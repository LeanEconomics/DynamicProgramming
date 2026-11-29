/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Sequential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Recursive competitive equilibrium

Ljungqvist and Sargent (LS), §8.9, pp. 274–279.

The event tree is Markov (`ls_markovProb` with a time-invariant transition matrix `π(s'|s)`) and
endowments are time-invariant functions of the current state, `yⁱ_t(sᵗ) = ȳⁱ(s_t)`. Throughout,
`(q, c)` is an interior Arrow–Debreu equilibrium with `q⁰₀(s₀) = 1`.

* (8.9.3): consumption is a function of the current state (`eq_8_9_3`, `eq_8_9_3_fn`).
* (8.9.4): the pricing kernel depends only on the current state (`eq_8_9_4`,
  `ls_Qtilde_markov`).
* **Proposition 4** (`proposition_4`): Arrow–Debreu relative prices are not history dependent.
* (8.9.5)–(8.9.6): natural debt limits and wealth are history independent (`eq_8_9_5`,
  `eq_8_9_6`).
* (8.9.8) along the equilibrium: the continuation utility satisfies the Bellman recursion
  (`eq_8_9_8_value`).
* (8.9.13): the debt limits satisfy `Ā(s) = ȳ(s) + Σ_{s'} Q(s'|s) Ā(s')` (`ls_debtLimit_rec`,
  `eq_8_9_13`); because `Q = β D⁻¹ π D` with `D = diag(u'(c̄))`, the matrix `I − Q` is
  invertible, so (8.9.13) determines `Ā = (I − Q)⁻¹ ȳ` uniquely (`ls_fixed_beta_stochastic`,
  `ls_eq_8_9_13_unique`, `ls_eq_8_9_13_inverse`).
* The equilibrium wealth `Ῡ` satisfies the recursive budget (8.9.9) with equality, the debt
  limits (8.9.10b) strictly, and the clearing condition (c) of the definition of a recursive
  competitive equilibrium (`ls_recursive_budget`).

Departures. (8.9.13) is printed with `Āⁱ(s'|s)`; the debt limit is a function `Āⁱ(s')` of the
state only (8.9.5). The value functions `vⁱ(a, s)` of the consumer's problem (8.9.8) at wealth
levels other than the equilibrium ones are not formalised: the Bellman recursion is proved along
the equilibrium, where its optimality is Proposition 3.
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {ι S : Type*}

/-- In the Markov tree, `π(s_{t+1} | sᵗ) = π(s_{t+1} | s_t)`: one-step conditional probabilities
are the transition probabilities. -/
theorem ls_markov_condPr_one [Fintype S] (π0 : S → S → ℝ) (s0 : S) (hπ : ∀ s s', 0 ≤ π0 s s')
    (hsum : ∀ s, ∑ s', π0 s s' = 1) (h : List S) (s : S)
    (hh : 0 < (ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum)).pr h) :
    po_condPr (ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum)) (s :: h) h =
      π0 (h.headD s0) s := by
  have := eq_8_9_2 (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum) [s] h hh
  simpa [ls_chain] using this

/-- LS, (8.9.3), p. 276: with Markov endowments `yⁱ_t(sᵗ) = ȳⁱ(s_t)`, equilibrium consumption at
nodes of positive probability depends only on the current state. -/
theorem eq_8_9_3 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (s0 : S) (ybar : ι → S → ℝ) (hy : ∀ i h, y i h = ybar i (h.headD s0))
    {h h' : List S} (hh : 0 < E.P.pr h) (hh' : 0 < E.P.pr h') (hs : h.headD s0 = h'.headD s0)
    (i : ι) : c i h = c i h' :=
  proposition_2 E hE hq0 hu hpos hh hh' (by simp only [hy, hs]) i

/-- LS, (8.9.3), p. 276: `cⁱ_t(sᵗ) = c̄ⁱ(s_t)` for a function `c̄ⁱ` of the state, at nodes of
positive probability. -/
theorem eq_8_9_3_fn [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (s0 : S) (ybar : ι → S → ℝ) (hy : ∀ i h, y i h = ybar i (h.headD s0)) :
    ∃ cbar : ι → S → ℝ, ∀ i h, 0 < E.P.pr h → c i h = cbar i (h.headD s0) := by
  classical
  refine ⟨fun i x => if hx : ∃ h, 0 < E.P.pr h ∧ h.headD s0 = x then c i hx.choose else 0,
    fun i h hh => ?_⟩
  have hx : ∃ g, 0 < E.P.pr g ∧ g.headD s0 = h.headD s0 := ⟨h, hh, rfl⟩
  simp only [hx, ↓reduceDIte]
  exact eq_8_9_3 E hE hq0 hu hpos s0 ybar hy hh hx.choose_spec.1 hx.choose_spec.2.symm i

/-- LS, (8.9.4), p. 276: in the Markov economy the sequential pricing kernel at a node of
positive probability is `Q̃_t(s_{t+1}|sᵗ) = β uᵢ'(cⁱ(s^{t+1}))/uᵢ'(cⁱ(sᵗ)) π(s_{t+1}|s_t)`. -/
theorem eq_8_9_4 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (π0 : S → S → ℝ) (s0 : S) (hπ : ∀ s s', 0 ≤ π0 s s') (hsum : ∀ s, ∑ s', π0 s s' = 1)
    (hP : E.P = ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum))
    (i : ι) {h : List S} (hh : 0 < E.P.pr h) (s : S) :
    ls_Qtilde q h s = E.β * deriv (E.u i) (c i (s :: h)) / deriv (E.u i) (c i h) *
      π0 (h.headD s0) s := by
  rw [eq_8_8_8 E hE hq0 hu hpos i h s hh]
  congr 1
  have hh' := hh
  rw [hP] at hh' ⊢
  exact ls_markov_condPr_one π0 s0 hπ hsum h s hh'

/-- In the Markov tree `π_{t+1}(s^{t+1}) = π(s_{t+1}|s_t) π_t(sᵗ)`. -/
theorem ls_markov_pr_cons [Fintype S] (π0 : S → S → ℝ) (s0 : S) (hπ : ∀ s s', 0 ≤ π0 s s')
    (hsum : ∀ s, ∑ s', π0 s s' = 1) (h : List S) (s : S) :
    (ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum)).pr (s :: h) =
      π0 (h.headD s0) s * (ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum)).pr h :=
  rfl

/-- LS, (8.9.4), p. 276 ("the pricing kernel in the sequential-trading equilibrium is a function
only of the current state"): two nodes of positive probability in the same current state have
the same kernel `Q̃(·|sᵗ) = Q(·|s_t)`. -/
theorem ls_Qtilde_markov [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (π0 : S → S → ℝ) (s0 : S) (hπ : ∀ s s', 0 ≤ π0 s s') (hsum : ∀ s, ∑ s', π0 s s' = 1)
    (hP : E.P = ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum))
    (ybar : ι → S → ℝ) (hy : ∀ i h, y i h = ybar i (h.headD s0)) [Nonempty ι]
    {h h' : List S} (hh : 0 < E.P.pr h) (hh' : 0 < E.P.pr h') (hs : h.headD s0 = h'.headD s0)
    (s : S) : ls_Qtilde q h s = ls_Qtilde q h' s := by
  set i : ι := Classical.arbitrary ι
  rcases (hπ (h.headD s0) s).lt_or_eq with hp | hp
  · have h1 : 0 < E.P.pr (s :: h) := by
      rw [hP, ls_markov_pr_cons]; rw [hP] at hh; exact mul_pos hp hh
    have h2 : 0 < E.P.pr (s :: h') := by
      rw [hP, ls_markov_pr_cons, ← hs]; rw [hP] at hh'; exact mul_pos hp hh'
    rw [eq_8_9_4 E hE hq0 hu hpos π0 s0 hπ hsum hP i hh s,
      eq_8_9_4 E hE hq0 hu hpos π0 s0 hπ hsum hP i hh' s, hs,
      eq_8_9_3 E hE hq0 hu hpos s0 ybar hy h1 h2 (by simp) i,
      eq_8_9_3 E hE hq0 hu hpos s0 ybar hy hh hh' hs i]
  · have h1 : E.P.pr (s :: h) = 0 := by rw [hP, ls_markov_pr_cons, ← hp, zero_mul]
    have h2 : E.P.pr (s :: h') = 0 := by rw [hP, ls_markov_pr_cons, ← hs, ← hp, zero_mul]
    unfold ls_Qtilde
    rw [ls_q_zero E hE hq0 hu hpos i h1, ls_q_zero E hE hq0 hu hpos i h2, zero_div, zero_div]

/-- **Proposition 4** (LS, p. 276). With Markov endowments, the Arrow–Debreu price of
date-`t`, history-`sᵗ` goods in units of date-`τ`, history-`s^τ` goods is not history dependent:
two nodes `s^τ`, `s̃^j` of positive probability in the same state, followed by the same events
`l`, give `q^τ_t(s^τ, l) = q^j_k(s̃^j, l)`, whatever their dates and histories. -/
theorem proposition_4 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (π0 : S → S → ℝ) (s0 : S) (hπ : ∀ s s', 0 ≤ π0 s s') (hsum : ∀ s, ∑ s', π0 s s' = 1)
    (hP : E.P = ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum))
    (ybar : ι → S → ℝ) (hy : ∀ i h, y i h = ybar i (h.headD s0)) [Nonempty ι]
    {h h' : List S} (hh : 0 < E.P.pr h) (hh' : 0 < E.P.pr h') (hs : h.headD s0 = h'.headD s0)
    (l : List S) : q (l ++ h) / q h = q (l ++ h') / q h' := by
  set i : ι := Classical.arbitrary ι
  have hcond : po_condPr E.P (l ++ h) h = po_condPr E.P (l ++ h') h' := by
    have hh1 := hh
    have hh1' := hh'
    rw [hP] at hh1 hh1' ⊢
    exact ls_markov_property π0 s0 hπ hsum l h h' hh1 hh1' hs
  rw [eq_8_7_5 E hE hq0 hu hpos i l h hh, eq_8_7_5 E hE hq0 hu hpos i l h' hh', hcond,
    eq_8_9_3 E hE hq0 hu hpos s0 ybar hy hh hh' hs i]
  rcases (show 0 ≤ po_condPr E.P (l ++ h') h' from
      div_nonneg (E.P.nonneg _) (E.P.nonneg _)).lt_or_eq with hc | hc
  · have hp1 : 0 < E.P.pr (l ++ h) := by
      have := (po_condPr_root E.P (l ++ h) h hh).2
      rw [this, hcond]; exact mul_pos hc hh
    have hp2 : 0 < E.P.pr (l ++ h') := by
      have := (po_condPr_root E.P (l ++ h') h' hh').2
      rw [this]; exact mul_pos hc hh'
    rw [eq_8_9_3 E hE hq0 hu hpos s0 ybar hy hp1 hp2
      (by rw [ls_headD_append, ls_headD_append, hs]) i]
  · rw [← hc, mul_zero, mul_zero]

/-- The ratio `q^t_τ = q⁰(l ++ h)/q⁰(h)` vanishes unless `(h, l)` has positive probability. -/
theorem ls_ratio_ne_zero [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h) (i : ι)
    {g h : List S} (hr : q g / q h ≠ 0) : 0 < E.P.pr g := by
  rcases (E.P.nonneg g).lt_or_eq with hp | hp
  · exact hp
  · exact absurd (by rw [ls_q_zero E hE hq0 hu hpos i hp.symm, zero_div]) hr

/-- LS, (8.9.5) and (8.9.6), p. 276: in the Markov economy the natural debt limits and the
financial wealth are history independent, `Aⁱ_t(sᵗ) = Āⁱ(s_t)`, `Υⁱ_t(sᵗ) = Ῡⁱ(s_t)`: two
nodes of positive probability in the same state have the same values. -/
theorem eq_8_9_5 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (π0 : S → S → ℝ) (s0 : S) (hπ : ∀ s s', 0 ≤ π0 s s') (hsum : ∀ s, ∑ s', π0 s s' = 1)
    (hP : E.P = ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum))
    (ybar : ι → S → ℝ) (hy : ∀ i h, y i h = ybar i (h.headD s0)) [Nonempty ι]
    {h h' : List S} (hh : 0 < E.P.pr h) (hh' : 0 < E.P.pr h') (hs : h.headD s0 = h'.headD s0)
    (i : ι) :
    ls_debtLimit q (y i) h = ls_debtLimit q (y i) h' ∧
      ls_Upsilon q (c i) (y i) h = ls_Upsilon q (c i) (y i) h' := by
  have hratio := proposition_4 E hE hq0 hu hpos π0 s0 hπ hsum hP ybar hy hh hh' hs
  have hhead : ∀ l, (l ++ h).headD s0 = (l ++ h').headD s0 := fun l => by
    rw [ls_headD_append, ls_headD_append, hs]
  unfold ls_debtLimit ls_Upsilon ls_tail
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine ⟨tsum_congr fun l => ?_, tsum_congr fun l => ?_⟩
  · have e1 : (q h)⁻¹ * (q (l ++ h) * y i (l ++ h)) = q (l ++ h) / q h * y i (l ++ h) := by ring
    have e2 : (q h')⁻¹ * (q (l ++ h') * y i (l ++ h')) =
        q (l ++ h') / q h' * y i (l ++ h') := by ring
    rw [e1, e2, hratio l, hy, hy, hhead]
  · have e1 : (q h)⁻¹ * (q (l ++ h) * (c i (l ++ h) - y i (l ++ h))) =
        q (l ++ h) / q h * (c i (l ++ h) - y i (l ++ h)) := by ring
    have e2 : (q h')⁻¹ * (q (l ++ h') * (c i (l ++ h') - y i (l ++ h'))) =
        q (l ++ h') / q h' * (c i (l ++ h') - y i (l ++ h')) := by ring
    rw [e1, e2, hratio l, hy, hy, hhead]
    by_cases hr : q (l ++ h') / q h' = 0
    · rw [hr, zero_mul, zero_mul]
    · have hp2 := ls_ratio_ne_zero E hE hq0 hu hpos i hr
      have hp1 := ls_ratio_ne_zero E hE hq0 hu hpos i (by rwa [hratio l])
      rw [eq_8_9_3 E hE hq0 hu hpos s0 ybar hy hp1 hp2 (hhead l) i]

/-- LS, (8.9.6), p. 276: financial wealth is history independent (the second half of
`eq_8_9_5`). -/
theorem eq_8_9_6 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (π0 : S → S → ℝ) (s0 : S) (hπ : ∀ s s', 0 ≤ π0 s s') (hsum : ∀ s, ∑ s', π0 s s' = 1)
    (hP : E.P = ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum))
    (ybar : ι → S → ℝ) (hy : ∀ i h, y i h = ybar i (h.headD s0)) [Nonempty ι]
    {h h' : List S} (hh : 0 < E.P.pr h) (hh' : 0 < E.P.pr h') (hs : h.headD s0 = h'.headD s0)
    (i : ι) : ls_Upsilon q (c i) (y i) h = ls_Upsilon q (c i) (y i) h' :=
  (eq_8_9_5 E hE hq0 hu hpos π0 s0 hπ hsum hP ybar hy hh hh' hs i).2

/-- LS, (8.9.13) in history form, p. 278: at a node of positive probability the natural debt
limit satisfies `Aⁱ_t(sᵗ) = yⁱ_t(sᵗ) + Σ_{s'} Q̃_t(s'|sᵗ) Aⁱ_{t+1}(sᵗ, s')`. -/
theorem ls_debtLimit_rec [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) :
    ls_debtLimit q (y i) h = y i h + ∑ s, ls_Qtilde q h s * ls_debtLimit q (y i) (s :: h) := by
  have hq := (ls_q_pos E hE hq0 hu hpos i hh).ne'
  have hsum := eq_13_5 hE.1 (po_Lplus_subset_Linfty (hy i))
  unfold ls_debtLimit
  rw [ls_tail_rec hsum h, mul_add, Finset.mul_sum]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun s _ => ?_
    unfold ls_Qtilde
    rcases (E.P.nonneg (s :: h)).lt_or_eq with hp | hp
    · have := (ls_q_pos E hE hq0 hu hpos i hp).ne'
      field_simp
    · rw [ls_q_zero E hE hq0 hu hpos i hp.symm]
      have hz : ls_tail (fun g => q g * y i g) (s :: h) = 0 := by
        unfold ls_tail
        have : ∀ l, q (l ++ s :: h) = 0 := fun l =>
          ls_q_zero E hE hq0 hu hpos i (ls_pr_append_zero E.P hp.symm l)
        simp [this]
      simp [hz]

/-- LS, (8.9.13), p. 278, corrected: in the Markov economy, if `Aⁱ_t(sᵗ) = Āⁱ(s_t)` at the
nodes of positive probability (8.9.5), then at every state `x` reached with positive probability
`Āⁱ(x) = ȳⁱ(x) + Σ_{s'} Q(s'|x) Āⁱ(s')`, with `Q(s'|x) = Q̃(s'|sᵗ)` the kernel of (8.9.4). The
debt limit on the right is `Āⁱ(s')`, not `Āⁱ(s'|s)` as printed. -/
theorem eq_8_9_13 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hyb : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h)
    (π0 : S → S → ℝ) (s0 : S) (hπ : ∀ s s', 0 ≤ π0 s s') (hsum : ∀ s, ∑ s', π0 s s' = 1)
    (hP : E.P = ls_markovProb (fun _ => π0) s0 (fun _ => hπ) (fun _ => hsum))
    (ybar : ι → S → ℝ) (hy : ∀ i h, y i h = ybar i (h.headD s0)) (i : ι)
    (Abar : S → ℝ) (hA : ∀ g, 0 < E.P.pr g → ls_debtLimit q (y i) g = Abar (g.headD s0))
    {h : List S} (hh : 0 < E.P.pr h) :
    Abar (h.headD s0) = ybar i (h.headD s0) + ∑ s, ls_Qtilde q h s * Abar s := by
  rw [← hA h hh, ls_debtLimit_rec E hyb hE hq0 hu hpos i hh, hy]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases (hπ (h.headD s0) s).lt_or_eq with hp | hp
  · have h1 : 0 < E.P.pr (s :: h) := by
      rw [hP, ls_markov_pr_cons]; rw [hP] at hh; exact mul_pos hp hh
    rw [hA _ h1]
    rfl
  · have h1 : E.P.pr (s :: h) = 0 := by rw [hP, ls_markov_pr_cons, ← hp, zero_mul]
    unfold ls_Qtilde
    rw [ls_q_zero E hE hq0 hu hpos i h1, zero_div, zero_mul, zero_mul]

/-- The fixed points of `w = β π w` for a stochastic matrix `π` and `0 ≤ β < 1` are zero. -/
theorem ls_fixed_beta_stochastic [Fintype S] {π0 : S → S → ℝ} (hπ : ∀ s s', 0 ≤ π0 s s')
    (hsum : ∀ s, ∑ s', π0 s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {w : S → ℝ}
    (hw : ∀ s, w s = β * ∑ s', π0 s s' * w s') : w = 0 := by
  rcases isEmpty_or_nonempty S with hS | hS
  · funext s
    exact isEmptyElim s
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun s => |w s|) Finset.univ_nonempty
  have hle : |w m| ≤ β * |w m| := by
    calc |w m| = β * |∑ s', π0 m s' * w s'| := by rw [hw m, abs_mul, abs_of_nonneg hβ0]
      _ ≤ β * ∑ s', π0 m s' * |w m| := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
          rw [abs_mul, abs_of_nonneg (hπ m s')]
          exact mul_le_mul_of_nonneg_left (hm s' (Finset.mem_univ _)) (hπ m s')
      _ = β * |w m| := by rw [← Finset.sum_mul, hsum, one_mul]
  have hz : |w m| = 0 := by
    have := abs_nonneg (w m)
    nlinarith
  funext s
  have := hm s (Finset.mem_univ s)
  rw [hz] at this
  exact abs_nonpos_iff.mp this

/-- LS, (8.9.13), p. 278: with `Q(s'|s) = β d(s')/d(s) π(s'|s)` (`d = u'(c̄) > 0`, as in (8.9.4)),
the recursion `Ā = ȳ + Q Ā` has at most one solution. -/
theorem ls_eq_8_9_13_unique [Fintype S] {π0 : S → S → ℝ} (hπ : ∀ s s', 0 ≤ π0 s s')
    (hsum : ∀ s, ∑ s', π0 s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d ybar A1 A2 : S → ℝ}
    (hd : ∀ s, 0 < d s)
    (h1 : ∀ s, A1 s = ybar s + ∑ s', β * d s' / d s * π0 s s' * A1 s')
    (h2 : ∀ s, A2 s = ybar s + ∑ s', β * d s' / d s * π0 s s' * A2 s') : A1 = A2 := by
  have hw := ls_fixed_beta_stochastic hπ hsum hβ0 hβ1 (w := fun s => d s * (A1 s - A2 s))
    (fun s => by
      have e1 := h1 s
      have e2 := h2 s
      have hds := (hd s).ne'
      have : A1 s - A2 s = ∑ s', β * d s' / d s * π0 s s' * (A1 s' - A2 s') := by
        rw [e1, e2]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [this, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      field_simp)
  funext s
  have := congrFun hw s
  simp only [Pi.zero_apply, mul_eq_zero] at this
  rcases this with h | h
  · exact absurd h (hd s).ne'
  · linarith

/-- LS, (8.9.13), p. 278: the matrix `I − Q`, `Q(s'|s) = β d(s')/d(s) π(s'|s)`, is invertible, and
the debt limits are `Ā = (I − Q)⁻¹ ȳ`. -/
theorem ls_eq_8_9_13_inverse [Fintype S] [DecidableEq S] {π0 : S → S → ℝ}
    (hπ : ∀ s s', 0 ≤ π0 s s') (hsum : ∀ s, ∑ s', π0 s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {d ybar A : S → ℝ} (hd : ∀ s, 0 < d s)
    (hA : ∀ s, A s = ybar s + ∑ s', β * d s' / d s * π0 s s' * A s') :
    IsUnit (1 - Matrix.of fun s s' => β * d s' / d s * π0 s s') ∧
      A = (1 - Matrix.of fun s s' => β * d s' / d s * π0 s s')⁻¹.mulVec ybar := by
  set Q : Matrix S S ℝ := Matrix.of fun s s' => β * d s' / d s * π0 s s' with hQ
  have hinj : Function.Injective (1 - Q).mulVec := by
    intro x z hxz
    have hsub : (1 - Q).mulVec (x - z) = 0 := by
      rw [Matrix.mulVec_sub, hxz, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsub
    have := ls_eq_8_9_13_unique hπ hsum hβ0 hβ1 (ybar := 0) (A1 := x - z) (A2 := 0) hd
      (fun s => by
        have e := congrFun hsub s
        simp only [Pi.sub_apply, Pi.zero_apply, hQ, Matrix.mulVec, dotProduct,
          Matrix.of_apply] at e
        simp only [Pi.sub_apply, Pi.zero_apply, zero_add]
        linarith)
      (fun s => by simp)
    exact sub_eq_zero.mp this
  have hunit : IsUnit (1 - Q) := (Matrix.mulVec_injective_iff_isUnit).mp hinj
  refine ⟨hunit, ?_⟩
  have hfix : (1 - Q).mulVec A = ybar := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    funext s
    simp only [Pi.sub_apply, hQ, Matrix.mulVec, dotProduct, Matrix.of_apply]
    linarith [hA s]
  rw [← hfix, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    hunit), Matrix.one_mulVec]

/-- LS, (8.9.9)–(8.9.10) and condition (c) of the definition of a recursive competitive
equilibrium, p. 278, at the equilibrium wealth: at a node of positive probability with wealth
`a = Υⁱ(sᵗ)`, consumption `c = cⁱ(sᵗ) ≥ 0` and next-period wealth `â(s') = Υⁱ(sᵗ, s')` satisfy the
budget (8.9.9) with equality, the debt limits (8.9.10b) hold (strictly), and the portfolios
clear. -/
theorem ls_recursive_budget [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) :
    (c i h + ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      y i h + ls_Upsilon q (c i) (y i) h) ∧ 0 ≤ c i h ∧
      (∀ s, 0 < E.P.pr (s :: h) →
        -ls_Upsilon q (c i) (y i) (s :: h) < ls_debtLimit q (y i) (s :: h)) ∧
      ∀ s, ∑ k, ls_Upsilon q (c k) (y k) (s :: h) = 0 :=
  ⟨ls_sequential_budget E hy hE hq0 hu hpos i hh, (hpos i h).le,
    fun _ hs => ls_debt_limit_slack E hy hE hq0 hu hpos i hs,
    fun s => ls_Upsilon_sum E hy hE (s :: h)⟩

/-- LS, (8.9.8), p. 277, along the equilibrium: the continuation utility
`Vⁱ(sᵗ) = (βᵗ π_t(sᵗ))⁻¹ Σ_{s^τ|sᵗ} β^τ uᵢ(cⁱ_τ) π_τ` satisfies the Bellman recursion
`Vⁱ(sᵗ) = uᵢ(cⁱ_t(sᵗ)) + β Σ_{s'} π(s'|sᵗ) Vⁱ(sᵗ, s')`; by Proposition 3 it is the maximal
utility attainable from the wealth `Υⁱ_t(sᵗ)`. -/
theorem eq_8_9_8_value [Fintype S] (E : POEconomy ι S) (i : ι) {x : List S → ℝ}
    (hx : x ∈ po_Lplus S) {h : List S} (hh : 0 < E.P.pr h) :
    (po_w E h)⁻¹ * ls_tail (fun g => po_w E g * E.u i (x g)) h =
      E.u i (x h) + E.β * ∑ s, po_condPr E.P (s :: h) h *
        ((po_w E (s :: h))⁻¹ * ls_tail (fun g => po_w E g * E.u i (x g)) (s :: h)) := by
  have hw := ls_w_pos E hh
  rw [ls_tail_rec (eq_13_1 E i hx) h, mul_add, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases (E.P.nonneg (s :: h)).lt_or_eq with hp | hp
  · have hws := (ls_w_pos E hp).ne'
    unfold po_condPr
    simp only [po_w, List.length_cons, pow_succ] at hws ⊢
    have hb := (pow_pos E.β_pos h.length).ne'
    have hβ := E.β_pos.ne'
    field_simp
  · have hz : ls_tail (fun g => po_w E g * E.u i (x g)) (s :: h) = 0 := by
      unfold ls_tail
      have : ∀ l, po_w E (l ++ s :: h) = 0 := fun l => by
        simp [po_w, ls_pr_append_zero E.P hp.symm l]
      simp [this]
    rw [hz]
    simp

end LS.CompleteMarkets
