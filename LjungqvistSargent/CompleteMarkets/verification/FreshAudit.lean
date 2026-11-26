import CompleteMarkets.POEventTree
import CompleteMarkets.RDTree
import CompleteMarkets.POPareto
import CompleteMarkets.POTimeZero
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OperatorsFixedPoints.SpectralRadius
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.InfiniteSum.Order
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The event tree and Markov histories

Ljungqvist and Sargent (LS), §8.2, pp. 249–250, and §8.9.1, p. 275.

The chapter's event tree is Miao's `POProb`: a history `sᵗ = [s₀, s₁, …, s_t]` with `s₀` given
is recorded by the list `[s_t, …, s₁]` of the later events, newest first; the root `s⁰` is `[]`,
the date of a node is its length, and the histories `sᵗ | sᵗ` following a node `h` are the
lists `l ++ h`. This module adds the sums over the tree that the chapter uses:

* `ls_tail G h = Σ_{sᵗ | h} G(sᵗ)`, the sum over the subtree at `h`, and its one-step recursion
  `ls_tail_rec`: the node itself plus the subtrees of its immediate successors.
* `ls_tsum_dates`: a sum over all histories is the sum over dates of the finite sums over the
  histories of each date.
* The Markov histories of §8.9.1: `ls_markovProb P s₀` is the probability on histories induced by
  transition probabilities `P t s s' = Prob(s_t = s' | s_{t−1} = s)` (time-varying in general,
  as in Example 4 of §8.6.5), and (8.9.1)–(8.9.2) hold (`eq_8_9_1`, `eq_8_9_2`); with a
  time-invariant chain the conditional probabilities depend only on the current state
  (`ls_markov_property`).
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {S : Type*}

/-- The sum over the nonempty histories splits by their oldest event: a list is `[]` or
`l ++ [s]`. -/
theorem ls_tsum_list_split [Fintype S] {F : List S → ℝ} (hF : Summable F) :
    ∑' l, F l = F [] + ∑ s, ∑' l, F (l ++ [s]) := by
  classical
  rw [hF.tsum_eq_add_tsum_ite []]
  congr 1
  have hinj := rd_snoc_injective S
  have hsupp : Function.support (fun l : List S => if l = [] then 0 else F l) ⊆
      Set.range (fun x : List S × S => x.1 ++ [x.2]) := by
    intro l hl
    have hne : l ≠ [] := by
      intro h
      apply hl
      simp [h]
    exact ⟨(l.dropLast, l.getLast hne), List.dropLast_append_getLast hne⟩
  rw [← hinj.tsum_eq hsupp]
  simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, ↓reduceIte]
  have hs : Summable (fun p : S × List S => F (p.2 ++ [p.1])) :=
    (hF.comp_injective hinj).comp_injective (Equiv.prodComm S (List S)).injective
  rw [← (Equiv.prodComm S (List S)).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hs.tsum_prod' fun s => hF.comp_injective (List.append_left_injective [s]), tsum_fintype]

/-- LS, §8.2: the sum `Σ_{sᵗ | h} G(sᵗ)` of `G` over the histories that follow the node `h`
(the node itself included). -/
noncomputable def ls_tail (G : List S → ℝ) (h : List S) : ℝ :=
  ∑' l, G (l ++ h)

/-- A summable family is summable on every subtree. -/
theorem ls_summable_tail {G : List S → ℝ} (hG : Summable G) (h : List S) :
    Summable fun l => G (l ++ h) :=
  hG.comp_injective (List.append_left_injective h)

/-- LS, §8.2: the subtree sum at `h` is the value at `h` plus the subtree sums at the immediate
successors `(h, s)`. -/
theorem ls_tail_rec [Fintype S] {G : List S → ℝ} (hG : Summable G) (h : List S) :
    ls_tail G h = G h + ∑ s, ls_tail G (s :: h) := by
  unfold ls_tail
  rw [ls_tsum_list_split (ls_summable_tail hG h)]
  simp only [List.nil_append, List.append_assoc, List.singleton_append]

/-- The subtree sum at the root is the sum over the whole tree. -/
theorem ls_tail_root (G : List S → ℝ) : ls_tail G [] = ∑' l, G l := by
  simp [ls_tail]

/-- A sum over all histories is the sum over dates `t` of the sums over the histories of
date `t`. -/
theorem ls_tsum_dates [Fintype S] {G : List S → ℝ} (hG : Summable G) :
    ∑' l, G l = ∑' t, ∑ f : Fin t → S, G (List.ofFn f) := by
  rw [← (List.equivSigmaTuple (α := S)).symm.tsum_eq]
  have hs : Summable fun x : (Σ n, Fin n → S) => G (List.equivSigmaTuple.symm x) :=
    hG.comp_injective (List.equivSigmaTuple (α := S)).symm.injective
  rw [hs.tsum_sigma' fun n => Summable.of_finite]
  refine tsum_congr fun t => ?_
  rw [tsum_fintype]
  rfl

/-- The subtree sum by dates: `Σ_{sᵗ | h} G = Σ_j Σ_{f : Fin j → S} G(f ++ h)`. -/
theorem ls_tail_dates [Fintype S] {G : List S → ℝ} (hG : Summable G) (h : List S) :
    ls_tail G h = ∑' j, ∑ f : Fin j → S, G (List.ofFn f ++ h) :=
  ls_tsum_dates (ls_summable_tail hG h)

/-- The probability of a history induced by transition probabilities `P t s s'` (from the
state at `t − 1` to the state at `t`) and the initial state `s₀`. -/
noncomputable def ls_markovPr (P : ℕ → S → S → ℝ) (s0 : S) : List S → ℝ
  | [] => 1
  | s :: h => P (h.length + 1) (h.headD s0) s * ls_markovPr P s0 h

/-- The probability of the continuation `l` of a node at date `t` in state `x`:
`π(s_{t+1} | x) π(s_{t+2} | s_{t+1}) ⋯`. -/
noncomputable def ls_chain (P : ℕ → S → S → ℝ) (x : S) (t : ℕ) : List S → ℝ
  | [] => 1
  | s :: l => P (l.length + t + 1) (l.headD x) s * ls_chain P x t l

/-- LS, §8.9.1, p. 275: the probability on histories induced by a Markov chain with transition
probabilities `P t s s'` and the observed initial state `s₀` (`π₀(s₀) = 1`). -/
noncomputable def ls_markovProb [Fintype S] (P : ℕ → S → S → ℝ) (s0 : S)
    (hP : ∀ t s s', 0 ≤ P t s s') (hsum : ∀ t s, ∑ s', P t s s' = 1) : POProb S where
  pr := ls_markovPr P s0
  nonneg h := by
    induction h with
    | nil => simp [ls_markovPr]
    | cons s h ih => exact mul_nonneg (hP _ _ _) ih
  root := rfl
  consistent h := by
    simp only [ls_markovPr]
    rw [← Finset.sum_mul, hsum, one_mul]

/-- LS, (8.9.1), p. 275: `π_t(sᵗ) = π(s_t | s_{t−1}) π_{t−1}(sᵗ⁻¹)`, so that
`π_t(sᵗ) = π(s_t|s_{t−1}) ⋯ π(s₁|s₀) π₀(s₀)` with `π₀(s₀) = 1`. -/
theorem eq_8_9_1 (P : ℕ → S → S → ℝ) (s0 : S) (s : S) (h : List S) :
    ls_markovPr P s0 (s :: h) = P (h.length + 1) (h.headD s0) s * ls_markovPr P s0 h ∧
      ls_markovPr P s0 [] = 1 :=
  ⟨rfl, rfl⟩

/-- The head of `l ++ h` is the head of `l`, or the head of `h` when `l = []`. -/
theorem ls_headD_append (l h : List S) (s0 : S) :
    (l ++ h).headD s0 = l.headD (h.headD s0) := by
  cases l <;> simp

/-- The probability of `l ++ h` is the probability of `h` times the chain probability of the
continuation `l` from the state and date of `h`. -/
theorem ls_markovPr_append (P : ℕ → S → S → ℝ) (s0 : S) (l h : List S) :
    ls_markovPr P s0 (l ++ h) = ls_chain P (h.headD s0) h.length l * ls_markovPr P s0 h := by
  induction l with
  | nil => simp [ls_chain]
  | cons s l ih =>
    simp only [List.cons_append, ls_markovPr, ls_chain, ih, List.length_append,
      ls_headD_append]
    ring_nf

/-- LS, (8.9.2), p. 275: the conditional probability `π_t(sᵗ | s^τ)` of a continuation is the
product of the transition probabilities along it from `s_τ`; it does not depend on the history
before `τ`. -/
theorem eq_8_9_2 [Fintype S] (P : ℕ → S → S → ℝ) (s0 : S) (hP : ∀ t s s', 0 ≤ P t s s')
    (hsum : ∀ t s, ∑ s', P t s s' = 1) (l h : List S)
    (hh : 0 < (ls_markovProb P s0 hP hsum).pr h) :
    po_condPr (ls_markovProb P s0 hP hsum) (l ++ h) h = ls_chain P (h.headD s0) h.length l := by
  unfold po_condPr
  have hh' : 0 < ls_markovPr P s0 h := hh
  change ls_markovPr P s0 (l ++ h) / ls_markovPr P s0 h = _
  rw [ls_markovPr_append, mul_div_assoc, div_self hh'.ne', mul_one]

/-- With time-invariant transition probabilities the chain probability of a continuation does
not depend on the date. -/
theorem ls_chain_homog (Q : S → S → ℝ) (x : S) (t t' : ℕ) (l : List S) :
    ls_chain (fun _ => Q) x t l = ls_chain (fun _ => Q) x t' l := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [ls_chain, ih]

/-- LS, §8.9.1, p. 275 ("Because of the Markov property, the conditional probability
`π_t(sᵗ|s^τ)` depends only on the state `s_τ`"): for a time-invariant chain, two nodes in the
same current state, at any dates and after any histories, give their continuations the same
conditional probabilities. -/
theorem ls_markov_property [Fintype S] (Q : S → S → ℝ) (s0 : S) (hP : ∀ s s', 0 ≤ Q s s')
    (hsum : ∀ s, ∑ s', Q s s' = 1) (l h h' : List S)
    (hh : 0 < (ls_markovProb (fun _ => Q) s0 (fun _ => hP) (fun _ => hsum)).pr h)
    (hh' : 0 < (ls_markovProb (fun _ => Q) s0 (fun _ => hP) (fun _ => hsum)).pr h')
    (hs : h.headD s0 = h'.headD s0) :
    po_condPr (ls_markovProb (fun _ => Q) s0 (fun _ => hP) (fun _ => hsum)) (l ++ h) h =
      po_condPr (ls_markovProb (fun _ => Q) s0 (fun _ => hP) (fun _ => hsum)) (l ++ h') h' := by
  rw [eq_8_9_2 _ _ _ _ _ _ hh, eq_8_9_2 _ _ _ _ _ _ hh', hs]
  exact ls_chain_homog Q _ _ _ l

/-- The chain probabilities of the date-`j` continuations sum to one. -/
theorem ls_chain_sum [Fintype S] (P : ℕ → S → S → ℝ) (hsum : ∀ t s, ∑ s', P t s s' = 1)
    (x : S) (t : ℕ) : ∀ j : ℕ, ∑ f : Fin j → S, ls_chain P x t (List.ofFn f) = 1 := by
  intro j
  induction j with
  | zero => simp [ls_chain]
  | succ j ih =>
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ls_chain]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hsum, one_mul]
    exact ih

/-- The marginal law of the state recurses one date at a time: the date-`(t + 1)` expectation of
a function `F` of the current state is the date-`t` expectation of `Σ_{s'} P(t + 1, s_t, s') F(s')`.
-/
theorem ls_markov_marginal [Fintype S] (P : ℕ → S → S → ℝ) (s0 : S) (F : S → ℝ) (t : ℕ) :
    ∑ f : Fin (t + 1) → S, ls_markovPr P s0 (List.ofFn f) * F ((List.ofFn f).headD s0) =
      ∑ f : Fin t → S, ls_markovPr P s0 (List.ofFn f) *
        ∑ s, P (t + 1) ((List.ofFn f).headD s0) s * F s := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ls_markovPr,
    List.headD_cons, List.length_ofFn]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The probabilities of the date-`t` histories of a Markov tree sum to one. -/
theorem ls_markovPr_sum [Fintype S] (P : ℕ → S → S → ℝ) (s0 : S)
    (hsum : ∀ t s, ∑ s', P t s s' = 1) (t : ℕ) :
    ∑ f : Fin t → S, ls_markovPr P s0 (List.ofFn f) = 1 := by
  have := ls_chain_sum P hsum s0 0 t
  refine (Finset.sum_congr rfl fun f _ => ?_).trans this
  have h := ls_markovPr_append P s0 (List.ofFn f) []
  simpa [ls_markovPr] using h

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Preferences, feasibility and the Pareto problem

Ljungqvist and Sargent (LS), §§8.2–8.4, pp. 249–254.

The economy is Miao's `POEconomy`: `I` consumers (`ι`), a finite event set `S`, the common
discount factor `β ∈ (0, 1)`, common probabilities `π_t(sᵗ)` on the event tree and felicity
functions `uᵢ`; `po_U E i c = Σ_t Σ_{sᵗ} βᵗ uᵢ(cᵢ_t(sᵗ)) π_t(sᵗ)` is (8.2.1).

* `ls_Assumption u`: LS's assumptions on `uᵢ` (increasing, `C²`, strictly concave on `c ≥ 0`,
  `lim_{c↓0} u'(c) = +∞`). It is implied by Miao's Assumption 13.1.1, so `√c` is an instance.
  It gives differentiability and strictly decreasing marginal utility on `(0, ∞)`.
* (8.2.1) as a convergent sum and as `E₀ Σ βᵗ uᵢ(cᵢ_t)` (`eq_8_2_1`); feasibility (8.2.2) with
  inequality reduces to feasibility at equality (`ls_feasible_le_dominated`), the form used
  throughout (as in the text's "(8.2.2) at equality").
* The Pareto problem (8.4.1) is Miao's `po_SolvesPlanner`; efficiency in LS's sense is Pareto
  optimality (`ls_efficient_iff`); only ratios of weights matter (`ls_planner_smul`).
* The first-order conditions (8.4.2)–(8.4.5) (`eq_8_4_2` … `eq_8_4_5`), the determination of
  the allocation by (8.4.5) (`ls_foc_aggregate_unique`) and **Proposition 1**
  (`proposition_1`, `proposition_1_fn`).

Departures. The first-order conditions hold at nodes of positive probability, with positive
Pareto weights and interior consumption; at nodes of probability zero the planner is indifferent,
so Proposition 1 is stated at nodes of positive probability (as in Miao); the counterexample is
`proposition_2_zero_probability_counterexample` (module `Examples`). Interior consumption
(footnote 2) is a hypothesis.
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets Filter Topology

variable {ι S : Type*}

/-- LS, §8.2, p. 250: `u` is increasing, twice continuously differentiable and strictly concave
on the consumption set `c ≥ 0`, and satisfies the Inada condition `lim_{c↓0} u'(c) = +∞`
(differentiability on `c > 0`). -/
def ls_Assumption (u : ℝ → ℝ) : Prop :=
  StrictMonoOn u (Set.Ici 0) ∧ ContDiffOn ℝ 2 u (Set.Ioi 0) ∧
    StrictConcaveOn ℝ (Set.Ici 0) u ∧ Tendsto (deriv u) (𝓝[>] 0) atTop

/-- Miao's Assumption 13.1.1 implies LS's assumption. -/
theorem ls_assumption_of_miao {u : ℝ → ℝ} (hu : Assumption13_1_1 u) : ls_Assumption u :=
  ⟨hu.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1⟩

/-- LS, §8.2: `u(c) = √c` satisfies the assumptions, so they are not vacuous. -/
theorem ls_assumption_sqrt : ls_Assumption (fun c => √c) :=
  ls_assumption_of_miao assumption_13_1_1_sqrt

/-- Under LS's assumption `u` is differentiable at every `c > 0`. -/
theorem ls_differentiableAt {u : ℝ → ℝ} (hu : ls_Assumption u) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ u x :=
  ((hu.2.1.differentiableOn (by norm_num)) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)

/-- Under LS's assumption marginal utility is strictly decreasing on `(0, ∞)`. -/
theorem ls_strictAntiOn_deriv {u : ℝ → ℝ} (hu : ls_Assumption u) :
    StrictAntiOn (deriv u) (Set.Ioi 0) :=
  (hu.2.2.1.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    fun _ hx => ls_differentiableAt hu hx

/-- Under LS's assumption marginal utility is positive on `(0, ∞)`. -/
theorem ls_deriv_pos {u : ℝ → ℝ} (hu : ls_Assumption u) {x : ℝ} (hx : 0 < x) :
    0 < deriv u x := by
  have hc : ConcaveOn ℝ (Set.Ici 0) u := hu.2.2.1.concaveOn
  have hd := ls_differentiableAt hu hx
  have h2 : u (2 * x) ≤ u x + deriv u x * (2 * x - x) := by
    rcases lt_trichotomy (2 * x) x with hlt | heq | hgt
    · linarith
    · linarith
    · have := hc.slope_le_deriv (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr (by linarith)) hgt hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  have hlt : u x < u (2 * x) :=
    hu.1 (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  nlinarith

/-- LS, (8.2.1), p. 250: for `c ∈ L∞₊` the series `Uᵢ(cⁱ) = Σ_t Σ_{sᵗ} βᵗ uᵢ(cⁱ_t(sᵗ)) π_t(sᵗ)`
converges and equals `E₀ Σ_t βᵗ uᵢ(cⁱ_t)`, the sum over dates of `βᵗ` times the date-`t`
expectation. -/
theorem eq_8_2_1 [Fintype S] (E : POEconomy ι S) (i : ι) {x : List S → ℝ}
    (hx : x ∈ po_Lplus S) :
    Summable (fun h => po_w E h * E.u i (x h)) ∧
      po_U E i x = ∑' t, E.β ^ t * ∑ f : Fin t → S,
        E.P.pr (List.ofFn f) * E.u i (x (List.ofFn f)) := by
  refine ⟨eq_13_1 E i hx, ?_⟩
  rw [po_U, ls_tsum_dates (eq_13_1 E i hx)]
  refine tsum_congr fun t => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [po_w, List.length_ofFn]
  ring

/-- LS, (8.2.2), p. 250: feasibility with inequality, `Σᵢ cⁱ_t(sᵗ) ≤ Σᵢ yⁱ_t(sᵗ)`, for plans in
`L∞₊`. -/
def ls_FeasibleLe [Fintype ι] (y c : ι → List S → ℝ) : Prop :=
  (∀ i, c i ∈ po_Lplus S) ∧ ∀ h, ∑ i, c i h ≤ ∑ i, y i h

/-- LS, (8.2.2): an allocation feasible with inequality is weakly dominated, for every consumer,
by one feasible at equality (give the slack to one consumer). So the Pareto problem may be posed
with (8.2.2) at equality, as the text does. -/
theorem ls_feasible_le_dominated [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y c : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) (hc : ls_FeasibleLe y c) (i₀ : ι) :
    ∃ d, po_Feasible y d ∧ ∀ i, po_U E i (c i) ≤ po_U E i (d i) := by
  classical
  set d : ι → List S → ℝ := fun i h =>
    c i h + if i = i₀ then ∑ k, y k h - ∑ k, c k h else 0 with hd
  have hslack : ∀ h, 0 ≤ ∑ k, y k h - ∑ k, c k h := fun h => sub_nonneg.mpr (hc.2 h)
  have hle : ∀ i h, c i h ≤ d i h := by
    intro i h
    simp only [hd]
    split_ifs
    · linarith [hslack h]
    · linarith
  have hdy : ∀ i h, d i h ≤ ∑ k, y k h := by
    intro i h
    have hci : c i h ≤ ∑ k, c k h :=
      Finset.single_le_sum (f := fun k => c k h) (fun k _ => (hc.1 k).1 h) (Finset.mem_univ i)
    simp only [hd]
    split_ifs
    · linarith
    · linarith [hc.2 h]
  have hyB : BddAbove (Set.range fun h => ∑ k, y k h) := by
    choose B hB using fun k => (hy k).2
    refine ⟨∑ k, B k, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact Finset.sum_le_sum fun k _ => hB k ⟨h, rfl⟩
  have hdmem : ∀ i, d i ∈ po_Lplus S := by
    intro i
    refine ⟨fun h => ((hc.1 i).1 h).trans (hle i h), ?_⟩
    obtain ⟨B, hB⟩ := hyB
    exact ⟨B, by rintro _ ⟨h, rfl⟩; exact (hdy i h).trans (hB ⟨h, rfl⟩)⟩
  refine ⟨d, ⟨hdmem, fun h => ?_⟩, fun i => po_U_mono E i (hc.1 i) (hdmem i) (hle i)⟩
  simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- LS, §8.4, p. 253 ("We call an allocation efficient if it solves this problem for some set
of nonnegative `λᵢ`'s"): with concave continuous felicity functions, an allocation is Pareto
optimal iff it solves the Pareto problem (8.4.1) for some nonzero nonnegative weights
(Miao's Proposition 13.2.1). -/
theorem ls_efficient_iff [Fintype ι] [Fintype S] [Nonempty ι] (E : POEconomy ι S)
    (hconc : ∀ i, ConcaveOn ℝ (Set.Ici 0) (E.u i))
    (hcont : ∀ i, ContinuousOn (E.u i) (Set.Ici 0)) (y c : ι → List S → ℝ) :
    po_ParetoOptimal E y c ↔
      ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ lam ≠ 0 ∧ po_SolvesPlanner E y lam c :=
  proposition_13_2_1 E hconc hcont y c

/-- LS, §8.4, p. 254 ("only the ratios of the Pareto weights matter, so that we are free to
normalize the weights"): `c` solves the Pareto problem with weights `λ` iff it solves it with
`κ λ`, `κ > 0`. -/
theorem ls_planner_smul [Fintype ι] [Fintype S] (E : POEconomy ι S) (y : ι → List S → ℝ)
    (lam : ι → ℝ) (c : ι → List S → ℝ) {κ : ℝ} (hκ : 0 < κ) :
    po_SolvesPlanner E y (fun i => κ * lam i) c ↔ po_SolvesPlanner E y lam c := by
  unfold po_SolvesPlanner
  refine and_congr Iff.rfl (forall_congr' fun d => imp_congr Iff.rfl ?_)
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_iff_of_pos_left hκ

/-- The planner's first-order conditions: at a node of positive probability,
`λᵢ uᵢ'(cⁱ_t) = λⱼ uⱼ'(cʲ_t)` for all `i, j`. -/
theorem ls_planner_foc [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {lam : ι → ℝ} {c : ι → List S → ℝ} (hc : po_SolvesPlanner E y lam c)
    (hpos : ∀ i h, 0 < c i h) (hdiff : ∀ i h, DifferentiableAt ℝ (E.u i) (c i h))
    {h : List S} (hw : 0 < po_w E h) (i j : ι) :
    lam i * deriv (E.u i) (c i h) = lam j * deriv (E.u j) (c j h) := by
  by_cases hij : i = j
  · rw [hij]
  · have := po_planner_foc E hc hij h (hpos i h) (hpos j h) (hdiff i h) (hdiff j h)
    have h0 := (mul_eq_zero.mp this).resolve_left hw.ne'
    linarith

/-- The weight `βᵗ π_t(sᵗ)` of a node of positive probability is positive. -/
theorem ls_w_pos [Fintype S] (E : POEconomy ι S) {h : List S} (hh : 0 < E.P.pr h) :
    0 < po_w E h :=
  mul_pos (pow_pos E.β_pos _) hh

/-- LS, (8.4.2), p. 253: with the multiplier `θ_t(sᵗ) = λ₁ βᵗ u₁'(c¹_t(sᵗ)) π_t(sᵗ)` on the
feasibility constraint, the first-order condition `βᵗ uᵢ'(cⁱ_t(sᵗ)) π_t(sᵗ) = λᵢ⁻¹ θ_t(sᵗ)`
holds for each `i` at each node of positive probability (positive weights, interior
consumption). -/
theorem eq_8_4_2 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {lam : ι → ℝ} {c : ι → List S → ℝ} (hc : po_SolvesPlanner E y lam c)
    (hlam : ∀ i, 0 < lam i) (hpos : ∀ i h, 0 < c i h)
    (hdiff : ∀ i h, DifferentiableAt ℝ (E.u i) (c i h)) (i₁ : ι) {h : List S}
    (hh : 0 < E.P.pr h) (i : ι) :
    E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h =
      (lam i)⁻¹ * (lam i₁ * (E.β ^ h.length * deriv (E.u i₁) (c i₁ h) * E.P.pr h)) := by
  have hf := ls_planner_foc E hc hpos hdiff (ls_w_pos E hh) i i₁
  have hl := (hlam i).ne'
  have : lam i₁ * (E.β ^ h.length * deriv (E.u i₁) (c i₁ h) * E.P.pr h) =
      lam i * (E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h) := by
    linear_combination (E.β ^ h.length * E.P.pr h) * hf.symm
  rw [this, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]

/-- LS, (8.4.3), p. 253: `uᵢ'(cⁱ_t(sᵗ)) / u₁'(c¹_t(sᵗ)) = λ₁ / λᵢ` at nodes of positive
probability. -/
theorem eq_8_4_3 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {lam : ι → ℝ} {c : ι → List S → ℝ} (hc : po_SolvesPlanner E y lam c)
    (hlam : ∀ i, 0 < lam i) (hpos : ∀ i h, 0 < c i h)
    (hdiff : ∀ i h, DifferentiableAt ℝ (E.u i) (c i h)) (i₁ : ι) {h : List S}
    (hh : 0 < E.P.pr h) (i : ι) (hd1 : deriv (E.u i₁) (c i₁ h) ≠ 0) :
    deriv (E.u i) (c i h) / deriv (E.u i₁) (c i₁ h) = lam i₁ / lam i := by
  have hf := ls_planner_foc E hc hpos hdiff (ls_w_pos E hh) i i₁
  have hl := (hlam i).ne'
  rw [div_eq_div_iff hd1 hl]
  linarith

/-- LS, (8.4.4), p. 253: `cⁱ_t(sᵗ) = uᵢ'⁻¹(λᵢ⁻¹ λ₁ u₁'(c¹_t(sᵗ)))`, the inverse taken on
`(0, ∞)`. -/
theorem eq_8_4_4 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {lam : ι → ℝ} {c : ι → List S → ℝ} (hc : po_SolvesPlanner E y lam c)
    (hlam : ∀ i, 0 < lam i) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    {h : List S} (hh : 0 < E.P.pr h) (i i₁ : ι) :
    c i h = Function.invFunOn (deriv (E.u i)) (Set.Ioi 0)
      ((lam i)⁻¹ * lam i₁ * deriv (E.u i₁) (c i₁ h)) :=
  (eq_13_3 E hc hlam h (ls_w_pos E hh) (hpos · h)
    (fun k => ls_differentiableAt (hu k) (hpos k h))
    (fun k => (ls_strictAntiOn_deriv (hu k)).injOn) i i₁).2

/-- LS, (8.4.5), p. 253: substituting (8.4.4) into (8.2.2) at equality,
`Σᵢ uᵢ'⁻¹(λᵢ⁻¹ λ₁ u₁'(c¹_t(sᵗ))) = Σᵢ yⁱ_t(sᵗ)`. -/
theorem eq_8_4_5 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {lam : ι → ℝ} {c : ι → List S → ℝ} (hc : po_SolvesPlanner E y lam c)
    (hlam : ∀ i, 0 < lam i) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    {h : List S} (hh : 0 < E.P.pr h) (i₁ : ι) :
    ∑ i, Function.invFunOn (deriv (E.u i)) (Set.Ioi 0)
      ((lam i)⁻¹ * lam i₁ * deriv (E.u i₁) (c i₁ h)) = ∑ i, y i h :=
  eq_13_4 E hc hlam h (ls_w_pos E hh) (hpos · h)
    (fun k => ls_differentiableAt (hu k) (hpos k h))
    (fun k => (ls_strictAntiOn_deriv (hu k)).injOn) i₁

/-- LS, p. 253 ("Equation (8.4.5) is one equation in the one unknown `c¹_t(sᵗ)`"): two interior
consumption vectors that satisfy the first-order conditions `λᵢ uᵢ'(aᵢ) = λⱼ uⱼ'(aⱼ)` with the
same weights and have the same total are equal, since marginal utilities are strictly
decreasing. -/
theorem ls_foc_aggregate_unique [Fintype ι] {u : ι → ℝ → ℝ}
    (hanti : ∀ i, StrictAntiOn (deriv (u i)) (Set.Ioi 0)) {lam a b : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hfa : ∀ i j, lam i * deriv (u i) (a i) = lam j * deriv (u j) (a j))
    (hfb : ∀ i j, lam i * deriv (u i) (b i) = lam j * deriv (u j) (b j))
    (hsum : ∑ i, a i = ∑ i, b i) : a = b := by
  have key : ∀ (a b : ι → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ i j, lam i * deriv (u i) (a i) = lam j * deriv (u j) (a j)) →
      (∀ i j, lam i * deriv (u i) (b i) = lam j * deriv (u j) (b j)) →
      ∀ i, a i < b i → ∑ k, a k < ∑ k, b k := by
    intro a b ha hb hfa hfb i hlt
    have hd : deriv (u i) (b i) < deriv (u i) (a i) := hanti i (ha i) (hb i) hlt
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ _, hlt⟩
    have hk : deriv (u k) (b k) < deriv (u k) (a k) := by
      have : lam k * deriv (u k) (b k) < lam k * deriv (u k) (a k) := by
        rw [hfa k i, hfb k i]
        exact mul_lt_mul_of_pos_left hd (hlam i)
      exact lt_of_mul_lt_mul_left this (hlam k).le
    by_contra hcon
    push Not at hcon
    exact absurd (hanti k (hb k) (ha k) hcon) (not_lt.mpr hk.le)
  funext i
  rcases lt_trichotomy (a i) (b i) with hlt | heq | hgt
  · exact absurd hsum (key a b ha hb hfa hfb i hlt).ne
  · exact heq
  · exact absurd hsum.symm (key b a hb ha hfb hfa i hgt).ne

/-- **Proposition 1** (LS, p. 254). An efficient allocation (a solution of the Pareto problem
with positive weights, interior) is a function of the realized aggregate endowment only:
`cⁱ_t(sᵗ) = cⁱ_τ(s̃^τ)` whenever `Σⱼ yʲ_t(sᵗ) = Σⱼ yʲ_τ(s̃^τ)`, for histories of positive
probability, whatever their dates and the cross-section of endowments. -/
theorem proposition_1 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {lam : ι → ℝ} {c : ι → List S → ℝ} (hc : po_SolvesPlanner E y lam c)
    (hlam : ∀ i, 0 < lam i) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    {h h' : List S} (hh : 0 < E.P.pr h) (hh' : 0 < E.P.pr h')
    (hy : ∑ j, y j h = ∑ j, y j h') (i : ι) : c i h = c i h' :=
  po_risk_sharing E hc.1 hlam (fun k => ls_strictAntiOn_deriv (hu k)) hpos
    (fun _ hw i j => ls_planner_foc E hc hpos
      (fun k g => ls_differentiableAt (hu k) (hpos k g)) hw i j)
    (ls_w_pos E hh) (ls_w_pos E hh') hy i

/-- LS, §8.4, p. 254 ("To compute an optimal allocation, first solve (8.4.5) for `c¹_t(sᵗ)`,
then solve (8.4.4)"): under the hypotheses of Proposition 1 there are functions `gᵢ` with
`cⁱ_t(sᵗ) = gᵢ(Σⱼ yʲ_t(sᵗ))` at every node of positive probability. -/
theorem proposition_1_fn [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {lam : ι → ℝ} {c : ι → List S → ℝ} (hc : po_SolvesPlanner E y lam c)
    (hlam : ∀ i, 0 < lam i) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h) :
    ∃ g : ι → ℝ → ℝ, ∀ i h, 0 < E.P.pr h → c i h = g i (∑ k, y k h) := by
  obtain ⟨g, hg⟩ := po_consumption_fn_aggregate E hc.1 hlam
    (fun k => ls_strictAntiOn_deriv (hu k)) hpos
    (fun _ hw i j => ls_planner_foc E hc hpos
      (fun k g => ls_differentiableAt (hu k) (hpos k g)) hw i j)
  exact ⟨g, fun i h hh => hg i h (ls_w_pos E hh)⟩

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Time 0 trading: Arrow–Debreu securities

Ljungqvist and Sargent (LS), §8.5, pp. 255–258.

Prices `q⁰_t(sᵗ)` are a function `q : List S → ℝ` on the event tree, the budget (8.5.1) is
`po_cost q cⁱ ≤ po_cost q yⁱ`, and a competitive equilibrium is Miao's `po_ADEquilibrium` (prices
in `L¹`, a feasible allocation, each consumer optimising over `L∞₊` subject to (8.5.1)).

* (8.5.1) is well defined (`eq_8_5_1`); (8.5.3) is the derivative of `Uᵢ` in one coordinate
  (`eq_8_5_3`).
* The first-order conditions (8.5.4)–(8.5.7) with the normalisation `q⁰₀(s₀) = 1`, which forces
  `μᵢ = uᵢ'(cⁱ₀(s₀))` (`eq_8_5_4`, `ls_mu_normalisation`, `eq_8_5_5`, `eq_8_5_6`, `eq_8_5_7`).
* **Proposition 2** (`proposition_2`): the equilibrium allocation depends only on the aggregate
  endowment.
* §8.5.2: the equilibrium allocation solves the Pareto problem with `λᵢ = μᵢ⁻¹`
  (`ls_equilibrium_solves_planner`), with shadow prices equal to the equilibrium prices
  (`ls_shadow_price_eq`); the weights are unique up to a positive scalar
  (`ls_pareto_weights_unique`); the first and second welfare theorems
  (`ls_first_welfare`, `ls_second_welfare`).
* §8.5.4, the Negishi algorithm: a fixed point of steps 1–3 is an equilibrium
  (`ls_negishi_fixed_point`); step 3 lowers consumption when `μᵢ` rises (`ls_negishi_step3`);
  scaling all `μᵢ` changes only the units of prices (`ls_negishi_scale`).

Departures: the first-order conditions are derived at interior allocations (footnote 2 of the
text says the Inada condition delivers interiority); Proposition 2 holds at nodes of positive
probability (at a node of probability zero a consumer's choice is unrestricted).
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {ι S : Type*}

/-- LS, (8.5.1), p. 255: for prices `q⁰ ∈ L¹` and a bounded plan `x` the value
`Σ_t Σ_{sᵗ} q⁰_t(sᵗ) x_t(sᵗ)` is an absolutely convergent series. -/
theorem eq_8_5_1 {q x : List S → ℝ} (hq : q ∈ po_L1 S) (hx : x ∈ po_Linfty S) :
    Summable fun h => q h * x h :=
  eq_13_5 hq hx

/-- LS, (8.5.3), p. 255: the derivative of `Uᵢ(cⁱ)` with respect to the time-`t`,
history-`sᵗ` component of consumption is `βᵗ uᵢ'(cⁱ_t(sᵗ)) π_t(sᵗ)`. -/
theorem eq_8_5_3 [Fintype S] [DecidableEq S] (E : POEconomy ι S) (i : ι) {x : List S → ℝ}
    (hx : x ∈ po_Lplus S) (h : List S) (hd : DifferentiableAt ℝ (E.u i) (x h)) :
    HasDerivAt (fun v => po_U E i (Function.update x h v))
      (E.β ^ h.length * deriv (E.u i) (x h) * E.P.pr h) (x h) := by
  have heq : (fun v => po_U E i (Function.update x h v)) =
      fun v => po_U E i x + po_w E h * (E.u i v - E.u i (x h)) := by
    funext v
    exact po_U_update E i hx h v
  rw [heq]
  have := ((hd.hasDerivAt.sub_const (E.u i (x h))).const_mul (po_w E h)).const_add
    (po_U E i x)
  convert this using 1
  simp only [po_w]
  ring

/-- LS, (8.5.4), p. 255, with the normalisation `q⁰₀(s₀) = 1` of §8.5.1: in an equilibrium with
interior consumption, `βᵗ uᵢ'(cⁱ_t(sᵗ)) π_t(sᵗ) = μᵢ q⁰_t(sᵗ)` with `μᵢ = uᵢ'(cⁱ₀(s₀))`. -/
theorem eq_8_5_4 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (h : List S) :
    E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h = deriv (E.u i) (c i []) * q h := by
  have := eq_13_6 E hE hq0 i (hpos i) (fun g => ls_differentiableAt (hu i) (hpos i g)) h
  rw [← this, po_w]
  ring

/-- LS, §8.5.1, p. 257 ("We shall set `q⁰₀(s₀) = 1` … This choice implies that
`μᵢ = uᵢ'[cⁱ₀(s₀)]`"): if (8.5.4) holds with some multiplier `μᵢ` and `q⁰₀(s₀) = 1`, then
`μᵢ = uᵢ'(cⁱ₀(s₀))`. -/
theorem ls_mu_normalisation [Fintype S] (E : POEconomy ι S) {q : List S → ℝ}
    {c : List S → ℝ} {μ : ℝ} (i : ι) (hq0 : q [] = 1)
    (hfoc : ∀ h, E.β ^ h.length * deriv (E.u i) (c h) * E.P.pr h = μ * q h) :
    μ = deriv (E.u i) (c []) := by
  have := hfoc []
  simp only [List.length_nil, pow_zero, one_mul, E.P.root, mul_one, hq0] at this
  exact this.symm

/-- LS, (8.5.5), p. 256: ratios of marginal utilities are constant across dates and histories,
`uᵢ'(cⁱ_t(sᵗ)) / uⱼ'(cʲ_t(sᵗ)) = μᵢ/μⱼ`, at nodes of positive probability. -/
theorem eq_8_5_5 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    {h : List S} (hh : 0 < E.P.pr h) (i j : ι) :
    deriv (E.u i) (c i h) / deriv (E.u j) (c j h) =
      deriv (E.u i) (c i []) / deriv (E.u j) (c j []) :=
  (eq_13_8 E hE hq0 hpos (fun k g => ls_differentiableAt (hu k) (hpos k g)) (ls_w_pos E hh)
    i j).2 (ls_deriv_pos (hu j) (hpos j h)).ne' (ls_deriv_pos (hu j) (hpos j [])).ne'

/-- LS, (8.5.6), p. 256: `cⁱ_t(sᵗ) = uᵢ'⁻¹(u₁'(c¹_t(sᵗ)) μᵢ/μ₁)`. -/
theorem eq_8_5_6 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    {h : List S} (hh : 0 < E.P.pr h) (i i₁ : ι) :
    c i h = Function.invFunOn (deriv (E.u i)) (Set.Ioi 0)
      (deriv (E.u i₁) (c i₁ h) * (deriv (E.u i) (c i []) / deriv (E.u i₁) (c i₁ []))) :=
  eq_13_9 E hE hq0 hpos (fun k g => ls_differentiableAt (hu k) (hpos k g))
    (fun k => (ls_strictAntiOn_deriv (hu k)).injOn) (ls_w_pos E hh) i i₁
    (ls_deriv_pos (hu i₁) (hpos i₁ [])).ne'

/-- LS, (8.5.7), p. 256: substituting (8.5.6) into (8.2.2) at equality,
`Σᵢ uᵢ'⁻¹(u₁'(c¹_t(sᵗ)) μᵢ/μ₁) = Σᵢ yⁱ_t(sᵗ)`. -/
theorem eq_8_5_7 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    {h : List S} (hh : 0 < E.P.pr h) (i₁ : ι) :
    ∑ i, Function.invFunOn (deriv (E.u i)) (Set.Ioi 0)
      (deriv (E.u i₁) (c i₁ h) * (deriv (E.u i) (c i []) / deriv (E.u i₁) (c i₁ []))) =
        ∑ i, y i h :=
  eq_13_10 E hE hq0 hpos (fun k g => ls_differentiableAt (hu k) (hpos k g))
    (fun k => (ls_strictAntiOn_deriv (hu k)).injOn) (ls_w_pos E hh) i₁
    (ls_deriv_pos (hu i₁) (hpos i₁ [])).ne'

/-- LS, §8.5.2, p. 257: a competitive equilibrium allocation (interior) solves the Pareto
problem with weights `λᵢ = μᵢ⁻¹ = uᵢ'(cⁱ₀(s₀))⁻¹`. -/
theorem ls_equilibrium_solves_planner [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h) :
    po_SolvesPlanner E y (fun i => (deriv (E.u i) (c i []))⁻¹) c :=
  po_AD_solves_planner E (fun i => (hu i).2.2.1.concaveOn) hE hq0 hpos
    (fun k g => ls_differentiableAt (hu k) (hpos k g))

/-- LS, §8.5.2, p. 257 ("the shadow prices `θ_t(sᵗ)` for the associated planning problem equal
competitive equilibrium prices `q⁰_t(sᵗ)`"): with `λᵢ = μᵢ⁻¹`, the multiplier
`θ_t(sᵗ) = λᵢ βᵗ uᵢ'(cⁱ_t(sᵗ)) π_t(sᵗ)` of (8.4.2) is `q⁰_t(sᵗ)`, for every `i`. -/
theorem ls_shadow_price_eq [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (h : List S) :
    (deriv (E.u i) (c i []))⁻¹ * (E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h) = q h := by
  rw [eq_8_5_4 E hE hq0 hu hpos i h, ← mul_assoc,
    inv_mul_cancel₀ (ls_deriv_pos (hu i) (hpos i [])).ne', one_mul]

/-- **Proposition 2** (LS, p. 256). The competitive equilibrium allocation is a function of the
realized aggregate endowment and does not depend on the date, the history or the cross-section
of endowments: `cⁱ_t(sᵗ) = cⁱ_τ(s̃^τ)` whenever `Σⱼ yʲ_t(sᵗ) = Σⱼ yʲ_τ(s̃^τ)` (histories of
positive probability, interior consumption). -/
theorem proposition_2 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    {h h' : List S} (hh : 0 < E.P.pr h) (hh' : 0 < E.P.pr h')
    (hy : ∑ j, y j h = ∑ j, y j h') (i : ι) : c i h = c i h' :=
  proposition_1 E (ls_equilibrium_solves_planner E hE hq0 hu hpos)
    (fun k => inv_pos.mpr (ls_deriv_pos (hu k) (hpos k []))) hu hpos hh hh' hy i

/-- LS, §8.5.2, p. 257 ("These weights are unique up to multiplication by a positive scalar"):
if an interior allocation solves the Pareto problem with positive weights `λ` and `λ'`, then
`λ' = κ λ` for some `κ > 0`. -/
theorem ls_pareto_weights_unique [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {lam lam' : ι → ℝ} {c : ι → List S → ℝ}
    (hc : po_SolvesPlanner E y lam c) (hc' : po_SolvesPlanner E y lam' c)
    (hlam : ∀ i, 0 < lam i) (hlam' : ∀ i, 0 < lam' i) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i₀ : ι) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i, lam' i = κ * lam i := by
  have hd : ∀ k g, DifferentiableAt ℝ (E.u k) (c k g) :=
    fun k g => ls_differentiableAt (hu k) (hpos k g)
  have hw : 0 < po_w E [] := by rw [po_w_root]; exact one_pos
  refine ⟨lam' i₀ / lam i₀, div_pos (hlam' i₀) (hlam i₀), fun i => ?_⟩
  have e := ls_planner_foc E hc hpos hd hw i i₀
  have e' := ls_planner_foc E hc' hpos hd hw i i₀
  have hdi := (ls_deriv_pos (hu i) (hpos i [])).ne'
  have hl0 := (hlam i₀).ne'
  field_simp
  have : lam' i * deriv (E.u i) (c i []) * lam i₀ =
      lam' i₀ * lam i * deriv (E.u i) (c i []) := by
    linear_combination lam i₀ * e' - lam' i₀ * e
  exact mul_right_cancel₀ hdi (by linear_combination this)

/-- LS, §8.5.2, p. 257 (first welfare theorem): a competitive equilibrium allocation is Pareto
optimal (endowments in `L∞₊`). -/
theorem ls_first_welfare [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) : po_ParetoOptimal E y c :=
  theorem_13_3_1 E hy hE

/-- LS, §8.5.2, p. 257 (second welfare theorem): an efficient allocation bounded away from zero
is supported as a competitive equilibrium allocation by some price system with `q⁰₀(s₀) = 1`,
when the initial distribution of wealth is the allocation itself. -/
theorem ls_second_welfare [Fintype ι] [Fintype S] [Nonempty ι] (E : POEconomy ι S)
    (hu : ∀ i, ls_Assumption (E.u i)) {y c : ι → List S → ℝ}
    (hpo : po_ParetoOptimal E y c) {δ : ℝ} (hδ : 0 < δ) (hint : ∀ i h, δ ≤ c i h) :
    ∃ q : List S → ℝ, q [] = 1 ∧ po_ADEquilibrium E c q c :=
  theorem_13_3_2 E (fun i => (hu i).2.2.1.concaveOn)
    (fun i _ hx => ls_differentiableAt (hu i) hx) hpo hδ hint

/-- LS, §8.5.4, p. 258 (the Negishi algorithm): at a fixed point of steps 1–3 — an interior
feasible allocation and prices `q ∈ L¹` satisfying (8.5.4) for multipliers `μᵢ > 0`, at which
every budget (8.5.1) holds with equality — the allocation and prices are a competitive
equilibrium. -/
theorem ls_negishi_fixed_point [Fintype ι] [Fintype S] (E : POEconomy ι S)
    (hu : ∀ i, ls_Assumption (E.u i)) {y c : ι → List S → ℝ}
    (hc : po_Feasible y c) (hpos : ∀ i h, 0 < c i h) {q : List S → ℝ} (hq : q ∈ po_L1 S)
    {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i)
    (hfoc : ∀ i h, E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h = μ i * q h)
    (hbud : ∀ i, po_cost q (c i) = po_cost q (y i)) : po_ADEquilibrium E y q c :=
  po_negishi_fixed_point E (fun i => (hu i).2.2.1.concaveOn) hc hpos
    (fun k g => ls_differentiableAt (hu k) (hpos k g)) hq hμ
    (fun i h => by rw [po_w, ← hfoc i h]; ring) hbud

/-- LS, §8.5.4, p. 258, step 3: by (8.5.4), at given prices `qᵥ > 0` raising `μᵢ` lowers
consumption, `uᵢ'(a) = μ q, uᵢ'(b) = μ' q, μ < μ' ⇒ b < a`; so raising `μᵢ` for consumers
whose consumption costs more than their endowment moves them towards their budget. -/
theorem ls_negishi_step3 {u : ℝ → ℝ} (hu : ls_Assumption u) {a b m m' v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (hm : m < m') (hua : deriv u a = m * v)
    (hub : deriv u b = m' * v) : b < a :=
  po_negishi_step3 (ls_strictAntiOn_deriv hu) ha hb hv hm hua hub

/-- LS, §8.5.4, p. 258 ("Multiplying all of the `μᵢ`'s by a positive scalar simply changes the
units of the price system"): (8.5.4) is unchanged when `μ` is scaled by `k ≠ 0` and `q` by
`1/k`, and the ratios `μᵢ/μ₁` are unchanged. -/
theorem ls_negishi_scale [Fintype S] (E : POEconomy ι S) {c : ι → List S → ℝ} {μ : ι → ℝ}
    {q : List S → ℝ}
    (hfoc : ∀ i h, E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h = μ i * q h) {k : ℝ}
    (hk : k ≠ 0) :
    (∀ i h, E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h = (k * μ i) * (q h / k)) ∧
      ∀ i i₁, k * μ i / (k * μ i₁) = μ i / μ i₁ := by
  refine ⟨fun i h => by rw [hfoc i h]; field_simp, fun i i₁ => ?_⟩
  rw [mul_div_mul_left _ _ hk]

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Simpler computational algorithm: Examples 1–3

Ljungqvist and Sargent (LS), §8.6.1–§8.6.4, pp. 259–262.

* Example 1, CRRA risk sharing: (8.6.1) (`eq_8_6_1`), constant consumption shares
  `αᵢ = μᵢ^{−1/γ}/Σⱼ μⱼ^{−1/γ}` (`ls_crra_shares`), the planner's version with Pareto weights and
  the claim of §8.4.1 that a consumer's share rises with its Pareto weight
  (`ls_crra_planner_shares`, `ls_share_strictMono_weight`), the price system (8.6.2) (`eq_8_6_2`)
  and `αᵢ` as consumer `i`'s share of aggregate wealth (`ls_alpha_wealth_share`).
* In equilibrium every budget binds (`ls_budget_binds`).
* Example 2, no aggregate uncertainty: consumption is constant, prices are
  `q⁰_t(sᵗ) = βᵗ π_t(sᵗ) uᵢ'(c̄ᵢ)/μᵢ = βᵗ π_t(sᵗ)` (`eq_8_6_3`), consumption is the annuity
  value (8.6.4) (`eq_8_6_4`), the shares add up (`ls_example2_sum`), footnote 7's permanent
  income form (`ls_fn7_permanent_income`).
* Example 3, periodic endowments: the deterministic alternating tree (`ls_ex3Prob`), its
  prices (`ls_ex3_prices`) and (8.6.5a,b) (`eq_8_6_5a`, `eq_8_6_5b`, `ls_ex3_consumption`):
  consumer 1 consumes `1/(1+β)` and consumer 2 `β/(1+β)`; consumer 1 consumes more
  (`ls_ex3_first_richer`).
* Propositions 1 and 2 fail at histories of probability zero: on the tree of Example 3 an interior
  equilibrium (and Pareto optimal) allocation can differ at an unreachable history with the same
  aggregate endowment (`proposition_2_zero_probability_counterexample`).

Departure: LS write the CRRA felicity as `(1 − γ)⁻¹ c^{1−γ}` for `γ > 0`, which is undefined at
`γ = 1` (log utility); only marginal utility `c^{−γ}` is used, and the results hold for every
`γ > 0`.
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {ι S : Type*}

/-- LS, (8.6.1), p. 259: with CRRA marginal utility `c^{−γ}`, (8.5.5) `(cⁱ)^{−γ} μⱼ = (cʲ)^{−γ} μᵢ`
gives `cⁱ_t(sᵗ) = cʲ_t(sᵗ) (μᵢ/μⱼ)^{−1/γ}`. -/
theorem eq_8_6_1 [Finite ι] {γ : ℝ} (hγ : 0 < γ) {μ c : ι → ℝ} (hμ : ∀ i, 0 < μ i)
    (hc : ∀ i, 0 < c i) (hfoc : ∀ i j, c i ^ (-γ) * μ j = c j ^ (-γ) * μ i) (i j : ι) :
    c i = c j * (μ i / μ j) ^ (-1 / γ) := by
  let := Fintype.ofFinite ι
  exact (example_13_3_1 hγ hμ hc hfoc rfl).1 i j

/-- LS, §8.6.1–8.6.2, p. 259–260: the consumption shares `αᵢ = μᵢ^{−1/γ}/Σⱼ μⱼ^{−1/γ}` of the
aggregate endowment are independent of the date and history: `cⁱ = αᵢ ȳ`. -/
theorem ls_crra_shares [Fintype ι] {γ : ℝ} (hγ : 0 < γ) {μ c : ι → ℝ} (hμ : ∀ i, 0 < μ i)
    (hc : ∀ i, 0 < c i) (hfoc : ∀ i j, c i ^ (-γ) * μ j = c j ^ (-γ) * μ i) {Y : ℝ}
    (hY : ∑ i, c i = Y) (i : ι) :
    c i = μ i ^ (-1 / γ) / (∑ j, μ j ^ (-1 / γ)) * Y :=
  (example_13_3_1 hγ hμ hc hfoc hY).2 i

/-- LS, §8.4.1 with CRRA utility: the planner's conditions `λᵢ (cⁱ)^{−γ} = λⱼ (cʲ)^{−γ}` give the
shares `cⁱ = λᵢ^{1/γ}/Σⱼ λⱼ^{1/γ} · ȳ`. -/
theorem ls_crra_planner_shares [Fintype ι] {γ : ℝ} (hγ : 0 < γ) {lam c : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (hc : ∀ i, 0 < c i)
    (hfoc : ∀ i j, lam i * c i ^ (-γ) = lam j * c j ^ (-γ)) {Y : ℝ} (hY : ∑ i, c i = Y)
    (i : ι) : c i = lam i ^ (1 / γ) / (∑ j, lam j ^ (1 / γ)) * Y := by
  have hf : ∀ i j, c i ^ (-γ) * (lam j)⁻¹ = c j ^ (-γ) * (lam i)⁻¹ := by
    intro i j
    have := hfoc i j
    have hi := (hlam i).ne'
    have hj := (hlam j).ne'
    field_simp
    linarith
  have key := (example_13_3_1 hγ (fun k => inv_pos.mpr (hlam k)) hc hf hY).2 i
  have hconv : ∀ k, (lam k)⁻¹ ^ (-1 / γ) = lam k ^ (1 / γ) := by
    intro k
    rw [Real.inv_rpow (hlam k).le, neg_div, Real.rpow_neg (hlam k).le, inv_inv]
  simp only [hconv] at key
  exact key

/-- LS, §8.4.1, p. 254 ("Consumer `i`'s share of the aggregate endowment varies directly with
his Pareto weight `λᵢ`"), with CRRA utility: raising `λᵢ`, other weights fixed, strictly raises
the share `λᵢ^{1/γ}/Σⱼ λⱼ^{1/γ}` (with at least two consumers). -/
theorem ls_share_strictMono_weight [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 0 < γ)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (i : ι) (hj : ∃ j, j ≠ i) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    (Function.update lam i a) i ^ (1 / γ) /
        ∑ j, (Function.update lam i a) j ^ (1 / γ) <
      (Function.update lam i b) i ^ (1 / γ) / ∑ j, (Function.update lam i b) j ^ (1 / γ) := by
  set R := ∑ j ∈ Finset.univ.erase i, lam j ^ (1 / γ) with hR
  have hsplit : ∀ x, ∑ j, (Function.update lam i x) j ^ (1 / γ) = x ^ (1 / γ) + R := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hRpos : 0 < R := by
    obtain ⟨j, hji⟩ := hj
    exact Finset.sum_pos' (fun k _ => (Real.rpow_pos_of_pos (hlam k) _).le)
      ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, Real.rpow_pos_of_pos (hlam j) _⟩
  rw [hsplit, hsplit, Function.update_self, Function.update_self]
  have hA := Real.rpow_pos_of_pos ha (1 / γ)
  have hAB : a ^ (1 / γ) < b ^ (1 / γ) :=
    Real.rpow_lt_rpow ha.le hab (by positivity)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- LS, (8.6.2), p. 260: with `cⁱ = αᵢ ȳ` and marginal utility `c^{−γ}`, (8.5.4) gives the price
system `q⁰_t(sᵗ) = μᵢ⁻¹ αᵢ^{−γ} βᵗ ȳ_t(sᵗ)^{−γ} π_t(sᵗ)`. -/
theorem eq_8_6_2 {γ β α μ ybar p q : ℝ} {n : ℕ} (hα : 0 < α) (hy : 0 < ybar) (hμ : μ ≠ 0)
    (hfoc : β ^ n * (α * ybar) ^ (-γ) * p = μ * q) :
    q = μ⁻¹ * α ^ (-γ) * β ^ n * ybar ^ (-γ) * p := by
  rw [Real.mul_rpow hα.le hy.le] at hfoc
  field_simp
  linarith

/-- In a competitive equilibrium (endowments in `L∞₊`) every consumer's budget (8.5.1) holds with
equality: the budgets add up to the value of the aggregate endowment by feasibility. -/
theorem ls_budget_binds [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (i : ι) : po_cost q (c i) = po_cost q (y i) := by
  have hsum : ∑ k, po_cost q (c k) = ∑ k, po_cost q (y k) := by
    rw [po_sum_cost hE.1 fun k => po_Lplus_subset_Linfty (hE.2.1.1 k),
      po_sum_cost hE.1 fun k => po_Lplus_subset_Linfty (hy k)]
    unfold po_cost
    simp only [hE.2.1.2]
  have hle : ∀ k, po_cost q (c k) ≤ po_cost q (y k) := fun k => (hE.2.2 k).1
  by_contra hne
  have hlt : po_cost q (c i) < po_cost q (y i) := lt_of_le_of_ne (hle i) hne
  have := Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ i, hlt⟩
  linarith

/-- LS, §8.6.2, p. 260: with `cⁱ = αᵢ ȳ` and the budget at equality, consumer `i`'s share is its
share of aggregate wealth, `αᵢ = Σ q⁰ yⁱ / Σ q⁰ ȳ`. -/
theorem ls_alpha_wealth_share {q yi ybar : List S → ℝ} {α : ℝ}
    (hbud : po_cost q (fun h => α * ybar h) = po_cost q yi) (hw : po_cost q ybar ≠ 0) :
    α = po_cost q yi / po_cost q ybar := by
  rw [eq_div_iff hw, ← hbud]
  unfold po_cost
  rw [← tsum_mul_left]
  exact tsum_congr fun h => by ring

/-- The weights `βᵗ π_t(sᵗ)` sum to `1/(1 − β)` over the tree. -/
theorem ls_tsum_w [Fintype S] (E : POEconomy ι S) : ∑' h, po_w E h = (1 - E.β)⁻¹ := by
  rw [ls_tsum_dates (po_summable_w E)]
  simp only [po_sum_w_time]
  exact tsum_geometric_of_lt_one E.β_pos.le E.β_lt_one

/-- The weights `βᵗ π_t` are in `L¹`. -/
theorem ls_w_L1 [Fintype S] (E : POEconomy ι S) : po_w E ∈ po_L1 S := by
  change Summable fun h => |po_w E h|
  simpa [abs_of_nonneg (po_w_nonneg E _)] using po_summable_w E

/-- LS, (8.6.3), p. 260 (Example 2, no aggregate uncertainty): with a constant aggregate
endowment, interior equilibrium consumption is constant, `cⁱ_t(sᵗ) = c̄ᵢ = cⁱ₀(s₀)`, at nodes of
positive probability, and the prices are `q⁰_t(sᵗ) = βᵗ π_t(sᵗ) uᵢ'(c̄ᵢ)/μᵢ = βᵗ π_t(sᵗ)`
(`μᵢ = uᵢ'(c̄ᵢ)`). -/
theorem eq_8_6_3 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (hconst : ∀ h, ∑ j, y j h = ∑ j, y j []) :
    (∀ i h, 0 < E.P.pr h → c i h = c i []) ∧
      ∀ i h, q h = E.β ^ h.length * E.P.pr h * deriv (E.u i) (c i []) /
        deriv (E.u i) (c i []) ∧ q h = E.β ^ h.length * E.P.pr h := by
  have hroot : 0 < E.P.pr [] := by rw [E.P.root]; exact one_pos
  have hc : ∀ i h, 0 < E.P.pr h → c i h = c i [] := fun i h hh =>
    proposition_2 E hE hq0 hu hpos hh hroot (hconst h) i
  refine ⟨hc, fun i h => ?_⟩
  have hd := (ls_deriv_pos (hu i) (hpos i [])).ne'
  have hq : q h = E.β ^ h.length * E.P.pr h := by
    have e := eq_8_5_4 E hE hq0 hu hpos i h
    rcases (E.P.nonneg h).lt_or_eq with hh | hh
    · rw [hc i h hh] at e
      exact mul_left_cancel₀ hd (by linarith)
    · rw [← hh, mul_zero] at e
      rw [← hh, mul_zero]
      exact ((mul_eq_zero.mp e.symm).resolve_left hd)
  exact ⟨by rw [hq]; field_simp, hq⟩

/-- LS, (8.6.4), p. 261: with the prices of (8.6.3), consumer `i`'s budget at equality gives the
constant consumption `c̄ᵢ = (1 − β) Σ_t Σ_{sᵗ} βᵗ π_t(sᵗ) yⁱ_t(sᵗ)`. -/
theorem eq_8_6_4 [Fintype S] (E : POEconomy ι S) {q c yi : List S → ℝ} {cbar : ℝ}
    (hq : ∀ h, q h = po_w E h) (hc : ∀ h, 0 < E.P.pr h → c h = cbar)
    (hbud : po_cost q c = po_cost q yi) :
    cbar = (1 - E.β) * ∑' h, po_w E h * yi h := by
  have hcost : po_cost q c = cbar * (1 - E.β)⁻¹ := by
    unfold po_cost
    rw [← ls_tsum_w, ← tsum_mul_left]
    refine tsum_congr fun h => ?_
    rw [hq]
    rcases (E.P.nonneg h).lt_or_eq with hh | hh
    · rw [hc h hh]
      ring
    · simp [po_w, ← hh]
  have hy : po_cost q yi = ∑' h, po_w E h * yi h := tsum_congr fun h => by rw [hq]
  have h1 : (1 - E.β) ≠ 0 := by linarith [E.β_lt_one]
  rw [← hy, ← hbud, hcost]
  field_simp

/-- LS, p. 261 ("Summing equation (8.6.4) verifies that `c̄¹ + c̄² = 1`"): if the endowments add
up to the constant `Ȳ`, the consumptions given by (8.6.4) add up to `Ȳ`. -/
theorem ls_example2_sum [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {Y : ℝ} (hY : ∀ h, ∑ i, y i h = Y) :
    ∑ i, (1 - E.β) * ∑' h, po_w E h * y i h = Y := by
  have hs : ∀ i, Summable fun h => po_w E h * y i h := fun i =>
    eq_13_5 (q := po_w E) (by
      change Summable fun h => |po_w E h|
      simpa [abs_of_nonneg (po_w_nonneg E _)] using po_summable_w E)
      (po_Lplus_subset_Linfty (hy i))
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun i _ => hs i]
  simp only [← Finset.mul_sum, hY]
  rw [tsum_mul_right, ls_tsum_w]
  have h1 : (1 - E.β) ≠ 0 := by linarith [E.β_lt_one]
  field_simp

/-- LS, footnote 7, p. 261: with `β⁻¹ = 1 + r`, `(1 − β) βᵗ = r/(1 + r) · (1 + r)^{−t}`, so (8.6.4)
is `c̄ᵢ = r/(1+r) E₀ Σ_t (1 + r)^{−t} yⁱ_t`, Friedman's permanent income. -/
theorem ls_fn7_permanent_income {r : ℝ} (hr : 0 < r) (t : ℕ) :
    (1 - (1 + r)⁻¹) * ((1 + r)⁻¹) ^ t = r / (1 + r) * ((1 + r) ^ t)⁻¹ := by
  have : (1 + r) ≠ 0 := by linarith
  rw [inv_pow]
  field_simp
  ring

/-- LS, §8.6.4, p. 261: the transition probabilities of Example 3, `s_t = 1 − s_{t−1}` for sure
(`true` stands for `1`). -/
noncomputable def ls_ex3P : ℕ → Bool → Bool → ℝ :=
  fun _ x s => if s = !x then 1 else 0

/-- LS, §8.6.4: the deterministic event tree of Example 3, `s₀ = 1` and the events alternate. -/
noncomputable def ls_ex3Prob : POProb Bool :=
  ls_markovProb ls_ex3P true (fun _ _ _ => by unfold ls_ex3P; split_ifs <;> norm_num)
    (fun _ x => by cases x <;> simp [ls_ex3P])

/-- LS, §8.6.4: the realised history `s̃ᵗ` of Example 3 (`s_t = 1` for `t` even), newest first. -/
def ls_ex3Path : ℕ → List Bool
  | 0 => []
  | t + 1 => decide (Even (t + 1)) :: ls_ex3Path t

/-- The current event of `s̃ᵗ` is `1` exactly at even dates. -/
theorem ls_ex3Path_head (t : ℕ) : (ls_ex3Path t).headD true = decide (Even t) := by
  cases t with
  | zero => simp [ls_ex3Path]
  | succ t => simp [ls_ex3Path]

/-- LS, §8.6.4, p. 261 ("`π_t(s̃ᵗ) = 1`, and the probability assigned to all other histories up to
`t` is zero"). -/
theorem ls_ex3_pr (h : List Bool) :
    ls_ex3Prob.pr h = if h = ls_ex3Path h.length then 1 else 0 := by
  change ls_markovPr ls_ex3P true h = _
  induction h with
  | nil => simp [ls_markovPr, ls_ex3Path]
  | cons s h ih =>
    simp only [ls_markovPr, ih, List.length_cons, ls_ex3Path, List.cons.injEq, ls_ex3P]
    by_cases hp : h = ls_ex3Path h.length
    · have hh : h.headD true = decide (Even h.length) := by
        rw [hp, ls_ex3Path_head, ← hp]
      have hev : decide (Even (h.length + 1)) = !decide (Even h.length) := by
        rw [Bool.eq_not_iff]
        simp only [Nat.even_add_one, ne_eq, decide_eq_decide]
        tauto
      have hp' : (h = ls_ex3Path h.length) = True := eq_true hp
      simp only [hp', and_true, ite_true, mul_one, hh, hev]
    · have hp' : (h = ls_ex3Path h.length) = False := eq_false hp
      simp only [hp', and_false, ite_false, mul_zero]

/-- LS, §8.6.4, p. 261: the equilibrium price system of Example 3 (from (8.6.3),
`q⁰_t = βᵗ π_t`): `q⁰_t(sᵗ) = βᵗ` if `sᵗ = s̃ᵗ`, and `0` otherwise. -/
theorem ls_ex3_prices (β : ℝ) (h : List Bool) :
    β ^ h.length * ls_ex3Prob.pr h = if h = ls_ex3Path h.length then β ^ h.length else 0 := by
  rw [ls_ex3_pr]
  split_ifs <;> simp

/-- In Example 3 consumer 1's endowment at date `t` has expectation `(1 + (−1)ᵗ)/2`: it is `1` at
even dates and `0` at odd dates. -/
theorem ls_ex3_mean (t : ℕ) :
    ∑ f : Fin t → Bool, ls_ex3Prob.pr (List.ofFn f) *
      (if (List.ofFn f).headD true then 1 else 0) = (1 + (-1) ^ t) / 2 := by
  change ∑ f : Fin t → Bool, ls_markovPr ls_ex3P true (List.ofFn f) *
      (if (List.ofFn f).headD true then (1 : ℝ) else 0) = _
  induction t with
  | zero => simp [ls_markovPr]
  | succ t ih =>
    rw [ls_markov_marginal ls_ex3P true (fun b => if b then (1 : ℝ) else 0) t]
    have hstep : ∀ x : Bool, (∑ s, ls_ex3P (t + 1) x s * (if s then (1 : ℝ) else 0)) =
        1 - (if x then 1 else 0) := by
      intro x
      cases x <;> simp [ls_ex3P]
    simp only [hstep, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [ls_markovPr_sum ls_ex3P true (fun _ x => by cases x <;> simp [ls_ex3P]) t, ih,
      pow_succ]
    ring

/-- LS, (8.6.5a), p. 261: `(1 − β) Σ_j β^{2j} = 1/(1 + β)`. -/
theorem eq_8_6_5a {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 - β) * ∑' j : ℕ, β ^ (2 * j) = 1 / (1 + β) := by
  have hsq : β ^ 2 < 1 := by nlinarith
  have : ∑' j : ℕ, β ^ (2 * j) = (1 - β ^ 2)⁻¹ := by
    simp only [pow_mul]
    exact tsum_geometric_of_lt_one (by positivity) hsq
  rw [this]
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : (1 + β) ≠ 0 := by linarith
  have h3 : (1 - β ^ 2) ≠ 0 := by nlinarith
  field_simp
  ring

/-- LS, (8.6.5b), p. 261: `(1 − β) β Σ_j β^{2j} = β/(1 + β)`. -/
theorem eq_8_6_5b {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 - β) * β * ∑' j : ℕ, β ^ (2 * j) = β / (1 + β) := by
  rw [mul_comm (1 - β) β, mul_assoc, eq_8_6_5a hβ0 hβ1]
  ring

/-- LS, (8.6.5a), p. 261, derived from (8.6.4) on the tree of Example 3: with endowments
`y¹_t = s_t` (`1, 0, 1, …`) and `y² = 1 − y¹`, the consumptions given by (8.6.4) are
`c̄¹ = 1/(1 + β)` and `c̄² = β/(1 + β)`. -/
theorem ls_ex3_consumption (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex3Prob) :
    (1 - E.β) * ∑' h, po_w E h * (if h.headD true then 1 else 0) = 1 / (1 + E.β) ∧
      (1 - E.β) * ∑' h, po_w E h * (1 - if h.headD true then 1 else 0) = E.β / (1 + E.β) := by
  have hb0 := E.β_pos
  have hb1 := E.β_lt_one
  have hsw : Summable (po_w E) := po_summable_w E
  have hs1 : Summable fun h : List Bool => po_w E h * (if h.headD true then 1 else 0) :=
    Summable.of_nonneg_of_le (fun h => mul_nonneg (po_w_nonneg E h) (by split_ifs <;> norm_num))
      (fun h => by
        have := po_w_nonneg E h
        split_ifs <;> simp [this]) hsw
  have hval : ∑' h, po_w E h * (if h.headD true then 1 else 0) =
      ((1 - E.β)⁻¹ + (1 + E.β)⁻¹) / 2 := by
    rw [ls_tsum_dates hs1]
    have hterm : ∀ t, ∑ f : Fin t → Bool, po_w E (List.ofFn f) *
        (if (List.ofFn f).headD true then 1 else 0) = (E.β ^ t + (-E.β) ^ t) / 2 := by
      intro t
      have := ls_ex3_mean t
      simp only [po_w, List.length_ofFn, hP, mul_assoc, ← Finset.mul_sum, this, neg_pow E.β t]
      ring
    simp only [hterm]
    have g1 := hasSum_geometric_of_lt_one hb0.le hb1
    have g2 : HasSum (fun t : ℕ => (-E.β) ^ t) (1 - -E.β)⁻¹ :=
      hasSum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos hb0]; exact hb1)
    rw [((g1.add g2).div_const 2).tsum_eq, sub_neg_eq_add]
  have hval2 : ∑' h, po_w E h * (1 - if h.headD true then 1 else 0) =
      (1 - E.β)⁻¹ - ((1 - E.β)⁻¹ + (1 + E.β)⁻¹) / 2 := by
    simp only [mul_sub, mul_one]
    rw [hsw.tsum_sub hs1, ls_tsum_w, hval]
  have h1 : (1 - E.β) ≠ 0 := by linarith
  have h2 : (1 + E.β) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hval]
    field_simp
    ring
  · rw [hval2]
    field_simp
    ring

/-- LS, p. 262 ("Consumer 1 consumes more every period because he is richer by virtue of
receiving his endowment earlier"): `1/(1 + β) > β/(1 + β)`. -/
theorem ls_ex3_first_richer {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    β / (1 + β) < 1 / (1 + β) :=
  div_lt_div_of_pos_right hβ1 (by linarith)

/-- A concrete economy on the tree of Example 3: `β = 1/2`, `uⁱ(c) = √c`. -/
noncomputable def ls_ex3Economy : POEconomy (Fin 2) Bool where
  β := 1 / 2
  β_pos := by norm_num
  β_lt_one := by norm_num
  P := ls_ex3Prob
  u _ := fun c => √c
  u_mono _ := ls_assumption_sqrt.1

/-- An allocation that gives each consumer `1/2`, except at the history `s₁ = 1`, which has
probability zero on the tree of Example 3, where it gives `1/4` and `3/4`. -/
noncomputable def ls_zeroProbAlloc : Fin 2 → List Bool → ℝ :=
  fun i h => if h = [true] then (if i = 0 then 1 / 4 else 3 / 4) else 1 / 2

/-- Propositions 1 and 2 (LS, pp. 254 and 256) hold only at histories of positive probability:
on the tree of Example 3 with endowments `1/2` each, the allocation `ls_zeroProbAlloc` with prices
`q⁰_t = βᵗ π_t` is an interior competitive equilibrium (hence solves the Pareto problem with
positive weights), yet consumer 1's consumption differs at `s⁰` and at `(s₀, s₁ = 1)`, where the
aggregate endowment is the same. -/
theorem proposition_2_zero_probability_counterexample :
    po_ADEquilibrium ls_ex3Economy (fun _ _ => 1 / 2) (po_w ls_ex3Economy) ls_zeroProbAlloc ∧
      po_w ls_ex3Economy [] = 1 ∧ (∀ i h, 0 < ls_zeroProbAlloc i h) ∧
      (∀ i, ls_Assumption (ls_ex3Economy.u i)) ∧
      po_SolvesPlanner ls_ex3Economy (fun _ _ => 1 / 2)
        (fun i => (deriv (ls_ex3Economy.u i) (ls_zeroProbAlloc i []))⁻¹) ls_zeroProbAlloc ∧
      ls_zeroProbAlloc 0 [true] ≠ ls_zeroProbAlloc 0 [] := by
  have hu : ∀ i, ls_Assumption (ls_ex3Economy.u i) := fun _ => ls_assumption_sqrt
  have hpos : ∀ i h, 0 < ls_zeroProbAlloc i h := by
    intro i h
    unfold ls_zeroProbAlloc
    split_ifs <;> norm_num
  have hpr : ls_ex3Economy.P.pr [true] = 0 := by
    change ls_ex3Prob.pr [true] = 0
    rw [ls_ex3_pr]
    simp [ls_ex3Path]
  have hw : po_w ls_ex3Economy [true] = 0 := by simp [po_w, hpr]
  have hfeas : po_Feasible (fun _ _ => (1 : ℝ) / 2) ls_zeroProbAlloc := by
    refine ⟨fun i => ⟨fun h => (hpos i h).le, 1, ?_⟩, fun h => ?_⟩
    · rintro _ ⟨h, rfl⟩
      unfold ls_zeroProbAlloc
      split_ifs <;> norm_num
    · by_cases hh : h = [true]
      · simp only [Fin.sum_univ_two, ls_zeroProbAlloc, hh, ↓reduceIte, Fin.isValue,
          one_ne_zero]
        norm_num
      · simp only [Fin.sum_univ_two, ls_zeroProbAlloc, hh, ↓reduceIte]
  have hE : po_ADEquilibrium ls_ex3Economy (fun _ _ => 1 / 2) (po_w ls_ex3Economy)
      ls_zeroProbAlloc := by
    refine ls_negishi_fixed_point ls_ex3Economy hu hfeas hpos (ls_w_L1 _)
      (μ := fun i => deriv (ls_ex3Economy.u i) (1 / 2))
      (fun i => ls_deriv_pos (hu i) (by norm_num)) (fun i h => ?_) (fun i => ?_)
    · by_cases hh : h = [true]
      · subst hh
        have : ls_ex3Economy.β ^ [true].length * deriv (ls_ex3Economy.u i)
            (ls_zeroProbAlloc i [true]) * ls_ex3Economy.P.pr [true] = 0 := by rw [hpr, mul_zero]
        rw [this, hw, mul_zero]
      · simp only [ls_zeroProbAlloc, hh, ↓reduceIte, po_w]
        ring
    · unfold po_cost
      refine tsum_congr fun h => ?_
      by_cases hh : h = [true]
      · rw [hh, hw, zero_mul, zero_mul]
      · simp [ls_zeroProbAlloc, hh]
  have hq0 : po_w ls_ex3Economy [] = 1 := po_w_root _
  refine ⟨hE, hq0, hpos, hu, ls_equilibrium_solves_planner _ hE hq0 hu hpos, ?_⟩
  simp only [ls_zeroProbAlloc, ↓reduceIte]
  norm_num

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Primer on asset pricing

Ljungqvist and Sargent (LS), §8.7, pp. 263–266.

* (8.7.1): the price `Σ_t Σ_{sᵗ} q⁰_t(sᵗ) d_t(sᵗ)` of a redundant asset is well defined, and any
  other price offers unbounded profits (`eq_8_7_1`, `eq_8_7_1_arbitrage`).
* (8.7.2) the riskless consol is the sum of the riskless strips (`eq_8_7_2`).
* Tail assets (8.7.3)–(8.7.6): `p⁰_τ(s^τ) = Σ_{sᵗ | s^τ} q⁰ d`, and in units of the date-`τ`
  good `p^τ_τ = Σ q^τ_t d` with `q^τ_t(sᵗ) = q⁰_t(sᵗ)/q⁰_τ(s^τ) =
  β^{t−τ} uᵢ'(cⁱ_t(sᵗ))/uᵢ'(cⁱ_τ(s^τ)) π_t(sᵗ | s^τ)` (`eq_8_7_4`, `eq_8_7_5`, `eq_8_7_6`).
* One-period returns: (8.7.7) `p = E_τ[β u'(c_{τ+1})/u'(c_τ) ω]` (`eq_8_7_7`), (8.7.8)
  `1 = E_τ[m R]` (`eq_8_7_8`) and, by iterated expectations, (8.7.9) `1 = E[m R]`
  (`eq_8_7_9`).
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {ι S : Type*}

/-- LS, (8.7.1), p. 263: for prices `q⁰ ∈ L¹` and a bounded dividend stream `d` the price
`p⁰₀(s₀) = Σ_t Σ_{sᵗ} q⁰_t(sᵗ) d_t(sᵗ)` is an absolutely convergent sum. -/
theorem eq_8_7_1 {q d : List S → ℝ} (hq : q ∈ po_L1 S) (hd : d ∈ po_Linfty S) :
    Summable fun h => q h * d h :=
  eq_13_5 hq hd

/-- LS, p. 263 ("If this equation did not hold, someone could make unbounded profits by
synthesizing this asset … and then either buying or selling the asset"): if the asset trades at
`p ≠ Σ q⁰ d`, selling `n` units of the asset and buying the synthetic bundle (or the reverse)
yields the riskless profit `n (Σ q⁰ d − p)`, which exceeds any bound for a suitable `n`. -/
theorem eq_8_7_1_arbitrage {p V : ℝ} (hp : p ≠ V) (M : ℝ) : ∃ n : ℝ, M ≤ n * (V - p) := by
  have h : V - p ≠ 0 := sub_ne_zero.mpr hp.symm
  exact ⟨M / (V - p), by rw [div_mul_cancel₀ M h]⟩

/-- LS, (8.7.2) and §8.7.3, pp. 263–264: the price `Σ_t Σ_{sᵗ} q⁰_t(sᵗ)` of the riskless consol
is the sum over `t` of the prices `Σ_{sᵗ} q⁰_t(sᵗ)` of the time-`t` riskless strips. -/
theorem eq_8_7_2 [Fintype S] {q : List S → ℝ} (hq : q ∈ po_L1 S) :
    ∑' h, q h = ∑' t, ∑ f : Fin t → S, q (List.ofFn f) :=
  ls_tsum_dates (hq.of_abs)

/-- LS, (8.7.3)–(8.7.4), p. 264: the time-0 price `p⁰_τ(s^τ) = Σ_{t ≥ τ} Σ_{sᵗ | s^τ} q⁰_t d_t`
of the tail asset at `s^τ`, and its price `p^τ_τ(s^τ) = p⁰_τ(s^τ)/q⁰_τ(s^τ)` in units of the
date-`τ`, history-`s^τ` good. -/
noncomputable def ls_tailPrice (q d : List S → ℝ) (h : List S) : ℝ :=
  ls_tail (fun g => q g * d g) h / q h

/-- LS, (8.7.4), p. 264: `p^τ_τ(s^τ) = Σ_{t≥τ} Σ_{sᵗ|s^τ} (q⁰_t(sᵗ)/q⁰_τ(s^τ)) d_t(sᵗ)`. -/
theorem eq_8_7_4 (q d : List S → ℝ) (h : List S) :
    ls_tailPrice q d h = ∑' l, q (l ++ h) / q h * d (l ++ h) := by
  unfold ls_tailPrice ls_tail
  rw [← tsum_div_const]
  exact tsum_congr fun l => by ring

/-- LS, (8.7.5), p. 264: in an equilibrium with interior consumption, for a node `s^τ` of
positive probability and any `sᵗ = (s^τ, l)` following it,
`q^τ_t(sᵗ) = q⁰_t(sᵗ)/q⁰_τ(s^τ) = β^{t−τ} uᵢ'(cⁱ_t(sᵗ))/uᵢ'(cⁱ_τ(s^τ)) π_t(sᵗ | s^τ)`,
for every consumer `i`. -/
theorem eq_8_7_5 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (l h : List S) (hh : 0 < E.P.pr h) :
    q (l ++ h) / q h = E.β ^ l.length * deriv (E.u i) (c i (l ++ h)) /
      deriv (E.u i) (c i h) * po_condPr E.P (l ++ h) h := by
  have e1 := eq_8_5_4 E hE hq0 hu hpos i (l ++ h)
  have e2 := eq_8_5_4 E hE hq0 hu hpos i h
  have hm := (ls_deriv_pos (hu i) (hpos i [])).ne'
  have hd := (ls_deriv_pos (hu i) (hpos i h)).ne'
  have hb : E.β ^ h.length ≠ 0 := (pow_pos E.β_pos _).ne'
  have hqh : q h = E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h / deriv (E.u i) (c i []) :=
    by field_simp; linarith
  have hqg : q (l ++ h) = E.β ^ (l ++ h).length * deriv (E.u i) (c i (l ++ h)) *
      E.P.pr (l ++ h) / deriv (E.u i) (c i []) := by field_simp; linarith
  rw [hqg, hqh, po_condPr, List.length_append, pow_add]
  field_simp

/-- LS, (8.7.6), p. 265: the tail-asset price is `p^τ_τ(s^τ) = Σ_{t≥τ} Σ_{sᵗ|s^τ} q^τ_t(sᵗ) d_t(sᵗ)`
with the pricing kernel `q^τ_t` of (8.7.5). -/
theorem eq_8_7_6 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (d : List S → ℝ) (h : List S) (hh : 0 < E.P.pr h) :
    ls_tailPrice q d h = ∑' l, E.β ^ l.length * deriv (E.u i) (c i (l ++ h)) /
      deriv (E.u i) (c i h) * po_condPr E.P (l ++ h) h * d (l ++ h) := by
  rw [eq_8_7_4]
  exact tsum_congr fun l => by rw [eq_8_7_5 E hE hq0 hu hpos i l h hh]

/-- LS, (8.7.7), p. 265: the price at `s^τ` of a claim to the random payoff `ω(s_{τ+1})` is
`p^τ_τ(s^τ) = Σ_{s_{τ+1}} q^τ_{τ+1}(s^{τ+1}) ω = E_τ[β u'(c_{τ+1})/u'(c_τ) ω(s_{τ+1})]`. -/
theorem eq_8_7_7 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (ω : S → ℝ) (h : List S) (hh : 0 < E.P.pr h) :
    ∑ s, q (s :: h) / q h * ω s = ∑ s, po_condPr E.P (s :: h) h *
      (E.β * deriv (E.u i) (c i (s :: h)) / deriv (E.u i) (c i h) * ω s) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have := eq_8_7_5 E hE hq0 hu hpos i [s] h hh
  simp only [List.singleton_append, List.length_singleton, pow_one] at this
  rw [this]
  ring

/-- LS, (8.7.8), p. 265: with the one-period gross return `R_{τ+1} = ω(s_{τ+1})/p^τ_τ(s^τ)` and the
stochastic discount factor `m_{τ+1} = β u'(c_{τ+1})/u'(c_τ)`, `1 = E_τ[m_{τ+1} R_{τ+1}]`. -/
theorem eq_8_7_8 {p : ℝ} (hp : p ≠ 0) {pc m ω : S → ℝ} [Fintype S]
    (h77 : p = ∑ s, pc s * (m s * ω s)) :
    1 = ∑ s, pc s * (m s * (ω s / p)) := by
  have : ∑ s, pc s * (m s * (ω s / p)) = (∑ s, pc s * (m s * ω s)) / p := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, ← h77, div_self hp]

/-- LS, (8.7.9), p. 266 (law of iterated expectations): if `E_τ[X_{τ+1}] = 1` at every date-`τ`
node of positive probability, then the unconditional expectation `E[X_{τ+1}]` is `1`. -/
theorem eq_8_7_9 [Fintype S] (P : POProb S) (X : List S → ℝ) (τ : ℕ)
    (hcond : ∀ g : List S, g.length = τ → 0 < P.pr g →
      ∑ s, po_condPr P (s :: g) g * X (s :: g) = 1) :
    ∑ f : Fin (τ + 1) → S, P.pr (List.ofFn f) * X (List.ofFn f) = 1 := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← po_sum_pr_time P τ]
  refine Finset.sum_congr rfl fun f _ => ?_
  rcases (P.nonneg (List.ofFn f)).lt_or_eq with hpos | hzero
  · have := hcond (List.ofFn f) (List.length_ofFn) hpos
    rw [← mul_one (P.pr (List.ofFn f)), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold po_condPr
    field_simp
  · have hz : ∀ s, P.pr (s :: List.ofFn f) = 0 := by
      intro s
      have hsum := P.consistent (List.ofFn f)
      rw [← hzero] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => P.nonneg _).mp hsum s
        (Finset.mem_univ s)
    simp [hz, ← hzero]

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sequential trading of Arrow securities

Ljungqvist and Sargent (LS), §8.8, pp. 266–274.

Throughout, `(q, c)` is an Arrow–Debreu equilibrium (`po_ADEquilibrium`) with `q⁰₀(s₀) = 1`,
interior consumption and endowments in `L∞₊`.

* Prices: `q⁰_t(sᵗ) ≥ 0`, positive exactly at the nodes of positive probability
  (`ls_q_nonneg`, `ls_q_pos`, `ls_q_zero`).
* Financial wealth (8.8.1) `Υⁱ_t(sᵗ) = Σ_{τ≥t} Σ_{s^τ|sᵗ} q^t_τ (cⁱ_τ − yⁱ_τ)` (`ls_Upsilon`):
  `Υⁱ₀(s₀) = 0` and `Σᵢ Υⁱ_t(sᵗ) = 0` (`ls_Upsilon_root`, `ls_Upsilon_sum`).
* **Proposition 3** (`proposition_3`, `proposition_3_affordable`): reopening markets at `sᵗ`
  with the wealth `Υⁱ_t(sᵗ)` and the prices (8.7.5), each consumer continues the tail of its
  plan. The reopened market is the Arrow–Debreu economy on the subtree at `sᵗ`
  (`ls_subProb`, `ls_subEconomy`, `ls_sub_U`).
* Natural debt limits (8.8.2) `Aⁱ_t(sᵗ)` (`ls_debtLimit`, `ls_debtLimit_nonneg`); a consumer at
  a binding natural debt limit must consume zero thereafter (`ls_binding_limit_zero`), and the
  limits do not bind at the equilibrium (`ls_debt_limit_slack`).
* The first-order conditions (8.8.5)–(8.8.6) (`eq_8_8_6`), the kernel (8.8.7)–(8.8.8)
  (`eq_8_8_8`), footnote 10 (`ls_fn10`), the portfolio value (8.8.9)–(8.8.10) (`eq_8_8_9`,
  `eq_8_8_10`), and the equivalence of allocations (§8.8.6): with zero initial wealth and the
  portfolio `ãⁱ_{t+1}(s_{t+1}, sᵗ) = Υⁱ_{t+1}(s^{t+1})` the sequential budgets (8.8.3) hold with
  equality at the Arrow–Debreu consumption (`ls_sequential_budget`, `ls_sequential_budget_root`,
  `ls_ctilde_eq`), the portfolios clear and are a distribution of wealth
  (`ls_portfolio_clearing`), and the tighter constraint of p. 274 is `ã ≥ Υ`
  (`ls_tighter_limit`).
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {ι S : Type*}

/-- Equilibrium prices are nonnegative. -/
theorem ls_q_nonneg [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (h : List S) : 0 ≤ q h := by
  have e := eq_8_5_4 E hE hq0 hu hpos i h
  have hm := ls_deriv_pos (hu i) (hpos i [])
  have hl : 0 ≤ E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h :=
    mul_nonneg (mul_nonneg (pow_pos E.β_pos _).le (ls_deriv_pos (hu i) (hpos i h)).le)
      (E.P.nonneg h)
  rw [e] at hl
  exact nonneg_of_mul_nonneg_right (by linarith) hm

/-- Equilibrium prices are positive at the nodes of positive probability. -/
theorem ls_q_pos [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) {h : List S} (hh : 0 < E.P.pr h) : 0 < q h := by
  have e := eq_8_5_4 E hE hq0 hu hpos i h
  have hm := ls_deriv_pos (hu i) (hpos i [])
  have hl : 0 < E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h :=
    mul_pos (mul_pos (pow_pos E.β_pos _) (ls_deriv_pos (hu i) (hpos i h))) hh
  rw [e] at hl
  exact pos_of_mul_pos_right hl hm.le

/-- Equilibrium prices vanish at the nodes of probability zero. -/
theorem ls_q_zero [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) {h : List S} (hh : E.P.pr h = 0) : q h = 0 := by
  have e := eq_8_5_4 E hE hq0 hu hpos i h
  rw [hh, mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (ls_deriv_pos (hu i) (hpos i [])).ne'

/-- The histories following a node of probability zero have probability zero. -/
theorem ls_pr_append_zero [Fintype S] (P : POProb S) {g : List S} (hg : P.pr g = 0) :
    ∀ l : List S, P.pr (l ++ g) = 0 := by
  intro l
  induction l with
  | nil => simpa using hg
  | cons s l ih =>
    have hsum := P.consistent (l ++ g)
    rw [ih] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => P.nonneg _).mp hsum s
      (Finset.mem_univ s)

/-- The value `Σ q⁰ (x − z)` of the difference of two plans in `L∞₊` is a convergent sum. -/
theorem ls_summable_qsub {q x z : List S → ℝ} (hq : q ∈ po_L1 S) (hx : x ∈ po_Lplus S)
    (hz : z ∈ po_Lplus S) : Summable fun g => q g * (x g - z g) := by
  have := (eq_13_5 hq (po_Lplus_subset_Linfty hx)).sub
    (eq_13_5 hq (po_Lplus_subset_Linfty hz))
  simpa only [mul_sub] using this

/-- LS, (8.8.1), p. 268: the financial wealth `Υⁱ_t(sᵗ) = Σ_{τ≥t} Σ_{s^τ|sᵗ} q^t_τ(s^τ)
(cⁱ_τ(s^τ) − yⁱ_τ(s^τ))` of a consumer at `sᵗ`, in units of the date-`t`, history-`sᵗ` good. -/
noncomputable def ls_Upsilon (q c y : List S → ℝ) (h : List S) : ℝ :=
  (q h)⁻¹ * ls_tail (fun g => q g * (c g - y g)) h

/-- LS, (8.8.2), p. 269: the natural debt limit `Aⁱ_t(sᵗ) = Σ_{τ≥t} Σ_{s^τ|sᵗ} q^t_τ(s^τ)
yⁱ_τ(s^τ)`, the value of the tail of the endowment. -/
noncomputable def ls_debtLimit (q y : List S → ℝ) (h : List S) : ℝ :=
  (q h)⁻¹ * ls_tail (fun g => q g * y g) h

/-- LS, (8.8.7), p. 272: the pricing kernel `Q̃_t(s_{t+1}|sᵗ) = q⁰_{t+1}(s^{t+1})/q⁰_t(sᵗ)`. -/
noncomputable def ls_Qtilde (q : List S → ℝ) (h : List S) (s : S) : ℝ :=
  q (s :: h) / q h

/-- LS, p. 268 ("budget constraint (8.5.1) at equality implies that each consumer starts with
zero financial wealth at time 0"): `Υⁱ₀(s₀) = 0`. -/
theorem ls_Upsilon_root [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (i : ι) :
    ls_Upsilon q (c i) (y i) [] = 0 := by
  unfold ls_Upsilon
  rw [hq0, inv_one, one_mul, ls_tail_root]
  have hs1 := eq_13_5 hE.1 (po_Lplus_subset_Linfty (hE.2.1.1 i))
  have hs2 := eq_13_5 hE.1 (po_Lplus_subset_Linfty (hy i))
  simp only [mul_sub]
  rw [hs1.tsum_sub hs2]
  have := ls_budget_binds E hy hE i
  unfold po_cost at this
  rw [this, sub_self]

/-- LS, p. 268: financial wealth sums to zero across consumers, `Σᵢ Υⁱ_t(sᵗ) = 0`: Arrow
securities are in zero net supply. -/
theorem ls_Upsilon_sum [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (h : List S) :
    ∑ i, ls_Upsilon q (c i) (y i) h = 0 := by
  unfold ls_Upsilon ls_tail
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun i _ =>
    ls_summable_tail (ls_summable_qsub hE.1 (hE.2.1.1 i) (hy i)) h]
  have : ∀ l, ∑ i, q (l ++ h) * (c i (l ++ h) - y i (l ++ h)) = 0 := by
    intro l
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hE.2.1.2, sub_self, mul_zero]
  simp only [this, tsum_zero, mul_zero]

/-- LS, §8.8.4: the natural debt limit is nonnegative. -/
theorem ls_debtLimit_nonneg {q y : List S → ℝ} (hq : ∀ g, 0 ≤ q g) (hy : ∀ g, 0 ≤ y g)
    (h : List S) : 0 ≤ ls_debtLimit q y h :=
  mul_nonneg (inv_nonneg.mpr (hq h)) (tsum_nonneg fun _ => mul_nonneg (hq _) (hy _))

/-- LS, §8.8.5, (8.8.5a)–(8.8.6), pp. 270–271: with the borrowing multipliers zero, the
conditions `ηₜ(sᵗ) = βᵗ uᵢ'(c̃ⁱ_t(sᵗ)) π_t(sᵗ)` and
`−ηₜ(sᵗ) Q̃_t(s_{t+1}|sᵗ) + η_{t+1}(s^{t+1}) = 0` give
`Q̃_t(s_{t+1}|sᵗ) = β uᵢ'(c̃ⁱ_{t+1})/uᵢ'(c̃ⁱ_t) π_t(s_{t+1}|sᵗ)`. -/
theorem eq_8_8_6 {β pt pt1 ηt ηt1 Q d0 d1 : ℝ} {n : ℕ} (hβ : 0 < β) (hd0 : 0 < d0)
    (hpt : 0 < pt) (ha : ηt = β ^ n * d0 * pt) (ha1 : ηt1 = β ^ (n + 1) * d1 * pt1)
    (hb : -ηt * Q + 0 + ηt1 = 0) : Q = β * d1 / d0 * (pt1 / pt) := by
  have hη : ηt ≠ 0 := by rw [ha]; positivity
  have hQ : Q = ηt1 / ηt := by field_simp; linarith
  rw [hQ, ha, ha1, pow_succ]
  have := (pow_pos hβ n).ne'
  field_simp

/-- LS, (8.8.8), p. 272: in the Arrow–Debreu equilibrium, `Q̃_t(s_{t+1}|sᵗ) = q⁰_{t+1}/q⁰_t =
β uᵢ'(cⁱ_{t+1}(s^{t+1}))/uᵢ'(cⁱ_t(sᵗ)) π(s_{t+1}|sᵗ)`, which is (8.8.6) at the Arrow–Debreu
allocation. -/
theorem eq_8_8_8 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (h : List S) (s : S) (hh : 0 < E.P.pr h) :
    ls_Qtilde q h s = E.β * deriv (E.u i) (c i (s :: h)) / deriv (E.u i) (c i h) *
      po_condPr E.P (s :: h) h := by
  have := eq_8_7_5 E hE hq0 hu hpos i [s] h hh
  simp only [List.singleton_append, List.length_singleton, pow_one] at this
  exact this

/-- LS, footnote 10, p. 273: `q^{t+1}_τ(s^τ) q^t_{t+1}(s^{t+1}) = q^t_τ(s^τ)` for `τ > t`. -/
theorem ls_fn10 {a b c : ℝ} (hb : b ≠ 0) : a / b * (b / c) = a / c := by
  rw [div_mul_div_comm, mul_comm a b, mul_div_mul_left _ _ hb]

/-- LS, (8.8.9), p. 273: the value at `sᵗ` of the portfolio `ãⁱ_{t+1}(s_{t+1}) = Υⁱ_{t+1}(s^{t+1})`
is `Σ_{τ≥t+1} Σ_{s^τ|sᵗ} q^t_τ(s^τ)(cⁱ_τ(s^τ) − yⁱ_τ(s^τ))`. -/
theorem eq_8_8_9 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (h : List S) :
    ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      (q h)⁻¹ * ∑ s, ls_tail (fun g => q g * (c i g - y i g)) (s :: h) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold ls_Upsilon ls_Qtilde
  rcases (E.P.nonneg (s :: h)).lt_or_eq with hp | hp
  · have := (ls_q_pos E hE hq0 hu hpos i hp).ne'
    field_simp
  · have hz : ls_tail (fun g => q g * (c i g - y i g)) (s :: h) = 0 := by
      unfold ls_tail
      have : ∀ l, q (l ++ s :: h) = 0 := fun l =>
        ls_q_zero E hE hq0 hu hpos i (ls_pr_append_zero E.P hp.symm l)
      simp [this]
    rw [hz]
    simp

/-- LS, (8.8.10), p. 273: at a node of positive probability the value of the portfolio is
`Σ_{s_{t+1}} ãⁱ_{t+1} Q̃_t = Υⁱ_t(sᵗ) − (cⁱ_t(sᵗ) − yⁱ_t(sᵗ))`. -/
theorem eq_8_8_10 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) :
    ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      ls_Upsilon q (c i) (y i) h - (c i h - y i h) := by
  rw [eq_8_8_9 E hE hq0 hu hpos i h]
  have hq := (ls_q_pos E hE hq0 hu hpos i hh).ne'
  unfold ls_Upsilon
  rw [ls_tail_rec (ls_summable_qsub hE.1 (hE.2.1.1 i) (hy i)) h]
  field_simp
  ring

/-- LS, §8.8.6, p. 273: at every node of positive probability the sequential budget (8.8.3)
holds with equality at the Arrow–Debreu consumption, with wealth `ãⁱ_t(sᵗ) = Υⁱ_t(sᵗ)` and the
portfolio `ãⁱ_{t+1}(s_{t+1}, sᵗ) = Υⁱ_{t+1}(s^{t+1})`. -/
theorem ls_sequential_budget [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) :
    c i h + ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      y i h + ls_Upsilon q (c i) (y i) h := by
  rw [eq_8_8_10 E hy hE hq0 hu hpos i hh]
  ring

/-- LS, §8.8.6, p. 273: in period 0, with zero initial wealth `ãⁱ₀(s₀) = 0`, the budget (8.8.3)
at equality gives `c̃ⁱ₀(s₀) + Σ_{t≥1} Σ_{sᵗ} q⁰_t(cⁱ_t − yⁱ_t) = yⁱ₀(s₀) + 0`, so that
`c̃ⁱ₀(s₀) = cⁱ₀(s₀)`. -/
theorem ls_sequential_budget_root [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) :
    c i [] + ∑ s, ls_Upsilon q (c i) (y i) [s] * ls_Qtilde q [] s = y i [] + 0 := by
  have hroot : 0 < E.P.pr [] := by rw [E.P.root]; exact one_pos
  rw [ls_sequential_budget E hy hE hq0 hu hpos i hroot, ls_Upsilon_root E hy hE hq0 i]

/-- LS, p. 273 ("it follows immediately from (8.8.3) that `c̃ⁱ_t(sᵗ) = cⁱ_t(sᵗ)`"): the
consumption that satisfies the sequential budget at equality with the portfolio `Υ` is the
Arrow–Debreu consumption. -/
theorem ls_ctilde_eq [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) {ct : ℝ}
    (hbud : ct + ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      y i h + ls_Upsilon q (c i) (y i) h) : ct = c i h := by
  have := ls_sequential_budget E hy hE hq0 hu hpos i hh
  linarith

/-- LS, §8.8.5, conditions (b) of the sequential equilibrium and the definition of a distribution
of wealth, p. 271: the portfolios `ãⁱ_{t+1}(s_{t+1}, sᵗ) = Υⁱ_{t+1}(s^{t+1})` clear,
`Σᵢ ãⁱ_{t+1} = 0`, and the initial wealth `ã₀ = 0` is a distribution of wealth. -/
theorem ls_portfolio_clearing [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (h : List S) (s : S) :
    ∑ i, ls_Upsilon q (c i) (y i) (s :: h) = 0 ∧ ∑ _i : ι, (0 : ℝ) = 0 :=
  ⟨ls_Upsilon_sum E hy hE (s :: h), by simp⟩

/-- LS, p. 274: the tighter constraint. The natural debt limit minus the value of the planned
future consumption is `Aⁱ_t(sᵗ) − Σ q^t c = −Υⁱ_t(sᵗ)`; so `−ã ≤ A − Σ q^t c` is `ã ≥ Υ`. -/
theorem ls_tighter_limit {q c y : List S → ℝ} (hq : q ∈ po_L1 S) (hc : c ∈ po_Lplus S)
    (hy : y ∈ po_Lplus S) (h : List S) :
    ls_debtLimit q y h - (q h)⁻¹ * ls_tail (fun g => q g * c g) h = -ls_Upsilon q c y h := by
  unfold ls_debtLimit ls_Upsilon ls_tail
  have hs1 := ls_summable_tail (eq_13_5 hq (po_Lplus_subset_Linfty hc)) h
  have hs2 := ls_summable_tail (eq_13_5 hq (po_Lplus_subset_Linfty hy)) h
  simp only [mul_sub]
  rw [hs1.tsum_sub hs2]
  ring

/-- LS, pp. 270–271 ("The natural debt limits (8.8.4) do not bind"): at a node of positive
probability with interior consumption, the wealth `Υⁱ_t(sᵗ)` exceeds the natural debt limit:
`−Υⁱ_t(sᵗ) < Aⁱ_t(sᵗ)`, so (8.8.4) holds strictly for the equilibrium portfolio. -/
theorem ls_debt_limit_slack [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) :
    -ls_Upsilon q (c i) (y i) h < ls_debtLimit q (y i) h := by
  have key := ls_tighter_limit hE.1 (hE.2.1.1 i) (hy i) h
  have hq := ls_q_pos E hE hq0 hu hpos i hh
  have hqn : ∀ g, 0 ≤ q g := ls_q_nonneg E hE hq0 hu hpos i
  have hsum := eq_13_5 hE.1 (po_Lplus_subset_Linfty (hE.2.1.1 i))
  have htail : q h * c i h ≤ ls_tail (fun g => q g * c i g) h := by
    rw [ls_tail_rec hsum h]
    have : 0 ≤ ∑ s, ls_tail (fun g => q g * c i g) (s :: h) :=
      Finset.sum_nonneg fun s _ => tsum_nonneg fun _ => mul_nonneg (hqn _) ((hE.2.1.1 i).1 _)
    linarith
  have hpos' : 0 < (q h)⁻¹ * ls_tail (fun g => q g * c i g) h :=
    mul_pos (inv_pos.mpr hq) (lt_of_lt_of_le (mul_pos hq (hpos i h)) htail)
  linarith

/-- LS, p. 271 ("if there were any history `s^{t+1}` leading to a binding natural debt limit, the
consumer would from then on have to set consumption equal to zero in order to honor its
debt"): a nonnegative tail plan `x` affordable from the wealth `a = −Aⁱ(sᵗ)` at positive tail
prices is zero. -/
theorem ls_binding_limit_zero {q y x : List S → ℝ} (h : List S) (hq : ∀ l, 0 < q (l ++ h))
    (hqs : Summable fun l => q (l ++ h) * x l) (hx : ∀ l, 0 ≤ x l)
    (hbud : ∑' l, q (l ++ h) * x l ≤
      ∑' l, q (l ++ h) * y (l ++ h) + -ls_tail (fun g => q g * y g) h) :
    ∀ l, x l = 0 := by
  have h0 : ∑' l, q (l ++ h) * x l ≤ 0 := by
    unfold ls_tail at hbud
    linarith
  have hnn : ∀ l, 0 ≤ q (l ++ h) * x l := fun l => mul_nonneg (hq l).le (hx l)
  have hz : ∑' l, q (l ++ h) * x l = 0 := le_antisymm h0 (tsum_nonneg hnn)
  intro l
  have h0' : HasSum (fun l => q (l ++ h) * x l) 0 := hz ▸ hqs.hasSum
  have hl := congrFun ((hasSum_zero_iff_of_nonneg hnn).mp h0') l
  exact (mul_eq_zero.mp hl).resolve_left (hq l).ne'

/-- LS, §8.8.3: the probabilities on the subtree at a node `sᵗ` of positive probability,
`π(sᵗ, l | sᵗ)`: the event tree of the markets reopened at `sᵗ`. -/
noncomputable def ls_subProb [Fintype S] (P : POProb S) (h : List S) (hh : 0 < P.pr h) :
    POProb S where
  pr l := P.pr (l ++ h) / P.pr h
  nonneg l := div_nonneg (P.nonneg _) hh.le
  root := by simp [div_self hh.ne']
  consistent l := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    exact P.consistent (l ++ h)

/-- LS, §8.8.3: the economy of the markets reopened at `sᵗ`: the same consumers and discount
factor, on the subtree at `sᵗ`. -/
noncomputable def ls_subEconomy [Fintype S] (E : POEconomy ι S) (h : List S)
    (hh : 0 < E.P.pr h) : POEconomy ι S :=
  { E with P := ls_subProb E.P h hh }

/-- LS, §8.8.3: utility in the reopened economy is the continuation utility at `sᵗ`,
`(βᵗ π_t(sᵗ))⁻¹ Σ_{s^τ|sᵗ} β^τ uᵢ(x) π_τ(s^τ)`. -/
theorem ls_sub_U [Fintype S] (E : POEconomy ι S) (h : List S) (hh : 0 < E.P.pr h) (i : ι)
    (x : List S → ℝ) :
    po_U (ls_subEconomy E h hh) i x = (po_w E h)⁻¹ * ∑' l, po_w E (l ++ h) * E.u i (x l) := by
  unfold po_U
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hb := (pow_pos E.β_pos h.length).ne'
  simp only [po_w, ls_subEconomy, ls_subProb, List.length_append, pow_add]
  field_simp

/-- **Proposition 3** (LS, p. 268). Reopening markets at a node `sᵗ` of positive probability,
with consumer `i`'s financial wealth `Υⁱ_t(sᵗ)` from the Arrow–Debreu equilibrium and the prices
`q^t_τ = q⁰_τ/q⁰_t` of (8.7.5): every tail plan `x` affordable at `sᵗ`,
`Σ q^t x ≤ Σ q^t yⁱ + Υⁱ_t(sᵗ)`, gives at most the continuation utility of the tail of the
original plan. So no trades occur. -/
theorem proposition_3 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) {x : List S → ℝ}
    (hx : x ∈ po_Lplus S)
    (hbud : ∑' l, q (l ++ h) / q h * x l ≤
      ∑' l, q (l ++ h) / q h * y i (l ++ h) + ls_Upsilon q (c i) (y i) h) :
    po_U (ls_subEconomy E h hh) i x ≤ po_U (ls_subEconomy E h hh) i (fun l => c i (l ++ h)) := by
  set E' := ls_subEconomy E h hh
  have hqh := ls_q_pos E hE hq0 hu hpos i hh
  have hm := ls_deriv_pos (hu i) (hpos i [])
  have hc' : (fun l => c i (l ++ h)) ∈ po_Lplus S := by
    obtain ⟨hc0, B, hB⟩ := hE.2.1.1 i
    exact ⟨fun l => hc0 _, B, by rintro _ ⟨l, rfl⟩; exact hB ⟨l ++ h, rfl⟩⟩
  have hy' : (fun l => y i (l ++ h)) ∈ po_Lplus S := by
    obtain ⟨hy0, B, hB⟩ := hy i
    exact ⟨fun l => hy0 _, B, by rintro _ ⟨l, rfl⟩; exact hB ⟨l ++ h, rfl⟩⟩
  have hq' : (fun l => q (l ++ h) / q h) ∈ po_L1 S := by
    change Summable fun l => |q (l ++ h) / q h|
    have : Summable fun l => |q (l ++ h)| := ls_summable_tail hE.1 h
    simpa only [abs_div, abs_of_pos hqh] using this.div_const (q h)
  have hfoc : ∀ l, po_w E' l * deriv (E'.u i) (c i (l ++ h)) =
      (deriv (E.u i) (c i []) * q h / (E.β ^ h.length * E.P.pr h)) * (q (l ++ h) / q h) := by
    intro l
    have e := eq_8_5_4 E hE hq0 hu hpos i (l ++ h)
    have hb := (pow_pos E.β_pos h.length).ne'
    have hp := hh.ne'
    have hq := hqh.ne'
    change E.β ^ l.length * (E.P.pr (l ++ h) / E.P.pr h) * deriv (E.u i) (c i (l ++ h)) = _
    rw [List.length_append, pow_add] at e
    calc E.β ^ l.length * (E.P.pr (l ++ h) / E.P.pr h) * deriv (E.u i) (c i (l ++ h))
        = E.β ^ l.length * E.β ^ h.length * deriv (E.u i) (c i (l ++ h)) * E.P.pr (l ++ h) /
            (E.β ^ h.length * E.P.pr h) := by field_simp
      _ = deriv (E.u i) (c i []) * q (l ++ h) / (E.β ^ h.length * E.P.pr h) := by rw [e]
      _ = _ := by field_simp
  have hμ : 0 ≤ deriv (E.u i) (c i []) * q h / (E.β ^ h.length * E.P.pr h) :=
    div_nonneg (mul_nonneg hm.le hqh.le) (mul_nonneg (pow_pos E.β_pos _).le hh.le)
  have hUps : ls_Upsilon q (c i) (y i) h =
      po_cost (fun l => q (l ++ h) / q h) (fun l => c i (l ++ h)) -
        po_cost (fun l => q (l ++ h) / q h) (fun l => y i (l ++ h)) := by
    unfold ls_Upsilon ls_tail po_cost
    rw [← (eq_13_5 hq' (po_Lplus_subset_Linfty hc')).tsum_sub
      (eq_13_5 hq' (po_Lplus_subset_Linfty hy')), ← tsum_mul_left]
    exact tsum_congr fun l => by ring
  refine po_optimal_of_foc E' i (hu i).2.2.1.concaveOn hc' (fun l => hpos i _)
    (fun l => ls_differentiableAt (hu i) (hpos i _)) hq' hμ hfoc rfl hx ?_
  unfold po_cost
  rw [hUps] at hbud
  unfold po_cost at hbud
  linarith

/-- LS, Proposition 3, p. 268: the tail of the original plan is affordable at `sᵗ` with the
wealth `Υⁱ_t(sᵗ)`: `Σ q^t cⁱ = Σ q^t yⁱ + Υⁱ_t(sᵗ)`. -/
theorem proposition_3_affordable [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (i : ι) (h : List S) :
    ∑' l, q (l ++ h) / q h * c i (l ++ h) =
      ∑' l, q (l ++ h) / q h * y i (l ++ h) + ls_Upsilon q (c i) (y i) h := by
  unfold ls_Upsilon ls_tail
  have hs1 := (ls_summable_tail (eq_13_5 hE.1 (po_Lplus_subset_Linfty (hE.2.1.1 i))) h)
  have hs2 := (ls_summable_tail (eq_13_5 hE.1 (po_Lplus_subset_Linfty (hy i))) h)
  simp only [mul_sub]
  rw [hs1.tsum_sub hs2]
  have eA : ∑' l, q (l ++ h) / q h * c i (l ++ h) =
      (q h)⁻¹ * ∑' l, q (l ++ h) * c i (l ++ h) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by ring
  have eB : ∑' l, q (l ++ h) / q h * y i (l ++ h) =
      (q h)⁻¹ * ∑' l, q (l ++ h) * y i (l ++ h) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by ring
  rw [eA, eB]
  ring

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equivalence of allocations

Ljungqvist and Sargent (LS), §8.8.5–§8.8.6, pp. 270–274.

The text shows that the Arrow–Debreu allocation is affordable under sequential trading with
zero initial wealth, and argues informally that the natural debt limits leave "no room to
increase consumption". Here that step is proved: summing the sequential budgets (8.8.3) along
the tree at the state prices, the borrowing constraints (8.8.4) make the value of the terminal
portfolio no smaller than minus the value of the remaining endowment, which vanishes in the limit;
so any sequentially affordable plan is affordable at time 0 (`ls_sequential_to_AD_budget`). Hence
the Arrow–Debreu allocation is optimal for each consumer in the sequential economy
(`ls_sequential_optimal`), and the Arrow–Debreu equilibrium with the kernel (8.8.7), the natural
debt limits (8.8.2), zero initial wealth and the portfolios `Υ` is a competitive equilibrium with
sequential trading of Arrow securities in the sense of the definition on p. 271
(`ls_SequentialEquilibrium`, `ls_equivalence`); Example 4 gives a concrete instance
(`ls_ex4_sequential`, in `Example4`).

Budgets and borrowing constraints are imposed at the histories of positive probability, the
histories that can be reached.
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets Filter Topology

variable {ι S : Type*}

/-- The date-`t` sums split by the newest event:
`Σ_{|h| = t+1} G(h) = Σ_{|g| = t} Σ_s G(s, g)`. -/
theorem ls_dates_succ [Fintype S] (G : List S → ℝ) (t : ℕ) :
    ∑ f : Fin (t + 1) → S, G (List.ofFn f) = ∑ f : Fin t → S, ∑ s, G (s :: List.ofFn f) := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

/-- The date-`T` sum of the subtree sums is the sum over all dates `≥ T`:
`Σ_{|h| = T} Σ_{g | h} G(g) = Σ_t Σ_{|g| = t} G(g) − Σ_{t < T} Σ_{|g| = t} G(g)`. -/
theorem ls_dates_tail [Fintype S] {G : List S → ℝ} (hG : Summable G) (T : ℕ) :
    ∑ f : Fin T → S, ls_tail G (List.ofFn f) =
      ∑' t, (∑ f : Fin t → S, G (List.ofFn f)) -
        ∑ t ∈ Finset.range T, ∑ f : Fin t → S, G (List.ofFn f) := by
  induction T with
  | zero =>
    simp only [Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero, ls_tail_root,
      Finset.range_zero, Finset.sum_empty, sub_zero]
    exact ls_tsum_dates hG
  | succ T ih =>
    have hrec : ∑ f : Fin T → S, ls_tail G (List.ofFn f) =
        ∑ f : Fin T → S, G (List.ofFn f) + ∑ f : Fin (T + 1) → S, ls_tail G (List.ofFn f) := by
      rw [ls_dates_succ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => ls_tail_rec hG _
    rw [Finset.sum_range_succ]
    linarith

/-- Summing the sequential budgets (8.8.3) and using the borrowing constraints (8.8.4): a plan
`(c̃, ã)` that satisfies the budgets with the kernel `Q̃ = q⁰_{t+1}/q⁰_t` and the natural debt
limits at the nodes with positive prices is affordable at time 0,
`Σ q⁰ c̃ ≤ Σ q⁰ y + q⁰₀ ã₀`. Prices are nonnegative and vanish after a node of price zero. -/
theorem ls_sequential_to_AD_budget [Fintype S] {q ct y a : List S → ℝ} (hq : ∀ h, 0 ≤ q h)
    (hq0 : ∀ h s, q h = 0 → q (s :: h) = 0) (hqL : q ∈ po_L1 S) (hct : ct ∈ po_Lplus S)
    (hy : y ∈ po_Lplus S)
    (hbud : ∀ h, 0 < q h → ct h + ∑ s, a (s :: h) * ls_Qtilde q h s ≤ y h + a h)
    (hlim : ∀ h, 0 < q h → -a h ≤ ls_debtLimit q y h) :
    po_cost q ct ≤ po_cost q y + q [] * a [] := by
  have hsy : Summable fun h => q h * y h := eq_13_5 hqL (po_Lplus_subset_Linfty hy)
  have hsc : Summable fun h => q h * ct h := eq_13_5 hqL (po_Lplus_subset_Linfty hct)
  have htail_nn : ∀ h, 0 ≤ ls_tail (fun g => q g * y g) h :=
    fun h => tsum_nonneg fun l => mul_nonneg (hq _) (hy.1 _)
  -- the budget at a node, multiplied by its price
  have hnode : ∀ h, q h * ct h + ∑ s, q (s :: h) * a (s :: h) ≤ q h * y h + q h * a h := by
    intro h
    rcases (hq h).lt_or_eq with hp | hp
    · have := mul_le_mul_of_nonneg_left (hbud h hp) (hq h)
      have e : q h * (ct h + ∑ s, a (s :: h) * ls_Qtilde q h s) =
          q h * ct h + ∑ s, q (s :: h) * a (s :: h) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold ls_Qtilde
        field_simp
      rw [e] at this
      linarith
    · simp [← hp, hq0 h _ hp.symm]
  -- the borrowing constraint, multiplied by the price
  have hnode_lim : ∀ h, -ls_tail (fun g => q g * y g) h ≤ q h * a h := by
    intro h
    rcases (hq h).lt_or_eq with hp | hp
    · have := mul_le_mul_of_nonneg_left (hlim h hp) (hq h)
      unfold ls_debtLimit at this
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at this
      linarith
    · rw [← hp, zero_mul]
      linarith [htail_nn h]
  set D : (List S → ℝ) → ℕ → ℝ := fun F t => ∑ f : Fin t → S, F (List.ofFn f) with hD
  -- telescoping the date sums
  have htel : ∀ T, ∑ t ∈ Finset.range T, D (fun h => q h * ct h) t + D (fun h => q h * a h) T ≤
      ∑ t ∈ Finset.range T, D (fun h => q h * y h) t + q [] * a [] := by
    intro T
    induction T with
    | zero => simp [hD]
    | succ T ih =>
      have hstep : D (fun h => q h * ct h) T + D (fun h => q h * a h) (T + 1) ≤
          D (fun h => q h * y h) T + D (fun h => q h * a h) T := by
        have e := ls_dates_succ (fun h => q h * a h) T
        simp only [hD] at e ⊢
        rw [e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun f _ => hnode _
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hbound : ∀ T, ∑ t ∈ Finset.range T, D (fun h => q h * ct h) t ≤
      po_cost q y + q [] * a [] := by
    intro T
    have h1 := htel T
    have h2 : -(∑' t, D (fun h => q h * y h) t -
        ∑ t ∈ Finset.range T, D (fun h => q h * y h) t) ≤ D (fun h => q h * a h) T := by
      rw [← ls_dates_tail hsy T]
      simp only [hD, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun f _ => hnode_lim _
    have h3 : po_cost q y = ∑' t, D (fun h => q h * y h) t := ls_tsum_dates hsy
    linarith
  have hnn : ∀ t, 0 ≤ D (fun h => q h * ct h) t :=
    fun t => Finset.sum_nonneg fun f _ => mul_nonneg (hq _) (hct.1 _)
  have := Real.tsum_le_of_sum_range_le hnn hbound
  unfold po_cost
  rw [ls_tsum_dates hsc]
  exact this

/-- LS, §8.8.6, p. 274 ("what precludes consumer `i` from further increasing current
consumption …? The answer lies in the debt limit restrictions"): in the sequential economy with
the kernel (8.8.7), the natural debt limits (8.8.2) and zero initial wealth, no plan satisfying
the budgets (8.8.3) and the borrowing constraints (8.8.4) at the histories of positive
probability gives consumer `i` more utility than the Arrow–Debreu allocation. -/
theorem ls_sequential_optimal [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {x a : List S → ℝ} (hx : x ∈ po_Lplus S) (ha0 : a [] = 0)
    (hbud : ∀ h, 0 < E.P.pr h → x h + ∑ s, a (s :: h) * ls_Qtilde q h s ≤ y i h + a h)
    (hlim : ∀ h, 0 < E.P.pr h → -a h ≤ ls_debtLimit q (y i) h) :
    po_U E i x ≤ po_U E i (c i) := by
  have hqpr : ∀ h, 0 < q h → 0 < E.P.pr h := fun h hqh => by
    rcases (E.P.nonneg h).lt_or_eq with hp | hp
    · exact hp
    · exact absurd (ls_q_zero E hE hq0 hu hpos i hp.symm) hqh.ne'
  have hqz : ∀ h s, q h = 0 → q (s :: h) = 0 := fun h s hqh => by
    rcases (E.P.nonneg h).lt_or_eq with hp | hp
    · exact absurd hqh (ls_q_pos E hE hq0 hu hpos i hp).ne'
    · exact ls_q_zero E hE hq0 hu hpos i (ls_pr_append_zero E.P hp.symm [s])
  have hb := ls_sequential_to_AD_budget (ls_q_nonneg E hE hq0 hu hpos i) hqz hE.1 hx (hy i)
    (fun h hqh => hbud h (hqpr h hqh)) (fun h hqh => hlim h (hqpr h hqh))
  rw [ha0, mul_zero, add_zero] at hb
  exact (hE.2.2 i).2 x hx hb

/-- LS, §8.8.5, Definition, p. 271: a competitive equilibrium with sequential trading of
one-period Arrow securities: an initial distribution of wealth `ã₀`, borrowing limits `A`, a
feasible allocation `c̃` with portfolios `ã`, and pricing kernels `Q̃` such that (a) each
consumer's plan satisfies its budgets (8.8.3) and borrowing constraints (8.8.4) and is optimal
among all plans that do, and (b) goods and Arrow securities clear (budgets and constraints at
the histories of positive probability). -/
def ls_SequentialEquilibrium [Fintype ι] [Fintype S] (E : POEconomy ι S)
    (y : ι → List S → ℝ) (Q : List S → S → ℝ) (A : ι → List S → ℝ) (a0 : ι → ℝ)
    (c a : ι → List S → ℝ) : Prop :=
  (∀ i, ∑ j, a0 j = 0 ∧ a i [] = a0 i) ∧
  (∀ i, c i ∈ po_Lplus S ∧
    (∀ h, 0 < E.P.pr h → c i h + ∑ s, a i (s :: h) * Q h s ≤ y i h + a i h) ∧
    (∀ h, 0 < E.P.pr h → -a i h ≤ A i h) ∧
    ∀ x b : List S → ℝ, x ∈ po_Lplus S → b [] = a0 i →
      (∀ h, 0 < E.P.pr h → x h + ∑ s, b (s :: h) * Q h s ≤ y i h + b h) →
      (∀ h, 0 < E.P.pr h → -b h ≤ A i h) → po_U E i x ≤ po_U E i (c i)) ∧
  (∀ h, ∑ i, c i h = ∑ i, y i h) ∧ ∀ h, ∑ i, a i h = 0

/-- LS, §8.8.6, pp. 272–274 (equivalence of allocations): an interior Arrow–Debreu equilibrium
allocation, with the kernel `Q̃ = q⁰_{t+1}/q⁰_t` (8.8.7), the natural debt limits (8.8.2), the
zero initial wealth vector and the portfolios `ãⁱ = Υⁱ` (8.8.1), is a competitive equilibrium
with sequential trading of Arrow securities. -/
theorem ls_equivalence [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) :
    ls_SequentialEquilibrium E y (ls_Qtilde q) (fun i => ls_debtLimit q (y i)) (fun _ => 0) c
      (fun i => ls_Upsilon q (c i) (y i)) := by
  refine ⟨fun i => ⟨by simp, ls_Upsilon_root E hy hE hq0 i⟩, fun i => ⟨hE.2.1.1 i,
    fun h hh => (ls_sequential_budget E hy hE hq0 hu hpos i hh).le,
    fun h hh => (ls_debt_limit_slack E hy hE hq0 hu hpos i hh).le,
    fun x b hx hb0 hbud hlim => ls_sequential_optimal E hy hE hq0 hu hpos i hx hb0 hbud hlim⟩,
    hE.2.1.2, fun h => ls_Upsilon_sum E hy hE h⟩

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Example 4 and its sequential-trading equilibrium

Ljungqvist and Sargent (LS), §8.6.5, p. 262, and §8.9.4, pp. 279.

The events are `S = {0, 1}` (`true` stands for `1`), `s₀ = 1`, `π₁(s₁ = 1|s₀ = 1) = 1`,
`π₂(s₂ = 1|s₁ = 1) = π₂(s₂ = 0|s₁ = 1) = 1/2`, and the state is absorbing from date 3 on
(`ls_ex4P`, `ls_ex4Prob`). Endowments are `y¹_t = y²_t = 1/2` for `t = 0, 1` and `y¹_t = s_t`,
`y²_t = 1 − s_t` for `t ≥ 2` (`ls_ex4y`).

* The two surviving histories each have probability `1/2` at every `t ≥ 2` (`ls_ex4_pr_path`).
* The endowment of each consumer has mean `1/2` at every date (`ls_ex4_mean`); its value at
  the prices `q⁰_t = βᵗ π_t` is `0.5/(1 − β)` (`ls_ex4_endowment_value`).
* The allocation `cⁱ_t(sᵗ) = 1/2` with the prices `q⁰_t(sᵗ) = βᵗ π_t(sᵗ)` is an Arrow–Debreu
  equilibrium, for any felicity functions satisfying the assumptions of §8.2
  (`ls_ex4_equilibrium`); the printed prices `q⁰₁(1,1) = β`, `q⁰₂ = .5β²`, `q⁰_t = .5βᵗ`
  (`ls_ex4_prices`). A concrete economy: `ls_ex4Economy`; its sequential-trading equilibrium
  (`ls_ex4_sequential`).
* §8.9.4: the Arrow prices `Q₀(1|1) = β`, `Q₀(0|1) = 0`, `Q₁(s₂|s₁ = 1) = .5β` for both `s₂`,
  `Q_t(s|s) = β` for `t ≥ 2` (`ls_ex4_arrow_prices`); wealth `Υⁱ_t = 0` for `t = 0, 1` and
  `Υ¹_t = ∓.5/(1 − β)`, `Υ²_t = ±.5/(1 − β)` for `t ≥ 2` (`ls_ex4_wealth`, `ls_ex4_wealth_early`),
  which are the period-1 portfolios and are rolled over forever.

Corrections (§8.9.4): the printed `Q₁(s₂ = 0|s₁ = 0) = .5β` should be `Q₁(s₂ = 0|s₁ = 1) = .5β`
(`s₁ = 1` with certainty), and the second consumer's holding printed `a¹₂(s₂ = 0)` is
`a²₂(s₂ = 0) = −.5/(1 − β)`. In §8.6.5 the histories are written newest first
(`π_t(0, 0, …, 0, 1, 1)`), contrary to the convention `sᵗ = [s₀, …, s_t]` of §8.2; here histories
are lists newest first throughout, and the surviving histories are `ls_ex4Node`.
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

/-- LS, §8.6.5, p. 262: the time-varying transition probabilities of Example 4,
`P t x s = Prob(s_t = s | s_{t−1} = x)`: a fair coin at `t = 2` after `s₁ = 1`, otherwise the
state stays put. -/
noncomputable def ls_ex4P : ℕ → Bool → Bool → ℝ :=
  fun t x s => if t = 2 ∧ x = true then 1 / 2 else if s = x then 1 else 0

theorem ls_ex4P_nonneg (t : ℕ) (x s : Bool) : 0 ≤ ls_ex4P t x s := by
  unfold ls_ex4P
  split_ifs <;> norm_num

theorem ls_ex4P_sum (t : ℕ) (x : Bool) : ∑ s, ls_ex4P t x s = 1 := by
  unfold ls_ex4P
  by_cases h : t = 2 ∧ x = true
  · simp only [h, and_self, ↓reduceIte, Fintype.sum_bool]
    norm_num
  · cases x <;> simp

/-- LS, §8.6.5: the event tree of Example 4, `π(s₀ = 1) = 1`. -/
noncomputable def ls_ex4Prob : POProb Bool :=
  ls_markovProb ls_ex4P true ls_ex4P_nonneg ls_ex4P_sum

/-- LS, §8.6.5: the endowments of Example 4: `1/2` each at `t = 0, 1`, then `y¹_t = s_t` and
`y²_t = 1 − s_t`. -/
noncomputable def ls_ex4y : Fin 2 → List Bool → ℝ :=
  fun i h => if i = 0 then (if h.length ≤ 1 then 1 / 2 else if h.headD true then 1 else 0)
    else 1 - (if h.length ≤ 1 then 1 / 2 else if h.headD true then 1 else 0)

/-- LS, §8.6.5: the surviving histories at date `k + 2`: `s₁ = 1` and `s₂ = ⋯ = s_{k+2} = b`
(newest first). -/
def ls_ex4Node (b : Bool) (k : ℕ) : List Bool :=
  List.replicate (k + 1) b ++ [true]

/-- LS, §8.6.5, p. 262 ("`π_t(1, 1, …, 1, 1, 1) = .5` and `π_t(0, 0, …, 0, 1, 1) = .5` for all
`t > 2`", with the histories written oldest first): each surviving history has probability `1/2`
at every date `t ≥ 2`. -/
theorem ls_ex4_pr_path (b : Bool) (k : ℕ) : ls_ex4Prob.pr (ls_ex4Node b k) = 1 / 2 := by
  change ls_markovPr ls_ex4P true (ls_ex4Node b k) = 1 / 2
  induction k with
  | zero => cases b <;> norm_num [ls_ex4Node, ls_markovPr, ls_ex4P]
  | succ k ih =>
    have hrep : ls_ex4Node b (k + 1) = b :: ls_ex4Node b k := rfl
    have hlen : (ls_ex4Node b k).length = k + 2 := by simp [ls_ex4Node]
    have hhead : (ls_ex4Node b k).headD true = b := by simp [ls_ex4Node, List.replicate_succ]
    rw [hrep, ls_markovPr, ih, hlen, hhead]
    simp [ls_ex4P]

/-- Example 4 after date 2: from a node at date `≥ 2` the state stays put, so the subtree sums of
a function of the current state reduce to the node. -/
theorem ls_ex4_subtree (F : Bool → ℝ) (h : List Bool) (hh : 2 ≤ h.length) (j : ℕ) :
    ∑ f : Fin j → Bool, ls_ex4Prob.pr (List.ofFn f ++ h) * F ((List.ofFn f ++ h).headD true) =
      ls_ex4Prob.pr h * F (h.headD true) := by
  change ∑ f : Fin j → Bool, ls_markovPr ls_ex4P true (List.ofFn f ++ h) *
      F ((List.ofFn f ++ h).headD true) = ls_markovPr ls_ex4P true h * F (h.headD true)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.cons_append, ls_markovPr, List.headD_cons]
    rw [← ih]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hlen : (List.ofFn f ++ h).length + 1 ≠ 2 := by
      simp only [List.length_append, List.length_ofFn]
      omega
    simp only [ls_ex4P, hlen, false_and, ↓reduceIte, Fintype.sum_bool]
    cases ((List.ofFn f ++ h).headD true) <;> simp

/-- LS, §8.6.5: each consumer's endowment has mean `1/2` at every date. -/
theorem ls_ex4_mean (i : Fin 2) (t : ℕ) :
    ∑ f : Fin t → Bool, ls_ex4Prob.pr (List.ofFn f) * ls_ex4y i (List.ofFn f) = 1 / 2 := by
  have hsum := ls_markovPr_sum ls_ex4P true ls_ex4P_sum
  have hm : ∀ t, 2 ≤ t → ∑ f : Fin t → Bool, ls_markovPr ls_ex4P true (List.ofFn f) *
      (if (List.ofFn f).headD true then 1 else 0) = 1 / 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [ls_markov_marginal ls_ex4P true (fun b => if b then (1 : ℝ) else 0) 1]
      rw [Fintype.sum_eq_single (fun _ => true) (fun f hf => by
        have : f = fun _ => false := by
          funext k
          have hk : k = 0 := Subsingleton.elim _ _
          subst hk
          cases hb : f 0
          · rfl
          · exact absurd (funext fun k => by rw [Subsingleton.elim k 0, hb]) hf
        subst this
        simp [ls_markovPr, ls_ex4P])]
      simp [ls_markovPr, ls_ex4P]
    | succ t ht ih =>
      rw [ls_markov_marginal ls_ex4P true (fun b => if b then (1 : ℝ) else 0) t, ← ih]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hne : t + 1 ≠ 2 := by omega
      simp only [ls_ex4P, hne, false_and, ↓reduceIte, Fintype.sum_bool]
      cases ((List.ofFn f).headD true) <;> simp
  change ∑ f : Fin t → Bool, ls_markovPr ls_ex4P true (List.ofFn f) *
      ls_ex4y i (List.ofFn f) = 1 / 2
  by_cases ht : t ≤ 1
  · have : ∀ f : Fin t → Bool, ls_ex4y i (List.ofFn f) = 1 / 2 := by
      intro f
      fin_cases i <;> norm_num [ls_ex4y, ht]
    simp only [this, ← Finset.sum_mul, hsum, one_mul]
  · have ht2 : 2 ≤ t := by omega
    fin_cases i
    · simp only [ls_ex4y, List.length_ofFn, ht, ↓reduceIte, Fin.zero_eta, Fin.isValue]
      exact hm t ht2
    · simp only [ls_ex4y, List.length_ofFn, ht, ↓reduceIte, Fin.mk_one, Fin.isValue,
        one_ne_zero, mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hm t ht2]
      norm_num

/-- The endowments of Example 4 lie in `L∞₊`. -/
theorem ls_ex4y_mem (i : Fin 2) : ls_ex4y i ∈ po_Lplus Bool := by
  refine ⟨fun h => ?_, 1, ?_⟩
  · fin_cases i <;> simp only [ls_ex4y] <;> split_ifs <;> norm_num
  · rintro _ ⟨h, rfl⟩
    fin_cases i <;> simp only [ls_ex4y] <;> split_ifs <;> norm_num

/-- LS, §8.6.5, p. 262: at the prices `q⁰_t(sᵗ) = βᵗ π_t(sᵗ)` the value of each consumer's
endowment is `Σ_t βᵗ · .5 = .5/(1 − β)`. -/
theorem ls_ex4_endowment_value (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob)
    (i : Fin 2) : po_cost (po_w E) (ls_ex4y i) = 1 / 2 * (1 - E.β)⁻¹ := by
  have hs := eq_13_5 (ls_w_L1 E) (po_Lplus_subset_Linfty (ls_ex4y_mem i))
  unfold po_cost
  rw [ls_tsum_dates hs]
  have : ∀ t, ∑ f : Fin t → Bool, po_w E (List.ofFn f) * ls_ex4y i (List.ofFn f) =
      E.β ^ t * (1 / 2) := by
    intro t
    simp only [po_w, List.length_ofFn, hP, mul_assoc, ← Finset.mul_sum, ls_ex4_mean]
  simp only [this]
  rw [tsum_mul_right, tsum_geometric_of_lt_one E.β_pos.le E.β_lt_one, mul_comm]

/-- LS, §8.6.5, p. 262: the constant allocation `cⁱ_t(sᵗ) = .5` with the prices
`q⁰_t(sᵗ) = βᵗ π_t(sᵗ)` is a competitive equilibrium of Example 4 (any felicity functions
satisfying the assumptions of §8.2). -/
theorem ls_ex4_equilibrium (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob)
    (hu : ∀ i, ls_Assumption (E.u i)) :
    po_ADEquilibrium E ls_ex4y (po_w E) (fun _ _ => 1 / 2) := by
  have hc : po_Feasible ls_ex4y (fun _ _ => (1 : ℝ) / 2) := by
    refine ⟨fun _ => ⟨fun _ => by norm_num, 1, by rintro _ ⟨_, rfl⟩; norm_num⟩, fun h => ?_⟩
    simp [ls_ex4y]
  refine ls_negishi_fixed_point E hu hc (fun _ _ => by norm_num) (ls_w_L1 E)
    (μ := fun i => deriv (E.u i) (1 / 2)) (fun i => ls_deriv_pos (hu i) (by norm_num))
    (fun i h => by simp only [po_w]; ring) (fun i => ?_)
  rw [ls_ex4_endowment_value E hP i]
  unfold po_cost
  rw [tsum_mul_right, ls_tsum_w, mul_comm]

/-- LS, §8.6.5, p. 262: the printed equilibrium prices, `q⁰₁(1, 1) = β`, `q⁰₂(·, 1, 1) = .5β²`
and `q⁰_t = .5βᵗ` on the two surviving histories for `t > 2`. -/
theorem ls_ex4_prices (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) (b : Bool) (k : ℕ) :
    po_w E [true] = E.β ∧ po_w E (ls_ex4Node b k) = 1 / 2 * E.β ^ (k + 2) := by
  refine ⟨?_, ?_⟩
  · simp only [po_w, hP, List.length_singleton, pow_one]
    change E.β * ls_markovPr ls_ex4P true [true] = E.β
    simp [ls_markovPr, ls_ex4P]
  · simp only [po_w, hP, ls_ex4_pr_path]
    simp [ls_ex4Node]
    ring

/-- A concrete economy for Example 4: `β = 1/2` and `uⁱ(c) = √c`. -/
noncomputable def ls_ex4Economy : POEconomy (Fin 2) Bool where
  β := 1 / 2
  β_pos := by norm_num
  β_lt_one := by norm_num
  P := ls_ex4Prob
  u _ := fun c => √c
  u_mono _ := ls_assumption_sqrt.1

/-- The concrete economy satisfies the hypotheses, so Example 4 has an equilibrium. -/
theorem ls_ex4Economy_equilibrium :
    po_ADEquilibrium ls_ex4Economy ls_ex4y (po_w ls_ex4Economy) (fun _ _ => 1 / 2) :=
  ls_ex4_equilibrium ls_ex4Economy rfl fun _ => ls_assumption_sqrt

/-- The one-step price ratio at a node of positive probability: `q⁰(s, h)/q⁰(h) = β P(t+1, s_t, s)`.
-/
theorem ls_ex4_ratio (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) (h : List Bool)
    (hh : 0 < E.P.pr h) (s : Bool) :
    ls_Qtilde (po_w E) h s = E.β * ls_ex4P (h.length + 1) (h.headD true) s := by
  unfold ls_Qtilde
  have hw := (ls_w_pos E hh).ne'
  rw [hP] at hh
  have hh' : 0 < ls_markovPr ls_ex4P true h := hh
  simp only [po_w, hP, List.length_cons, pow_succ]
  change E.β ^ h.length * E.β * ls_markovPr ls_ex4P true (s :: h) /
      (E.β ^ h.length * ls_markovPr ls_ex4P true h) = _
  rw [ls_markovPr]
  have hb := (pow_pos E.β_pos h.length).ne'
  field_simp

/-- LS, §8.9.4, p. 279, corrected: the Arrow prices of Example 4, `Q₀(s₁ = 1|s₀ = 1) = β`,
`Q₀(s₁ = 0|s₀ = 1) = 0`, `Q₁(s₂ = 1|s₁ = 1) = Q₁(s₂ = 0|s₁ = 1) = .5β` (printed with
`s₁ = 0`), and `Q_t(s_{t+1} = s|s_t = s) = β`, `Q_t(s_{t+1} ≠ s|s_t = s) = 0` for `t ≥ 2`. -/
theorem ls_ex4_arrow_prices (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) (b : Bool)
    (k : ℕ) :
    ls_Qtilde (po_w E) [] true = E.β ∧ ls_Qtilde (po_w E) [] false = 0 ∧
      ls_Qtilde (po_w E) [true] true = 1 / 2 * E.β ∧
      ls_Qtilde (po_w E) [true] false = 1 / 2 * E.β ∧
      ls_Qtilde (po_w E) (ls_ex4Node b k) b = E.β ∧
      ls_Qtilde (po_w E) (ls_ex4Node b k) (!b) = 0 := by
  have h0 : 0 < E.P.pr [] := by rw [E.P.root]; exact one_pos
  have h1 : 0 < E.P.pr [true] := by
    rw [hP]; change 0 < ls_markovPr ls_ex4P true [true]; simp [ls_markovPr, ls_ex4P]
  have h2 : 0 < E.P.pr (ls_ex4Node b k) := by rw [hP, ls_ex4_pr_path]; norm_num
  have hlen : (ls_ex4Node b k).length + 1 ≠ 2 := by simp [ls_ex4Node]
  have hhead : (ls_ex4Node b k).headD true = b := by simp [ls_ex4Node, List.replicate_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ls_ex4_ratio E hP [] h0]; simp [ls_ex4P]
  · rw [ls_ex4_ratio E hP [] h0]; simp [ls_ex4P]
  · rw [ls_ex4_ratio E hP [true] h1]; simp [ls_ex4P]; ring
  · rw [ls_ex4_ratio E hP [true] h1]; simp [ls_ex4P]; ring
  · rw [ls_ex4_ratio E hP _ h2, hhead]; simp [ls_ex4P, hlen]
  · rw [ls_ex4_ratio E hP _ h2, hhead]; simp [ls_ex4P, hlen]

/-- LS, §8.9.4, p. 279: at a node `h` of positive probability at a date `t ≥ 2`, consumer 1's
financial wealth is `Υ¹_t = Σ_{τ≥t} β^{τ−t}(.5 − s_t) = (.5 − s_t)/(1 − β)` and consumer 2's is
`Υ²_t = (s_t − .5)/(1 − β)`: `−.5/(1 − β)` and `.5/(1 − β)` in state 1, the reverse in state 0. -/
theorem ls_ex4_wealth (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) (h : List Bool)
    (hh : 0 < E.P.pr h) (h2 : 2 ≤ h.length) :
    ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 0) h =
        (1 / 2 - if h.headD true then 1 else 0) / (1 - E.β) ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 1) h =
        ((if h.headD true then 1 else 0) - 1 / 2) / (1 - E.β) := by
  have hw := ls_w_pos E hh
  have hb1 : (1 - E.β) ≠ 0 := by linarith [E.β_lt_one]
  have key : ∀ i : Fin 2, ∀ F : Bool → ℝ, (∀ g : List Bool, 2 ≤ g.length →
      (1 / 2 - ls_ex4y i g) = F (g.headD true)) →
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y i) h = F (h.headD true) / (1 - E.β) := by
    intro i F hF
    unfold ls_Upsilon
    rw [ls_tail_dates (ls_summable_qsub (ls_w_L1 E)
      ⟨fun _ => by norm_num, 1, by rintro _ ⟨_, rfl⟩; norm_num⟩ (ls_ex4y_mem i)) h]
    have hterm : ∀ j, ∑ f : Fin j → Bool, po_w E (List.ofFn f ++ h) *
        (1 / 2 - ls_ex4y i (List.ofFn f ++ h)) =
        E.β ^ j * (po_w E h * F (h.headD true)) := by
      intro j
      have hl : ∀ f : Fin j → Bool, 2 ≤ (List.ofFn f ++ h).length := fun f => by
        simp only [List.length_append, List.length_ofFn]; omega
      simp only [fun f => hF _ (hl f), po_w, List.length_append, List.length_ofFn, pow_add,
        hP]
      have := ls_ex4_subtree F h h2 j
      calc ∑ f : Fin j → Bool, E.β ^ j * E.β ^ h.length * ls_ex4Prob.pr (List.ofFn f ++ h) *
            F ((List.ofFn f ++ h).headD true)
          = E.β ^ j * E.β ^ h.length * ∑ f : Fin j → Bool,
              ls_ex4Prob.pr (List.ofFn f ++ h) * F ((List.ofFn f ++ h).headD true) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
        _ = _ := by rw [this]; ring
    simp only [hterm]
    rw [tsum_mul_right, tsum_geometric_of_lt_one E.β_pos.le E.β_lt_one]
    field_simp
  refine ⟨key 0 (fun b => 1 / 2 - if b then 1 else 0) fun g hg => ?_,
    key 1 (fun b => (if b then 1 else 0) - 1 / 2) fun g hg => ?_⟩
  · have : ¬ g.length ≤ 1 := by omega
    simp [ls_ex4y, this]
  · have : ¬ g.length ≤ 1 := by omega
    simp [ls_ex4y, this]
    ring

/-- LS, §8.9.4, p. 279 ("`Υⁱ_t(sᵗ) = 0` for `i = 1, 2` and `t = 0, 1`"): financial wealth is zero
at the root and after `s₁ = 1`. -/
theorem ls_ex4_wealth_early (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob)
    (hu : ∀ i, ls_Assumption (E.u i)) (i : Fin 2) :
    ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y i) [] = 0 ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y i) [true] = 0 := by
  have hE := ls_ex4_equilibrium E hP hu
  have hq0 : po_w E [] = 1 := po_w_root E
  have hpos : ∀ (k : Fin 2) (h : List Bool), (0 : ℝ) < (fun _ _ => 1 / 2) k h :=
    fun _ _ => by norm_num
  have h0 : 0 < E.P.pr [] := by rw [E.P.root]; exact one_pos
  have hroot := ls_Upsilon_root E ls_ex4y_mem hE hq0 i
  refine ⟨hroot, ?_⟩
  have e := eq_8_8_10 E ls_ex4y_mem hE hq0 hu hpos i h0
  have ar := ls_ex4_arrow_prices E hP true 0
  rw [Fintype.sum_bool, ar.1, ar.2.1, hroot] at e
  have hy0 : ls_ex4y i [] = 1 / 2 := by fin_cases i <;> norm_num [ls_ex4y]
  simp only [hy0, sub_self, mul_zero, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_right E.β_pos.ne'

/-- LS, §8.9.4, p. 279, corrected: the Arrow-security holdings chosen in period 1 are
`a¹₂(s₂ = 1) = −.5/(1 − β)`, `a¹₂(s₂ = 0) = .5/(1 − β)`, `a²₂(s₂ = 1) = .5/(1 − β)` and
`a²₂(s₂ = 0) = −.5/(1 − β)` (the last printed as `a¹₂(s₂ = 0)`); from period 2 on the same
holdings are rolled over (`ls_ex4_wealth` at every later date). -/
theorem ls_ex4_portfolios (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) :
    ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 0) [true, true] = -(1 / 2) / (1 - E.β) ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 0) [false, true] = 1 / 2 / (1 - E.β) ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 1) [true, true] = 1 / 2 / (1 - E.β) ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 1) [false, true] = -(1 / 2) / (1 - E.β) := by
  have hp : ∀ b : Bool, 0 < E.P.pr [b, true] := fun b => by
    have := ls_ex4_pr_path b 0
    have hn : ls_ex4Node b 0 = [b, true] := rfl
    rw [hP, ← hn, this]
    norm_num
  have h1 := ls_ex4_wealth E hP [true, true] (hp true) (by simp)
  have h0 := ls_ex4_wealth E hP [false, true] (hp false) (by simp)
  simp only [List.headD_cons, ↓reduceIte, Bool.false_eq_true] at h1 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1]; ring
  · rw [h0.1]; ring
  · rw [h1.2]; ring
  · rw [h0.2]; ring

/-- LS, §8.9.4, p. 279: the concrete Example 4 economy has a competitive equilibrium with
sequential trading of Arrow securities, synthesized from its Arrow–Debreu equilibrium (so the
definition `ls_SequentialEquilibrium` is not vacuous). -/
theorem ls_ex4_sequential :
    ls_SequentialEquilibrium ls_ex4Economy ls_ex4y (ls_Qtilde (po_w ls_ex4Economy))
      (fun i => ls_debtLimit (po_w ls_ex4Economy) (ls_ex4y i)) (fun _ => 0) (fun _ _ => 1 / 2)
      (fun i => ls_Upsilon (po_w ls_ex4Economy) (fun _ => 1 / 2) (ls_ex4y i)) :=
  ls_equivalence ls_ex4Economy ls_ex4y_mem ls_ex4Economy_equilibrium (po_w_root _)
    (fun _ => ls_assumption_sqrt) (fun _ _ => by norm_num)

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The j-step pricing kernel and the term structure of yields

Ljungqvist and Sargent (LS), §8.10, pp. 280–282, and §8.11, pp. 283–284.

The one-step kernel of a Markov economy is a matrix `Q : Matrix S S ℝ`, `Q s s' = Q(s'|s)`.

* (8.10.3)/(8.10.6b): the `j`-step kernels are the matrix powers, `Q_j = Q^j`, and satisfy
  `Q_j(s''|s) = Σ_{s'} Q₁(s'|s) Q_{j−1}(s''|s')` (`eq_8_10_3`); with `Q = β u'(c̄(s'))/u'(c̄(s))
  π(s'|s)` (8.9.12), `Q^j(s''|s) = β^j u'(c̄(s''))/u'(c̄(s)) π^j(s''|s)` (`eq_8_10_2`).
* (8.10.4)–(8.10.5): with finitely many horizons, substituting the wealth (8.10.4b) into the
  budget (8.10.4a) is the identity (8.10.5) (`eq_8_10_5`); unbounded profits unless the braces
  vanish, i.e. the arbitrage-free formulas (8.10.6a,b) (`eq_8_10_6`).
* §8.11: risk-free prices `p_τ(s) = Σ_{s'} Q^τ(s'|s)` (`ls_riskfreePrice`), the recursion
  `p_τ = Q p_{τ−1}` (`ls_riskfreePrice_succ`), yields (8.11.1) (`eq_8_11_1`); footnote 15, the
  gross return (`ls_fn15_gross`, `ls_fn15_printed`).
* §8.11.1: unbundling bond prices `V = D P`: `P = D⁻¹ V` (`ls_unbundle_square`), the least-squares
  formula (8.11.2) recovers `P` (`eq_8_11_2`), and (8.11.3) gives prices consistent with `V` of
  least norm (`eq_8_11_3`, `eq_8_11_3_min_norm`).

Corrections. Footnote 15 calls `(p_{τ−1}(s_{t+1}) − p_τ(s_t))/p_τ(s_t)` the gross return; it is
the net return, the gross return is `p_{τ−1}(s_{t+1})/p_τ(s_t)`. In §8.11 the yield is of a sure
claim to time `t + τ` consumption (printed `t + j`), and the stacked equation `V_t = D_t P_t` has
the last column `d_{i,t+T}` and the last price `p_T(s_t)` (printed `d_{i,t+τ}`, `p_I`).
-/

namespace LS.CompleteMarkets

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (8.10.3) and (8.10.6b), pp. 281–282: the `j`-step kernels are the powers of the one-step
kernel, `Q_{j+1}(s''|s) = Σ_{s'} Q₁(s'|s) Q_j(s''|s')`. -/
theorem eq_8_10_3 (Q : Matrix S S ℝ) (j : ℕ) (s s'' : S) :
    (Q ^ (j + 1)) s s'' = ∑ s', Q s s' * (Q ^ j) s' s'' := by
  rw [pow_succ', Matrix.mul_apply]

/-- LS, (8.10.2), p. 280: with the one-step kernel `Q(s'|s) = β d(s')/d(s) π(s'|s)` of (8.9.12)
(`d = u'(c̄)`), the `j`-step kernel is `Q_j(s''|s) = β^j d(s'')/d(s) π^j(s''|s)`. -/
theorem eq_8_10_2 {β : ℝ} {d : S → ℝ} (hd : ∀ s, d s ≠ 0) (π0 : Matrix S S ℝ) (j : ℕ)
    (s s'' : S) :
    ((Matrix.of fun s s' => β * d s' / d s * π0 s s') ^ j) s s'' =
      β ^ j * d s'' / d s * (π0 ^ j) s s'' := by
  induction j generalizing s with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, one_mul]
    split_ifs with h
    · subst h; rw [div_self (hd s), one_mul]
    · simp
  | succ j ih =>
    rw [eq_8_10_3, eq_8_10_3 π0]
    simp only [ih, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have := hd s
    have := hd s'
    field_simp
    ring

omit [DecidableEq S] in
/-- LS, (8.10.4)–(8.10.5), pp. 281–282, with claims of horizons `j ≤ J`: substituting the wealth
(8.10.4b) `a(s') = z₁(s') + [p(s') + d(s')] N + Σ_{j≥2} Σ_{s''} Q_{j−1}(s''|s') z_j(s'')` into the
budget (8.10.4a) gives (8.10.5): the cost of the portfolio is
`(p − Σ Q₁ (p' + d')) N + Σ_{j≥2} Σ_{s''} (Q_j − Σ_{s'} Q_{j−1} Q₁) z_j + Σ_{s'} Q₁ a(s')`. -/
theorem eq_8_10_5 (J : ℕ) (Qk : ℕ → S → ℝ) (Qstep : ℕ → S → S → ℝ) (Q1 p' d' z1 : S → ℝ)
    (z : ℕ → S → ℝ) (p N : ℝ) (a : S → ℝ)
    (ha : ∀ s', a s' = z1 s' + (p' s' + d' s') * N +
      ∑ j ∈ Finset.range J, ∑ s'', Qstep j s' s'' * z j s'') :
    ∑ s', Q1 s' * z1 s' + ∑ j ∈ Finset.range J, ∑ s'', Qk j s'' * z j s'' + p * N =
      (p - ∑ s', Q1 s' * (p' s' + d' s')) * N +
        ∑ j ∈ Finset.range J, ∑ s'', (Qk j s'' - ∑ s', Qstep j s' s'' * Q1 s') * z j s'' +
        ∑ s', Q1 s' * a s' := by
  simp only [ha, mul_add, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range J)]
  have : ∀ j ∈ Finset.range J, ∑ s', ∑ s'', Q1 s' * (Qstep j s' s'' * z j s'') =
      ∑ s'', ∑ s', Qstep j s' s'' * Q1 s' * z j s'' := by
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl this]
  have e : ∀ s', Q1 s' * ((p' s' + d' s') * N) = Q1 s' * (p' s' + d' s') * N := fun _ => by ring
  simp only [e]
  have e2 : ∑ x, Q1 x * (p' x + d' x) * N = (∑ x, Q1 x * p' x + ∑ x, Q1 x * d' x) * N := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e2]
  ring

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.10.6), p. 282 ("If the two terms in braces are not zero, the consumer can attain
unbounded consumption … Therefore, so long as the utility function has no satiation point, in any
equilibrium, the terms in the braces must be zero"): if the consumption `w − k N` attainable by
holding `N` units of a redundant asset is bounded above over all positions `N`, the price
discrepancy `k` is zero. Applied to the stock it gives (8.10.6a),
`p(s) = Σ Q₁(s'|s)[p(s') + d(s')]`; applied to each `j`-step claim, (8.10.6b). -/
theorem eq_8_10_6 {w k : ℝ} (hb : BddAbove (Set.range fun N : ℝ => w - k * N)) : k = 0 := by
  obtain ⟨B, hB⟩ := hb
  by_contra hk
  have h := hB ⟨(w - B - 1) / k, rfl⟩
  simp only at h
  rw [mul_div_cancel₀ _ hk] at h
  linarith

/-- LS, §8.11, p. 283: the price at state `s` of a risk-free claim to one unit of consumption
`τ` periods ahead, `p_τ(s) = Σ_{s'} Q_τ(s'|s)`. -/
noncomputable def ls_riskfreePrice (Q : Matrix S S ℝ) (τ : ℕ) (s : S) : ℝ :=
  ∑ s', (Q ^ τ) s s'

/-- LS, §8.11 and (8.10.3): `p_{τ+1}(s) = Σ_{s'} Q(s'|s) p_τ(s')`, `p₀ = 1`. -/
theorem ls_riskfreePrice_succ (Q : Matrix S S ℝ) (τ : ℕ) (s : S) :
    ls_riskfreePrice Q (τ + 1) s = ∑ s', Q s s' * ls_riskfreePrice Q τ s' ∧
      ls_riskfreePrice Q 0 s = 1 := by
  refine ⟨?_, ?_⟩
  · unfold ls_riskfreePrice
    simp only [eq_8_10_3, Finset.mul_sum]
    exact Finset.sum_comm
  · simp [ls_riskfreePrice, Matrix.one_apply]

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.11.1), p. 283: the yield `ρ_τ = −log p_τ / τ` is the scalar with
`p_τ = exp(−τ ρ_τ)`, for `p_τ > 0` and `τ ≥ 1`. -/
theorem eq_8_11_1 {p : ℝ} (hp : 0 < p) {τ : ℕ} (hτ : τ ≠ 0) (ρ : ℝ) :
    p = Real.exp (-(τ : ℝ) * ρ) ↔ ρ = -Real.log p / τ := by
  have hτ' : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  constructor
  · intro h
    rw [h, Real.log_exp]
    field_simp
  · intro h
    rw [h]
    have : -(τ : ℝ) * (-Real.log p / τ) = Real.log p := by field_simp
    rw [this, Real.exp_log hp]

/-- LS, footnote 15, p. 283, corrected: the gross one-period return on the risk-free claim to
time-`t + τ` consumption is `R = p_{τ−1}(s_{t+1})/p_τ(s_t)`, and it satisfies (8.7.8),
`Σ_{s'} Q(s'|s) R(s') = 1`. -/
theorem ls_fn15_gross (Q : Matrix S S ℝ) (τ : ℕ) (s : S) (hp : ls_riskfreePrice Q (τ + 1) s ≠ 0) :
    ∑ s', Q s s' * (ls_riskfreePrice Q τ s' / ls_riskfreePrice Q (τ + 1) s) = 1 := by
  have h := (ls_riskfreePrice_succ Q τ s).1
  have e : ∑ s', Q s s' * (ls_riskfreePrice Q τ s' / ls_riskfreePrice Q (τ + 1) s) =
      (∑ s', Q s s' * ls_riskfreePrice Q τ s') / ls_riskfreePrice Q (τ + 1) s := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ← h, div_self hp]

/-- LS, footnote 15, p. 283: the printed return `(p_{τ−1}(s_{t+1}) − p_τ(s_t))/p_τ(s_t)` is the net
return: it is the gross return minus one, and `Σ_{s'} Q(s'|s) R(s') = 1 − p₁(s) ≠ 1` whenever
`p₁(s) ≠ 0`, so it does not satisfy (8.7.8). -/
theorem ls_fn15_printed (Q : Matrix S S ℝ) (τ : ℕ) (s : S)
    (hp : ls_riskfreePrice Q (τ + 1) s ≠ 0) :
    (∀ s', (ls_riskfreePrice Q τ s' - ls_riskfreePrice Q (τ + 1) s) /
        ls_riskfreePrice Q (τ + 1) s =
        ls_riskfreePrice Q τ s' / ls_riskfreePrice Q (τ + 1) s - 1) ∧
      ∑ s', Q s s' * ((ls_riskfreePrice Q τ s' - ls_riskfreePrice Q (τ + 1) s) /
        ls_riskfreePrice Q (τ + 1) s) = 1 - ls_riskfreePrice Q 1 s := by
  have hfix : ∀ s', (ls_riskfreePrice Q τ s' - ls_riskfreePrice Q (τ + 1) s) /
      ls_riskfreePrice Q (τ + 1) s =
      ls_riskfreePrice Q τ s' / ls_riskfreePrice Q (τ + 1) s - 1 := fun s' => by
    field_simp
  refine ⟨hfix, ?_⟩
  simp only [hfix, mul_sub, mul_one, Finset.sum_sub_distrib, ls_fn15_gross Q τ s hp]
  congr 1
  have := (ls_riskfreePrice_succ Q 0 s)
  rw [this.1]
  simp [(ls_riskfreePrice_succ Q 0 _).2]

omit [Fintype S] [DecidableEq S] in
/-- LS, §8.11.1, p. 284: with `I = T` bonds and `D_t` of full rank, `V_t = D_t P_t` gives
`P_t = D_t⁻¹ V_t`. -/
theorem ls_unbundle_square {T : Type*} [Fintype T] [DecidableEq T] {D : Matrix T T ℝ}
    (hD : IsUnit D.det) {P V : T → ℝ} (hV : V = D.mulVec P) : P = D⁻¹.mulVec V := by
  rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec]

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.11.2), p. 284: with more bonds than horizons and `D_t' D_t` invertible, the
least-squares formula `P̂_t = (D_t' D_t)⁻¹ D_t' V_t` recovers the prices when `V_t = D_t P_t`. -/
theorem eq_8_11_2 {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T] {D : Matrix I T ℝ}
    (hD : IsUnit (D.transpose * D).det) {P : T → ℝ} {V : I → ℝ} (hV : V = D.mulVec P) :
    (D.transpose * D)⁻¹.mulVec (D.transpose.mulVec V) = P := by
  rw [hV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec]

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.11.3), p. 284: with fewer bonds than horizons and `D_t D_t'` invertible, the formula
`P̂_t = D_t' (D_t D_t')⁻¹ V_t` gives prices consistent with the observed bond prices,
`D_t P̂_t = V_t`. -/
theorem eq_8_11_3 {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] {D : Matrix I T ℝ}
    (hD : IsUnit (D * D.transpose).det) (V : I → ℝ) :
    D.mulVec (D.transpose.mulVec ((D * D.transpose)⁻¹.mulVec V)) = V := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD,
    Matrix.one_mulVec]

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.11.3), p. 284: among all price vectors consistent with the observed bond prices,
`D_t P = V_t`, the formula (8.11.3) has the least Euclidean norm. -/
theorem eq_8_11_3_min_norm {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]
    {D : Matrix I T ℝ} (hD : IsUnit (D * D.transpose).det) {P : T → ℝ} {V : I → ℝ}
    (hV : D.mulVec P = V) :
    D.transpose.mulVec ((D * D.transpose)⁻¹.mulVec V) ⬝ᵥ
        D.transpose.mulVec ((D * D.transpose)⁻¹.mulVec V) ≤ P ⬝ᵥ P := by
  set w := (D * D.transpose)⁻¹.mulVec V
  set Ph := D.transpose.mulVec w
  have hPh : D.mulVec Ph = V := eq_8_11_3 hD V
  have horth : Ph ⬝ᵥ (P - Ph) = 0 := by
    have : D.mulVec (P - Ph) = 0 := by rw [Matrix.mulVec_sub, hV, hPh, sub_self]
    simp only [Ph]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, this,
      zero_dotProduct]
  have hexp : P ⬝ᵥ P = Ph ⬝ᵥ Ph + (P - Ph) ⬝ᵥ (P - Ph) := by
    have e : P = Ph + (P - Ph) := by abel
    conv_lhs => rw [e]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm (P - Ph) Ph,
      horth]
    ring
  rw [hexp]
  have : 0 ≤ (P - Ph) ⬝ᵥ (P - Ph) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recursive version of the Pareto problem

Ljungqvist and Sargent (LS), §8.12, pp. 285–287.

Two consumers share the constant aggregate endowment `1` (the setting of Example 2), so an
allocation is a plan `x = c¹ ∈ L∞₊` with `x ≤ 1` and `c² = 1 − x`.

* The constant allocation `c` delivers `v = u₁(c)/(1 − β)` and `P(v) = u₂(1 − c)/(1 − β)`, which
  satisfy the recursions of p. 285–286 with `w_s = v` (`ls_rp_recursion`).
* The Pareto frontier (beyond the text, which asserts the properties of `P` it uses): by Jensen's
  inequality along the tree (`ls_rp_jensen`), every allocation that promises consumer 1 at least
  `u₁(c*)/(1 − β)` gives consumer 2 at most `u₂(1 − c*)/(1 − β)` (`ls_rp_frontier`), which the
  constant allocation attains (`ls_U_const`). So `P(v) = u₂(1 − u₁⁻¹((1 − β)v))/(1 − β)`
  (`ls_rp_P`, `ls_rp_P_eq`) on `V = [u₁(ε)/(1 − β), u₁(1)/(1 − β)]`, and `P` is strictly concave
  on `V` (`ls_rp_P_strictConcave`), as the text asserts ("P(v) happens to be strictly concave").
* The first-order conditions (8.12.3) and the envelope condition: `P'(w_s) = P'(v)` forces
  `w_s = v` (`ls_rp_ws_eq_v`), and (8.12.4) forces `c_s` to be independent of `s`
  (`eq_8_12_4`, `ls_rp_ratio_injective`).

Correction: in the first display of p. 285 the probability is `Π_s`, printed `Πᵢ`.
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {S : Type*}

/-- LS, pp. 285–286: at the constant allocation `c` the promised values `v = u₁(c)/(1 − β)` and
`P(v) = u₂(1 − c)/(1 − β)` satisfy `v = Σ_s [u₁(c) + β v] Π_s` and
`P(v) = Σ_s [u₂(1 − c) + β P(v)] Π_s` (continuation values `w_s = v`). -/
theorem ls_rp_recursion [Fintype S] {pS : S → ℝ} (hpS : ∑ s, pS s = 1) {β a b : ℝ}
    (hβ : β < 1) :
    a / (1 - β) = ∑ s, (a + β * (a / (1 - β))) * pS s ∧
      b / (1 - β) = ∑ s, (b + β * (b / (1 - β))) * pS s := by
  have h1 : (1 - β) ≠ 0 := by linarith
  simp only [← Finset.mul_sum, hpS, mul_one]
  constructor <;> field_simp <;> ring

/-- The discounted utility of a constant plan: `Uᵢ(c) = uᵢ(c)/(1 − β)`. -/
theorem ls_U_const [Fintype S] {ι : Type*} (E : POEconomy ι S) (i : ι) (c : ℝ) :
    po_U E i (fun _ => c) = E.u i c * (1 - E.β)⁻¹ := by
  unfold po_U
  rw [tsum_mul_right, ls_tsum_w, mul_comm]

/-- Jensen's inequality along the tree: with the mean `m = (1 − β) Σ βᵗ π_t x_t > 0`,
`Uᵢ(x) ≤ uᵢ(m)/(1 − β)` for concave `uᵢ` differentiable at `m`. -/
theorem ls_rp_jensen [Fintype S] {ι : Type*} (E : POEconomy ι S) (i : ι)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (E.u i)) {x : List S → ℝ} (hx : x ∈ po_Lplus S) {m : ℝ}
    (hm : 0 < m) (hmdef : m = (1 - E.β) * ∑' h, po_w E h * x h)
    (hd : DifferentiableAt ℝ (E.u i) m) : po_U E i x ≤ E.u i m * (1 - E.β)⁻¹ := by
  have hb1 : (1 - E.β) ≠ 0 := by linarith [E.β_lt_one]
  have hsw := po_summable_w E
  have hsx : Summable fun h => po_w E h * x h :=
    eq_13_5 (ls_w_L1 E) (po_Lplus_subset_Linfty hx)
  have hrhs : Summable fun h => po_w E h * (E.u i m + deriv (E.u i) m * (x h - m)) := by
    have := (hsw.mul_right (E.u i m - deriv (E.u i) m * m)).add
      (hsx.mul_left (deriv (E.u i) m))
    refine this.congr fun h => ?_
    ring
  have hle : po_U E i x ≤ ∑' h, po_w E h * (E.u i m + deriv (E.u i) m * (x h - m)) :=
    (eq_13_1 E i hx).tsum_le_tsum (fun h => mul_le_mul_of_nonneg_left
      (po_tangent hconc hm (hx.1 h) hd) (po_w_nonneg E h)) hrhs
  have hval : ∑' h, po_w E h * (E.u i m + deriv (E.u i) m * (x h - m)) =
      E.u i m * (1 - E.β)⁻¹ := by
    have e : (fun h => po_w E h * (E.u i m + deriv (E.u i) m * (x h - m))) =
        fun h => po_w E h * (E.u i m - deriv (E.u i) m * m) +
          deriv (E.u i) m * (po_w E h * x h) := by
      funext h
      ring
    rw [e, (hsw.mul_right _).tsum_add (hsx.mul_left _), tsum_mul_right, tsum_mul_left,
      ls_tsum_w]
    have hx' : ∑' h, po_w E h * x h = m * (1 - E.β)⁻¹ := by
      rw [hmdef]
      field_simp
    rw [hx']
    ring
  linarith

/-- If a nonnegative plan has mean zero, `Σ βᵗ π_t x_t = 0`, then `Uᵢ(x) = uᵢ(0)/(1 − β)`. -/
theorem ls_rp_mean_zero [Fintype S] {ι : Type*} (E : POEconomy ι S) (i : ι) {x : List S → ℝ}
    (hx : x ∈ po_Lplus S) (h0 : ∑' h, po_w E h * x h = 0) :
    po_U E i x = E.u i 0 * (1 - E.β)⁻¹ := by
  have hsx : Summable fun h => po_w E h * x h :=
    eq_13_5 (ls_w_L1 E) (po_Lplus_subset_Linfty hx)
  have hnn : ∀ h, 0 ≤ po_w E h * x h := fun h => mul_nonneg (po_w_nonneg E h) (hx.1 h)
  have hz := (hasSum_zero_iff_of_nonneg hnn).mp (h0 ▸ hsx.hasSum)
  rw [← ls_U_const E i 0]
  unfold po_U
  refine tsum_congr fun h => ?_
  have := congrFun hz h
  rcases mul_eq_zero.mp this with hw | hxh
  · rw [hw, zero_mul, zero_mul]
  · rw [hxh]

/-- The Pareto frontier of §8.12 (beyond the text): if an allocation `(x, 1 − x)` promises
consumer 1 at least `u₁(c*)/(1 − β)`, `0 < c* ≤ 1`, then consumer 2 gets at most
`u₂(1 − c*)/(1 − β)`; the constant allocation `c*` attains both (`ls_U_const`). -/
theorem ls_rp_frontier [Fintype S] (E : POEconomy (Fin 2) S) (hu : ∀ i, ls_Assumption (E.u i))
    {cs : ℝ} (hc0 : 0 < cs) (hc1 : cs ≤ 1) {x : List S → ℝ} (hx : x ∈ po_Lplus S)
    (hx1 : ∀ h, x h ≤ 1) (hU : E.u 0 cs * (1 - E.β)⁻¹ ≤ po_U E 0 x) :
    po_U E 1 (fun h => 1 - x h) ≤ E.u 1 (1 - cs) * (1 - E.β)⁻¹ := by
  have hb : 0 < 1 - E.β := by linarith [E.β_lt_one]
  have hbinv : 0 < (1 - E.β)⁻¹ := inv_pos.mpr hb
  have hx' : (fun h => 1 - x h) ∈ po_Lplus S :=
    ⟨fun h => by linarith [hx1 h], 1, by rintro _ ⟨h, rfl⟩; linarith [hx.1 h]⟩
  have hsw := po_summable_w E
  have hsx : Summable fun h => po_w E h * x h :=
    eq_13_5 (ls_w_L1 E) (po_Lplus_subset_Linfty hx)
  set m := (1 - E.β) * ∑' h, po_w E h * x h with hm
  have hm0 : 0 ≤ m := mul_nonneg hb.le (tsum_nonneg fun h => mul_nonneg (po_w_nonneg E h)
    (hx.1 h))
  have hcompl : ∑' h, po_w E h * (1 - x h) = (1 - m) * (1 - E.β)⁻¹ := by
    have e : (fun h => po_w E h * (1 - x h)) = fun h => po_w E h - po_w E h * x h := by
      funext h; ring
    rw [e, hsw.tsum_sub hsx, ls_tsum_w, hm]
    field_simp
  have hm1 : m ≤ 1 := by
    have : 0 ≤ ∑' h, po_w E h * (1 - x h) :=
      tsum_nonneg fun h => mul_nonneg (po_w_nonneg E h) (by linarith [hx1 h])
    rw [hcompl] at this
    nlinarith
  have hmono : ∀ i a b, 0 ≤ a → a ≤ b → E.u i a ≤ E.u i b := fun i a b ha hab =>
    (hu i).1.monotoneOn (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab
  rcases hm0.lt_or_eq with hmpos | hmz
  · have hj := ls_rp_jensen E 0 (hu 0).2.2.1.concaveOn hx hmpos hm
      (ls_differentiableAt (hu 0) hmpos)
    have hcm : cs ≤ m := by
      by_contra hlt
      push Not at hlt
      have := (hu 0).1 (Set.mem_Ici.mpr hmpos.le) (Set.mem_Ici.mpr hc0.le) hlt
      have := mul_lt_mul_of_pos_right this hbinv
      linarith
    rcases hm1.lt_or_eq with hm1' | hm1'
    · have hj2 := ls_rp_jensen E 1 (hu 1).2.2.1.concaveOn hx' (m := 1 - m) (by linarith)
        (by rw [hcompl]; field_simp) (ls_differentiableAt (hu 1) (by linarith))
      have := hmono 1 (1 - m) (1 - cs) (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_right this hbinv.le
      linarith
    · have hz : ∑' h, po_w E h * (1 - x h) = 0 := by rw [hcompl, hm1', sub_self, zero_mul]
      rw [ls_rp_mean_zero E 1 hx' hz]
      exact mul_le_mul_of_nonneg_right (hmono 1 0 (1 - cs) le_rfl (by linarith)) hbinv.le
  · have hz : ∑' h, po_w E h * x h = 0 := by
      have : (1 - E.β) * ∑' h, po_w E h * x h = 0 := by rw [← hm, ← hmz]
      exact (mul_eq_zero.mp this).resolve_left hb.ne'
    rw [ls_rp_mean_zero E 0 hx hz] at hU
    have := (hu 0).1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc0.le) hc0
    have := mul_lt_mul_of_pos_right this hbinv
    linarith

/-- LS, §8.12: the Pareto frontier `P(v) = u₂(1 − u₁⁻¹((1 − β)v))/(1 − β)`, with `u₁⁻¹` taken on
`[ε, 1]`. -/
noncomputable def ls_rp_P (u1 u2 : ℝ → ℝ) (β ε v : ℝ) : ℝ :=
  u2 (1 - Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v)) / (1 - β)

/-- On `V = [u₁(ε)/(1 − β), u₁(1)/(1 − β)]` the inverse `u₁⁻¹((1 − β)v)` exists in `[ε, 1]`. -/
theorem ls_rp_inv {u1 : ℝ → ℝ} (hu : ls_Assumption u1) {β ε : ℝ} (hβ : β < 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {v : ℝ} (hv : v ∈ Set.Icc (u1 ε / (1 - β)) (u1 1 / (1 - β))) :
    Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v) ∈ Set.Icc ε 1 ∧
      u1 (Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v)) = (1 - β) * v := by
  have hb : 0 < 1 - β := by linarith
  have hcont : ContinuousOn u1 (Set.Icc ε 1) := fun x hx =>
    (ls_differentiableAt hu (hε.trans_le hx.1)).continuousAt.continuousWithinAt
  have hy : (1 - β) * v ∈ u1 '' Set.Icc ε 1 := by
    refine intermediate_value_Icc hε1 hcont ⟨?_, ?_⟩
    · have := hv.1
      rw [div_le_iff₀ hb] at this
      linarith
    · have := hv.2
      rw [le_div_iff₀ hb] at this
      linarith
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

/-- LS, p. 285 ("when a type 1 person is promised `v = u₁(c)/(1 − β)`, a type 2 person attains
life-time utility `P(v) = u₂(1 − c)/(1 − β)`"). -/
theorem ls_rp_P_eq {u1 u2 : ℝ → ℝ} (hu : ls_Assumption u1) {β ε : ℝ} (hβ : β < 1)
    (hε : 0 < ε) {c : ℝ} (hc : c ∈ Set.Icc ε 1) :
    ls_rp_P u1 u2 β ε (u1 c / (1 - β)) = u2 (1 - c) / (1 - β) := by
  have hb : (1 - β) ≠ 0 := by linarith
  unfold ls_rp_P
  rw [mul_div_cancel₀ _ hb]
  have hy : u1 c ∈ u1 '' Set.Icc ε 1 := ⟨c, hc, rfl⟩
  have hinj : Set.InjOn u1 (Set.Icc ε 1) :=
    hu.1.injOn.mono fun x hx => Set.mem_Ici.mpr (hε.le.trans hx.1)
  rw [hinj (Function.invFunOn_mem hy) hc (Function.invFunOn_eq hy)]

/-- LS, p. 286 ("But `P(v)` happens to be strictly concave"): the frontier `P` is strictly
concave on `V = [u₁(ε)/(1 − β), u₁(1)/(1 − β)]`. -/
theorem ls_rp_P_strictConcave {u1 u2 : ℝ → ℝ} (hu1 : ls_Assumption u1) (hu2 : ls_Assumption u2)
    {β ε : ℝ} (hβ : β < 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    StrictConcaveOn ℝ (Set.Icc (u1 ε / (1 - β)) (u1 1 / (1 - β))) (ls_rp_P u1 u2 β ε) := by
  have hb : 0 < 1 - β := by linarith
  refine ⟨convex_Icc _ _, fun v1 hv1 v2 hv2 hne a b ha hb' hab => ?_⟩
  have hmid : a • v1 + b • v2 ∈ Set.Icc (u1 ε / (1 - β)) (u1 1 / (1 - β)) :=
    convex_Icc _ _ hv1 hv2 ha.le hb'.le hab
  obtain ⟨hc1, he1⟩ := ls_rp_inv hu1 hβ hε hε1 hv1
  obtain ⟨hc2, he2⟩ := ls_rp_inv hu1 hβ hε hε1 hv2
  obtain ⟨hcm, hem⟩ := ls_rp_inv hu1 hβ hε hε1 hmid
  unfold ls_rp_P
  simp only [smul_eq_mul] at hem hcm ⊢
  generalize Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * (a * v1 + b * v2)) = cm at hcm hem ⊢
  generalize Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v1) = c1 at hc1 he1 ⊢
  generalize Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v2) = c2 at hc2 he2 ⊢
  have hconc1 : ConcaveOn ℝ (Set.Ici 0) u1 := hu1.2.2.1.concaveOn
  have hlin : a * u1 c1 + b * u1 c2 ≤ u1 (a * c1 + b * c2) := by
    have := hconc1.2 (Set.mem_Ici.mpr (hε.le.trans hc1.1)) (Set.mem_Ici.mpr (hε.le.trans hc2.1))
      ha.le hb'.le hab
    simpa only [smul_eq_mul] using this
  have hcm_le : cm ≤ a * c1 + b * c2 := by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ a * c1 + b * c2 := by
      nlinarith [hε.le.trans hc1.1, hε.le.trans hc2.1]
    have := hu1.1 (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (hε.le.trans hcm.1)) hlt
    rw [hem, he1, he2] at *
    nlinarith
  have hc12 : c1 ≠ c2 := by
    intro h
    apply hne
    have : (1 - β) * v1 = (1 - β) * v2 := by rw [← he1, ← he2, h]
    exact mul_left_cancel₀ hb.ne' this
  have hd1 : 0 ≤ 1 - c1 := by linarith [hc1.2]
  have hd2 : 0 ≤ 1 - c2 := by linarith [hc2.2]
  have hstrict : a * u2 (1 - c1) + b * u2 (1 - c2) < u2 (a * (1 - c1) + b * (1 - c2)) := by
    have := hu2.2.2.1.2 (Set.mem_Ici.mpr hd1) (Set.mem_Ici.mpr hd2)
      (fun h => hc12 (by linarith)) ha hb' hab
    simpa only [smul_eq_mul] using this
  have hmono : u2 (a * (1 - c1) + b * (1 - c2)) ≤ u2 (1 - cm) := by
    have h0 : 0 ≤ a * (1 - c1) + b * (1 - c2) := by positivity
    refine hu2.1.monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (by linarith)) ?_
    nlinarith
  have key : a * u2 (1 - c1) + b * u2 (1 - c2) < u2 (1 - cm) := by linarith
  have : a * (u2 (1 - c1) / (1 - β)) + b * (u2 (1 - c2) / (1 - β)) =
      (a * u2 (1 - c1) + b * u2 (1 - c2)) / (1 - β) := by ring
  rw [this]
  exact div_lt_div_of_pos_right key hb

/-- LS, (8.12.3b) and the envelope condition, p. 286: `P'(w_s) = −θ = P'(v)`; since `P` is
strictly concave, `w_s = v`. -/
theorem ls_rp_ws_eq_v {P : ℝ → ℝ} {V : Set ℝ} (hP : StrictConcaveOn ℝ V P)
    (hd : ∀ x ∈ V, DifferentiableAt ℝ P x) {ws v θ : ℝ} (hws : ws ∈ V) (hv : v ∈ V)
    (hfoc : deriv P ws + θ = 0) (henv : deriv P v = -θ) : ws = v :=
  (hP.strictAntiOn_deriv hd).injOn hws hv (by linarith)

/-- LS, §8.12: the ratio `u₂'(1 − c)/u₁'(c)` is strictly increasing on `(0, 1)`, so it determines
`c`. -/
theorem ls_rp_ratio_injective {u1 u2 : ℝ → ℝ} (hu1 : ls_Assumption u1) (hu2 : ls_Assumption u2)
    {c c' : ℝ} (hc : c ∈ Set.Ioo 0 1) (hc' : c' ∈ Set.Ioo 0 1)
    (heq : deriv u2 (1 - c) / deriv u1 c = deriv u2 (1 - c') / deriv u1 c') : c = c' := by
  have key : ∀ a b : ℝ, a ∈ Set.Ioo 0 1 → b ∈ Set.Ioo 0 1 → a < b →
      deriv u2 (1 - a) / deriv u1 a < deriv u2 (1 - b) / deriv u1 b := by
    intro a b ha hb hab
    have h1 : deriv u2 (1 - a) < deriv u2 (1 - b) :=
      ls_strictAntiOn_deriv hu2 (Set.mem_Ioi.mpr (by linarith [hb.2]))
        (Set.mem_Ioi.mpr (by linarith [ha.2])) (by linarith)
    have h2 : deriv u1 b < deriv u1 a :=
      ls_strictAntiOn_deriv hu1 (Set.mem_Ioi.mpr ha.1) (Set.mem_Ioi.mpr hb.1) hab
    have pa := ls_deriv_pos hu1 ha.1
    have pb := ls_deriv_pos hu1 hb.1
    have p2 := ls_deriv_pos hu2 (show 0 < 1 - a by linarith [ha.2])
    rw [div_lt_div_iff₀ pa pb]
    nlinarith
  rcases lt_trichotomy c c' with h | h | h
  · exact absurd heq (key c c' hc hc' h).ne
  · exact h
  · exact absurd heq.symm (key c' c hc' hc h).ne

/-- LS, (8.12.3a) and (8.12.4), pp. 286–287: if `−u₂'(1 − c_s) + θ u₁'(c_s) = 0` in every state
`s`, then `u₂'(1 − c_s)/u₁'(c_s) = θ` (`= −P'(v)` by the envelope condition) and `c_s` is the same
in every state. -/
theorem eq_8_12_4 {u1 u2 : ℝ → ℝ} (hu1 : ls_Assumption u1) (hu2 : ls_Assumption u2)
    {c : S → ℝ} (hc : ∀ s, c s ∈ Set.Ioo 0 1) {θ : ℝ}
    (hfoc : ∀ s, -deriv u2 (1 - c s) + θ * deriv u1 (c s) = 0) :
    (∀ s, deriv u2 (1 - c s) / deriv u1 (c s) = θ) ∧ ∀ s s', c s = c s' := by
  have hr : ∀ s, deriv u2 (1 - c s) / deriv u1 (c s) = θ := fun s => by
    have := (ls_deriv_pos hu1 (hc s).1).ne'
    rw [div_eq_iff this]
    linarith [hfoc s]
  exact ⟨hr, fun s s' => ls_rp_ratio_injective hu1 hu2 (hc s) (hc s') (by rw [hr, hr])⟩

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The law of large numbers on the path space of an i.i.d. event process

Ljungqvist and Sargent (LS), Chapter 8, Appendices B.1 and C.2, pp. 292–300.

Both appendices assume that the events `s_t` are i.i.d. with `Prob(s_t = s) = π(s) > 0` on a
finite set `S`. We model the history space `S^ℕ` with the product measure
`Measure.infinitePi (fun _ ↦ μ)`, where `μ` is the probability measure on `S` with
`μ{s} = π(s)`; a path is `ω : ℕ → S` and `s_t = ω t`.

* `ls_path_lln`: for any `f : S → ℝ`, `(1/n) Σ_{τ<n} f(s_τ) → Σ_s π(s) f(s)` almost surely
  (Mathlib's strong law `strong_law_ae_real`, applied to the coordinates, which are i.i.d. by
  `iIndepFun_infinitePi`).
* `ls_sum_tendsto_atTop_of_avg` and `ls_sum_tendsto_atBot_of_avg`: a sequence whose average
  converges to a strictly positive (negative) limit diverges to `+∞` (`-∞`); so
  `Σ_{τ<n} f(s_τ) → +∞` almost surely when the mean of `f` is positive (`ls_path_sum_atTop`).
-/

namespace LS.CompleteMarkets

open MeasureTheory ProbabilityTheory Filter Topology Finset

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- LS, Appendix B.1, p. 293 (the law of large numbers): if the events `s_τ` are i.i.d. with
law `μ`, then for every `f : S → ℝ`, `(1/n) Σ_{τ<n} f(s_τ) → Σ_s π(s) f(s)` with probability one,
where `π(s) = μ{s}`. -/
theorem ls_path_lln (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ (∑ τ ∈ range n, f (ω τ)) / n) atTop
        (𝓝 (∑ s, μ.real {s} * f s)) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ μ
  have hf : Measurable f := Measurable.of_discrete
  have hev : ∀ i : ℕ, Measurable fun ω : ℕ → S ↦ ω i := fun i ↦ measurable_pi_apply i
  have hmap : ∀ i : ℕ, P.map (fun ω ↦ ω i) = μ := fun i ↦ Measure.infinitePi_map_eval _ i
  have hind : iIndepFun (fun i (ω : ℕ → S) ↦ f (ω i)) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ f) (fun _ ↦ hf)
  have hint0 : Integrable f μ := Integrable.of_finite
  have hint : Integrable (fun ω : ℕ → S ↦ f (ω 0)) P := by
    have : Integrable f (P.map fun ω ↦ ω 0) := by rw [hmap 0]; exact hint0
    exact this.comp_measurable (hev 0)
  have hident : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → S ↦ f (ω i)) (fun ω ↦ f (ω 0)) P P := by
    intro i
    refine ⟨(hf.comp (hev i)).aemeasurable, (hf.comp (hev 0)).aemeasurable, ?_⟩
    have h1 : P.map (fun ω : ℕ → S ↦ f (ω i)) = μ.map f := by
      rw [← hmap i, Measure.map_map hf (hev i)]; rfl
    have h2 : P.map (fun ω : ℕ → S ↦ f (ω 0)) = μ.map f := by
      rw [← hmap 0, Measure.map_map hf (hev 0)]; rfl
    rw [h1, h2]
  have hlaw := strong_law_ae_real (μ := P) (fun i ω ↦ f (ω i)) hint
    (fun i j hij ↦ hind.indepFun hij) hident
  have hmean : ∫ ω, f (ω 0) ∂P = ∑ s, μ.real {s} * f s := by
    have : ∫ ω, f (ω 0) ∂P = ∫ s, f s ∂(P.map fun ω ↦ ω 0) :=
      (integral_map (hev 0).aemeasurable hf.aestronglyMeasurable).symm
    rw [this, hmap 0, integral_fintype hint0]
    simp only [smul_eq_mul]
  rw [hmean] at hlaw
  exact hlaw

/-- A sequence whose running average `a_n / n` converges to a strictly positive limit diverges to
`+∞` (used to pass from the law of large numbers to the divergence of log-likelihood ratios). -/
theorem ls_sum_tendsto_atTop_of_avg {a : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 L)) : Tendsto a atTop atTop := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hprod := hn.atTop_mul_pos hL h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- A sequence whose running average `a_n / n` converges to a strictly negative limit diverges to
`-∞`. -/
theorem ls_sum_tendsto_atBot_of_avg {a : ℕ → ℝ} {L : ℝ} (hL : L < 0)
    (h : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 L)) : Tendsto a atTop atBot := by
  have h' : Tendsto (fun n : ℕ ↦ (-a n) / n) atTop (𝓝 (-L)) := by
    have := h.neg
    refine this.congr fun n ↦ ?_
    ring
  exact tendsto_neg_atTop_iff.mp (ls_sum_tendsto_atTop_of_avg (by linarith) h')

/-- LS, Appendix B.1, p. 293: if the mean `Σ_s π(s) f(s)` is strictly positive, then
`Σ_{τ<n} f(s_τ) → +∞` with probability one. -/
theorem ls_path_sum_atTop (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ)
    (hf : 0 < ∑ s, μ.real {s} * f s) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ ∑ τ ∈ range n, f (ω τ)) atTop atTop := by
  filter_upwards [ls_path_lln μ f] with ω hω
  exact ls_sum_tendsto_atTop_of_avg hf hω

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Relative entropy and the finite Jensen inequality for the logarithm

Ljungqvist and Sargent (LS), Chapter 8, Appendix B.1 and footnote 17, pp. 292–293, and the
Jensen step of Appendix C.2, p. 300.

For distributions `π, πⁱ` on a finite set with `π(s), πⁱ(s) > 0`, the relative entropy is
`ent(π, πⁱ) = Σ_s π(s) log(π(s)/πⁱ(s))` (`ls_ent`).

* Footnote 17: `ent(π, πⁱ) ≥ 0` (`ls_ent_nonneg`), `ent(π, π) = 0` (`ls_ent_self`), and
  `ent(π, πⁱ) > 0` for `πⁱ ≠ π` (`ls_ent_pos`); so `ent(π, πⁱ) = 0 ↔ πⁱ = π`
  (`ls_ent_eq_zero_iff`).
* The mean under `π` of the log-likelihood ratio `log(π¹/πⁱ)` is `ent(π, πⁱ) − ent(π, π¹)`
  (`ls_ent_sub`).
* Jensen for the logarithm: `Σ π log Z ≤ log Σ π Z` (`ls_jensen_log`), strictly when `Z` is not
  constant (`ls_jensen_log_strict`).

The book proves footnote 17 by Jensen's inequality; we use the equivalent tangent-line bound
`log x ≤ x − 1`, strict for `x ≠ 1`.
-/

namespace LS.CompleteMarkets

open Real

variable {S : Type*} [Fintype S]

/-- LS, Appendix B.1, p. 292: the entropy of `π` relative to `q`,
`ent(π, q) = Σ_s π(s) log(π(s)/q(s))`. -/
noncomputable def ls_ent (pr q : S → ℝ) : ℝ := ∑ s, pr s * log (pr s / q s)

/-- LS, footnote 17, p. 292: `−ent(π, q) = Σ π log(q/π) ≤ Σ (q − π) = 0`. -/
theorem ls_ent_nonneg {pr q : S → ℝ} (hpr : ∀ s, 0 < pr s) (hq : ∀ s, 0 < q s)
    (hpr1 : ∑ s, pr s = 1) (hq1 : ∑ s, q s = 1) : 0 ≤ ls_ent pr q := by
  have key : ∀ s, pr s * log (q s / pr s) ≤ q s - pr s := fun s ↦ by
    have h := log_le_sub_one_of_pos (div_pos (hq s) (hpr s))
    have := mul_le_mul_of_nonneg_left h (hpr s).le
    rw [mul_sub, mul_div_cancel₀ _ (hpr s).ne', mul_one] at this
    exact this
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ key s
  rw [Finset.sum_sub_distrib, hpr1, hq1, sub_self] at hsum
  have : ls_ent pr q = -∑ s, pr s * log (q s / pr s) := by
    rw [ls_ent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_neg, ← log_inv, inv_div]
  linarith

/-- LS, footnote 17, p. 292: relative entropy attains the value `0` at `q = π`. -/
theorem ls_ent_self {pr : S → ℝ} (hpr : ∀ s, 0 < pr s) : ls_ent pr pr = 0 := by
  simp only [ls_ent]
  exact Finset.sum_eq_zero fun s _ ↦ by rw [div_self (hpr s).ne', log_one, mul_zero]

/-- LS, footnote 17, p. 292: by strict concavity of the logarithm, `ent(π, q) > 0` for
`q ≠ π`. -/
theorem ls_ent_pos {pr q : S → ℝ} (hpr : ∀ s, 0 < pr s) (hq : ∀ s, 0 < q s)
    (hpr1 : ∑ s, pr s = 1) (hq1 : ∑ s, q s = 1) (hne : q ≠ pr) : 0 < ls_ent pr q := by
  obtain ⟨s₀, hs₀⟩ : ∃ s, q s ≠ pr s := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have key : ∀ s, pr s * log (q s / pr s) ≤ q s - pr s := fun s ↦ by
    have h := log_le_sub_one_of_pos (div_pos (hq s) (hpr s))
    have := mul_le_mul_of_nonneg_left h (hpr s).le
    rw [mul_sub, mul_div_cancel₀ _ (hpr s).ne', mul_one] at this
    exact this
  have key0 : pr s₀ * log (q s₀ / pr s₀) < q s₀ - pr s₀ := by
    have hne1 : q s₀ / pr s₀ ≠ 1 := fun h ↦ hs₀ ((div_eq_one_iff_eq (hpr s₀).ne').mp h)
    have h := log_lt_sub_one_of_pos (div_pos (hq s₀) (hpr s₀)) hne1
    have := mul_lt_mul_of_pos_left h (hpr s₀)
    rw [mul_sub, mul_div_cancel₀ _ (hpr s₀).ne', mul_one] at this
    exact this
  have hsum := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) ↦ key s)
    ⟨s₀, Finset.mem_univ _, key0⟩
  rw [Finset.sum_sub_distrib, hpr1, hq1, sub_self] at hsum
  have : ls_ent pr q = -∑ s, pr s * log (q s / pr s) := by
    rw [ls_ent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_neg, ← log_inv, inv_div]
  linarith

/-- LS, footnote 17, p. 292: relative entropy vanishes exactly at `q = π`. -/
theorem ls_ent_eq_zero_iff {pr q : S → ℝ} (hpr : ∀ s, 0 < pr s) (hq : ∀ s, 0 < q s)
    (hpr1 : ∑ s, pr s = 1) (hq1 : ∑ s, q s = 1) : ls_ent pr q = 0 ↔ q = pr := by
  constructor
  · intro h
    by_contra hne
    exact (ls_ent_pos hpr hq hpr1 hq1 hne).ne' h
  · rintro rfl
    exact ls_ent_self hpr

/-- LS, Appendix B.1, p. 293: the mean under `π` of the log-likelihood ratio
`log(π¹/πⁱ) = log(π/πⁱ) − log(π/π¹)` is `ent(π, πⁱ) − ent(π, π¹)`. -/
theorem ls_ent_sub {pr p1 q : S → ℝ} (hpr : ∀ s, 0 < pr s) (hp1 : ∀ s, 0 < p1 s)
    (hq : ∀ s, 0 < q s) :
    ∑ s, pr s * log (p1 s / q s) = ls_ent pr q - ls_ent pr p1 := by
  rw [ls_ent, ls_ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_sub, ← log_div (div_pos (hpr s) (hq s)).ne' (div_pos (hpr s) (hp1 s)).ne']
  congr 2
  field_simp
  rw [mul_div_mul_right _ _ (hpr s).ne']

/-- LS, Appendix C.2, p. 300 (Jensen's inequality for the logarithm): for a distribution `π` and
`Z > 0`, `Σ_s π(s) log Z(s) ≤ log Σ_s π(s) Z(s)`. -/
theorem ls_jensen_log {pr Z : S → ℝ} (hpr : ∀ s, 0 ≤ pr s) (hpr1 : ∑ s, pr s = 1)
    (hZ : ∀ s, 0 < Z s) : ∑ s, pr s * log (Z s) ≤ log (∑ s, pr s * Z s) := by
  have hA : 0 < ∑ s, pr s * Z s := by
    obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < pr s := by
      by_contra h
      push Not at h
      have : ∑ s, pr s = 0 := Finset.sum_eq_zero fun s _ ↦ le_antisymm (h s) (hpr s)
      linarith
    exact lt_of_lt_of_le (mul_pos hs₀ (hZ s₀))
      (Finset.single_le_sum (fun s _ ↦ mul_nonneg (hpr s) (hZ s).le) (Finset.mem_univ s₀))
  set A := ∑ s, pr s * Z s with hAdef
  have key : ∀ s, pr s * log (Z s / A) ≤ pr s * Z s / A - pr s := fun s ↦ by
    have h := log_le_sub_one_of_pos (div_pos (hZ s) hA)
    have := mul_le_mul_of_nonneg_left h (hpr s)
    rw [mul_sub, mul_one, ← mul_div_assoc] at this
    exact this
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ key s
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hAdef, div_self hA.ne', hpr1, sub_self]
    at hsum
  have : ∑ s, pr s * log (Z s / A) = ∑ s, pr s * log (Z s) - log A := by
    rw [show log A = ∑ s, pr s * log A by rw [← Finset.sum_mul, hpr1, one_mul],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [log_div (hZ s).ne' hA.ne']; ring
  linarith

/-- LS, Appendix C.2, p. 300 (strict Jensen): if `π(s) > 0` for every `s` and `Z > 0` is not
constant, then `Σ_s π(s) log Z(s) < log Σ_s π(s) Z(s)`. -/
theorem ls_jensen_log_strict {pr Z : S → ℝ} (hpr : ∀ s, 0 < pr s) (hpr1 : ∑ s, pr s = 1)
    (hZ : ∀ s, 0 < Z s) (hnc : ∃ s s', Z s ≠ Z s') :
    ∑ s, pr s * log (Z s) < log (∑ s, pr s * Z s) := by
  obtain ⟨s₁, s₂, h12⟩ := hnc
  have hA : 0 < ∑ s, pr s * Z s :=
    lt_of_lt_of_le (mul_pos (hpr s₁) (hZ s₁))
      (Finset.single_le_sum (fun s _ ↦ mul_nonneg (hpr s).le (hZ s).le) (Finset.mem_univ s₁))
  set A := ∑ s, pr s * Z s with hAdef
  obtain ⟨s₀, hs₀⟩ : ∃ s, Z s ≠ A := by
    by_contra h
    push Not at h
    exact h12 ((h s₁).trans (h s₂).symm)
  have key : ∀ s, pr s * log (Z s / A) ≤ pr s * Z s / A - pr s := fun s ↦ by
    have h := log_le_sub_one_of_pos (div_pos (hZ s) hA)
    have := mul_le_mul_of_nonneg_left h (hpr s).le
    rw [mul_sub, mul_one, ← mul_div_assoc] at this
    exact this
  have key0 : pr s₀ * log (Z s₀ / A) < pr s₀ * Z s₀ / A - pr s₀ := by
    have hne1 : Z s₀ / A ≠ 1 := fun h ↦ hs₀ ((div_eq_one_iff_eq hA.ne').mp h)
    have h := log_lt_sub_one_of_pos (div_pos (hZ s₀) hA) hne1
    have := mul_lt_mul_of_pos_left h (hpr s₀)
    rw [mul_sub, mul_one, ← mul_div_assoc] at this
    exact this
  have hsum := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) ↦ key s)
    ⟨s₀, Finset.mem_univ _, key0⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hAdef, div_self hA.ne', hpr1, sub_self]
    at hsum
  have : ∑ s, pr s * log (Z s / A) = ∑ s, pr s * log (Z s) - log A := by
    rw [show log A = ∑ s, pr s * log A by rw [← Finset.sum_mul, hpr1, one_mul],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [log_div (hZ s).ne' hA.ne']; ring
  linarith

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Appendix C: incomplete markets (the Beker–Chattopadhyay example), node by node

Ljungqvist and Sargent (LS), Chapter 8, Appendix C.1–C.2, pp. 295–300.

Two consumers trade one asset with payoff `μ_{t+1}(s^{t+1}) > 0` at price `p_t`; consumer `i`
has wealth `aⁱ_t = μ_t bⁱ_t + yⁱ_t` (8.C.3) and budget `cⁱ_t + p_t bⁱ_{t+1} ≤ aⁱ_t` (8.C.2).
Consumer 1 has CRRA utility with parameter `γ`, consumer 2 log utility and endowment only at
date 0. This module proves the one-node algebra; the almost-sure limit is in
`IncompleteMarketsLimit`.

* Footnote 21 (the guess-and-verify Bellman step): with the guess
  `v_{t+1}(a', s') = log a'/(1−β₂) + v̂_{t+1}(s')`, the right side of the Bellman equation (⋆) is
  uniquely maximised at `b = β₂a/p` (8.C.5b) (`ls_footnote21_argmax`,
  `ls_footnote21_unique`), consumption is then `c = (1−β₂)a` (8.C.5a) (`eq_8_C_5a`), and the
  maximised value is `log a/(1−β₂) + v̂_t` with `v̂_t` as printed (`ls_footnote21_value`).
* (8.C.6): substituting the rule into consumer 2's Euler equation (8.C.4), the expectation
  collapses and `p_t = β₂ μ_{t+1}(s̃) [c²_{t+1}(s̃)]⁻¹ / [c²_t]⁻¹` for every successor `s̃`
  (`eq_8_C_6`); the decision rules satisfy (8.C.4) at any beliefs (`ls_log_rule_euler`).
* (8.C.7)–(8.C.8): market clearing gives `c¹_t = Y_t − (1−β₂) μ_t b²_t` (`eq_8_C_8`).
* (8.C.9): `ξⁱ` has conditional mean one (`eq_8_C_9`), and `ξ² ≡ 1` (`ls_xi_const`).
* (8.C.11): with `μ_t = Y_t` i.i.d., `ξ¹(s̃) = Y(s̃)^{1−γ} / Σ_s π¹(s) Y(s)^{1−γ}` (`eq_8_C_11`).
* (8.C.12)–(8.C.13): equating the two Euler equations,
  `[c¹_{t+1}]^γ / c²_{t+1} = (β₁/(β₂ ξ¹_{t+1})) [c¹_t]^γ / c²_t` (`eq_8_C_13_step`), and iterating,
  `[c¹_t]^γ / c²_t = (β₁/β₂)^t (Π_{j=1}^t ξ¹(s̃_j))⁻¹ [c¹₀]^γ / c²₀` (`eq_8_C_13`).
-/

namespace LS.CompleteMarkets

open Real Finset

variable {S : Type*} [Fintype S]

/-- LS, footnote 21, p. 297: the right side of the Bellman equation (⋆) for the logarithmic
consumer 2 at wealth `a` and price `p`, under the guess `v_{t+1}(a', s') = log a'/(1−β) + v̂'(s')`,
as a function of the asset purchase `b`; `q` are consumer 2's conditional beliefs, `μ'` the
asset payoffs next period. -/
noncomputable def ls_bellmanRHS (β a p : ℝ) (q μ' vhat' : S → ℝ) (b : ℝ) : ℝ :=
  log (a - p * b) + β * ∑ s, q s * (log (μ' s * b) / (1 - β) + vhat' s)

/-- LS, footnote 21, p. 298: the constant `v̂_t = log(1−β) + β Σ q (log(βμ'/p)/(1−β) + v̂')`. -/
noncomputable def ls_vhat (β p : ℝ) (q μ' vhat' : S → ℝ) : ℝ :=
  log (1 - β) + β * ∑ s, q s * (log (β * μ' s / p) / (1 - β) + vhat' s)

/-- The Bellman right side is `log(a − pb) + (β/(1−β)) log b + const`. -/
theorem ls_bellmanRHS_eq {β a p : ℝ} {q μ' vhat' : S → ℝ} (hq1 : ∑ s, q s = 1)
    (hμ' : ∀ s, 0 < μ' s) {b : ℝ} (hb : 0 < b) :
    ls_bellmanRHS β a p q μ' vhat' b = log (a - p * b) + β / (1 - β) * log b +
      β * ∑ s, q s * (log (μ' s) / (1 - β) + vhat' s) := by
  rw [ls_bellmanRHS, add_assoc]
  congr 1
  have : ∑ s, q s * (log (μ' s * b) / (1 - β) + vhat' s) =
      log b / (1 - β) + ∑ s, q s * (log (μ' s) / (1 - β) + vhat' s) := by
    rw [show log b / (1 - β) = ∑ s, q s * (log b / (1 - β)) by rw [← sum_mul, hq1, one_mul],
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [log_mul (hμ' s).ne' hb.ne']; ring
  rw [this]; ring

/-- The two-term inequality behind footnote 21: on `0 < b < a/p`,
`log(a − pb) + (β/(1−β)) log b ≤ log((1−β)a) + (β/(1−β)) log(βa/p)`, strictly unless
`b = βa/p`. -/
theorem ls_log_saving_ineq {β a p b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    (hb : 0 < b) (hb' : p * b < a) (hne : b ≠ β * a / p) :
    log (a - p * b) + β / (1 - β) * log b <
      log ((1 - β) * a) + β / (1 - β) * log (β * a / p) := by
  have h1β : 0 < 1 - β := by linarith
  have hx : 0 < (a - p * b) / ((1 - β) * a) := div_pos (by linarith) (mul_pos h1β ha)
  have hbs : 0 < β * a / p := div_pos (mul_pos hβ0 ha) hp
  have hy : 0 < b / (β * a / p) := div_pos hb hbs
  have hy1 : b / (β * a / p) ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hbs.ne').mp h)
  have e1 := log_le_sub_one_of_pos hx
  have e2 := log_lt_sub_one_of_pos hy hy1
  rw [log_div (by linarith) (mul_pos h1β ha).ne'] at e1
  rw [log_div hb.ne' hbs.ne'] at e2
  have hk : 0 < β / (1 - β) := div_pos hβ0 h1β
  have e2' := mul_lt_mul_of_pos_left e2 hk
  have key : (a - p * b) / ((1 - β) * a) - 1 + β / (1 - β) * (b / (β * a / p) - 1) = 0 := by
    field_simp
    ring
  nlinarith

/-- LS, (8.C.5b) and footnote 21, p. 297–298: `b = β a/p` maximises the Bellman right side over
feasible purchases `0 < b < a/p`. -/
theorem ls_footnote21_argmax {β a p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    {q μ' vhat' : S → ℝ} (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s) {b : ℝ} (hb : 0 < b)
    (hb' : p * b < a) :
    ls_bellmanRHS β a p q μ' vhat' b ≤ ls_bellmanRHS β a p q μ' vhat' (β * a / p) := by
  have hbs : 0 < β * a / p := div_pos (mul_pos hβ0 ha) hp
  rw [ls_bellmanRHS_eq hq1 hμ' hb, ls_bellmanRHS_eq hq1 hμ' hbs]
  have e : a - p * (β * a / p) = (1 - β) * a := by field_simp
  rw [e]
  by_cases h : b = β * a / p
  · rw [h, e]
  · linarith [ls_log_saving_ineq hβ0 hβ1 ha hp hb hb' h]

/-- LS, footnote 21, p. 298: the maximiser `b = βa/p` of the Bellman right side is unique. -/
theorem ls_footnote21_unique {β a p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    {q μ' vhat' : S → ℝ} (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s) {b : ℝ} (hb : 0 < b)
    (hb' : p * b < a)
    (hmax : ls_bellmanRHS β a p q μ' vhat' (β * a / p) ≤ ls_bellmanRHS β a p q μ' vhat' b) :
    b = β * a / p := by
  by_contra h
  have hbs : 0 < β * a / p := div_pos (mul_pos hβ0 ha) hp
  rw [ls_bellmanRHS_eq hq1 hμ' hb, ls_bellmanRHS_eq hq1 hμ' hbs] at hmax
  have e : a - p * (β * a / p) = (1 - β) * a := by field_simp
  rw [e] at hmax
  linarith [ls_log_saving_ineq hβ0 hβ1 ha hp hb hb' h]

/-- LS, footnote 21, p. 298: at the maximiser the Bellman right side equals
`log a/(1−β) + v̂_t`, which verifies the guessed form of the value function. -/
theorem ls_footnote21_value {β a p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    {q μ' vhat' : S → ℝ} (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s) :
    ls_bellmanRHS β a p q μ' vhat' (β * a / p) = log a / (1 - β) + ls_vhat β p q μ' vhat' := by
  have h1β : 0 < 1 - β := by linarith
  have e : a - p * (β * a / p) = (1 - β) * a := by field_simp
  rw [ls_bellmanRHS, ls_vhat, e, log_mul h1β.ne' ha.ne']
  have : ∑ s, q s * (log (μ' s * (β * a / p)) / (1 - β) + vhat' s) =
      log a / (1 - β) + ∑ s, q s * (log (β * μ' s / p) / (1 - β) + vhat' s) := by
    rw [show log a / (1 - β) = ∑ s, q s * (log a / (1 - β)) by rw [← sum_mul, hq1, one_mul],
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    have hm := hμ' s
    rw [show μ' s * (β * a / p) = (β * μ' s / p) * a by ring,
      log_mul (div_pos (mul_pos hβ0 hm) hp).ne' ha.ne']
    ring
  rw [this]
  have h2 : 1 + β / (1 - β) = 1 / (1 - β) := by
    rw [eq_div_iff h1β.ne', add_mul, div_mul_cancel₀ _ h1β.ne']; ring
  linear_combination (log a) * h2

/-- LS, (8.C.5a), p. 297: with `b = βa/p`, the budget constraint (8.C.2) gives `c = (1−β)a`. -/
theorem eq_8_C_5a {β a p : ℝ} (hp : 0 < p) : a - p * (β * a / p) = (1 - β) * a := by
  field_simp

/-- LS, (8.C.6), p. 298 (first equality): if next period's consumption follows the rule (8.C.5a)
with the wealth (8.C.3), `c'(s') = (1−β) μ'(s') b`, then the expectation in consumer 2's Euler
equation (8.C.4) collapses: `β Σ_{s'} q(s') μ'(s') [c'(s')]⁻¹ / c⁻¹ = β [(1−β) b]⁻¹ / c⁻¹`. -/
theorem eq_8_C_6_sum {β b c : ℝ} (hβ1 : β < 1) (hb : 0 < b) {q μ' c' : S → ℝ}
    (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s) (hc' : ∀ s, c' s = (1 - β) * μ' s * b) :
    β * (∑ s, q s * μ' s * (c' s)⁻¹) / c⁻¹ = β * ((1 - β) * b)⁻¹ / c⁻¹ := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hconst : ∀ s, μ' s * (c' s)⁻¹ = ((1 - β) * b)⁻¹ := fun s ↦ by
    rw [hc' s]; have := (hμ' s).ne'; have := hb.ne'; field_simp
  congr 2
  rw [show ((1 - β) * b)⁻¹ = ∑ s, q s * ((1 - β) * b)⁻¹ by rw [← sum_mul, hq1, one_mul]]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc, hconst s]

omit [Fintype S] in
/-- LS, (8.C.6), p. 298 (second equality): under the same rule, `μ'(s')[c'(s')]⁻¹` is the same
for every successor, so `β [(1−β) b]⁻¹ / c⁻¹ = β μ'(s̃) [c'(s̃)]⁻¹ / c⁻¹` for any `s̃`: the product
of two `s^{t+1}`-measurable variables is `sᵗ`-measurable. -/
theorem eq_8_C_6 {β b c : ℝ} (hβ1 : β < 1) (hb : 0 < b) {μ' c' : S → ℝ}
    (hμ' : ∀ s, 0 < μ' s) (hc' : ∀ s, c' s = (1 - β) * μ' s * b) (st : S) :
    β * ((1 - β) * b)⁻¹ / c⁻¹ = β * (μ' st * (c' st)⁻¹) / c⁻¹ := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [hc' st]; have := (hμ' st).ne'; have := hb.ne'
  field_simp

/-- LS, (8.C.5)–(8.C.6), p. 298: the decision rules `c = (1−β)a`, `b = βa/p` satisfy consumer 2's
Euler equation (8.C.4), `p = β Σ q μ' [c']⁻¹ / c⁻¹`, whatever consumer 2's beliefs `q`. -/
theorem ls_log_rule_euler {β a p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    {q μ' c' : S → ℝ} (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s)
    (hc' : ∀ s, c' s = (1 - β) * μ' s * (β * a / p)) :
    p = β * (∑ s, q s * μ' s * (c' s)⁻¹) / ((1 - β) * a)⁻¹ := by
  have hb : 0 < β * a / p := div_pos (mul_pos hβ0 ha) hp
  rw [eq_8_C_6_sum hβ1 hb hq1 hμ' hc']
  have h1β : (1 - β) ≠ 0 := by linarith
  field_simp

/-- LS, (8.C.7a) and (8.C.8), p. 298: for `t > 0` consumer 2 has no endowment, so with the rule
(8.C.5a) and the wealth (8.C.3), market clearing `c¹_t = Y_t − c²_t` reads
`c¹_t = Y_t − (1−β₂) μ_t b²_t`; and (8.C.7b) `b¹ = −b²` clears the asset market. -/
theorem eq_8_C_8 {β₂ Y μ b2 c1 c2 a2 : ℝ} (hc2 : c2 = (1 - β₂) * a2) (ha2 : a2 = μ * b2 + 0)
    (hclear : c1 = Y - c2) : c1 = Y - (1 - β₂) * μ * b2 := by
  rw [hclear, hc2, ha2]; ring

/-- LS, (8.C.9), p. 299: the random variable
`ξ(s̃) = w(s̃) / Σ_s q(s) w(s)`, with `w = μ_t [cⁱ_t]^{−γ}` and conditional beliefs `q`. -/
noncomputable def ls_xi (q w : S → ℝ) (st : S) : ℝ := w st / ∑ s, q s * w s

/-- LS, (8.C.9), p. 299: `ξ` has conditional mean one, `Σ_s q(s) ξ(s) = 1`. -/
theorem eq_8_C_9 {q w : S → ℝ} (hq : ∀ s, 0 ≤ q s) (hw : ∀ s, 0 < w s)
    (hpos : ∃ s, 0 < q s) : ∑ s, q s * ls_xi q w s = 1 := by
  obtain ⟨s₀, hs₀⟩ := hpos
  have hA : 0 < ∑ s, q s * w s :=
    (mul_pos hs₀ (hw s₀)).trans_le
      (single_le_sum (fun s _ ↦ mul_nonneg (hq s) (hw s).le) (mem_univ s₀))
  simp only [ls_xi, mul_div_assoc', ← sum_div]
  exact div_self hA.ne'

/-- LS, p. 299: for consumer 2, (8.C.6) makes `w = μ_t [c²_t]⁻¹` constant across `s̃`, hence
`ξ² ≡ 1` (given beliefs summing to one). -/
theorem ls_xi_const {q w : S → ℝ} (hq1 : ∑ s, q s = 1) {k : ℝ} (hk : 0 < k)
    (hw : ∀ s, w s = k) (st : S) : ls_xi q w st = 1 := by
  simp only [ls_xi, hw, ← sum_mul, hq1, one_mul]
  exact div_self hk.ne'

/-- LS, (8.C.10)–(8.C.11), p. 299: with asset payoff equal to the i.i.d. aggregate endowment,
`μ_t = Y_t = Y(s_t)`, and consumer 1's consumption `c¹ = Y − (1−β₂) Y b²` from (8.C.8) (where
`b² = b²_t(s^{t−1})` does not depend on `s̃` and `1 − (1−β₂) b² > 0`), the factor
`[1 − (1−β₂)b²]^{−γ}` cancels: `ξ¹(s̃) = Y(s̃)^{1−γ} / Σ_s π¹(s) Y(s)^{1−γ}`. -/
theorem eq_8_C_11 {q Y : S → ℝ} (hY : ∀ s, 0 < Y s) {β₂ b2 γ : ℝ}
    (hc1 : 0 < 1 - (1 - β₂) * b2) (st : S) :
    ls_xi q (fun s ↦ Y s * (Y s - (1 - β₂) * Y s * b2) ^ (-γ)) st =
      Y st ^ (1 - γ) / ∑ s, q s * Y s ^ (1 - γ) := by
  set k := 1 - (1 - β₂) * b2
  have e : ∀ s, Y s * (Y s - (1 - β₂) * Y s * b2) ^ (-γ) = Y s ^ (1 - γ) * k ^ (-γ) := by
    intro s
    rw [show Y s - (1 - β₂) * Y s * b2 = Y s * k by ring, mul_rpow (hY s).le hc1.le,
      sub_eq_add_neg, rpow_add (hY s), rpow_one]
    ring
  have hk : 0 < k ^ (-γ) := rpow_pos_of_pos hc1 _
  simp only [ls_xi, e, ← mul_assoc, ← sum_mul]
  exact mul_div_mul_right _ _ hk.ne'

/-- LS, (8.C.11), p. 299: with logarithmic utility for consumer 1 too (`γ = 1`), `ξ¹ ≡ 1`
(used in §8.C.3). -/
theorem ls_xi_log {q Y : S → ℝ} (hq1 : ∑ s, q s = 1) (st : S) :
    Y st ^ (1 - (1 : ℝ)) / ∑ s, q s * Y s ^ (1 - (1 : ℝ)) = 1 := by
  simp [hq1]

/-- LS, (8.C.12)–(8.C.13), p. 299–300 (one step): equating consumer 1's Euler equation
`p = β₁ Σ π¹ Y' [c¹']^{−γ} / [c¹]^{−γ}` with consumer 2's (8.C.6)
`p = β₂ Y'(s̃) [c²'(s̃)]⁻¹ / [c²]⁻¹`, and writing
`ξ¹(s̃) = Y'(s̃)[c¹'(s̃)]^{−γ} / Σ π¹ Y'[c¹']^{−γ}`,
gives `[c¹'(s̃)]^γ / c²'(s̃) = (β₁/(β₂ ξ¹(s̃))) [c¹]^γ / c²`. -/
theorem eq_8_C_13_step {β₁ β₂ γ c1 c2 p : ℝ} (hβ₂ : 0 < β₂) (hc1 : 0 < c1) (hc2 : 0 < c2)
    {q Y c1' c2' : S → ℝ} (hq : ∀ s, 0 ≤ q s) (hpos : ∃ s, 0 < q s) (hY : ∀ s, 0 < Y s)
    (hc1' : ∀ s, 0 < c1' s) (hc2' : ∀ s, 0 < c2' s) (st : S)
    (heu1 : p = β₁ * (∑ s, q s * Y s * c1' s ^ (-γ)) / c1 ^ (-γ))
    (heu2 : p = β₂ * (Y st * (c2' st)⁻¹) / c2⁻¹) :
    c1' st ^ γ / c2' st =
      β₁ / (β₂ * ls_xi q (fun s ↦ Y s * c1' s ^ (-γ)) st) * (c1 ^ γ / c2) := by
  obtain ⟨s₀, hs₀⟩ := hpos
  have hA : 0 < ∑ s, q s * (Y s * c1' s ^ (-γ)) :=
    (mul_pos hs₀ (mul_pos (hY s₀) (rpow_pos_of_pos (hc1' s₀) _))).trans_le
      (single_le_sum (fun s _ ↦ mul_nonneg (hq s)
        (mul_pos (hY s) (rpow_pos_of_pos (hc1' s) _)).le) (mem_univ s₀))
  have hsum : ∑ s, q s * Y s * c1' s ^ (-γ) = ∑ s, q s * (Y s * c1' s ^ (-γ)) :=
    sum_congr rfl fun s _ ↦ by ring
  rw [hsum] at heu1
  have hx1 : 0 < c1' st ^ γ := rpow_pos_of_pos (hc1' st) _
  have hx0 : 0 < c1 ^ γ := rpow_pos_of_pos hc1 _
  have hYs := hY st
  have hc2s := hc2' st
  rw [rpow_neg hc1.le] at heu1
  simp only [ls_xi, rpow_neg (hc1' _).le] at heu1 ⊢
  set A := ∑ s, q s * (Y s * (c1' s ^ γ)⁻¹)
  have heq : β₁ * A / (c1 ^ γ)⁻¹ = β₂ * (Y st * (c2' st)⁻¹) / c2⁻¹ := heu1.symm.trans heu2
  field_simp at heq ⊢
  linarith

/-- LS, (8.C.13), p. 300 (iterating): if `r_t = [c¹_t]^γ / c²_t` obeys
`r_{t+1} = (β₁/(β₂ ξ_{t+1})) r_t`, then `r_t = (β₁/β₂)^t / Π_{j=1}^t ξ_j · r₀`. -/
theorem eq_8_C_13 {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) {ξ r : ℕ → ℝ} (hξ : ∀ j, 0 < ξ j)
    (hrec : ∀ t, r (t + 1) = β₁ / (β₂ * ξ (t + 1)) * r t) (t : ℕ) :
    r t = (β₁ / β₂) ^ t / (∏ j ∈ range t, ξ (j + 1)) * r 0 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [hrec n, ih, prod_range_succ, pow_succ]
    have := hξ (n + 1)
    have : 0 < ∏ j ∈ range n, ξ (j + 1) := prod_pos fun j _ ↦ hξ (j + 1)
    field_simp

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Appendix C.2: consumer 2's consumption vanishes almost surely

Ljungqvist and Sargent (LS), Chapter 8, Appendix C.2, pp. 299–301.

The asset pays the i.i.d. aggregate endowment, `μ_t = Y_t = Y(s_t)`, so (8.C.11)
`ξ¹(s) = Y(s)^{1−γ} / Σ π¹ Y^{1−γ}` (`ls_xiY`), and (8.C.13) says that
`r_t = [c¹_t]^γ / c²_t` obeys `r_{t+1} = (β₁/(β₂ ξ¹(s_{t+1}))) r_t`.

* (8.C.14) and the law of large numbers: `(1/T) Σ_{j=1}^T log ξ¹(s_j) → L(π¹)` almost surely, with
  `L(π¹) = Σ π log Y^{1−γ} − log Σ π¹ Y^{1−γ}` (`ls_xiLimit`, `eq_8_C_14`).
* Jensen: if `γ ≠ 1` and `Y` is not constant, `L(π) < 0` (`ls_xiLimit_true_neg`), and by
  continuity there is `δ > 0` with `L(π¹) < −δ` whenever `|π¹(s) − π(s)| < δ` for all `s`
  (`ls_xiLimit_near_neg`).
* The Beker–Chattopadhyay example (`ls_beker_chattopadhyay`): if `L(π¹) < log(β₁/β₂)`, then
  almost surely `r_t → ∞` and `c²_t → 0` (since `c¹_t ≤ Y_t` is bounded). Consumer 2's beliefs do
  not enter.
* With market clearing, `c¹_t / c²_t → ∞` almost surely (`ls_bc_ratio_diverges`).
* Corollaries: with equal discount factors and true beliefs for consumer 1, consumer 2's
  consumption vanishes (`ls_bc_true_beliefs`); and there is `δ > 0` such that it still vanishes
  when consumer 1's beliefs are within `δ` of the truth and consumer 1 is marginally less
  patient, `log(β₁/β₂) > −δ` (`ls_bc_near`).
* The hypotheses are satisfiable (`ls_bc_instance`).

The text says "the ratio of consumer 1's consumption to consumer 2's consumption diverges"; what
(8.C.13) delivers is the divergence of `[c¹_t]^γ / c²_t`, which suffices for `c²_t → 0` because
`c¹_t ≤ Y_t` (recorded in the corrections).
-/

namespace LS.CompleteMarkets

open MeasureTheory Filter Topology Finset Real

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- The point masses of a probability measure on a finite set sum to one. -/
theorem ls_sum_measureReal_singleton (μ : Measure S) [IsProbabilityMeasure μ] :
    ∑ s, μ.real {s} = 1 := by
  rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun s _ ↦ measurableSet_singleton s)]
  simp [Set.iUnion_of_singleton]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- LS, (8.C.11), p. 299: `ξ¹(s) = Y(s)^{1−γ} / Σ_s π¹(s) Y(s)^{1−γ}`. -/
noncomputable def ls_xiY (q Y : S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  Y s ^ (1 - γ) / ∑ s', q s' * Y s' ^ (1 - γ)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- LS, (8.C.14), p. 300: the almost-sure limit of `(1/T) Σ_{j=1}^T log ξ¹(s_j)`,
`L = Σ π log Y^{1−γ} − log Σ π¹ Y^{1−γ}`. -/
noncomputable def ls_xiLimit (pr q Y : S → ℝ) (γ : ℝ) : ℝ :=
  ∑ s, pr s * log (Y s ^ (1 - γ)) - log (∑ s, q s * Y s ^ (1 - γ))

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem ls_xiY_pos {q Y : S → ℝ} (hq : ∀ s, 0 < q s) (hY : ∀ s, 0 < Y s) (γ : ℝ) (s : S) :
    0 < ls_xiY q Y γ s := by
  have hZ : ∀ s, 0 < Y s ^ (1 - γ) := fun s ↦ rpow_pos_of_pos (hY s) _
  exact div_pos (hZ s) ((mul_pos (hq s) (hZ s)).trans_le
    (single_le_sum (fun s' _ ↦ (mul_pos (hq s') (hZ s')).le) (mem_univ s)))

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The mean of `log ξ¹` under the true distribution is `L(π¹)`. -/
theorem ls_mean_log_xiY {pr q Y : S → ℝ} (hpr1 : ∑ s, pr s = 1) (hq : ∀ s, 0 < q s)
    (hY : ∀ s, 0 < Y s) (γ : ℝ) :
    ∑ s, pr s * log (ls_xiY q Y γ s) = ls_xiLimit pr q Y γ := by
  obtain h | ⟨⟨s₀⟩⟩ := isEmpty_or_nonempty S
  · simp at hpr1
  have hZ : ∀ s, 0 < Y s ^ (1 - γ) := fun s ↦ rpow_pos_of_pos (hY s) _
  have hA : 0 < ∑ s', q s' * Y s' ^ (1 - γ) := (mul_pos (hq s₀) (hZ s₀)).trans_le
    (single_le_sum (fun s' _ ↦ (mul_pos (hq s') (hZ s')).le) (mem_univ s₀))
  simp only [ls_xiY, ls_xiLimit]
  rw [show log (∑ s', q s' * Y s' ^ (1 - γ)) =
    ∑ s, pr s * log (∑ s', q s' * Y s' ^ (1 - γ)) by rw [← sum_mul, hpr1, one_mul],
    ← sum_sub_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [log_div (hZ s).ne' hA.ne']; ring

/-- LS, (8.C.14), p. 300: by the law of large numbers, almost surely
`(1/T) Σ_{j=1}^T log ξ¹(s_j) → Σ π log Y^{1−γ} − log Σ π¹ Y^{1−γ}`. -/
theorem eq_8_C_14 (μ : Measure S) [IsProbabilityMeasure μ] {q Y : S → ℝ}
    (hq : ∀ s, 0 < q s) (hY : ∀ s, 0 < Y s) (γ : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ j ∈ range T, log (ls_xiY q Y γ (ω (j + 1))))
        atTop (𝓝 (ls_xiLimit (fun s ↦ μ.real {s}) q Y γ)) := by
  set f : S → ℝ := fun s ↦ log (ls_xiY q Y γ s)
  have hmean : ∑ s, μ.real {s} * f s = ls_xiLimit (fun s ↦ μ.real {s}) q Y γ :=
    ls_mean_log_xiY (ls_sum_measureReal_singleton μ) hq hY γ
  filter_upwards [ls_path_lln μ f] with ω hω
  rw [hmean] at hω
  have h1 := ls_avg_succ hω
  have h0 : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * f (ω 0)) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.mul_const (f (ω 0))
  have h2 := h1.sub h0
  rw [sub_zero] at h2
  refine h2.congr fun T ↦ ?_
  rw [sum_range_succ']
  simp only [f]
  ring

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- LS, p. 300 (Jensen's inequality): if `γ ≠ 1` and the endowment is not constant, then with
true beliefs `L(π) = Σ π log Y^{1−γ} − log Σ π Y^{1−γ} < 0`. -/
theorem ls_xiLimit_true_neg {pr Y : S → ℝ} (hpr : ∀ s, 0 < pr s) (hpr1 : ∑ s, pr s = 1)
    (hY : ∀ s, 0 < Y s) (hnc : ∃ s s', Y s ≠ Y s') {γ : ℝ} (hγ : γ ≠ 1) :
    ls_xiLimit pr pr Y γ < 0 := by
  have hZ : ∀ s, 0 < Y s ^ (1 - γ) := fun s ↦ rpow_pos_of_pos (hY s) _
  have hncZ : ∃ s s', Y s ^ (1 - γ) ≠ Y s' ^ (1 - γ) := by
    obtain ⟨s, s', h⟩ := hnc
    refine ⟨s, s', fun he ↦ h ?_⟩
    have := congrArg log he
    rw [log_rpow (hY s), log_rpow (hY s')] at this
    have h1γ : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    exact log_injOn_pos (Set.mem_Ioi.mpr (hY s)) (Set.mem_Ioi.mpr (hY s'))
      (mul_left_cancel₀ h1γ this)
  have := ls_jensen_log_strict hpr hpr1 hZ hncZ
  rw [ls_xiLimit]
  linarith

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- LS, p. 300 ("by continuity, the inequality in (8.C.14) also holds for `π¹` sufficiently close
to `π`"): there is `δ > 0` such that `L(π¹) < −δ` whenever `|π¹(s) − π(s)| < δ` for every `s`. -/
theorem ls_xiLimit_near_neg {pr Y : S → ℝ} (hpr : ∀ s, 0 < pr s) (hpr1 : ∑ s, pr s = 1)
    (hY : ∀ s, 0 < Y s) (hnc : ∃ s s', Y s ≠ Y s') {γ : ℝ} (hγ : γ ≠ 1) :
    ∃ δ > 0, ∀ q : S → ℝ, (∀ s, |q s - pr s| < δ) → ls_xiLimit pr q Y γ < -δ := by
  obtain ⟨s₀, -, -⟩ := id hnc
  set Z : S → ℝ := fun s ↦ Y s ^ (1 - γ)
  have hZ : ∀ s, 0 < Z s := fun s ↦ rpow_pos_of_pos (hY s) _
  set A := ∑ s, pr s * Z s
  set B := ∑ s, pr s * log (Z s)
  set D := ∑ s, Z s
  have hA : 0 < A := (mul_pos (hpr s₀) (hZ s₀)).trans_le
    (single_le_sum (fun s _ ↦ (mul_pos (hpr s) (hZ s)).le) (mem_univ s₀))
  have hD : 0 < D := (hZ s₀).trans_le (single_le_sum (fun s _ ↦ (hZ s).le) (mem_univ s₀))
  have hBA : B < log A := by
    have := ls_xiLimit_true_neg hpr hpr1 hY ‹_› hγ
    rw [ls_xiLimit] at this
    linarith
  set κ := (log A - B) / 2
  have hκ : 0 < κ := by simp only [κ]; linarith
  set m := (B + log A) / 2
  have hm : exp m < A := by
    rw [← exp_log hA]; exact exp_lt_exp.mpr (by simp only [m]; linarith)
  set δ := min κ ((A - exp m) / (D + 1))
  have hδ : 0 < δ := lt_min hκ (div_pos (by linarith) (by linarith))
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hlow : A - δ * D ≤ ∑ s, q s * Z s := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun s _ ↦ ?_
    have := (abs_lt.mp (hq s)).1
    nlinarith [hZ s]
  have hδD : δ * D < A - exp m := by
    have h1 : δ ≤ (A - exp m) / (D + 1) := min_le_right _ _
    have h2 : (A - exp m) / (D + 1) * D < A - exp m := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    calc δ * D ≤ (A - exp m) / (D + 1) * D := mul_le_mul_of_nonneg_right h1 hD.le
      _ < A - exp m := h2
  have hgt : exp m < ∑ s, q s * Z s := by linarith
  have hlog : m < log (∑ s, q s * Z s) := by
    rw [← log_exp m]; exact log_lt_log (exp_pos m) hgt
  have : ls_xiLimit pr q Y γ = B - log (∑ s, q s * Z s) := rfl
  rw [this]
  have : δ ≤ κ := min_le_left _ _
  simp only [m, κ] at hlog this ⊢
  linarith

/-- LS, Appendix C.2, pp. 299–301 (the Beker–Chattopadhyay example). The events are i.i.d. with
law `μ` (`π(s) = μ{s} > 0`), the endowment `Y(s_t) > 0` is also the asset payoff, consumer 1 has
CRRA parameter `γ > 0` and i.i.d. beliefs `π¹ > 0`; consumptions are positive with
`c¹_t ≤ Y(s_t)`, and `[c¹_t]^γ/c²_t` obeys the recursion (8.C.13). If
`L(π¹) < log(β₁/β₂)`, then almost surely `[c¹_t]^γ/c²_t → ∞` and `c²_t → 0`. Consumer 2's
beliefs do not appear. -/
theorem ls_beker_chattopadhyay (μ : Measure S) [IsProbabilityMeasure μ] {Y p1 : S → ℝ}
    (hY : ∀ s, 0 < Y s) (hp1 : ∀ s, 0 < p1 s) {γ β₁ β₂ : ℝ} (hγ : 0 < γ) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (c1 c2 : ℕ → (ℕ → S) → ℝ) (hc1 : ∀ t ω, 0 < c1 t ω)
    (hc2 : ∀ t ω, 0 < c2 t ω) (hc1Y : ∀ t ω, c1 t ω ≤ Y (ω t))
    (hrec : ∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
      β₁ / (β₂ * ls_xiY p1 Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω))
    (hgap : ls_xiLimit (fun s ↦ μ.real {s}) p1 Y γ < log (β₁ / β₂)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ c1 t ω ^ γ / c2 t ω) atTop atTop ∧
        Tendsto (fun t ↦ c2 t ω) atTop (𝓝 0) := by
  set g : S → ℝ := fun s ↦ log (β₁ / β₂) - log (ls_xiY p1 Y γ s)
  have hmean : 0 < ∑ s, μ.real {s} * g s := by
    have e : ∑ s, μ.real {s} * g s =
        log (β₁ / β₂) - ∑ s, μ.real {s} * log (ls_xiY p1 Y γ s) := by
      simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, ls_sum_measureReal_singleton μ,
        one_mul]
    rw [e, ls_mean_log_xiY (ls_sum_measureReal_singleton μ) hp1 hY γ]
    linarith
  filter_upwards [ls_path_sum_atTop μ g hmean] with ω hω
  -- the shifted partial sums `G_T = Σ_{j<T} g(s_{j+1})` diverge
  set G : ℕ → ℝ := fun T ↦ ∑ j ∈ range T, g (ω (j + 1))
  have hG : Tendsto G atTop atTop := by
    have h1 : Tendsto (fun T ↦ ∑ j ∈ range (T + 1), g (ω j)) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).mpr hω
    refine (tendsto_atTop_add_const_right _ (-g (ω 0)) h1).congr fun T ↦ ?_
    simp only [G, sum_range_succ']
    ring
  -- closed form `r_T = exp(G_T) r_0`
  set r : ℕ → ℝ := fun t ↦ c1 t ω ^ γ / c2 t ω
  have hr0 : 0 < r 0 := div_pos (rpow_pos_of_pos (hc1 0 ω) _) (hc2 0 ω)
  have hclosed : ∀ T, r T = exp (G T) * r 0 := by
    intro T
    induction T with
    | zero => simp [G]
    | succ n ih =>
      have hxi := ls_xiY_pos hp1 hY γ (ω (n + 1))
      have hfac : β₁ / (β₂ * ls_xiY p1 Y γ (ω (n + 1))) = exp (g (ω (n + 1))) := by
        simp only [g]
        rw [exp_sub, exp_log (div_pos hβ₁ hβ₂), exp_log hxi]
        field_simp
      simp only [r] at ih ⊢
      rw [hrec n ω, hfac, ih]
      simp only [G, sum_range_succ, exp_add]
      ring
  have hrdiv : Tendsto r atTop atTop :=
    ((tendsto_exp_atTop.comp hG).atTop_mul_const hr0).congr fun T ↦ (hclosed T).symm
  refine ⟨hrdiv, ?_⟩
  -- `c²_T = [c¹_T]^γ / r_T ≤ Ȳ^γ / r_T → 0`
  obtain ⟨Ybar, hYbar⟩ : ∃ Ybar, ∀ s, Y s ≤ Ybar :=
    ⟨∑ s, |Y s|, fun s ↦ (le_abs_self _).trans
      (single_le_sum (fun s _ ↦ abs_nonneg (Y s)) (mem_univ s))⟩
  have hup : Tendsto (fun T ↦ Ybar ^ γ * (r T)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hrdiv).const_mul (Ybar ^ γ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun T ↦ (hc2 T ω).le) (fun T ↦ ?_)
  have hc1γ : c1 T ω ^ γ ≤ Ybar ^ γ :=
    rpow_le_rpow (hc1 T ω).le ((hc1Y T ω).trans (hYbar _)) hγ.le
  have hx : 0 < c1 T ω ^ γ := rpow_pos_of_pos (hc1 T ω) _
  have hc2T := hc2 T ω
  have e : c2 T ω = c1 T ω ^ γ * (r T)⁻¹ := by
    simp only [r]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hc1γ (inv_nonneg.mpr (by
    simp only [r]; exact (div_pos hx hc2T).le))

/-- LS, p. 301 ("the ratio of consumer 1's consumption to consumer 2's consumption diverges to
`+∞`"): under the hypotheses of `ls_beker_chattopadhyay` and market clearing
`c¹_t + c²_t = Y(s_t)`, almost surely `c¹_t / c²_t → ∞`. -/
theorem ls_bc_ratio_diverges (μ : Measure S) [IsProbabilityMeasure μ] {Y p1 : S → ℝ}
    (hY : ∀ s, 0 < Y s) (hp1 : ∀ s, 0 < p1 s) {γ β₁ β₂ : ℝ} (hγ : 0 < γ) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (c1 c2 : ℕ → (ℕ → S) → ℝ) (hc1 : ∀ t ω, 0 < c1 t ω)
    (hc2 : ∀ t ω, 0 < c2 t ω) (hclear : ∀ t ω, c1 t ω + c2 t ω = Y (ω t))
    (hrec : ∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
      β₁ / (β₂ * ls_xiY p1 Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω))
    (hgap : ls_xiLimit (fun s ↦ μ.real {s}) p1 Y γ < log (β₁ / β₂)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ c1 t ω / c2 t ω) atTop atTop := by
  have hc1Y : ∀ t ω, c1 t ω ≤ Y (ω t) := fun t ω ↦ by
    linarith [hclear t ω, hc2 t ω]
  filter_upwards [ls_beker_chattopadhyay μ hY hp1 hγ hβ₁ hβ₂ c1 c2 hc1 hc2 hc1Y hrec hgap]
    with ω hω
  obtain ⟨smin, -, hsmin⟩ := exists_min_image univ Y ⟨ω 0, mem_univ _⟩
  have h0 : Tendsto (fun t ↦ c2 t ω) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hω.2, Eventually.of_forall fun t ↦ hc2 t ω⟩
  have hinv : Tendsto (fun t ↦ Y smin * (c2 t ω)⁻¹ + -1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop (hY smin))
  refine tendsto_atTop_mono (fun t ↦ ?_) hinv
  have hc2t := hc2 t ω
  have e : c1 t ω / c2 t ω = Y (ω t) * (c2 t ω)⁻¹ + -1 := by
    rw [← hclear t ω]; field_simp; ring
  rw [e]
  have := hsmin (ω t) (mem_univ _)
  have : Y smin * (c2 t ω)⁻¹ ≤ Y (ω t) * (c2 t ω)⁻¹ :=
    mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hc2t.le)
  linarith

/-- LS, p. 301: with equal discount factors `β₁ = β₂` and consumer 1 holding the true beliefs,
`γ ≠ 1` and a non-constant endowment, consumer 2's consumption vanishes with probability one
(whatever consumer 2 believes). -/
theorem ls_bc_true_beliefs (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ∀ s, 0 < μ.real {s}) {Y : S → ℝ} (hY : ∀ s, 0 < Y s) (hnc : ∃ s s', Y s ≠ Y s')
    {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hβ : 0 < β) (c1 c2 : ℕ → (ℕ → S) → ℝ)
    (hc1 : ∀ t ω, 0 < c1 t ω) (hc2 : ∀ t ω, 0 < c2 t ω) (hc1Y : ∀ t ω, c1 t ω ≤ Y (ω t))
    (hrec : ∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
      β / (β * ls_xiY (fun s ↦ μ.real {s}) Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun t ↦ c2 t ω) atTop (𝓝 0) := by
  have hgap : ls_xiLimit (fun s ↦ μ.real {s}) (fun s ↦ μ.real {s}) Y γ < log (β / β) := by
    rw [div_self hβ.ne', log_one]
    exact ls_xiLimit_true_neg hμ (ls_sum_measureReal_singleton μ) hY hnc hγ1
  filter_upwards [ls_beker_chattopadhyay μ hY hμ hγ hβ hβ c1 c2 hc1 hc2 hc1Y hrec hgap]
    with ω hω
  exact hω.2

/-- LS, p. 301: there is `δ > 0` such that consumer 2's consumption vanishes almost surely
whenever consumer 1's beliefs are within `δ` of the truth and consumer 1 is at most marginally
less patient, `log(β₁/β₂) > −δ` (so possibly `β₁ < β₂` and `π¹ ≠ π`). -/
theorem ls_bc_near (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ∀ s, 0 < μ.real {s}) {Y : S → ℝ} (hY : ∀ s, 0 < Y s) (hnc : ∃ s s', Y s ≠ Y s')
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    ∃ δ > 0, ∀ p1 : S → ℝ, (∀ s, 0 < p1 s) → (∀ s, |p1 s - μ.real {s}| < δ) →
      ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ → -δ < log (β₁ / β₂) →
      ∀ c1 c2 : ℕ → (ℕ → S) → ℝ, (∀ t ω, 0 < c1 t ω) → (∀ t ω, 0 < c2 t ω) →
      (∀ t ω, c1 t ω ≤ Y (ω t)) →
      (∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
        β₁ / (β₂ * ls_xiY p1 Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω)) →
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun t ↦ c2 t ω) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hnear⟩ :=
    ls_xiLimit_near_neg hμ (ls_sum_measureReal_singleton μ) hY hnc hγ1
  refine ⟨δ, hδ, fun p1 hp1 hclose β₁ β₂ hβ₁ hβ₂ hβ c1 c2 hc1 hc2 hc1Y hrec ↦ ?_⟩
  have hgap : ls_xiLimit (fun s ↦ μ.real {s}) p1 Y γ < log (β₁ / β₂) :=
    (hnear p1 hclose).trans hβ
  filter_upwards [ls_beker_chattopadhyay μ hY hp1 hγ hβ₁ hβ₂ c1 c2 hc1 hc2 hc1Y hrec hgap]
    with ω hω
  exact hω.2

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The hypotheses of `ls_beker_chattopadhyay` are satisfiable: `c¹_t = Y(s_t)/2` and
`c²_t = [c¹_t]^γ / Π_{j<t} β₁/(β₂ ξ¹(s_{j+1}))` are positive, `c¹_t ≤ Y(s_t)`, and they obey
the recursion (8.C.13). -/
theorem ls_bc_instance {Y p1 : S → ℝ} (hY : ∀ s, 0 < Y s) (hp1 : ∀ s, 0 < p1 s)
    {γ β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    ∃ c1 c2 : ℕ → (ℕ → S) → ℝ, (∀ t ω, 0 < c1 t ω) ∧ (∀ t ω, 0 < c2 t ω) ∧
      (∀ t ω, c1 t ω ≤ Y (ω t)) ∧
      ∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
        β₁ / (β₂ * ls_xiY p1 Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω) := by
  set R : ℕ → (ℕ → S) → ℝ := fun t ω ↦
    ∏ j ∈ range t, β₁ / (β₂ * ls_xiY p1 Y γ (ω (j + 1)))
  have hR : ∀ t ω, 0 < R t ω := fun t ω ↦ prod_pos fun j _ ↦
    div_pos hβ₁ (mul_pos hβ₂ (ls_xiY_pos hp1 hY γ _))
  set c1 : ℕ → (ℕ → S) → ℝ := fun t ω ↦ Y (ω t) / 2
  have hc1 : ∀ t ω, 0 < c1 t ω := fun t ω ↦ half_pos (hY _)
  have hratio : ∀ t ω, c1 t ω ^ γ / (c1 t ω ^ γ / R t ω) = R t ω := fun t ω ↦ by
    have := rpow_pos_of_pos (hc1 t ω) γ
    have := hR t ω
    field_simp
  refine ⟨c1, fun t ω ↦ c1 t ω ^ γ / R t ω, hc1,
    fun t ω ↦ div_pos (rpow_pos_of_pos (hc1 t ω) _) (hR t ω),
    fun t ω ↦ by simp only [c1]; linarith [hY (ω t)], fun t ω ↦ ?_⟩
  rw [hratio, hratio]
  simp only [R, prod_range_succ]
  ring

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Appendix C.3: "beneficial" market incompleteness

Ljungqvist and Sargent (LS), Chapter 8, Appendix C.3, pp. 301–304.

Both consumers have logarithmic utility and the same discount factor `β`; the single asset pays
the aggregate endowment; consumer 2 owns `Y₀` at date 0 and consumer 1 owns `Y_t` for `t ≥ 1`.

* Complete markets with correct beliefs: the Arrow–Debreu prices (8.C.15)
  `q⁰_t = βᵗ π_t [λᵢY_t]⁻¹/[λᵢY₀]⁻¹ = βᵗ π_t Y₀/Y_t` (`eq_8_C_15`), the date-`t` value of the
  endowment `Σ_{sᵗ} q⁰_t Y_t = βᵗ Y₀` (`ls_date_value`), and the wealth shares (8.C.16)
  `λ₂ = Y₀/(Y₀ + Σ_{t≥1} Σ_{sᵗ} q⁰_t Y_t) = 1 − β`, `λ₁ = β` (`eq_8_C_16`).
* Incomplete markets: consumer 2's Euler equation (8.C.6) at the conjectured shares gives
  `p_t = βY_t` (8.C.17) (`eq_8_C_17`); then `b²_{t+1} = βa²_t/p_t = 1` and `a²_{t+1} = Y_{t+1}`
  (`ls_beneficial_asset`), and the conjectured allocation `(c¹, c²) = (βY, (1−β)Y)` with
  `b² = 1 = −b¹` satisfies both consumers' Euler equations whatever their beliefs (footnote 23),
  both budget constraints and market clearing at every node (`ls_beneficial_node`,
  `ls_beneficial_date0`). So the incomplete-markets allocation equals the complete-markets one
  with correct beliefs, `c²/c¹ = (1−β)/β` constant.
-/

namespace LS.CompleteMarkets

open Finset

/-- LS, (8.C.15), p. 302: with logarithmic utility and constant consumption shares `λᵢY_t`, the
Arrow–Debreu prices with numeraire date-0 consumption are
`q⁰_t = βᵗ π_t [λᵢY_t]⁻¹ / [λᵢY₀]⁻¹ = βᵗ π_t Y₀ / Y_t`. -/
theorem eq_8_C_15 {β pt lam Y0 Yt : ℝ} {t : ℕ} (hlam : 0 < lam) (hY0 : 0 < Y0) (hYt : 0 < Yt) :
    β ^ t * pt * ((lam * Yt)⁻¹ / (lam * Y0)⁻¹) = β ^ t * pt * (Y0 / Yt) := by
  congr 1
  field_simp

/-- LS, p. 302: the value at the prices (8.C.15) of the date-`t` endowment is
`Σ_{sᵗ} q⁰_t(sᵗ) Y_t(sᵗ) = βᵗ Y₀`, because `Σ_{sᵗ} π_t(sᵗ) = 1`. -/
theorem ls_date_value {H : Type*} [Fintype H] {β Y0 : ℝ} (t : ℕ) {pt Yt : H → ℝ}
    (hpt1 : ∑ h, pt h = 1) (hYt : ∀ h, 0 < Yt h) :
    ∑ h, β ^ t * pt h * (Y0 / Yt h) * Yt h = β ^ t * Y0 := by
  have e : ∀ h, β ^ t * pt h * (Y0 / Yt h) * Yt h = β ^ t * Y0 * pt h := fun h ↦ by
    have := (hYt h).ne'; field_simp
  simp only [e, ← mul_sum, hpt1, mul_one]

/-- LS, (8.C.16), p. 302: consumer 1's wealth `Σ_{t≥1} Σ_{sᵗ} q⁰_t Y_t = βY₀/(1−β)`, so consumer
2's share of aggregate wealth is `λ₂ = Y₀/(Y₀ + βY₀/(1−β)) = 1 − β`, and consumer 1's is
`λ₁ = β`. Histories of date `t` form a finite type `H t` with probabilities `pt t` summing to one
and endowments `Y t > 0`. -/
theorem eq_8_C_16 {H : ℕ → Type*} [∀ t, Fintype (H t)] {β Y0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hY0 : 0 < Y0) (pt Y : ∀ t, H t → ℝ) (hpt1 : ∀ t, ∑ h, pt t h = 1)
    (hY : ∀ t h, 0 < Y t h) :
    (∑' t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) * Y (t + 1) h) =
        β * Y0 / (1 - β) ∧
      Y0 / (Y0 + ∑' t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) *
        Y (t + 1) h) = 1 - β ∧
      1 - Y0 / (Y0 + ∑' t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) *
        Y (t + 1) h) = β := by
  have h1β : 0 < 1 - β := by linarith
  have hw : (∑' t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) * Y (t + 1) h) =
      β * Y0 / (1 - β) := by
    have e : ∀ t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) * Y (t + 1) h =
        β * Y0 * β ^ t := fun t ↦ by
      rw [ls_date_value (t + 1) (hpt1 (t + 1)) (hY (t + 1)), pow_succ]; ring
    simp only [e]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_mul_inv]
  refine ⟨hw, ?_, ?_⟩ <;> rw [hw]
  · field_simp; ring
  · have : Y0 / (Y0 + β * Y0 / (1 - β)) = 1 - β := by field_simp; ring
    rw [this]; ring

/-- LS, (8.C.17), p. 303: consumer 2's Euler equation (8.C.6) at the conjectured consumption
`c² = λ₂Y` gives the asset price `p_t = β Y_{t+1}(s̃)[λ₂Y_{t+1}(s̃)]⁻¹ / [λ₂Y_t]⁻¹ = βY_t`. -/
theorem eq_8_C_17 {β lam2 Yt Yn : ℝ} (hlam : 0 < lam2) (hYt : 0 < Yt) (hYn : 0 < Yn) :
    β * (Yn * (lam2 * Yn)⁻¹) / (lam2 * Yt)⁻¹ = β * Yt := by
  field_simp

/-- LS, p. 303: at the price `p_t = βY_t`, consumer 2's rule (8.C.5b) buys
`b²_{t+1} = βa²_t/p_t = 1` unit when `a²_t = Y_t`, so next period's wealth (8.C.3) is
`a²_{t+1} = μ_{t+1} b²_{t+1} + 0 = Y_{t+1}`, and consumption (8.C.5a) is `(1−β)Y_t`. -/
theorem ls_beneficial_asset {β Yt Yn : ℝ} (hβ : 0 < β) (hYt : 0 < Yt) :
    β * Yt / (β * Yt) = 1 ∧ Yn * (β * Yt / (β * Yt)) + 0 = Yn ∧
      Yt - β * Yt * (β * Yt / (β * Yt)) = (1 - β) * Yt := by
  have h : β * Yt / (β * Yt) = 1 := div_self (mul_pos hβ hYt).ne'
  refine ⟨h, by rw [h]; ring, by rw [h]; ring⟩

variable {S : Type*} [Fintype S]

/-- LS, pp. 302–303 and footnote 23: at a node with endowment `Y_t > 0` and successor endowments
`Y' > 0`, the conjectured allocation `c¹ = βY`, `c² = (1−β)Y`, holdings `b² = 1`, `b¹ = −1` and
price `p = βY_t` satisfy, for any beliefs `q₁, q₂` of the two consumers (summing to one):
consumer 2's Euler equation (8.C.4) (`γ = 1`), consumer 1's Euler equation (`γ = 1`), the budget
constraints (8.C.2)–(8.C.3) of both consumers for `t ≥ 1` (consumer 1 owns `Y_t`, consumer 2 has
wealth `a² = Y_t · 1`), and market clearing (8.C.7). -/
theorem ls_beneficial_node {β Yt : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hYt : 0 < Yt)
    {q1 q2 Y' : S → ℝ} (hq1 : ∑ s, q1 s = 1) (hq2 : ∑ s, q2 s = 1) (hY' : ∀ s, 0 < Y' s) :
    β * Yt = β * (∑ s, q2 s * Y' s * ((1 - β) * Y' s)⁻¹) / ((1 - β) * Yt)⁻¹ ∧
      β * Yt = β * (∑ s, q1 s * Y' s * (β * Y' s)⁻¹) / (β * Yt)⁻¹ ∧
      (1 - β) * Yt + β * Yt * 1 = Yt * 1 + 0 ∧
      β * Yt + β * Yt * (-1) = Yt * (-1) + Yt ∧
      β * Yt + (1 - β) * Yt = Yt := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have e2 : ∀ s, q2 s * Y' s * ((1 - β) * Y' s)⁻¹ = q2 s * (1 - β)⁻¹ := fun s ↦ by
    have := (hY' s).ne'; field_simp
  have e1 : ∀ s, q1 s * Y' s * (β * Y' s)⁻¹ = q1 s * β⁻¹ := fun s ↦ by
    have := (hY' s).ne'; have := hβ0.ne'; field_simp
  simp only [e1, e2, ← sum_mul, hq1, hq2, one_mul]
  refine ⟨?_, ?_, by ring, by ring, by ring⟩
  · field_simp
  · have := hβ0.ne'; field_simp

/-- LS, p. 303: at date 0 consumer 2 owns the whole endowment, `a²₀ = Y₀`, and consumes
`(1−β)Y₀ = λ₂Y₀` by (8.C.5a); consumer 1 has no wealth and consumes `βY₀` by selling one unit of
the asset at `p₀ = βY₀`, so `c¹₀ + p₀ b¹₁ = 0` and `c¹₀ + c²₀ = Y₀`. -/
theorem ls_beneficial_date0 {β Y0 : ℝ} (hβ : 0 < β) (hY0 : 0 < Y0) :
    Y0 - β * Y0 * (β * Y0 / (β * Y0)) = (1 - β) * Y0 ∧
      β * Y0 + β * Y0 * (-1) = 0 ∧ β * Y0 + (1 - β) * Y0 = Y0 := by
  rw [div_self (mul_pos hβ hY0).ne']
  refine ⟨by ring, by ring, by ring⟩

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 8.1 and 8.2: family economics

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.1–8.2, pp. 304–305.

Both exercises are the static problem: maximise `λ₁ log c₁ + λ₂ (log c₂ − n₂)` subject to
`c₁ + c₂ ≤ a n₂ + b`, `n₂ ≥ 0`, where `a > 0` is the productivity of person 2's labour and `b > 0`
the endowment of person 1. Exercise 8.1 is `a = 1`, `b = s`; Exercise 8.2 is `a = s`, `b = 1`.
We solve the general problem once and specialise.

* (a) The Lagrangian `ls_familyLagrangian` and its first-order conditions at the candidate
  (`exercise_8_1_a`).
* (b) The interior solution `c₁ = aλ₁/λ₂`, `c₂ = a`, `n₂ = λ₁/λ₂ + 1 − b/a`, multiplier
  `μ = λ₂/a`, optimal whenever `bλ₂ ≤ a(λ₁ + λ₂)` (`ls_family_interior`, `exercise_8_1_b`,
  `exercise_8_2_b`); otherwise the corner `n₂ = 0`, `cᵢ = λᵢ b/(λ₁ + λ₂)` is optimal
  (`ls_family_corner`).
* (c) The multiplier is the derivative of the optimal value with respect to the endowment `b`:
  the shadow price of the endowment of goods (`exercise_8_1_c`, `exercise_8_2_c`).
* (d)–(e) Decentralisation: with the wage `a` (goods per unit of labour), person 1 owning the
  endowment and transferring `τ` to person 2, person 2's problem is solved by `c₂ = a`,
  `n₂ = 1 − τ/a` (`ls_family_worker_opt`); markets clear; the transfer `τ = b − aλ₁/λ₂` supports
  the Pareto allocation with weights `λ` (`ls_family_decentralise`), and with no transfer the
  equilibrium is the Pareto allocation with `λ₁/λ₂ = b/a` (`exercise_8_1_e`, `exercise_8_2_e`).
* (f) Exercise 8.1: `n₂ = λ₁/λ₂ + 1 − s` falls one for one with `s` (`exercise_8_1_f`);
  Exercise 8.2: `n₂ = λ₁/λ₂ + 1 − 1/s` rises with `s` (`exercise_8_2_f`).

Corrections. Exercise 8.1 says "Person 2 has no labor but is endowed with `s` units", but `n₂` is
person 2's labour; the endowment belongs to person 1 (as in Exercise 8.2). Exercise 8.2 says
"Preferences are identical with those described in exercise 8.25"; it means Exercise 8.1. Labour
must be nonnegative, `n₂ ≥ 0`; the book's interior solution needs `bλ₂ ≤ a(λ₁ + λ₂)`.
-/

namespace LS.CompleteMarkets

open Real

/-- The tangent-line bound for the logarithm, `log x ≤ log y + x/y − 1`. -/
theorem ls_ex1_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x ≤ log y + x / y - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith

/-- The family's welfare `λ₁ log c₁ + λ₂ (log c₂ − n₂)`. -/
noncomputable def ls_familyW (lam1 lam2 c1 c2 n2 : ℝ) : ℝ :=
  lam1 * log c1 + lam2 * (log c2 - n2)

/-- LS, Exercise 8.1(a), p. 304: the Lagrangian of the family's Pareto problem with feasibility
`c₁ + c₂ ≤ a n₂ + b`. -/
noncomputable def ls_familyLagrangian (lam1 lam2 a b c1 c2 n2 mu : ℝ) : ℝ :=
  ls_familyW lam1 lam2 c1 c2 n2 + mu * (a * n2 + b - c1 - c2)

/-- LS, Exercise 8.1(a)–(b), p. 304: at `c₁ = aλ₁/λ₂`, `c₂ = a`, multiplier `μ = λ₂/a`, the three
partial derivatives of the Lagrangian vanish (in `c₁`, `c₂`, `n₂`), and the constraint binds at
`n₂ = λ₁/λ₂ + 1 − b/a`. -/
theorem exercise_8_1_a {lam1 lam2 a b : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (ha : 0 < a)
    (c1 c2 n2 : ℝ) :
    HasDerivAt (fun x ↦ ls_familyLagrangian lam1 lam2 a b x c2 n2 (lam2 / a)) 0
        (a * lam1 / lam2) ∧
      HasDerivAt (fun x ↦ ls_familyLagrangian lam1 lam2 a b c1 x n2 (lam2 / a)) 0 a ∧
      HasDerivAt (fun x ↦ ls_familyLagrangian lam1 lam2 a b c1 c2 x (lam2 / a)) 0 n2 ∧
      a * lam1 / lam2 + a = a * (lam1 / lam2 + 1 - b / a) + b := by
  have hc : a * lam1 / lam2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (((hasDerivAt_log hc).const_mul lam1).add_const (lam2 * (log c2 - n2))).add
      (((hasDerivAt_id (a * lam1 / lam2)).const_sub (a * n2 + b)).sub_const c2 |>.const_mul
        (lam2 / a))
    convert h using 1
    · funext x; simp only [ls_familyLagrangian, ls_familyW, Pi.add_apply, id]
    · field_simp; ring
  · have h := ((((hasDerivAt_log ha.ne').sub_const n2).const_mul lam2).const_add
      (lam1 * log c1)).add
      ((((hasDerivAt_id a).const_sub (a * n2 + b - c1))).const_mul (lam2 / a))
    convert h using 1
    · funext x; simp only [ls_familyLagrangian, ls_familyW, Pi.add_apply, id]
    · field_simp; ring
  · have h := ((((hasDerivAt_id n2).const_sub (log c2)).const_mul lam2).const_add
      (lam1 * log c1)).add (((hasDerivAt_id n2).const_mul a).add_const (b - c1 - c2) |>.const_mul
        (lam2 / a))
    convert h using 1
    · funext x; simp only [ls_familyLagrangian, ls_familyW, Pi.add_apply, id]; ring
    · field_simp; ring
  · field_simp; ring

/-- LS, Exercise 8.1(b), p. 304, general form: if `bλ₂ ≤ a(λ₁ + λ₂)`, the allocation
`c₁ = aλ₁/λ₂`, `c₂ = a`, `n₂ = λ₁/λ₂ + 1 − b/a` is feasible (with `n₂ ≥ 0` and a binding
constraint) and attains at least the welfare of every feasible allocation. -/
theorem ls_family_interior {lam1 lam2 a b : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (ha : 0 < a)
    (hint : b * lam2 ≤ a * (lam1 + lam2)) :
    0 ≤ lam1 / lam2 + 1 - b / a ∧
      a * lam1 / lam2 + a = a * (lam1 / lam2 + 1 - b / a) + b ∧
      ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ a * n2 + b →
        ls_familyW lam1 lam2 c1 c2 n2 ≤
          ls_familyW lam1 lam2 (a * lam1 / lam2) a (lam1 / lam2 + 1 - b / a) := by
  refine ⟨?_, by field_simp; ring, ?_⟩
  · have e : lam1 / lam2 + 1 - b / a = (a * (lam1 + lam2) - b * lam2) / (a * lam2) := by
      field_simp
    rw [e]; exact div_nonneg (by linarith) (by positivity)
  · intro c1 c2 n2 hc1 hc2 _ hf
    have hA : 0 < a * lam1 / lam2 := by positivity
    have e1 := ls_ex1_log_le hc1 hA
    have e2 := ls_ex1_log_le hc2 ha
    have k1 : lam1 * (c1 / (a * lam1 / lam2)) = lam2 / a * c1 := by field_simp
    have k2 : lam2 * (c2 / a) = lam2 / a * c2 := by ring
    have k3 : lam2 / a * (a * n2) = lam2 * n2 := by field_simp
    have k4 : lam2 / a * b = lam2 * (b / a) := by ring
    have hmu : 0 ≤ lam2 / a := by positivity
    simp only [ls_familyW]
    have := mul_le_mul_of_nonneg_left e1 h1.le
    have := mul_le_mul_of_nonneg_left e2 h2.le
    have := mul_le_mul_of_nonneg_left hf hmu
    have k6 : lam2 * (lam1 / lam2) = lam1 := by field_simp
    have f1 : lam1 * (log (a * lam1 / lam2) + c1 / (a * lam1 / lam2) - 1) =
        lam1 * log (a * lam1 / lam2) + lam2 / a * c1 - lam1 := by rw [← k1]; ring
    have f2 : lam2 * (log a + c2 / a - 1) = lam2 * log a + lam2 / a * c2 - lam2 := by ring
    have f3 : lam2 / a * (a * n2 + b) = lam2 * n2 + lam2 * (b / a) := by rw [← k3, ← k4]; ring
    have f4 : lam2 * (log a - (lam1 / lam2 + 1 - b / a)) =
        lam2 * log a - lam1 - lam2 + lam2 * (b / a) := by
      rw [mul_sub, mul_sub, mul_add, k6]; ring
    rw [f4]
    nlinarith

/-- LS, Exercise 8.1(b), p. 304, the corner: if `bλ₂ ≥ a(λ₁ + λ₂)`, then `n₂ = 0`,
`cᵢ = λᵢ b/(λ₁ + λ₂)` (multiplier `μ = (λ₁ + λ₂)/b ≤ λ₂/a`) is optimal. -/
theorem ls_family_corner {lam1 lam2 a b : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (hb : 0 < b)
    (hcorner : a * (lam1 + lam2) ≤ b * lam2) :
    ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ a * n2 + b →
      ls_familyW lam1 lam2 c1 c2 n2 ≤
        ls_familyW lam1 lam2 (lam1 * b / (lam1 + lam2)) (lam2 * b / (lam1 + lam2)) 0 := by
  intro c1 c2 n2 hc1 hc2 hn hf
  have hs : 0 < lam1 + lam2 := by linarith
  have hA : 0 < lam1 * b / (lam1 + lam2) := by positivity
  have hB : 0 < lam2 * b / (lam1 + lam2) := by positivity
  have e1 := mul_le_mul_of_nonneg_left (ls_ex1_log_le hc1 hA) h1.le
  have e2 := mul_le_mul_of_nonneg_left (ls_ex1_log_le hc2 hB) h2.le
  set mu := (lam1 + lam2) / b with hmu
  have k1 : lam1 * (c1 / (lam1 * b / (lam1 + lam2))) = mu * c1 := by rw [hmu]; field_simp
  have k2 : lam2 * (c2 / (lam2 * b / (lam1 + lam2))) = mu * c2 := by rw [hmu]; field_simp
  have hmu0 : 0 ≤ mu := by positivity
  have hmua : mu * a ≤ lam2 := by
    rw [hmu, div_mul_eq_mul_div, div_le_iff₀ hb]; linarith
  have hf' := mul_le_mul_of_nonneg_left hf hmu0
  have hmub : mu * b = lam1 + lam2 := by rw [hmu]; field_simp
  simp only [ls_familyW]
  nlinarith [mul_le_mul_of_nonneg_right hmua hn]

/-- LS, Exercise 8.1(b), p. 304, Exercise 8.1 itself (`a = 1`, `b = s`): if `s ≤ 1 + λ₁/λ₂`, the
optimum is `c₁ = λ₁/λ₂`, `c₂ = 1`, `n₂ = λ₁/λ₂ + 1 − s`, with multiplier `λ₂`. -/
theorem exercise_8_1_b {lam1 lam2 s : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2)
    (hs : s * lam2 ≤ lam1 + lam2) :
    ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ n2 + s →
      ls_familyW lam1 lam2 c1 c2 n2 ≤
        ls_familyW lam1 lam2 (lam1 / lam2) 1 (lam1 / lam2 + 1 - s) := by
  intro c1 c2 n2 hc1 hc2 hn hf
  have h := (ls_family_interior h1 h2 one_pos (b := s) (by linarith)).2.2 c1 c2 n2 hc1 hc2 hn
    (by linarith)
  simpa using h

/-- LS, Exercise 8.2(b), p. 305 (`a = s`, `b = 1`): if `λ₂ ≤ s(λ₁ + λ₂)`, the optimum is
`c₁ = sλ₁/λ₂`, `c₂ = s`, `n₂ = λ₁/λ₂ + 1 − 1/s`, with multiplier `λ₂/s`. -/
theorem exercise_8_2_b {lam1 lam2 s : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (hs0 : 0 < s)
    (hs : lam2 ≤ s * (lam1 + lam2)) :
    ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ s * n2 + 1 →
      ls_familyW lam1 lam2 c1 c2 n2 ≤
        ls_familyW lam1 lam2 (s * lam1 / lam2) s (lam1 / lam2 + 1 - 1 / s) :=
  (ls_family_interior h1 h2 hs0 (b := 1) (by linarith)).2.2

/-- The optimal value of the interior problem as a function of the endowment `b`. -/
noncomputable def ls_familyValue (lam1 lam2 a b : ℝ) : ℝ :=
  ls_familyW lam1 lam2 (a * lam1 / lam2) a (lam1 / lam2 + 1 - b / a)

/-- LS, Exercise 8.1(c), p. 305: the multiplier `μ = λ₂/a` is the derivative of the optimal
value with respect to the endowment `b`, i.e. the shadow price of a unit of the endowed good. -/
theorem exercise_8_1_c (lam1 lam2 : ℝ) {a : ℝ} (b : ℝ) :
    HasDerivAt (ls_familyValue lam1 lam2 a) (lam2 / a) b := by
  have h := (((hasDerivAt_id b).div_const a).const_sub (lam1 / lam2 + 1)).const_sub (log a)
    |>.const_mul lam2 |>.const_add (lam1 * log (a * lam1 / lam2))
  convert h using 1
  · funext x; simp [ls_familyValue, ls_familyW]
  · ring

/-- LS, Exercise 8.2(c), p. 305: with `a = s`, `b = 1`, the shadow price of the good is `λ₂/s`. -/
theorem exercise_8_2_c (lam1 lam2 s : ℝ) :
    HasDerivAt (ls_familyValue lam1 lam2 s) (lam2 / s) 1 :=
  exercise_8_1_c lam1 lam2 1

/-- LS, Exercise 8.1(d)–(e), p. 305, the worker: with wage `a` and a lump-sum transfer
`τ ≤ a`, person 2's problem `max log c₂ − n₂` s.t. `c₂ ≤ a n₂ + τ`, `n₂ ≥ 0` is solved by
`c₂ = a`, `n₂ = 1 − τ/a`. -/
theorem ls_family_worker_opt {a τ : ℝ} (ha : 0 < a) (hτ : τ ≤ a) :
    0 ≤ 1 - τ / a ∧ a = a * (1 - τ / a) + τ ∧
      ∀ c2 n2 : ℝ, 0 < c2 → c2 ≤ a * n2 + τ → log c2 - n2 ≤ log a - (1 - τ / a) := by
  refine ⟨?_, by field_simp; ring, ?_⟩
  · have : τ / a ≤ 1 := (div_le_one ha).mpr hτ
    linarith
  · intro c2 n2 hc2 hb
    have e := ls_ex1_log_le hc2 ha
    have : c2 / a ≤ n2 + τ / a := by
      rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']; linarith
    linarith

/-- LS, Exercise 8.1(d)–(e), p. 305: the competitive economy. Person 1 owns the endowment `b`,
person 2 owns its labour, the wage is `a`, and person 1 transfers `τ = b − aλ₁/λ₂` to person 2.
Person 1 consumes `b − τ = aλ₁/λ₂`, person 2 chooses `c₂ = a`, `n₂ = 1 − τ/a`; the goods market
clears and the allocation is the Pareto optimum of `ls_family_interior`. -/
theorem ls_family_decentralise {lam1 lam2 a b : ℝ} (h2 : 0 < lam2) (ha : 0 < a)
    (hint : b * lam2 ≤ a * (lam1 + lam2)) :
    let τ := b - a * lam1 / lam2
    τ ≤ a ∧ b - τ = a * lam1 / lam2 ∧ 1 - τ / a = lam1 / lam2 + 1 - b / a ∧
      (b - τ) + a = a * (1 - τ / a) + b := by
  intro τ
  refine ⟨?_, by ring, ?_, ?_⟩
  · change b - a * lam1 / lam2 ≤ a
    have e : a + a * lam1 / lam2 = a * (lam1 + lam2) / lam2 := by field_simp; ring
    have : b ≤ a * (lam1 + lam2) / lam2 := (le_div_iff₀ h2).mpr hint
    linarith
  · change 1 - (b - a * lam1 / lam2) / a = lam1 / lam2 + 1 - b / a
    field_simp; ring
  · change (b - (b - a * lam1 / lam2)) + a = a * (1 - (b - a * lam1 / lam2) / a) + b
    field_simp; ring

/-- LS, Exercise 8.1(e), p. 305: with no transfer (person 1 owns `s`, wage `1`), the competitive
equilibrium is `c₁ = s`, `c₂ = 1`, `n₂ = 1`; it is the Pareto optimum for weights with
`λ₁/λ₂ = s`. -/
theorem exercise_8_1_e {s : ℝ} (hs : 0 < s) :
    (∀ c2 n2 : ℝ, 0 < c2 → c2 ≤ 1 * n2 + 0 → log c2 - n2 ≤ log 1 - (1 - 0 / 1)) ∧
      s + 1 = 1 * 1 + s ∧
      ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ n2 + s →
        ls_familyW s 1 c1 c2 n2 ≤ ls_familyW s 1 s 1 1 := by
  refine ⟨(ls_family_worker_opt one_pos zero_le_one).2.2, by ring, ?_⟩
  intro c1 c2 n2 hc1 hc2 hn hf
  have h := exercise_8_1_b hs one_pos (by linarith) c1 c2 n2 hc1 hc2 hn hf
  simpa using h

/-- LS, Exercise 8.2(e), p. 305: with no transfer (household 1 owns one unit, wage `s`), the
competitive equilibrium is `c₁ = 1`, `c₂ = s`, `n₂ = 1`; it is the Pareto optimum for
`λ₁/λ₂ = 1/s`. -/
theorem exercise_8_2_e {s : ℝ} (hs : 0 < s) :
    (∀ c2 n2 : ℝ, 0 < c2 → c2 ≤ s * n2 + 0 → log c2 - n2 ≤ log s - (1 - 0 / s)) ∧
      1 + s = s * 1 + 1 ∧
      ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ s * n2 + 1 →
        ls_familyW 1 s c1 c2 n2 ≤ ls_familyW 1 s 1 s 1 := by
  refine ⟨(ls_family_worker_opt hs hs.le).2.2, by ring, ?_⟩
  intro c1 c2 n2 hc1 hc2 hn hf
  have h := (ls_family_interior one_pos hs hs (b := 1) (by nlinarith)).2.2 c1 c2 n2 hc1 hc2 hn hf
  have e1 : s * 1 / s = 1 := by field_simp
  have e2 : 1 / s + 1 - 1 / s = 1 := by ring
  rwa [e1, e2] at h

/-- LS, Exercise 8.1(f), p. 305: in the interior region the optimal labour supply
`n₂(s) = λ₁/λ₂ + 1 − s` falls one for one with the endowment `s` (derivative `−1`); it is
antitone on `s ≤ 1 + λ₁/λ₂`. -/
theorem exercise_8_1_f (lam1 lam2 s : ℝ) :
    HasDerivAt (fun x ↦ lam1 / lam2 + 1 - x) (-1) s ∧
      Antitone fun x : ℝ ↦ lam1 / lam2 + 1 - x :=
  ⟨by simpa using (hasDerivAt_id s).const_sub (lam1 / lam2 + 1),
    fun _ _ h ↦ by simp only; linarith⟩

/-- LS, Exercise 8.2(f), p. 305: in the interior region the optimal labour supply
`n₂(s) = λ₁/λ₂ + 1 − 1/s` rises with the productivity `s` (derivative `1/s² > 0`). -/
theorem exercise_8_2_f (lam1 lam2 : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x ↦ lam1 / lam2 + 1 - 1 / x) (1 / s ^ 2) s ∧
      StrictMonoOn (fun x : ℝ ↦ lam1 / lam2 + 1 - 1 / x) (Set.Ioi 0) := by
  refine ⟨?_, fun x hx y hy hxy ↦ ?_⟩
  · have h := ((hasDerivAt_inv hs.ne').const_sub (lam1 / lam2 + 1))
    convert h using 1
    · funext x; simp [one_div]
    · simp [one_div]
  · simp only
    have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
    linarith

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 8.3: existence of a representative consumer

Ljungqvist and Sargent (LS), Chapter 8, Exercise 8.3, pp. 305–306.

Consumers have one-period utilities `u`, `w`, increasing, strictly concave and differentiable on
`(0, ∞)`; the planner with weight `θ ∈ (0, 1)` solves
`v_θ(c) = max θ u(c₁) + (1 − θ) w(c₂)` subject to `c₁ + c₂ = c`.

We take an interior Pareto optimal allocation `c ↦ (c₁(c), c − c₁(c))` characterised by the
first-order condition `θ u'(c₁) = (1 − θ) w'(c₂)` (the book's starting point) and prove:

* the first-order condition gives the maximum: `v_θ(c) = θ u(c₁(c)) + (1 − θ) w(c₂(c))`
  (`exercise_8_3_max`, from the tangent-line inequality for concave functions
  `ls_concave_tangent`);
* `v_θ` is concave (`exercise_8_3_concave`);
* `v_θ'(c) = θ u'(c₁(c)) = (1 − θ) w'(c₂(c))` (`exercise_8_3_deriv`): the envelope argument,
  proved by squeezing `v_θ(c + h) − v_θ(c) − v_θ'(c) h` between `0` and a remainder of `u`.

Only concavity (not strict concavity) and differentiability of `u` and `w` are used; strict
concavity makes the maximiser unique but is not needed for the three claims.
-/

namespace LS.CompleteMarkets

open Set Filter Topology Asymptotics

/-- The tangent-line inequality: a concave function lies below its tangent,
`f y ≤ f x + f'(x) (y − x)` for `x, y ∈ S`. -/
theorem ls_concave_tangent {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) {x y f' : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f f' x) : f y ≤ f x + f' * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hf.slope_le_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at h
    linarith
  · simp
  · have h := hf.le_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    linarith

/-- The planner's value at the allocation `c₁ = c1 c`, `c₂ = c − c1 c`. -/
noncomputable def ls_repValue (θ : ℝ) (u w c1 : ℝ → ℝ) (c : ℝ) : ℝ :=
  θ * u (c1 c) + (1 - θ) * w (c - c1 c)

variable {θ : ℝ} {u w u' w' c1 : ℝ → ℝ}

/-- LS, Exercise 8.3, p. 305: if `0 < c₁ < c` satisfies `θ u'(c₁) = (1 − θ) w'(c − c₁)`, then
`c₁` maximises `θ u(x) + (1 − θ) w(c − x)` over `0 < x < c`, so the planner's value is
`v_θ(c) = θ u(c₁) + (1 − θ) w(c − c₁)`. -/
theorem exercise_8_3_max (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hw : ConcaveOn ℝ (Ioi 0) w) {c x : ℝ} (hc1 : 0 < c1 c) (hc2 : 0 < c - c1 c)
    (hdu : HasDerivAt u (u' (c1 c)) (c1 c)) (hdw : HasDerivAt w (w' (c - c1 c)) (c - c1 c))
    (hfoc : θ * u' (c1 c) = (1 - θ) * w' (c - c1 c)) (hx : 0 < x) (hxc : 0 < c - x) :
    θ * u x + (1 - θ) * w (c - x) ≤ ls_repValue θ u w c1 c := by
  have e1 := mul_le_mul_of_nonneg_left (ls_concave_tangent hu hc1 hx hdu) hθ0.le
  have e2 := mul_le_mul_of_nonneg_left (ls_concave_tangent hw hc2 (mem_Ioi.mpr hxc) hdw)
    (sub_nonneg.mpr hθ1.le)
  simp only [ls_repValue]
  have : θ * (u' (c1 c) * (x - c1 c)) + (1 - θ) * (w' (c - c1 c) * (c - x - (c - c1 c))) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hfoc]; ring
  nlinarith

/-- LS, Exercise 8.3, p. 305: the representative consumer's utility `v_θ` is concave on
`(0, ∞)`, given an interior Pareto optimal allocation at every `c > 0`. -/
theorem exercise_8_3_concave (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hw : ConcaveOn ℝ (Ioi 0) w) (hc1 : ∀ c, 0 < c → 0 < c1 c) (hc2 : ∀ c, 0 < c → 0 < c - c1 c)
    (hdu : ∀ c, 0 < c → HasDerivAt u (u' (c1 c)) (c1 c))
    (hdw : ∀ c, 0 < c → HasDerivAt w (w' (c - c1 c)) (c - c1 c))
    (hfoc : ∀ c, 0 < c → θ * u' (c1 c) = (1 - θ) * w' (c - c1 c)) :
    ConcaveOn ℝ (Ioi 0) (ls_repValue θ u w c1) := by
  refine ⟨convex_Ioi 0, fun c hc c' hc' a b ha hb hab ↦ ?_⟩
  have hc : (0 : ℝ) < c := hc
  have hc' : (0 : ℝ) < c' := hc'
  have hz : 0 < a • c + b • c' := by
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hc'
    · exact add_pos_of_pos_of_nonneg (smul_pos ha' hc) (smul_nonneg hb hc'.le)
  have hx : 0 < a • c1 c + b • c1 c' := by
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hc1 c' hc'
    · exact add_pos_of_pos_of_nonneg (smul_pos ha' (hc1 c hc)) (smul_nonneg hb (hc1 c' hc').le)
  have hy : 0 < a • (c - c1 c) + b • (c' - c1 c') := by
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hc2 c' hc'
    · exact add_pos_of_pos_of_nonneg (smul_pos ha' (hc2 c hc))
        (smul_nonneg hb (hc2 c' hc').le)
  have hyc : a • c + b • c' - (a • c1 c + b • c1 c') = a • (c - c1 c) + b • (c' - c1 c') := by
    simp only [smul_eq_mul]; ring
  have hmax := exercise_8_3_max hθ0 hθ1 hu hw (hc1 _ hz) (hc2 _ hz) (hdu _ hz) (hdw _ hz)
    (hfoc _ hz) hx (by rw [hyc]; exact hy)
  have cu := hu.2 (mem_Ioi.mpr (hc1 c hc)) (mem_Ioi.mpr (hc1 c' hc')) ha hb hab
  have cw := hw.2 (mem_Ioi.mpr (hc2 c hc)) (mem_Ioi.mpr (hc2 c' hc')) ha hb hab
  rw [hyc] at hmax
  simp only [ls_repValue, smul_eq_mul] at *
  have h1 := mul_le_mul_of_nonneg_left cu hθ0.le
  have h2 := mul_le_mul_of_nonneg_left cw (sub_nonneg.mpr hθ1.le)
  nlinarith

/-- LS, Exercise 8.3, p. 305: `v_θ'(c) = θ u'(c₁(c)) = (1 − θ) w'(c₂(c))`. -/
theorem exercise_8_3_deriv (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hw : ConcaveOn ℝ (Ioi 0) w) (hc1 : ∀ c, 0 < c → 0 < c1 c) (hc2 : ∀ c, 0 < c → 0 < c - c1 c)
    (hdu : ∀ c, 0 < c → HasDerivAt u (u' (c1 c)) (c1 c))
    (hdw : ∀ c, 0 < c → HasDerivAt w (w' (c - c1 c)) (c - c1 c))
    (hfoc : ∀ c, 0 < c → θ * u' (c1 c) = (1 - θ) * w' (c - c1 c)) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (ls_repValue θ u w c1) (θ * u' (c1 c)) c ∧
      θ * u' (c1 c) = (1 - θ) * w' (c - c1 c) := by
  refine ⟨?_, hfoc c hc⟩
  set x := c1 c
  set m := θ * u' x
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hu0 := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hdu c hc))
  refine IsBigO.trans_isLittleO (g := fun h ↦ u (x + h) - u x - h • u' x) ?_ hu0
  refine IsBigO.of_bound θ ?_
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), -x < h := Ioi_mem_nhds (by linarith [hc1 c hc])
  filter_upwards [hev] with h hh
  have hxh : 0 < x + h := by linarith
  have hch : 0 < c + h := by linarith [hc2 c hc]
  -- upper bound: `v(c + h) ≤ v(c) + m h`
  have hup : ls_repValue θ u w c1 (c + h) ≤ ls_repValue θ u w c1 c + m * h := by
    have e1 := mul_le_mul_of_nonneg_left
      (ls_concave_tangent hu (hc1 c hc) (hc1 _ hch) (hdu c hc)) hθ0.le
    have e2 := mul_le_mul_of_nonneg_left
      (ls_concave_tangent hw (hc2 c hc) (mem_Ioi.mpr (hc2 _ hch)) (hdw c hc))
      (sub_nonneg.mpr hθ1.le)
    have hf := hfoc c hc
    simp only [ls_repValue, m]
    have : θ * (u' x * (c1 (c + h) - x)) +
        (1 - θ) * (w' (c - x) * (c + h - c1 (c + h) - (c - x))) = θ * u' x * h := by
      rw [← mul_assoc, ← mul_assoc, hf]; ring
    nlinarith
  -- lower bound: `v(c + h) ≥ θ u(x + h) + (1 − θ) w(c − x)`
  have hlo := exercise_8_3_max hθ0 hθ1 hu hw (hc1 _ hch) (hc2 _ hch) (hdu _ hch) (hdw _ hch)
    (hfoc _ hch) hxh (by linarith [hc2 c hc] : 0 < c + h - (x + h))
  have hsimp : c + h - (x + h) = c - x := by ring
  rw [hsimp] at hlo
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have hV : ls_repValue θ u w c1 c = θ * u x + (1 - θ) * w (c - x) := rfl
  have hr := neg_abs_le (u (x + h) - u x - h * u' x)
  rw [abs_of_nonpos (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left hr hθ0.le]

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 8.5, 8.9 and 8.10: deterministic cyclical endowments and corners

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.5, 8.9, 8.10, pp. 307, 312–314.

Consumer optimality against a price system, over an arbitrary set `H` of dates (or date–history
nodes) with discount-probability weights `w` and prices `q`:

* logarithmic utility: if `w = μ q c*` (the first-order condition) then `c*` maximises
  `Σ w log c` subject to `Σ q c ≤ Σ q c*` (`ls_log_optimal`); zero weights are allowed (nodes a
  consumer believes impossible);
* linear utility: if `w ≤ μ q` with equality where `c* > 0`, then `c* ≥ 0` maximises `Σ w c`
  (`ls_linear_optimal`), the Kuhn–Tucker conditions with the corner `c ≥ 0`;
* concave utility with constant consumption and `q_t = βᵗ` (`ls_concave_const_optimal`).

Exercise 8.5 (endowments `1, 0, 0, 1, …` and `0, 1, 1, 0, …`): `q_t = βᵗ`, consumer 1 consumes
`1/(1 + β + β²)` and consumer 2 `(β + β²)/(1 + β + β²)` (`exercise_8_5_b`); a claim to `.05`
each period costs `.05/(1 − β)` (`exercise_8_5_c`).

Exercise 8.9 = 8.10(a)–(c) (linear type 1 with `y¹ = μ`, log type 2 with `y² = 0, α, 0, α, …`,
`α = μ(1 + β⁻¹)`): `q_t = βᵗ`, `c² = μ`, `c¹ = y²` (`exercise_8_9_b`); both time-0 wealths are
`μ/(1 − β)` (`exercise_8_9_c`); with sequential trading of one-period claims (price `β`) the
holdings are `a² = 0` in even and `−μ/β` in odd periods (`exercise_8_9_e`); the gross interest
rate is `1/β` in every period (`exercise_8_10_b`).

Exercise 8.10(d)–(e) (`α > μ(1 + β⁻¹)`): with `k = αβ/(1 + β) > μ`, consumer 1 consumes `0` in
even periods (a corner) and `μ + α − k` in odd periods, consumer 2 consumes `μ` and `k`, and the
prices are `q_t = βᵗ k/μ` (even `t`) and `βᵗ` (odd `t`) (`exercise_8_10_d`). The gross interest
rate is `k/(μβ) > 1/β` from even to odd periods and `μ/(kβ) < 1/β` from odd to even periods
(`exercise_8_10_e`): it is higher than in part (b) in one half of the periods and lower in the
other, with the same two-period rate `1/β²`.

Correction. Exercise 8.10(d) says "The endowment of consumer 1 continues to be 1 each period";
it is `μ`.
-/

namespace LS.CompleteMarkets

open Real Filter

/-- Consumer optimality with logarithmic utility. If `w = μ q c*` with `μ > 0`, `q ≥ 0`, and
`c* > 0` wherever `w > 0`, then for every plan `c ≥ 0` (positive where `w > 0`) that costs no more
than `c*`, `Σ w log c ≤ Σ w log c*` (sums over any index set, with the stated summability). -/
theorem ls_log_optimal {H : Type*} {w q cs c : H → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hq : ∀ x, 0 ≤ q x) (hfoc : ∀ x, w x = mu * q x * cs x) (hcs : ∀ x, 0 < w x → 0 < cs x)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x) (hcpos : ∀ x, 0 < w x → 0 < c x)
    (s1 : Summable fun x ↦ w x * log (c x)) (s2 : Summable fun x ↦ w x * log (cs x))
    (s3 : Summable fun x ↦ q x * c x) (s4 : Summable fun x ↦ q x * cs x)
    (hbud : ∑' x, q x * c x ≤ ∑' x, q x * cs x) :
    ∑' x, w x * log (c x) ≤ ∑' x, w x * log (cs x) := by
  have hpt : ∀ x, w x * log (c x) ≤
      w x * log (cs x) + (mu * (q x * c x) - mu * (q x * cs x)) := by
    intro x
    rcases (hw x).eq_or_lt with h0 | hpos
    · rw [← h0]
      have : mu * q x * cs x = 0 := by rw [← hfoc]; exact h0.symm
      have : 0 ≤ mu * (q x * c x) := mul_nonneg hmu.le (mul_nonneg (hq x) (hc x))
      nlinarith
    · have hcs' := hcs x hpos
      have e := mul_le_mul_of_nonneg_left (ls_ex1_log_le (hcpos x hpos) hcs') (hw x)
      have : w x * (c x / cs x) = mu * (q x * c x) := by
        rw [hfoc x]; field_simp
      nlinarith [hfoc x]
  have hsum : Summable fun x ↦ w x * log (cs x) + (mu * (q x * c x) - mu * (q x * cs x)) :=
    s2.add ((s3.mul_left mu).sub (s4.mul_left mu))
  have h := s1.tsum_le_tsum hpt hsum
  rw [s2.tsum_add ((s3.mul_left mu).sub (s4.mul_left mu)),
    (s3.mul_left mu).tsum_sub (s4.mul_left mu), s3.tsum_mul_left, s4.tsum_mul_left] at h
  nlinarith

/-- Consumer optimality with linear utility (Kuhn–Tucker). If `w ≤ μ q` everywhere with equality
where `c* > 0`, then for every plan `c ≥ 0` costing no more than `c* ≥ 0`, `Σ w c ≤ Σ w c*`. -/
theorem ls_linear_optimal {H : Type*} {w q cs c : H → ℝ} {mu : ℝ} (hmu : 0 ≤ mu)
    (hle : ∀ x, w x ≤ mu * q x) (hslack : ∀ x, (mu * q x - w x) * cs x = 0)
    (hc : ∀ x, 0 ≤ c x) (s1 : Summable fun x ↦ w x * c x)
    (s3 : Summable fun x ↦ q x * c x) (s4 : Summable fun x ↦ q x * cs x)
    (hbud : ∑' x, q x * c x ≤ ∑' x, q x * cs x) :
    ∑' x, w x * c x ≤ ∑' x, w x * cs x := by
  have h1 : ∑' x, w x * c x ≤ ∑' x, mu * (q x * c x) :=
    s1.tsum_le_tsum (fun x ↦ by nlinarith [hle x, hc x]) (s3.mul_left mu)
  have h2 : ∑' x, w x * cs x = ∑' x, mu * (q x * cs x) :=
    tsum_congr fun x ↦ by linarith [hslack x]
  rw [s3.tsum_mul_left] at h1
  rw [h2, s4.tsum_mul_left]
  nlinarith

/-- Consumer optimality with a concave utility, prices `q_t = βᵗ` and constant consumption
`c* > 0`: every positive plan with `Σ βᵗ c_t ≤ Σ βᵗ c*` gives `Σ βᵗ u(c_t) ≤ Σ βᵗ u(c*)`
(nonnegative marginal utility `u'(c*)`, the multiplier). -/
theorem ls_concave_const_optimal {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Ioi 0) u) {cs du β : ℝ}
    (hcs : 0 < cs) (hd : HasDerivAt u du cs) (hdu : 0 ≤ du) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {c : ℕ → ℝ} (hc : ∀ t, 0 < c t) (s1 : Summable fun t ↦ β ^ t * u (c t))
    (s3 : Summable fun t ↦ β ^ t * c t) (hbud : ∑' t, β ^ t * c t ≤ ∑' t, β ^ t * cs) :
    ∑' t, β ^ t * u (c t) ≤ ∑' t, β ^ t * u cs := by
  have hg := summable_geometric_of_lt_one hβ0 hβ1
  have hpt : ∀ t, β ^ t * u (c t) ≤ β ^ t * u cs + du * (β ^ t * c t - β ^ t * cs) := by
    intro t
    have e := mul_le_mul_of_nonneg_left (ls_concave_tangent hu hcs (hc t) hd)
      (pow_nonneg hβ0 t)
    nlinarith
  have hs : Summable fun t ↦ β ^ t * u cs + du * (β ^ t * c t - β ^ t * cs) :=
    (hg.mul_right _).add ((s3.sub (hg.mul_right cs)).mul_left du)
  have h := s1.tsum_le_tsum hpt hs
  rw [(hg.mul_right _).tsum_add ((s3.sub (hg.mul_right cs)).mul_left du),
    (s3.sub (hg.mul_right cs)).tsum_mul_left, s3.tsum_sub (hg.mul_right cs)] at h
  nlinarith [mul_nonneg hdu (sub_nonneg.mpr hbud)]

/-- Sums over a residue class: `Σ_{t ≡ r (mod n)} βᵗ = βʳ/(1 − βⁿ)`. -/
theorem ls_hasSum_mod {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n r : ℕ} (hn : 0 < n) (hr : r < n) :
    HasSum (fun t : ℕ ↦ if t % n = r then β ^ t else 0) (β ^ r * (1 - β ^ n)⁻¹) := by
  have hβn : β ^ n < 1 := pow_lt_one₀ hβ0 hβ1 hn.ne'
  have hg : Function.Injective fun k : ℕ ↦ n * k + r := fun a b h ↦ by
    simp only at h; exact Nat.eq_of_mul_eq_mul_left hn (by omega)
  rw [← hg.hasSum_iff]
  · have : (fun k : ℕ ↦ β ^ r * (β ^ n) ^ k) =
        (fun t : ℕ ↦ if t % n = r then β ^ t else 0) ∘ fun k ↦ n * k + r := by
      funext k
      simp only [Function.comp_apply, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, ↓reduceIte]
      rw [pow_add, ← pow_mul, mul_comm]
    rw [← this]
    exact (hasSum_geometric_of_lt_one (pow_nonneg hβ0 n) hβn).mul_left _
  · intro t ht
    split_ifs with h
    · exact absurd ⟨t / n, by rw [← h]; exact Nat.div_add_mod t n⟩ ht
    · rfl

/-- The endowment of consumer 1 in Exercise 8.5: `1, 0, 0, 1, 0, 0, …`. -/
def ls_ex85y1 (t : ℕ) : ℝ := if t % 3 = 0 then 1 else 0

theorem ls_ex85_value1 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t ↦ β ^ t * ls_ex85y1 t) ((1 - β ^ 3)⁻¹) := by
  have h := ls_hasSum_mod hβ0 hβ1 (n := 3) (r := 0) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul] at h
  convert h using 2 with t
  simp only [ls_ex85y1]; split_ifs <;> simp

/-- LS, Exercise 8.5(b), p. 307: with `q_t = βᵗ` (the marginal utility of the constant
consumption absorbed into the multiplier), consumer 1's budget `Σ βᵗ c¹ = Σ βᵗ y¹_t` gives
`c¹ = 1/(1 + β + β²)`, consumer 2's budget gives `c² = (β + β²)/(1 + β + β²)`, and
`c¹ + c² = 1 = y¹_t + y²_t`. Each consumer's plan is optimal (`ls_concave_const_optimal`). -/
theorem exercise_8_5_b {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t ↦ β ^ t * (1 / (1 + β + β ^ 2))) ((1 - β ^ 3)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * ((β + β ^ 2) / (1 + β + β ^ 2)))
        ((1 - β)⁻¹ - (1 - β ^ 3)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * (1 - ls_ex85y1 t)) ((1 - β)⁻¹ - (1 - β ^ 3)⁻¹) ∧
      1 / (1 + β + β ^ 2) + (β + β ^ 2) / (1 + β + β ^ 2) = 1 := by
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  have hd : 0 < 1 + β + β ^ 2 := by positivity
  have h1β : 0 < 1 - β := by linarith
  have e3 : 1 - β ^ 3 = (1 - β) * (1 + β + β ^ 2) := by ring
  refine ⟨?_, ?_, ?_, by field_simp; ring⟩
  · convert hg.mul_right (1 / (1 + β + β ^ 2)) using 1
    rw [e3]; field_simp
  · convert hg.mul_right ((β + β ^ 2) / (1 + β + β ^ 2)) using 1
    rw [e3]; field_simp; ring
  · have := hg.sub (ls_ex85_value1 hβ0 hβ1)
    convert this using 1
    funext t; ring

/-- LS, Exercise 8.5(c), p. 307: a claim to `.05` units of consumption every period costs
`Σ βᵗ · .05 = .05/(1 − β)`. -/
theorem exercise_8_5_c {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t ↦ β ^ t * (5 / 100)) ((5 / 100) / (1 - β)) := by
  convert (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (5 / 100) using 1
  rw [div_eq_mul_inv, mul_comm]

/-- The endowment of type 2 in Exercises 8.9–8.10: `0` in even and `α` in odd periods. -/
def ls_ex89y2 (α : ℝ) (t : ℕ) : ℝ := if t % 2 = 1 then α else 0

theorem ls_hasSum_odd {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : ℝ) :
    HasSum (fun t ↦ β ^ t * ls_ex89y2 x t) (x * (β * (1 - β ^ 2)⁻¹)) := by
  have h := (ls_hasSum_mod hβ0 hβ1 (n := 2) (r := 1) (by norm_num) (by norm_num)).mul_left x
  simp only [pow_one] at h
  convert h using 2 with t
  simp only [ls_ex89y2]; split_ifs <;> ring

theorem ls_hasSum_even {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : ℝ) :
    HasSum (fun t ↦ β ^ t * (if t % 2 = 1 then 0 else x)) (x * (1 - β ^ 2)⁻¹) := by
  have h := (ls_hasSum_mod hβ0 hβ1 (n := 2) (r := 0) (by norm_num) (by norm_num)).mul_left x
  simp only [pow_zero, one_mul] at h
  convert h using 2 with t
  have := Nat.mod_two_eq_zero_or_one t
  split_ifs <;> first | (exfalso; omega) | ring

/-- LS, Exercise 8.9(b), p. 313 (= Exercise 8.10(b)): with `q_t = βᵗ`, `α = μ(1 + β⁻¹)`, the
allocation `c²_t = μ`, `c¹_t = y²_t` clears the market (`c¹ + c² = μ + y²`) and both budgets
hold: `Σ βᵗ c¹_t = Σ βᵗ μ` and `Σ βᵗ c²_t = Σ βᵗ y²_t`, both equal to `μ/(1 − β)`. The
consumers' optimality: type 2 by `ls_log_optimal` (`w = βᵗ = μ⁻¹ q c²`), type 1 by
`ls_linear_optimal` (`w = q`). -/
theorem exercise_8_9_b {β μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ t, ls_ex89y2 (μ * (1 + β⁻¹)) t + μ = μ + ls_ex89y2 (μ * (1 + β⁻¹)) t) ∧
      HasSum (fun t ↦ β ^ t * ls_ex89y2 (μ * (1 + β⁻¹)) t) (μ * (1 - β)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * μ) (μ * (1 - β)⁻¹) ∧
      (∀ t, β ^ t = μ⁻¹ * β ^ t * μ ∨ μ = 0) := by
  refine ⟨fun t ↦ by ring, ?_, ?_, fun t ↦ ?_⟩
  · convert ls_hasSum_odd hβ0.le hβ1 (μ * (1 + β⁻¹)) using 1
    have : (1 - β ^ 2) = (1 - β) * (1 + β) := by ring
    rw [this]; field_simp; ring
  · rw [mul_comm]; simp_rw [mul_comm _ μ]
    exact (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left μ
  · rcases eq_or_ne μ 0 with h | h
    · exact Or.inr h
    · left; field_simp

/-- LS, Exercise 8.9(b), the consumers' optimality: type 2 (logarithmic, `c² = μ > 0`) and
type 1 (linear, `c¹ = y² ≥ 0`) maximise against `q_t = βᵗ` (for any competing plans with the
stated summability and budgets). -/
theorem exercise_8_9_optimal {β μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hμ : 0 < μ)
    {c : ℕ → ℝ} (hc : ∀ t, 0 < c t) (s1 : Summable fun t ↦ β ^ t * log (c t))
    (s3 : Summable fun t ↦ β ^ t * c t) (hbud : ∑' t, β ^ t * c t ≤ ∑' t, β ^ t * μ)
    {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) (s5 : Summable fun t ↦ β ^ t * d t)
    (hbud1 : ∑' t, β ^ t * d t ≤ ∑' t, β ^ t * ls_ex89y2 (μ * (1 + β⁻¹)) t) :
    ∑' t, β ^ t * log (c t) ≤ ∑' t, β ^ t * log μ ∧
      ∑' t, β ^ t * d t ≤ ∑' t, β ^ t * ls_ex89y2 (μ * (1 + β⁻¹)) t := by
  have hg := summable_geometric_of_lt_one hβ0.le hβ1
  refine ⟨ls_log_optimal (w := fun t ↦ β ^ t) (q := fun t ↦ β ^ t) (mu := μ⁻¹)
    (inv_pos.mpr hμ) (fun t ↦ by positivity) (fun t ↦ by field_simp) (fun _ _ ↦ hμ)
    (fun t ↦ by positivity) (fun t ↦ (hc t).le) (fun t _ ↦ hc t) s1 (hg.mul_right _) s3
    (hg.mul_right _) hbud, ?_⟩
  exact ls_linear_optimal (w := fun t ↦ β ^ t) (q := fun t ↦ β ^ t) (mu := 1) zero_le_one
    (fun t ↦ by simp) (fun t ↦ by simp) hd s5 s5 (ls_hasSum_odd hβ0.le hβ1 _).summable hbud1

/-- LS, Exercise 8.9(c), p. 313: the time-0 wealths `Σ βᵗ y¹_t = μ/(1 − β)` and
`Σ βᵗ y²_t = αβ/(1 − β²) = μ/(1 − β)` are equal. -/
theorem exercise_8_9_c {β μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasSum (fun t ↦ β ^ t * μ) (μ * (1 - β)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * ls_ex89y2 (μ * (1 + β⁻¹)) t) (μ * (1 - β)⁻¹) :=
  ⟨(exercise_8_9_b (μ := μ) hβ0 hβ1).2.2.1, (exercise_8_9_b hβ0 hβ1).2.1⟩

/-- LS, Exercise 8.9(d)–(e), p. 313: sequential trading. A one-period claim costs
`q_{t+1}/q_t = β`; type 2 holds `a²_t = 0` in even and `a²_t = −μ/β` in odd periods, type 1 holds
`a¹_t = −a²_t`, and both period budgets `c_t + β a_{t+1} = y_t + a_t` hold. -/
theorem exercise_8_9_e {β μ : ℝ} (hβ0 : 0 < β) (t : ℕ) :
    let a2 : ℕ → ℝ := fun t ↦ if t % 2 = 1 then -(μ / β) else 0
    let y2 := ls_ex89y2 (μ * (1 + β⁻¹))
    μ + β * a2 (t + 1) = y2 t + a2 t ∧
      y2 t + β * (-a2 (t + 1)) = μ + -a2 t := by
  intro a2 y2
  have hβ : β ≠ 0 := hβ0.ne'
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have h' : (t + 1) % 2 = 1 := by omega
    simp only [a2, y2, ls_ex89y2, h, h', zero_ne_one, ↓reduceIte]
    constructor <;> field_simp <;> ring
  · have h' : (t + 1) % 2 = 0 := by omega
    simp only [a2, y2, ls_ex89y2, h, h', zero_ne_one, ↓reduceIte]
    constructor <;> field_simp <;> ring

/-- LS, Exercise 8.10(b), p. 314: with `q_t = βᵗ` the one-period gross interest rate
`q_t/q_{t+1} = 1/β` is the same in odd and even periods. -/
theorem exercise_8_10_b {β : ℝ} (hβ0 : 0 < β) (t : ℕ) : β ^ t / β ^ (t + 1) = 1 / β := by
  rw [pow_succ]; field_simp

/-- The price system of Exercise 8.10(d): `q_t = βᵗ k/μ` (even `t`), `βᵗ` (odd `t`). -/
noncomputable def ls_ex810q (β μ k : ℝ) (t : ℕ) : ℝ := if t % 2 = 1 then β ^ t else β ^ t * k / μ

/-- LS, Exercise 8.10(d), p. 314: if `α > μ(1 + β⁻¹)`, put `k = αβ/(1 + β)`, so `k > μ`. Against
the prices `ls_ex810q`: type 2's first-order condition `βᵗ = k⁻¹ q_t c²_t` holds with `c² = μ`
(even) and `k` (odd); type 1's Kuhn–Tucker conditions `βᵗ ≤ q_t`, with equality at odd dates
where `c¹ = μ + α − k > 0`, and `c¹ = 0` at even dates; the market clears; and type 2's budget
holds: `Σ q c² = Σ q y² = k/(1 − β)`. -/
theorem exercise_8_10_d {β μ α : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hμ : 0 < μ)
    (hα : μ * (1 + β⁻¹) < α) :
    let k := α * β / (1 + β)
    let c2 : ℕ → ℝ := fun t ↦ if t % 2 = 1 then k else μ
    let c1 : ℕ → ℝ := fun t ↦ if t % 2 = 1 then μ + α - k else 0
    μ < k ∧ 0 < μ + α - k ∧
      (∀ t, β ^ t = k⁻¹ * ls_ex810q β μ k t * c2 t) ∧
      (∀ t, β ^ t ≤ 1 * ls_ex810q β μ k t) ∧
      (∀ t, (1 * ls_ex810q β μ k t - β ^ t) * c1 t = 0) ∧
      (∀ t, c1 t + c2 t = μ + ls_ex89y2 α t) ∧
      HasSum (fun t ↦ ls_ex810q β μ k t * c2 t) (k * (1 - β)⁻¹) ∧
      HasSum (fun t ↦ ls_ex810q β μ k t * ls_ex89y2 α t) (k * (1 - β)⁻¹) := by
  intro k c2 c1
  have h1β : 0 < 1 + β := by linarith
  have hk : μ < k := by
    simp only [k]
    rw [lt_div_iff₀ h1β]
    have : μ * (1 + β⁻¹) * β = μ * (1 + β) := by field_simp; ring
    nlinarith
  have hk0 : 0 < k := hμ.trans hk
  have hc1 : 0 < μ + α - k := by
    simp only [k]
    have : α - α * β / (1 + β) = α / (1 + β) := by field_simp; ring
    have hα0 : 0 < α := by
      have : 0 < μ * (1 + β⁻¹) := by positivity
      linarith
    rw [add_sub_assoc, this]; positivity
  have e2 : (1 - β ^ 2) = (1 - β) * (1 + β) := by ring
  refine ⟨hk, hc1, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · simp only [c2, ls_ex810q]; split_ifs <;> field_simp
  · simp only [ls_ex810q, one_mul]; split_ifs
    · exact le_rfl
    · rw [mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hμ).mpr hk.le)
  · simp only [c1, ls_ex810q, one_mul]; split_ifs <;> ring
  · simp only [c1, c2, ls_ex89y2]; split_ifs <;> ring
  · have hodd := ls_hasSum_odd hβ0.le hβ1 k
    have hev := ls_hasSum_even hβ0.le hβ1 k
    convert hodd.add hev using 1
    · funext t; simp only [c2, ls_ex810q, ls_ex89y2]; split_ifs <;> field_simp <;> ring
    · rw [e2]; field_simp; ring
  · have hodd := ls_hasSum_odd hβ0.le hβ1 α
    convert hodd using 1
    · funext t; simp only [ls_ex810q, ls_ex89y2]; split_ifs <;> ring
    · simp only [k]; rw [e2]; field_simp

/-- LS, Exercise 8.10(e), p. 314: under the prices of part (d) the gross interest rate
`q_t/q_{t+1}` is `k/(μβ) > 1/β` from an even to an odd period and `μ/(kβ) < 1/β` from an odd to
an even period; the two-period rate is `1/β²`, as in part (b). -/
theorem exercise_8_10_e {β μ k : ℝ} (hβ0 : 0 < β) (hμ : 0 < μ) (hk : μ < k) (t : ℕ) :
    (t % 2 = 0 → ls_ex810q β μ k t / ls_ex810q β μ k (t + 1) = k / (μ * β) ∧
        1 / β < k / (μ * β)) ∧
      (t % 2 = 1 → ls_ex810q β μ k t / ls_ex810q β μ k (t + 1) = μ / (k * β) ∧
        μ / (k * β) < 1 / β) ∧
      ls_ex810q β μ k t / ls_ex810q β μ k (t + 2) = 1 / β ^ 2 := by
  have hk0 : 0 < k := hμ.trans hk
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have h' : (t + 1) % 2 = 1 := by omega
    simp only [ls_ex810q, h, h', zero_ne_one, ↓reduceIte]
    refine ⟨by rw [pow_succ]; field_simp, ?_⟩
    rw [div_lt_div_iff₀ hβ0 (by positivity)]; nlinarith
  · have h' : (t + 1) % 2 = 0 := by omega
    simp only [ls_ex810q, h, h', zero_ne_one, ↓reduceIte]
    refine ⟨by rw [pow_succ]; field_simp, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) hβ0]; nlinarith
  · have h' : (t + 2) % 2 = t % 2 := by omega
    simp only [ls_ex810q, h']
    split_ifs <;> (rw [pow_add]; field_simp)

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 8.4, 8.6, 8.20 and 8.25: Markov growth economies

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.4, 8.6, 8.20, 8.25, pp. 306–309, 322–323,
326–327.

A representative consumer with `u(c) = c^{1−γ}/(1−γ)` consumes the endowment
`y_{t+1} = λ_{t+1} y_t`,
the growth rate `λ_t = λ(s_t)` following a Markov chain `P`. The one-period Arrow price is
`Q(j|i) = β P_{ij} λ_j^{−γ}` (`ls_growthQ`).

* Euler equation: `β P_{ij} u'(λ_j y)/u'(y) = Q(j|i)` for every endowment level `y > 0`
  (`exercise_8_4_b`), so prices are a function of the Markov state only.
* The time-0 price of a history is `βᵗ π_t (y_t/y_0)^{−γ} = Π_k Q(s_{k+1}|s_k)`
  (`exercise_8_6_b`; Exercise 8.6(b)–(c) are its evaluations at two histories).
* `j`-period claims: contingent on `s_j = k` they cost `(Q^j)_{ik}`, the risk-free one costs
  `Σ_k (Q^j)_{ik}`; so the risk-free price is the sum of the contingent prices, and `j = 0` gives
  `1` and the indicator (`exercise_8_4_g`, Exercise 8.4(d)–(g) and 8.6(e), (i)).
* Claims on the endowment: with `B_{ij} = β P_{ij} λ_j^{1−γ}` the price-dividend vector
  `v = (I − B)⁻¹ 1` satisfies `v = 1 + B v`, the natural debt limit `Ā(y, i) = y v_i` satisfies the
  recursion `Ā(y, i) = y + Σ_j Q(j|i) Ā(λ_j y, j)` of (8.9.13) (`exercise_8_6_g`), and when
  `ρ(B) < 1` the price of the whole endowment stream is `y₀ Σ_t (Bᵗ 1)_i = y₀ ((I − B)⁻¹ 1)_i`
  (`exercise_8_6_d`). For the numbers of Exercise 8.6, `ρ(B) < 1` (`exercise_8_6_d_numbers`).
* Exercise 8.20 (log utility, `λ = 1` or `1 + ζ`): the risk-free rate depends on the history only
  through `s_t`, `R(s) = 1/(β Σ_j P_{sj}/λ_j)` (`exercise_8_20_e`), and for the numbers of part (f)
  `R(1) = 20/19`, `R(2) = 2040/1919` (`exercise_8_20_f`).
* Exercise 8.25: (a) `Q_h = Q Q_{h−1}` (`exercise_8_25_a`); (b) one row of `Q` and of `Q²` give
  the other row (`exercise_8_25_b`); (c) the formula `ls_growthQ`; (d) `Q` does not identify `β`
  even when `γ` is known: rescaling `β` and the growth rates leaves `Q` unchanged
  (`exercise_8_25_d`, with an explicit instance `exercise_8_25_d_instance`); but `Q` does
  identify `P` when it is invertible (`exercise_8_25_P_identified`).

Correction. In Exercise 8.25(d) only `β` (with the levels `λ_j`) is unidentified; the transition
matrix `P` is identified from `Q` whenever `Q` is invertible.
-/

namespace LS.CompleteMarkets

open Finset Matrix Real

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, Exercise 8.4(b), p. 306: the one-period Arrow prices of the Markov growth economy,
`Q(j|i) = β P_{ij} λ_j^{−γ}`. -/
noncomputable def ls_growthQ (β γ : ℝ) (P : Matrix S S ℝ) (lam : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ β * P i j * lam j ^ (-γ)

omit [Fintype S] [DecidableEq S] in
/-- LS, Exercise 8.4(b), p. 306: the consumer's Euler equation. With `u'(c) = c^{−γ}` and
consumption equal to the endowment, the price of a claim on next period's state `j` is
`β P_{ij} u'(λ_j y)/u'(y) = Q(j|i)` for every level `y > 0`. -/
theorem exercise_8_4_b {β γ : ℝ} {P : Matrix S S ℝ} {lam : S → ℝ} (hlam : ∀ j, 0 < lam j)
    {y : ℝ} (hy : 0 < y) (i j : S) :
    β * P i j * (lam j * y) ^ (-γ) / y ^ (-γ) = ls_growthQ β γ P lam i j := by
  have : 0 < y ^ (-γ) := rpow_pos_of_pos hy _
  rw [mul_rpow (hlam j).le hy.le, ls_growthQ, of_apply]
  field_simp

omit [Fintype S] [DecidableEq S] in
/-- LS, Exercise 8.6(b)–(c), p. 308: along a path `s₀, s₁, …` the time-0 price of the history
`(s₁, …, s_t)` is `βᵗ π_t (y_t/y_0)^{−γ} = βᵗ (Π P_{s_k s_{k+1}}) (Π λ_{s_{k+1}})^{−γ}`, the product
of the one-period Arrow prices along the path. -/
theorem exercise_8_6_b {β γ : ℝ} {P : Matrix S S ℝ} {lam : S → ℝ} (hlam : ∀ j, 0 < lam j)
    (ω : ℕ → S) (t : ℕ) :
    β ^ t * (∏ k ∈ range t, P (ω k) (ω (k + 1))) * (∏ k ∈ range t, lam (ω (k + 1))) ^ (-γ) =
      ∏ k ∈ range t, ls_growthQ β γ P lam (ω k) (ω (k + 1)) := by
  rw [← Real.finsetProd_rpow _ _ (fun k _ ↦ (hlam _).le)]
  simp only [ls_growthQ, of_apply, prod_mul_distrib, prod_const, card_range]

/-- LS, Exercise 8.4(d)–(g), p. 306, and Exercise 8.6(e), (i), p. 309: the price at state `i` of a
claim to one unit at date `j` contingent on `s_j = k` is `(Q^j)_{ik}`; the risk-free claim is the
sum of the contingent claims, `p_j(i) = Σ_k (Q^j)_{ik}`, with `p₀ = 1`, `(Q⁰)_{ik} = 1_{i = k}`,
and `p_{j+1}(i) = Σ_{i'} Q(i'|i) p_j(i')`. -/
theorem exercise_8_4_g (Q : Matrix S S ℝ) (j : ℕ) (i k : S) :
    ls_riskfreePrice Q j i = ∑ k', (Q ^ j) i k' ∧ (Q ^ 0) i k = (if i = k then (1 : ℝ) else 0) ∧
      ls_riskfreePrice Q 0 i = 1 ∧
      ls_riskfreePrice Q (j + 1) i = ∑ i', Q i i' * ls_riskfreePrice Q j i' :=
  ⟨rfl, by simp [one_apply], (ls_riskfreePrice_succ Q j i).2, (ls_riskfreePrice_succ Q j i).1⟩

/-- LS, Exercise 8.4(g), p. 307, with two states: the price of the `j`-period risk-free bond is
the sum of the prices of the claims contingent on `λ_j = λ̄₁` and on `λ_j = λ̄₂`. -/
theorem exercise_8_4_g_two (Q : Matrix (Fin 2) (Fin 2) ℝ) (j : ℕ) (i : Fin 2) :
    ls_riskfreePrice Q j i = (Q ^ j) i 0 + (Q ^ j) i 1 := by
  simp [ls_riskfreePrice, Fin.sum_univ_two]

omit [DecidableEq S] in
/-- LS, Exercise 8.6(g), p. 309: with `B_{ij} = β P_{ij} λ_j^{1−γ}`, if `v = 1 + B v`, the natural
debt limit `Ā(y, i) = y v_i` (the value of the endowment from today on) satisfies the recursion
(8.9.13) of the growth economy, `Ā(y, i) = y + Σ_j Q(j|i) Ā(λ_j y, j)`. -/
theorem exercise_8_6_g {β γ : ℝ} {P : Matrix S S ℝ} {lam : S → ℝ} (hlam : ∀ j, 0 < lam j)
    {v : S → ℝ} (hv : ∀ i, v i = 1 + ∑ j, β * P i j * lam j ^ (1 - γ) * v j) (y : ℝ) (i : S) :
    y * v i = y + ∑ j, ls_growthQ β γ P lam i j * (lam j * y * v j) := by
  rw [hv i, mul_add, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have : lam j ^ (1 - γ) = lam j ^ (-γ) * lam j := by
    rw [show (1 - γ) = -γ + 1 by ring, rpow_add_one (hlam j).ne']
  simp only [ls_growthQ, of_apply, this]
  ring

/-- LS, Exercise 8.6(g): the vector `v = (I − B)⁻¹ 1` solves `v = 1 + B v` when `I − B` is
invertible. -/
theorem ls_ex86_v_fixed {B : Matrix S S ℝ} (hB : IsUnit (1 - B)) (i : S) :
    ((1 - B)⁻¹ *ᵥ fun _ ↦ 1) i = 1 + ∑ j, B i j * ((1 - B)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) j := by
  have h : (1 - B) *ᵥ ((1 - B)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB), one_mulVec]
  have hi := congrFun h i
  rw [sub_mulVec, one_mulVec, Pi.sub_apply] at hi
  simp only [mulVec, dotProduct] at hi ⊢
  linarith

open SargentStachurski.OperatorsFixedPoints in
/-- LS, Exercise 8.6(d), p. 308: the time-0 price of a claim on the whole endowment stream. The
date-`t` endowment claim at state `i` is worth `y₀ (Bᵗ 1)_i`; if `ρ(B) < 1` the series converges
and the price is `y₀ ((I − B)⁻¹ 1)_i`. -/
theorem exercise_8_6_d {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} (hB : specRad B < 1)
    (y0 : ℝ) (i : Fin n) :
    HasSum (fun t : ℕ ↦ y0 * ((B ^ t) *ᵥ fun _ ↦ 1) i) (y0 * (((1 - B)⁻¹) *ᵥ fun _ ↦ 1) i) := by
  have hs := summable_pow B hB
  rw [(neumann_series B hB).2]
  have hcl : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ y0 * (M *ᵥ fun _ ↦ (1 : ℝ)) i := by
    refine continuous_const.mul ?_
    simp only [mulVec, dotProduct, mul_one]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp (continuous_apply i)
  have hlin : ∀ M N : Matrix (Fin n) (Fin n) ℝ, y0 * ((M + N) *ᵥ fun _ ↦ (1 : ℝ)) i =
      y0 * (M *ᵥ fun _ ↦ 1) i + y0 * (N *ᵥ fun _ ↦ 1) i := fun M N ↦ by
    rw [add_mulVec, Pi.add_apply, mul_add]
  let L : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
    { toFun := fun M ↦ y0 * (M *ᵥ fun _ ↦ (1 : ℝ)) i
      map_zero' := by simp
      map_add' := hlin }
  exact hs.hasSum.map L hcl

open SargentStachurski.OperatorsFixedPoints in
/-- LS, Exercise 8.6(d), p. 308, with the book's numbers (`β = .95`, `γ = 2`,
`P = [.8 .2; .1 .9]`, `λ̄ = (.97, 1.03)`): `B_{ij} = β P_{ij}/λ̄_j` is nonnegative with row sums
below one, so `ρ(B) < 1` and the price of the endowment stream is finite. -/
theorem exercise_8_6_d_numbers :
    specRad !![(95 / 100 : ℝ) * (8 / 10) / (97 / 100), 95 / 100 * (2 / 10) / (103 / 100);
      95 / 100 * (1 / 10) / (97 / 100), 95 / 100 * (9 / 10) / (103 / 100)] < 1 := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![(95 / 100 : ℝ) * (8 / 10) / (97 / 100),
    95 / 100 * (2 / 10) / (103 / 100); 95 / 100 * (1 / 10) / (97 / 100),
    95 / 100 * (9 / 10) / (103 / 100)]
  have hrow : ∀ i, ∑ j, |B i j| ≤ 97 / 100 := by
    intro i; fin_cases i <;> simp [B, Fin.sum_univ_two] <;> norm_num
  exact ((specRad_le_norm B).trans (norm_le_of_rowsum_abs_le B (by norm_num) hrow)).trans_lt
    (by norm_num)

omit [Fintype S] [DecidableEq S] in
/-- LS, Exercise 8.20(c)–(e), pp. 322–323: with logarithmic utility the Arrow price is
`Q(j|s) = β P_{sj}/λ_j`, and the risk-free gross rate `R(s) = 1/Σ_j Q(j|s)` depends on the
history `sᵗ` only through `s_t`. -/
theorem exercise_8_20_e [Fintype S] {β : ℝ} {P : Matrix S S ℝ} {lam : S → ℝ} (s : S) :
    (∑ j, ls_growthQ β 1 P lam s j)⁻¹ = (β * ∑ j, P s j / lam j)⁻¹ := by
  simp only [ls_growthQ, of_apply, rpow_neg_one, mul_sum, div_eq_mul_inv, mul_assoc]

/-- LS, Exercise 8.20(f), p. 323: with `β = .95`, `ζ = .02` and `P = [1 0; .5 .5]`,
`R(1) = 1/β = 20/19` and `R(2) = 1/(β(.5 + .5/1.02)) = 2040/1919`. -/
theorem exercise_8_20_f :
    ((95 / 100 : ℝ) * (1 / 1 + 0 / (102 / 100)))⁻¹ = 20 / 19 ∧
      ((95 / 100 : ℝ) * ((5 / 10) / 1 + (5 / 10) / (102 / 100)))⁻¹ = 2040 / 1919 := by
  constructor <;> norm_num

/-- LS, Exercise 8.25(a), p. 326: `Q_h = Q Q_{h−1}` for `h ≥ 1`, i.e. (8.10.3) in matrix form. -/
theorem exercise_8_25_a (Q : Matrix S S ℝ) (h : ℕ) : Q ^ (h + 1) = Q * Q ^ h := pow_succ' Q h

/-- LS, Exercise 8.25(b), p. 327 (and Exercise 8.24(b)): with two states, row `0` of `Q` and of
`Q²` determine row `1` of `Q` when `Q(1|0) ≠ 0`:
`Q(k|1) = (Q²(k|0) − Q(0|0) Q(k|0))/Q(1|0)`. -/
theorem exercise_8_25_b (Q : Matrix (Fin 2) (Fin 2) ℝ) (h01 : Q 0 1 ≠ 0) (k : Fin 2) :
    Q 1 k = ((Q * Q) 0 k - Q 0 0 * Q 0 k) / Q 0 1 := by
  rw [mul_apply, Fin.sum_univ_two]
  field_simp
  ring

omit [Fintype S] [DecidableEq S] in
/-- LS, Exercise 8.25(d), p. 327: knowing `Q` (and `γ`) does not identify `β`. For any
`β' > 0`, the economy with discount factor `β'` and growth rates `λ'_j = λ_j (β'/β)^{1/γ}` has the
same Arrow prices. -/
theorem exercise_8_25_d {β β' γ : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (hγ : γ ≠ 0)
    (P : Matrix S S ℝ) {lam : S → ℝ} (hlam : ∀ j, 0 < lam j) :
    ls_growthQ β' γ P (fun j ↦ lam j * (β' / β) ^ γ⁻¹) = ls_growthQ β γ P lam := by
  ext i j
  have hr : 0 < β' / β := div_pos hβ' hβ
  simp only [ls_growthQ, of_apply]
  rw [mul_rpow (hlam j).le (rpow_nonneg hr.le _), ← rpow_mul hr.le,
    show γ⁻¹ * -γ = -1 by field_simp, rpow_neg_one]
  field_simp

/-- LS, Exercise 8.25(d), an explicit instance: with `γ = 1`, any `P`, the economies
`(β, λ) = (1/2, (1, 1))` and `(1/4, (1/2, 1/2))` have the same Arrow prices, with different `β`. -/
theorem exercise_8_25_d_instance (P : Matrix (Fin 2) (Fin 2) ℝ) :
    ls_growthQ (1 / 2) 1 P (fun _ ↦ 1) = ls_growthQ (1 / 4) 1 P (fun _ ↦ 1 / 2) ∧
      (1 / 2 : ℝ) ≠ 1 / 4 := by
  refine ⟨?_, by norm_num⟩
  ext i j
  simp only [ls_growthQ, of_apply, rpow_neg_one]
  norm_num
  ring

/-- LS, Exercise 8.25(d), what is identified: if two growth economies (any `β, β' > 0`, any
`γ, γ'`, positive growth rates, stochastic `P, P'`) have the same invertible Arrow-price matrix,
then `P = P'`. -/
theorem exercise_8_25_P_identified {β β' γ γ' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    {P P' : Matrix S S ℝ} {lam lam' : S → ℝ} (hlam : ∀ j, 0 < lam j) (hlam' : ∀ j, 0 < lam' j)
    (hP : ∀ i, ∑ j, P i j = 1) (hP' : ∀ i, ∑ j, P' i j = 1)
    (hQ : ls_growthQ β γ P lam = ls_growthQ β' γ' P' lam')
    (hinv : IsUnit (ls_growthQ β γ P lam)) : P = P' := by
  set Q := ls_growthQ β γ P lam
  set x : S → ℝ := fun j ↦ lam j ^ γ / β
  set x' : S → ℝ := fun j ↦ lam' j ^ γ' / β'
  have key : ∀ (b g : ℝ) (R : Matrix S S ℝ) (l : S → ℝ), 0 < b → (∀ j, 0 < l j) →
      ∀ i j, ls_growthQ b g R l i j * (l j ^ g / b) = R i j := by
    intro b g R l hb hl i j
    simp only [ls_growthQ, of_apply]
    rw [rpow_neg (hl j).le]
    have := rpow_pos_of_pos (hl j) g
    field_simp
  have hx : Q *ᵥ x = fun _ ↦ 1 := by
    funext i; simp only [mulVec, dotProduct, Q, x, key β γ P lam hβ hlam, hP]
  have hx' : Q *ᵥ x' = fun _ ↦ 1 := by
    funext i; simp only [mulVec, dotProduct, Q, x', hQ, key β' γ' P' lam' hβ' hlam', hP']
  have hinj := (mulVec_injective_iff_isUnit (A := Q)).mpr hinv
  have hxx : x = x' := hinj (hx.trans hx'.symm)
  ext i j
  rw [← key β γ P lam hβ hlam i j, ← key β' γ' P' lam' hβ' hlam' i j, ← hQ]
  exact congrArg (Q i j * ·) (congrFun hxx j)

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 8.7, 8.13 and 8.17: Markov economies with logarithmic and general utility

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.7, 8.13, 8.17, pp. 309–311, 315–316, 319–320.

* The node-wise logarithmic Pareto problem: maximising `Σᵢ aᵢ log cᵢ` subject to `Σᵢ cᵢ ≤ Y`
  gives `cᵢ = aᵢ Y/Σⱼ aⱼ` (`ls_log_pareto_node`); with `aᵢ = λᵢ πⁱ_t(sᵗ) βᵗ` this is the Pareto
  problem history by history.

Exercise 8.7 (`y¹ = s ∈ {0, 1}`, `y² = 1`, log utility):
* (b) `c¹ = θY`, `c² = (1 − θ)Y` (`exercise_8_7_b`);
* (d), (f) the prices `q⁰_t = βᵗ π_t Y(s₀)/Y(s_t)` satisfy both consumers' first-order conditions
  for every `θ` (`exercise_8_7_d`): they can be computed before the allocation; `θ` is then
  consumer 1's share of the value of the aggregate endowment (`exercise_8_7_theta`);
* (h) the Arrow prices `Q(s'|s) = β π(s'|s) Y(s)/Y(s')`, four numbers, for `β = .95`,
  `P = [.8 .2; .3 .7]`: `.76, .095, .57, .665` (`exercise_8_7_h`);
* (i) one-period risk-free prices `.855` (`s = 0`) and `1.235` (`s = 1`) (`exercise_8_7_i`);
* (j) two-period risk-free prices `.767125` and `1.308625` (`exercise_8_7_j`);
* (k) five-period claims `Q⁵(s''|s) = β⁵ (Y(s)/Y(s'')) P⁵(s''|s)` (`exercise_8_7_k`).

Exercise 8.13 = Exercise 8.17 Part I (states `{0, 1, 2}`, `s₀ = 1`, `P = [1 0 0; .5 0 .5; 0 0 1]`,
`y¹ = s/2`, `y² = 1 − s/2`): the aggregate endowment is `1` at every state, so consumption is
constant, Arrow prices are `Q = βP` (Euler equation for any utility), the natural debt limits are
`Ā¹ = (0, 1/2, 1)/(1 − β)` (`exercise_8_13_debt_limits`), and the equilibrium is `c¹ = c² = 1/2`
with holdings `a¹ = (1/2, 0, −1/2)/(1 − β)`, `a² = −a¹`, which satisfy every budget and lie
within the debt limits (`exercise_8_13_b`). Along the two possible histories `1, 0, 0, …` and
`1, 2, 2, …` consumption is `1/2` and wealth `a¹_t` is `0` at `t = 0` and `±1/(2(1 − β))` after
(`exercise_8_13_c`).

Exercise 8.17 Part II (consumer 2 believes `P̂(·|1) = (.4, 0, .6)`): (e) consumer 2's history
probabilities (`exercise_8_17_e`); (f) the Pareto allocation `c¹ = λ₁π¹/(λ₁π¹ + λ₂π²)`
(`ls_log_pareto_node`); (g)–(h) the time-0 equilibrium: with `w₁ = (5 + β)/(10 + β)`, `w₂ = 1 − w₁`,
`q_t = βᵗ (w₁π¹_t + w₂π²_t)`, both first-order conditions hold and consumer 1's budget holds
(`exercise_8_17_h`); (i) with sequential trading the Arrow prices at `t = 0` are
`β(.5w₁ + .4w₂)` and `β(.5w₁ + .6w₂)`, consumer 1's holdings at `t = 1` are `c¹(s)/(1 − β)` and
`(c¹(s) − 1)/(1 − β)`, and the date-0 sequential budget holds (`exercise_8_17_i`).
-/

namespace LS.CompleteMarkets

open Finset Real Matrix

/-- The node-wise logarithmic Pareto problem: with weights `aᵢ ≥ 0`, `A = Σ aᵢ > 0`, `Y > 0`,
every `c ≥ 0` (positive where `aᵢ > 0`) with `Σ cᵢ ≤ Y` gives
`Σ aᵢ log cᵢ ≤ Σ aᵢ log(aᵢ Y/A)`. -/
theorem ls_log_pareto_node {ι : Type*} [Fintype ι] {a c : ι → ℝ} {Y : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hA : 0 < ∑ i, a i) (hY : 0 < Y) (hc : ∀ i, 0 ≤ c i)
    (hcpos : ∀ i, 0 < a i → 0 < c i) (hfeas : ∑ i, c i ≤ Y) :
    ∑ i, a i * log (c i) ≤ ∑ i, a i * log (a i * Y / ∑ j, a j) := by
  set A := ∑ j, a j
  have hpt : ∀ i, a i * log (c i) ≤ a i * log (a i * Y / A) + (A / Y * c i - a i) := by
    intro i
    rcases (ha i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [zero_mul, sub_zero, zero_add]
      exact mul_nonneg (div_nonneg hA.le hY.le) (hc i)
    · have hs : 0 < a i * Y / A := by positivity
      have e := mul_le_mul_of_nonneg_left (ls_ex1_log_le (hcpos i hpos) hs) hpos.le
      have : a i * (c i / (a i * Y / A)) = A / Y * c i := by field_simp
      nlinarith
  have hs := sum_le_sum fun i (_ : i ∈ univ) ↦ hpt i
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
  have : A / Y * ∑ i, c i ≤ A := by
    calc A / Y * ∑ i, c i ≤ A / Y * Y := mul_le_mul_of_nonneg_left hfeas (by positivity)
      _ = A := by field_simp
  linarith

/-- LS, Exercise 8.7(b), p. 310: with logarithmic utility and Pareto weight `θ`, the Pareto
allocation at every history is `c¹ = θY`, `c² = (1 − θ)Y` (the common probability `π_t` and
discount `βᵗ` scale both weights). -/
theorem exercise_8_7_b {θ Y wt : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hY : 0 < Y) (hw : 0 < wt)
    {c : Fin 2 → ℝ} (hc : ∀ i, 0 < c i) (hfeas : c 0 + c 1 ≤ Y) :
    wt * θ * log (c 0) + wt * (1 - θ) * log (c 1) ≤
      wt * θ * log (θ * Y) + wt * (1 - θ) * log ((1 - θ) * Y) := by
  have h := ls_log_pareto_node (a := ![wt * θ, wt * (1 - θ)]) (c := c) (Y := Y)
    (fun i ↦ by fin_cases i <;> simp <;> nlinarith) (by simp; nlinarith) hY
    (fun i ↦ (hc i).le) (fun i _ ↦ hc i) (by simpa [Fin.sum_univ_two] using hfeas)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : wt * θ + wt * (1 - θ) = wt := by ring
  rw [e] at h
  have e1 : wt * θ * Y / wt = θ * Y := by field_simp
  have e2 : wt * (1 - θ) * Y / wt = (1 - θ) * Y := by field_simp
  rwa [e1, e2] at h

/-- LS, Exercise 8.7(d), (f), p. 310: the price system `q⁰_t = βᵗ π_t Y(s₀)/Y(s_t)` satisfies the
first-order condition `βᵗ π_t u'(cⁱ_t) = μᵢ q⁰_t` of both consumers, `u'(c) = 1/c`, with
`c¹ = θY`, `c² = (1 − θ)Y` and `μᵢ = u'(cⁱ₀)`, for every `θ ∈ (0, 1)`: the prices are computed
from the aggregate endowment alone, before the allocation. -/
theorem exercise_8_7_d {θ bt pr Y0 Yt : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hY0 : 0 < Y0)
    (hYt : 0 < Yt) :
    bt * pr * (θ * Yt)⁻¹ = (θ * Y0)⁻¹ * (bt * pr * Y0 / Yt) ∧
      bt * pr * ((1 - θ) * Yt)⁻¹ = ((1 - θ) * Y0)⁻¹ * (bt * pr * Y0 / Yt) := by
  have : 0 < 1 - θ := by linarith
  constructor <;> field_simp

/-- LS, Exercise 8.7(d)–(e), p. 310: consumer 1's budget `Σ q c¹ = Σ q y¹` with `c¹ = θY`
determines `θ` as consumer 1's share of the value of the aggregate endowment. -/
theorem exercise_8_7_theta {θ VY V1 : ℝ} (hVY : 0 < VY) : θ * VY = V1 ↔ θ = V1 / VY := by
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- The Arrow prices of Exercise 8.7(h), `Q(s'|s) = β P(s'|s) Y(s)/Y(s')` with `Y = (1, 2)`,
`β = .95`, `P = [.8 .2; .3 .7]`. -/
noncomputable def ls_ex87Q : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun s s' ↦ 95 / 100 * (!![8 / 10, 2 / 10; 3 / 10, 7 / 10] : Matrix (Fin 2) (Fin 2) ℝ)
    s s' * ![1, 2] s / ![1, 2] s'

/-- LS, Exercise 8.7(h), p. 310: the four one-period Arrow prices. -/
theorem exercise_8_7_h :
    ls_ex87Q 0 0 = 76 / 100 ∧ ls_ex87Q 0 1 = 95 / 1000 ∧ ls_ex87Q 1 0 = 57 / 100 ∧
      ls_ex87Q 1 1 = 665 / 1000 := by
  simp only [ls_ex87Q, of_apply]
  norm_num

/-- LS, Exercise 8.7(i), p. 310: the one-period risk-free claim costs `Σ_{s'} Q(s'|s)`:
`.855` when `s_t = 0` and `1.235` when `s_t = 1`. -/
theorem exercise_8_7_i :
    ls_riskfreePrice ls_ex87Q 1 0 = 855 / 1000 ∧ ls_riskfreePrice ls_ex87Q 1 1 = 1235 / 1000 := by
  simp only [ls_riskfreePrice, pow_one, Fin.sum_univ_two, ls_ex87Q, of_apply]
  norm_num

/-- LS, Exercise 8.7(j), p. 311: the two-period risk-free claim costs `Σ_{s''} Q²(s''|s)`:
`.767125` when `s_t = 0` and `1.308625` when `s_t = 1`. -/
theorem exercise_8_7_j :
    ls_riskfreePrice ls_ex87Q 2 0 = 767125 / 1000000 ∧
      ls_riskfreePrice ls_ex87Q 2 1 = 1308625 / 1000000 := by
  simp only [ls_riskfreePrice, sq, mul_apply, Fin.sum_univ_two, ls_ex87Q, of_apply]
  norm_num

/-- LS, Exercise 8.7(k), p. 311: the price at `s_t = s` of a claim to one unit at `t + 5`
contingent on `s_{t+5} = s''` is `Q⁵(s''|s) = β⁵ (Y(s)/Y(s'')) P⁵(s''|s)` ((8.10.2) with
`u'(c) = 1/(θY)`). -/
theorem exercise_8_7_k {β : ℝ} {Y : Fin 2 → ℝ} (hY : ∀ s, Y s ≠ 0) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (s s'' : Fin 2) :
    ((Matrix.of fun s s' ↦ β * (Y s')⁻¹ / (Y s)⁻¹ * P s s') ^ 5) s s'' =
      β ^ 5 * (Y s'')⁻¹ / (Y s)⁻¹ * (P ^ 5) s s'' :=
  eq_8_10_2 (fun s ↦ inv_ne_zero (hY s)) P 5 s s''

/-- The transition matrix of Exercises 8.13 and 8.17 on the states `{0, 1, 2}`. -/
noncomputable def ls_ex813P : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 2, 0, 1 / 2; 0, 0, 1]

/-- Consumer 1's endowment `y¹ = s/2` in Exercises 8.13 and 8.17. -/
noncomputable def ls_ex813y1 : Fin 3 → ℝ := ![0, 1 / 2, 1]

/-- LS, Exercise 8.13, p. 315: the aggregate endowment `s/2 + (1 − s/2)` equals `1` in every
state, and `ls_ex813P` is a stochastic matrix. -/
theorem exercise_8_13_aggregate :
    (∀ s, ls_ex813y1 s + (1 - ls_ex813y1 s) = 1) ∧ ∀ s, ∑ s', ls_ex813P s s' = 1 := by
  refine ⟨fun s ↦ by ring, fun s ↦ ?_⟩
  fin_cases s <;> norm_num [ls_ex813P, Fin.sum_univ_three]

/-- LS, Exercise 8.13(a)–(b), p. 316: with constant consumption, the Euler equation
`Q(s'|s) = β P(s'|s) u'(c̄)/u'(c̄) = β P(s'|s)` holds for any utility with `u'(c̄) ≠ 0`. -/
theorem exercise_8_13_euler {β du : ℝ} (hdu : du ≠ 0) (s s' : Fin 3) :
    β * ls_ex813P s s' * du / du = β * ls_ex813P s s' := by field_simp

/-- LS, Exercise 8.13(a), p. 316: the natural debt limits of consumer 1,
`Ā¹ = (0, 1/2, 1)/(1 − β)`, solve `Ā¹(s) = y¹(s) + Σ_{s'} Q(s'|s) Ā¹(s')` with `Q = βP`, and those
of consumer 2 are `1/(1 − β) − Ā¹`. -/
theorem exercise_8_13_debt_limits {β : ℝ} (hβ1 : β < 1) (s : Fin 3) :
    let A1 : Fin 3 → ℝ := ![0, 1 / 2 / (1 - β), 1 / (1 - β)]
    A1 s = ls_ex813y1 s + ∑ s', β * ls_ex813P s s' * A1 s' ∧
      1 / (1 - β) - A1 s =
        (1 - ls_ex813y1 s) + ∑ s', β * ls_ex813P s s' * (1 / (1 - β) - A1 s') := by
  intro A1
  have h : 1 - β ≠ 0 := by linarith
  constructor <;> fin_cases s <;>
    simp [A1, ls_ex813y1, ls_ex813P, Fin.sum_univ_three] <;> field_simp <;> ring

/-- LS, Exercise 8.13(b), p. 316: the equilibrium with Arrow securities. Consumption is
`c¹ = c² = 1/2` in every state, Arrow prices are `βP`, consumer 1 holds
`a¹ = (1/2, 0, −1/2)/(1 − β)` and consumer 2 holds `a² = −a¹`; each consumer's budget
`c + Σ_{s'} Q(s'|s) a(s') = y(s) + a(s)` holds in every state, the Arrow markets clear, initial
wealth is zero (`s₀ = 1`), and holdings respect the natural debt limits `a ≥ −Ā`. -/
theorem exercise_8_13_b {β : ℝ} (hβ1 : β < 1) (s : Fin 3) :
    let a1 : Fin 3 → ℝ := ![1 / 2 / (1 - β), 0, -(1 / 2 / (1 - β))]
    let A1 : Fin 3 → ℝ := ![0, 1 / 2 / (1 - β), 1 / (1 - β)]
    1 / 2 + ∑ s', β * ls_ex813P s s' * a1 s' = ls_ex813y1 s + a1 s ∧
      1 / 2 + ∑ s', β * ls_ex813P s s' * (-a1 s') = (1 - ls_ex813y1 s) + -a1 s ∧
      a1 s + -a1 s = 0 ∧ a1 1 = 0 ∧ -A1 s ≤ a1 s ∧ -(1 / (1 - β) - A1 s) ≤ -a1 s := by
  intro a1 A1
  have h : 0 < 1 - β := by linarith
  have h' : 1 - β ≠ 0 := h.ne'
  have hp : 0 < (2 : ℝ)⁻¹ / (1 - β) := by positivity
  have hp1 : 1 / 2 / (1 - β) ≤ 1 / (1 - β) := by
    rw [div_le_div_iff_of_pos_right h]; norm_num
  refine ⟨?_, ?_, by ring, by simp [a1], ?_, ?_⟩
  · fin_cases s <;> simp [a1, ls_ex813y1, ls_ex813P, Fin.sum_univ_three] <;> field_simp <;> ring
  · fin_cases s <;> simp [a1, ls_ex813y1, ls_ex813P, Fin.sum_univ_three] <;> field_simp <;> ring
  · fin_cases s <;> simp [a1, A1] at hp1 ⊢ <;> linarith
  · fin_cases s <;> simp [a1, A1] at hp1 ⊢ <;> linarith

/-- LS, Exercise 8.13(c), p. 316: "simulating by hand". The only histories of positive
probability are `1, 0, 0, …` and `1, 2, 2, …`; along them `c¹_t = c²_t = 1/2` and consumer 1's
wealth is `a¹₀ = 0` and `a¹_t = 1/(2(1 − β))`, respectively `−1/(2(1 − β))`, for `t ≥ 1`;
consumer 2's wealth is the negative. -/
theorem exercise_8_13_c {β : ℝ} (t : ℕ) (ht : 1 ≤ t) :
    let a1 : Fin 3 → ℝ := ![1 / 2 / (1 - β), 0, -(1 / 2 / (1 - β))]
    let path0 : ℕ → Fin 3 := fun t ↦ if t = 0 then 1 else 0
    let path2 : ℕ → Fin 3 := fun t ↦ if t = 0 then 1 else 2
    a1 (path0 0) = 0 ∧ a1 (path2 0) = 0 ∧ a1 (path0 t) = 1 / (2 * (1 - β)) ∧
      a1 (path2 t) = -(1 / (2 * (1 - β))) ∧
      (∀ τ, ls_ex813P (path0 τ) (path0 (τ + 1)) ≠ 0) ∧
      ∀ τ, ls_ex813P (path2 τ) (path2 (τ + 1)) ≠ 0 := by
  intro a1 path0 path2
  have ht0 : t ≠ 0 := by omega
  refine ⟨by simp [a1, path0], by simp [a1, path2], ?_, ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · simp only [a1, path0, ht0, ↓reduceIte]; simp; ring
  · simp only [a1, path2, ht0, ↓reduceIte]; simp; ring
  · rcases Nat.eq_zero_or_pos τ with rfl | hτ
    · simp [path0, ls_ex813P]
    · simp [path0, ls_ex813P, hτ.ne']
  · rcases Nat.eq_zero_or_pos τ with rfl | hτ
    · simp [path2, ls_ex813P]
    · simp [path2, ls_ex813P, hτ.ne']

/-- LS, Exercise 8.17(e), p. 320: consumer 2's beliefs. Under `(π₀, P̂)`, the history
`1, s, s, …, s` (`s ∈ {0, 2}`, length `t + 1 ≥ 2`) has probability `P̂(s|1) = .4` or `.6`, the
product of the transition probabilities along it; every other history has probability zero. -/
theorem exercise_8_17_e (t : ℕ) :
    (∏ k ∈ range (t + 1), (!![1, 0, 0; 4 / 10, 0, 6 / 10; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        (if k = 0 then 1 else 0) 0) = 4 / 10 ∧
      (∏ k ∈ range (t + 1), (!![1, 0, 0; 4 / 10, 0, 6 / 10; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        (if k = 0 then 1 else 2) 2) = 6 / 10 := by
  constructor
  · rw [prod_range_succ']
    simp
  · rw [prod_range_succ']
    simp

/-- Consumer 1's normalised wealth in Exercise 8.17(h): `w₁ = (5 + β)/(10 + β)`. -/
noncomputable def ls_ex817w (β : ℝ) : ℝ := (5 + β) / (10 + β)

/-- LS, Exercise 8.17(g)–(h), p. 320: the time-0 equilibrium under diverse beliefs. With
`w₁ = (5 + β)/(10 + β)`, `w₂ = 1 − w₁`, the prices `q_t(h) = βᵗ (w₁π¹(h) + w₂π²(h))` (`π¹ = .5`,
`π² = .4` on the history ending in state `0`; `.5`, `.6` on the one ending in state `2`) and the
allocation `c¹(h) = w₁π¹(h)/(w₁π¹(h) + w₂π²(h))`, `c² = 1 − c¹` (from date 1; `c¹₀ = w₁`):
both consumers' first-order conditions `βᵗπⁱ/cⁱ = μᵢ q` hold with `μᵢ = 1/wᵢ`, and consumer 1's
budget `w₁/(1 − β) = 1/2 + β/(1 − β) (.5w₁ + .6w₂)` holds (the value of `c¹` equals the value of
`y¹`; consumer 2's budget follows from market clearing). -/
theorem exercise_8_17_h {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (bt : ℝ) (p1 p2 : ℝ) (hp1 : 0 < p1)
    (hp2 : 0 < p2) :
    let w1 := ls_ex817w β
    let q := bt * (w1 * p1 + (1 - w1) * p2)
    let c1 := w1 * p1 / (w1 * p1 + (1 - w1) * p2)
    0 < w1 ∧ w1 < 1 ∧ bt * p1 / c1 = w1⁻¹ * q ∧ bt * p2 / (1 - c1) = (1 - w1)⁻¹ * q ∧
      w1 / (1 - β) = 1 / 2 + β / (1 - β) * (1 / 2 * w1 + 6 / 10 * (1 - w1)) := by
  intro w1 q c1
  have h10 : 0 < 10 + β := by linarith
  have hw0 : 0 < w1 := by simp only [w1, ls_ex817w]; positivity
  have hw1 : w1 < 1 := by
    simp only [w1, ls_ex817w]; rw [div_lt_one h10]; linarith
  have hw1' : 0 < 1 - w1 := by linarith
  have hden : 0 < w1 * p1 + (1 - w1) * p2 := by positivity
  have hc1 : 1 - c1 = (1 - w1) * p2 / (w1 * p1 + (1 - w1) * p2) := by
    simp only [c1]; field_simp; ring
  refine ⟨hw0, hw1, ?_, ?_, ?_⟩
  · simp only [c1, q]; field_simp
  · rw [hc1]; simp only [q]; field_simp
  · have h : 1 - β ≠ 0 := by linarith
    simp only [w1, ls_ex817w]
    field_simp
    ring

/-- LS, Exercise 8.17(i), p. 320: sequential trading. At `t = 0` the Arrow prices are
`Q(0|1) = β(.5w₁ + .4w₂)` and `Q(2|1) = β(.5w₁ + .6w₂)`; from `t = 1` on the state is absorbing and
consumption constant, so consumer 1's holdings are `a¹(0) = c¹(0)/(1 − β)` (endowment `0`) and
`a¹(2) = (c¹(2) − 1)/(1 − β)` (endowment `1`), and the date-0 budget
`c¹₀ + Q(0|1) a¹(0) + Q(2|1) a¹(2) = y¹₀ = 1/2` holds with `c¹₀ = w₁`. -/
theorem exercise_8_17_i {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let w1 := ls_ex817w β
    let c10 := w1 * (1 / 2) / (w1 * (1 / 2) + (1 - w1) * (4 / 10))
    let c12 := w1 * (1 / 2) / (w1 * (1 / 2) + (1 - w1) * (6 / 10))
    w1 + β * (w1 * (1 / 2) + (1 - w1) * (4 / 10)) * (c10 / (1 - β)) +
        β * (w1 * (1 / 2) + (1 - w1) * (6 / 10)) * ((c12 - 1) / (1 - β)) = 1 / 2 := by
  intro w1 c10 c12
  have h10 : 0 < 10 + β := by linarith
  have hw0 : 0 < w1 := by simp only [w1, ls_ex817w]; positivity
  have hw1 : 0 < 1 - w1 := by
    simp only [w1, ls_ex817w]; rw [sub_pos, div_lt_one h10]; linarith
  have hd0 : 0 < w1 * (1 / 2) + (1 - w1) * (4 / 10) := by positivity
  have hd2 : 0 < w1 * (1 / 2) + (1 - w1) * (6 / 10) := by positivity
  have h : 1 - β ≠ 0 := by linarith
  have e0 : (w1 * (1 / 2) + (1 - w1) * (4 / 10)) * c10 = w1 * (1 / 2) := by
    simp only [c10]; field_simp
  have e2 : (w1 * (1 / 2) + (1 - w1) * (6 / 10)) * (c12 - 1) = -((1 - w1) * (6 / 10)) := by
    simp only [c12]; field_simp; ring
  have key : β * (w1 * (1 / 2) + (1 - w1) * (4 / 10)) * (c10 / (1 - β)) +
      β * (w1 * (1 / 2) + (1 - w1) * (6 / 10)) * ((c12 - 1) / (1 - β)) =
      β * (w1 * (1 / 2) - (1 - w1) * (6 / 10)) / (1 - β) := by
    rw [show β * (w1 * (1 / 2) + (1 - w1) * (4 / 10)) * (c10 / (1 - β)) =
        β * ((w1 * (1 / 2) + (1 - w1) * (4 / 10)) * c10) / (1 - β) by ring,
      show β * (w1 * (1 / 2) + (1 - w1) * (6 / 10)) * ((c12 - 1) / (1 - β)) =
        β * ((w1 * (1 / 2) + (1 - w1) * (6 / 10)) * (c12 - 1)) / (1 - β) by ring, e0, e2]
    ring
  rw [add_assoc, key]
  simp only [w1, ls_ex817w]
  field_simp
  ring

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 8.8: optimal taxation (tax smoothing)

Ljungqvist and Sargent (LS), Chapter 8, Exercise 8.8, pp. 311–312.

The government minimises `E₀ Σ βᵗ W(R_t)` subject to the value of revenues covering the value
of purchases, both valued at the exogenous prices `p⁰_t(gᵗ) = βᵗ π_t(gᵗ)`.

* (a)–(b) Over any index set of date–history nodes with weights `w = βᵗπ_t ≥ 0` summing to `Ŵ`,
  if `W` is convex and differentiable with `W'(R̄) ≥ 0`, the constant plan
  `R̄ = (Σ w g)/Ŵ = (1 − β) E₀ Σ βᵗ g_t` minimises the expected dead-weight loss among all plans
  with `Σ w R ≥ Σ w g` (`exercise_8_8_b`). This holds in particular for `W(R) = R²/2`.
* (b) With the book's numbers (`ḡ = (.2, 1)`, `P = [.8 .2; .5 .5]`, `g₀ = .2`), the value of
  purchases `v = g + βPv` is `v = (v₁, v₁ + 8/(10 − 3β))`, `v₁ = (2 + β)/((1 − β)(10 − 3β))`, so
  `R̄ = (1 − β)v₁ = (2 + β)/(10 − 3β)` (`exercise_8_8_b_numbers`).
* (c) The one-period Arrow price at `t` of a claim on `g_{t+1} = g'` is
  `p⁰_{t+1}/p⁰_t = β P(g'|g)` (`exercise_8_8_c`).
* (d)–(e) The government's holdings of Arrow securities entering a state are the value of its
  future deficits `B(g) = v(g) − R̄/(1 − β)`: `B(peace) = 0`, `B(war) = 8/(10 − 3β) > 0`, and the
  sequential budget `B(g) = g − R̄ + β Σ_{g'} P(g'|g) B(g')` holds in both states
  (`exercise_8_8_d`). The government runs a surplus in peace, used to buy claims that pay
  off in war; in war it runs a deficit financed by those claims: it insures against war.

The book writes `B_t(g_t)` for the securities the government *issued*; with that sign convention
`B(war) = −8/(10 − 3β)`.
-/

namespace LS.CompleteMarkets

open Set

/-- The tangent-line inequality for a convex function, `f x + f'(x)(y − x) ≤ f y`. -/
theorem ls_convex_tangent {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) {x y f' : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f f' x) : f x + f' * (y - x) ≤ f y := by
  have h := ls_concave_tangent hf.neg hx hy hd.neg
  simp only [Pi.neg_apply] at h
  linarith

/-- LS, Exercise 8.8(a)–(b), p. 312: tax smoothing. Over date–history nodes `H` with weights
`w ≥ 0` (`w = βᵗ π_t`), `Σ w = Ŵ > 0`, let `R̄ = (Σ w g)/Ŵ`. If the dead-weight loss `W` is convex
and differentiable at `R̄` with `W'(R̄) ≥ 0`, then every revenue plan with
`Σ w R ≥ Σ w g` has `Σ w W(R) ≥ Σ w W(R̄)`: the constant plan is optimal. -/
theorem exercise_8_8_b {H : Type*} {w g R : H → ℝ} {W : ℝ → ℝ} {dW Wsum : ℝ}
    (hw : ∀ x, 0 ≤ w x) (sw : HasSum w Wsum) (hW0 : 0 < Wsum)
    (sR : Summable fun x ↦ w x * R x) (sWR : Summable fun x ↦ w x * W (R x))
    (hconv : ConvexOn ℝ univ W) (hd : HasDerivAt W dW ((∑' x, w x * g x) / Wsum))
    (hdW : 0 ≤ dW) (hbud : ∑' x, w x * g x ≤ ∑' x, w x * R x) :
    ∑' x, w x * W ((∑' x, w x * g x) / Wsum) ≤ ∑' x, w x * W (R x) := by
  set Rb := (∑' x, w x * g x) / Wsum
  have hpt : ∀ x, w x * W Rb + dW * (w x * R x - w x * Rb) ≤ w x * W (R x) := by
    intro x
    have e := mul_le_mul_of_nonneg_left (ls_convex_tangent hconv (mem_univ Rb)
      (mem_univ (R x)) hd) (hw x)
    nlinarith
  have s1 : Summable fun x ↦ w x * W Rb + dW * (w x * R x - w x * Rb) :=
    (sw.summable.mul_right _).add ((sR.sub (sw.summable.mul_right Rb)).mul_left dW)
  have h := s1.tsum_le_tsum hpt sWR
  rw [(sw.summable.mul_right _).tsum_add ((sR.sub (sw.summable.mul_right Rb)).mul_left dW),
    (sR.sub (sw.summable.mul_right Rb)).tsum_mul_left, sR.tsum_sub (sw.summable.mul_right Rb)]
    at h
  have c1 : ∑' x, w x * W Rb = Wsum * W Rb := by rw [sw.summable.tsum_mul_right, sw.tsum_eq]
  have c2 : ∑' x, w x * Rb = Wsum * Rb := by rw [sw.summable.tsum_mul_right, sw.tsum_eq]
  rw [c1, c2] at h
  rw [c1]
  have hRb : Wsum * Rb = ∑' x, w x * g x := by simp only [Rb]; field_simp
  have : 0 ≤ dW * (∑' x, w x * R x - Rb * Wsum) := by
    refine mul_nonneg hdW ?_
    rw [mul_comm Rb, hRb]; linarith
  nlinarith

/-- LS, Exercise 8.8(b), p. 312: `W(R) = R²/2` is convex with `W'(R) = R`, so for nonnegative
purchases the hypotheses of `exercise_8_8_b` hold. -/
theorem exercise_8_8_b_quadratic (R : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) ∧ HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) R R := by
  refine ⟨?_, by simpa using ((hasDerivAt_pow 2 R).div_const 2)⟩
  have h := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).smul (c := (1 / 2 : ℝ)) (by norm_num)
  refine h.congr fun x _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- LS, Exercise 8.8(b), p. 312, the book's numbers: with `ḡ = (.2, 1)`, `P = [.8 .2; .5 .5]`,
the value of purchases `v(g) = g + β Σ_{g'} P(g'|g) v(g')` is
`v₁ = (2 + β)/((1 − β)(10 − 3β))`, `v₂ = v₁ + 8/(10 − 3β)`, and from `g₀ = .2` the smoothed tax is
`R̄ = (1 − β) v₁ = (2 + β)/(10 − 3β)`. -/
theorem exercise_8_8_b_numbers {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let v1 := (2 + β) / ((1 - β) * (10 - 3 * β))
    let v2 := v1 + 8 / (10 - 3 * β)
    v1 = 2 / 10 + β * (8 / 10 * v1 + 2 / 10 * v2) ∧ v2 = 1 + β * (5 / 10 * v1 + 5 / 10 * v2) ∧
      (1 - β) * v1 = (2 + β) / (10 - 3 * β) := by
  intro v1 v2
  have h1 : 1 - β ≠ 0 := by linarith
  have h2 : 10 - 3 * β ≠ 0 := by linarith
  have h3 : 10 - β * 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [v2, v1] <;> field_simp <;> ring

/-- LS, Exercise 8.8(c), p. 312: with `p⁰_t(gᵗ) = βᵗ π_t(gᵗ)` and
`π_{t+1}(gᵗ⁺¹) = π_t(gᵗ) P(g'|g_t)`, the one-period Arrow price is `β P(g'|g_t)`. -/
theorem exercise_8_8_c {β pt Pgg : ℝ} (t : ℕ) (hβ : β ≠ 0) (hp : pt ≠ 0) :
    β ^ (t + 1) * (pt * Pgg) / (β ^ t * pt) = β * Pgg := by
  rw [pow_succ]; field_simp

/-- LS, Exercise 8.8(d)–(e), p. 312: the government's Arrow-security holdings entering each
state, `B(peace) = 0` and `B(war) = 8/(10 − 3β) > 0`, satisfy the sequential budget
`B(g) = g − R̄ + β Σ_{g'} P(g'|g) B(g')` in both states, with `R̄ = (2 + β)/(10 − 3β)`. -/
theorem exercise_8_8_d {β : ℝ} (hβ1 : β < 1) :
    let Rb := (2 + β) / (10 - 3 * β)
    let Bw := 8 / (10 - 3 * β)
    (0 : ℝ) = 2 / 10 - Rb + β * (8 / 10 * 0 + 2 / 10 * Bw) ∧
      Bw = 1 - Rb + β * (5 / 10 * 0 + 5 / 10 * Bw) ∧ 0 < Bw ∧
      Rb - 2 / 10 = β * (2 / 10) * Bw ∧ 1 - Rb = Bw - β * (5 / 10) * Bw := by
  intro Rb Bw
  have h2 : 0 < 10 - 3 * β := by linarith
  have h3 : 10 - β * 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, by positivity, ?_, ?_⟩ <;> simp only [Rb, Bw] <;> field_simp <;> ring

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 8.11, 8.12 and 8.21: twisted measures and relative entropy

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.11, 8.12, 8.21, pp. 314–315, 323.

At each date `t` the histories form a finite set `N t`; `m_t(sᵗ) = βᵗ uᵢ'(cⁱ_t(sᵗ)) π_t(sᵗ)/μᵢ`
is the Arrow–Debreu price `q⁰_t(sᵗ)` by (8.5.4).

* Exercise 8.11: `b_t = Σ_{sᵗ} m_t(sᵗ)` is the price of a sure claim on one unit at `t` (a
  `t`-period zero-coupon bond) (`exercise_8_11_bond`); `π̃_t = m_t/b_t` is a probability
  measure, positive exactly where `π_t` is (`exercise_8_11_prob`); and
  `a₀ = Σ_t Σ_{sᵗ} m_t d_t = Σ_t b_t Ẽ_t d_t` (`exercise_8_11_rep`).
* Exercise 8.12: with `p⁰_t = q⁰_t/(βᵗπ_t)`, `a₀ = Σ_t Σ_{sᵗ} βᵗ p⁰_t d_t π_t = E₀ Σ βᵗ p⁰_t d_t`
  (`exercise_8_12`), using that `q⁰_t = 0` wherever `π_t = 0` (which (8.5.4) gives).
* Exercise 8.21: for densities `f > 0`, `f̃ ≥ 0` with respect to any measure, with `∫ f = ∫ f̃ = 1`,
  `ent(f, f̃) = ∫ f̃ log(f̃/f) ≥ 0` and `ent(f̃, f̃) = 0` (`exercise_8_21`), by the hints: with
  `m = f̃/f`, `ent = ∫ m log m · f` (`exercise_8_21_hint1`), `m log m ≥ m − 1`
  (`exercise_8_21_hint2`) and `∫ m f = 1` (`exercise_8_21_hint3`). The finite-state version is
  `ls_ent_nonneg` (footnote 17).
-/

namespace LS.CompleteMarkets

open Finset Real MeasureTheory

/-- LS, Exercise 8.11, p. 315: `b_t = Σ_{sᵗ} q⁰_t(sᵗ)` is the time-0 price of the payout `1` at
every date-`t` history, a `t`-period zero-coupon bond. -/
theorem exercise_8_11_bond {N : Type*} [Fintype N] (q : N → ℝ) :
    ∑ s, q s * 1 = ∑ s, q s := by simp

/-- LS, Exercise 8.11, p. 315: the twisted measure `π̃_t = m_t/b_t`, `m_t = βᵗ u'(c_t) π_t/μ`,
is a probability measure on date-`t` histories, and it is equivalent to `π_t`: `π̃_t(sᵗ) > 0`
iff `π_t(sᵗ) > 0` (given `β, μ > 0`, `u' > 0`). -/
theorem exercise_8_11_prob {N : Type*} [Fintype N] {pr du : N → ℝ} {bt mu : ℝ} (hbt : 0 < bt)
    (hmu : 0 < mu) (hpr : ∀ s, 0 ≤ pr s) (hdu : ∀ s, 0 < du s)
    (hb : 0 < ∑ s, bt * du s * pr s / mu) :
    let m : N → ℝ := fun s ↦ bt * du s * pr s / mu
    (∀ s, 0 ≤ m s / ∑ s', m s') ∧ ∑ s, m s / ∑ s', m s' = 1 ∧
      ∀ s, (0 < m s / ∑ s', m s' ↔ 0 < pr s) := by
  intro m
  have hm : ∀ s, 0 ≤ m s := fun s ↦ by simp only [m]; have := hdu s; have := hpr s; positivity
  refine ⟨fun s ↦ div_nonneg (hm s) hb.le, ?_, fun s ↦ ?_⟩
  · rw [← sum_div, div_self hb.ne']
  · rw [div_pos_iff_of_pos_right hb]
    simp only [m]
    constructor
    · intro h
      by_contra hc
      have : pr s = 0 := le_antisymm (not_lt.mp hc) (hpr s)
      rw [this] at h; simp at h
    · intro h; have := hdu s; positivity

/-- LS, Exercise 8.11, (1), p. 314: `a₀ = Σ_t Σ_{sᵗ} m_t(sᵗ) d_t(sᵗ) = Σ_t b_t Σ_{sᵗ} d_t π̃_t
= Ẽ₀ Σ_t b_t d_t`, with `b_t = Σ m_t > 0` and `π̃_t = m_t/b_t`. -/
theorem exercise_8_11_rep {N : ℕ → Type*} [∀ t, Fintype (N t)] (m d : ∀ t, N t → ℝ)
    (hb : ∀ t, 0 < ∑ s, m t s) :
    ∑' t, ∑ s, m t s * d t s = ∑' t, (∑ s', m t s') * ∑ s, d t s * (m t s / ∑ s', m t s') := by
  refine tsum_congr fun t ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  have := (hb t).ne'
  field_simp

/-- LS, Exercise 8.12, p. 315: the Harrison–Kreps representation. With
`p⁰_t(sᵗ) = q⁰_t(sᵗ)/(βᵗ π_t(sᵗ))` and `q⁰_t = 0` where `π_t = 0`,
`a₀ = Σ_t Σ_{sᵗ} q⁰_t d_t = Σ_t Σ_{sᵗ} βᵗ p⁰_t d_t π_t`. -/
theorem exercise_8_12 {N : ℕ → Type*} [∀ t, Fintype (N t)] {β : ℝ} (hβ : β ≠ 0)
    (q pr d : ∀ t, N t → ℝ) (hq0 : ∀ t s, pr t s = 0 → q t s = 0) :
    ∑' t, ∑ s, q t s * d t s = ∑' t, ∑ s, β ^ t * (q t s / (β ^ t * pr t s)) * d t s * pr t s := by
  refine tsum_congr fun t ↦ sum_congr rfl fun s _ ↦ ?_
  by_cases h : pr t s = 0
  · simp [h, hq0 t s h]
  · have : β ^ t ≠ 0 := pow_ne_zero t hβ
    field_simp

/-- LS, Exercise 8.21, Hint 2, p. 323: `m log m ≥ m − 1` for `m ≥ 0`. -/
theorem exercise_8_21_hint2 {m : ℝ} (hm : 0 ≤ m) : m - 1 ≤ m * log m := by
  rcases hm.eq_or_lt with rfl | hm
  · simp
  · have h := log_le_sub_one_of_pos (inv_pos.mpr hm)
    rw [log_inv] at h
    have h' := mul_le_mul_of_nonneg_left h hm.le
    rw [mul_sub, mul_inv_cancel₀ hm.ne', mul_one] at h'
    linarith

/-- LS, Exercise 8.21, Hint 1, p. 323: with `m = f̃/f`, `f̃ log(f̃/f) = m log m · f`. -/
theorem exercise_8_21_hint1 {Ω : Type*} {f ft : Ω → ℝ} (hf : ∀ s, 0 < f s) (s : Ω) :
    ft s * log (ft s / f s) = ft s / f s * log (ft s / f s) * f s := by
  have := (hf s).ne'
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- LS, Exercise 8.21, Hint 3, p. 323: `∫ m f = ∫ f̃ = 1`. -/
theorem exercise_8_21_hint3 {f ft : Ω → ℝ} (hf : ∀ s, 0 < f s) (hft1 : ∫ s, ft s ∂μ = 1) :
    ∫ s, ft s / f s * f s ∂μ = 1 := by
  rw [← hft1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  have := (hf s).ne'
  simp only
  field_simp

/-- LS, Exercise 8.21, p. 323: relative entropy is nonnegative and vanishes on the diagonal.
For densities `f > 0` and `f̃ ≥ 0` with `∫ f = ∫ f̃ = 1` and `f̃ log(f̃/f)` integrable,
`ent(f, f̃) = ∫ f̃ log(f̃/f) ≥ 0`, and `ent(f̃, f̃) = ∫ f̃ log(f̃/f̃) = 0`. -/
theorem exercise_8_21 {f ft : Ω → ℝ} (hf : ∀ s, 0 < f s) (hft : ∀ s, 0 ≤ ft s)
    (if1 : Integrable f μ) (ift : Integrable ft μ)
    (ient : Integrable (fun s ↦ ft s * log (ft s / f s)) μ)
    (hf1 : ∫ s, f s ∂μ = 1) (hft1 : ∫ s, ft s ∂μ = 1) :
    0 ≤ ∫ s, ft s * log (ft s / f s) ∂μ ∧ ∫ s, ft s * log (ft s / ft s) ∂μ = 0 := by
  constructor
  · have hpt : ∀ s, ft s - f s ≤ ft s * log (ft s / f s) := by
      intro s
      have h := mul_le_mul_of_nonneg_right
        (exercise_8_21_hint2 (div_nonneg (hft s) (hf s).le)) (hf s).le
      rw [← exercise_8_21_hint1 hf s, sub_mul, div_mul_cancel₀ _ (hf s).ne', one_mul] at h
      exact h
    have := integral_mono (ift.sub if1) ient hpt
    simp only [Pi.sub_apply] at this
    rw [integral_sub ift if1, hft1, hf1, sub_self] at this
    exact this
  · have : (fun s ↦ ft s * log (ft s / ft s)) = fun _ ↦ 0 := by
      funext s
      rcases (hft s).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [div_self h.ne', log_one, mul_zero]
    rw [this, integral_zero]

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 8.14 (Weill): CRRA risk sharing, spanning with bonds, and default

Ljungqvist and Sargent (LS), Chapter 8, Exercise 8.14, pp. 316–317.

Two types with CRRA utility `c^{1−γ}/(1−γ)` and endowments `y⁰ = (1 − s)ȳ⁰`, `y¹ = s ȳ¹`.

* (a) With constant shares `cʲ = αⱼ y`, the prices `q⁰_t = βᵗ π_t (y_t/y_0)^{−γ}` satisfy both
  types' first-order conditions with `μⱼ = (αⱼ y_0)^{−γ}` (`exercise_8_14_a`); `αⱼ` is type `j`'s
  share of the value of the aggregate endowment (`ls_alpha_wealth_share`, §8.6).
* (b) The same prices are those of the single-agent economy `(Ū, y)` with `Ū = E₀ Σ βᵗ u(c_t)`
  and the same `u`: its first-order condition holds whatever the distribution of endowments
  (`exercise_8_14_b`).
* (c)(iii) Two risk-free bonds (one- and two-period) span the two Arrow securities at `t + 1` iff
  the next-period price of the one-period bond differs across states, `p₁(0) ≠ p₁(1)`
  (`exercise_8_14_c`); without aggregate uncertainty `p₁ ≡ β` and they do not
  (`exercise_8_14_c_no_aggregate`).
* (d) With the deterministic alternation `s = 1, 0, 1, 0, …`: the wealths are
  `W¹ = ȳ¹/(1 − β²)` and `W⁰ = β (ȳ⁰/ȳ¹)^{−γ} ȳ⁰/(1 − β²)` (`exercise_8_14_d_wealth`), so
  `α₁ = 1/(1 + β (ȳ⁰/ȳ¹)^{1−γ})` (`exercise_8_14_d_share`); type 1 consumes the larger share iff
  `β (ȳ⁰/ȳ¹)^{1−γ} < 1`, which always holds for `γ ≤ 1` (`exercise_8_14_d_le_one`) but can fail
  for `γ > 1` (`exercise_8_14_d_counterexample`: `γ = 2`, `β = 1/2`, `ȳ⁰ = 1`, `ȳ¹ = 4`).
* (e) Default at `t = 1`: for `γ ≥ 1` the autarky value is `−∞` (zero consumption in even
  periods; `u(c) → −∞` as `c ↓ 0`, `exercise_8_14_e_never`), so type 0 never defaults; for
  `γ < 1` the contract and autarky values are `α₀^{1−γ}(ȳ₀^{1−γ} + β ȳ₁^{1−γ})/((1−γ)(1−β²))` and
  `ȳ₀^{1−γ}/((1−γ)(1−β²))` (`exercise_8_14_e_values`), and default can occur
  (`exercise_8_14_e_default`: `γ = 1/2`, `β = 1/4`, `ȳ⁰ = 1`, `ȳ¹ = 4`).

Correction. The exercise says "booms `y_t(1) = ȳ⁰`"; booms are `y_t(1) = ȳ¹`.
-/

namespace LS.CompleteMarkets

open Real Filter Topology

/-- LS, Exercise 8.14(a), p. 316: with `cʲ_t = αⱼ y_t` and `μⱼ = (αⱼ y₀)^{−γ}`, the prices
`q⁰_t = βᵗ π_t (y_t/y₀)^{−γ}` satisfy `βᵗ π_t (cʲ_t)^{−γ} = μⱼ q⁰_t` for every type `j`. -/
theorem exercise_8_14_a {γ bt pr α y0 yt : ℝ} (hα : 0 < α) (hy0 : 0 < y0) (hyt : 0 < yt) :
    bt * pr * (α * yt) ^ (-γ) = (α * y0) ^ (-γ) * (bt * pr * (yt / y0) ^ (-γ)) := by
  rw [mul_rpow hα.le hyt.le, mul_rpow hα.le hy0.le, div_rpow hyt.le hy0.le]
  have := rpow_pos_of_pos hy0 (-γ)
  field_simp

/-- LS, Exercise 8.14(b), p. 316: the representative consumer with the same CRRA `u`, consuming
the aggregate endowment, has the first-order condition `βᵗ π_t u'(y_t)/u'(y₀) = q⁰_t` — the same
prices, whatever the distribution of the endowment between the two types. -/
theorem exercise_8_14_b {γ bt pr y0 yt : ℝ} (hy0 : 0 < y0) (hyt : 0 < yt) :
    bt * pr * yt ^ (-γ) / y0 ^ (-γ) = bt * pr * (yt / y0) ^ (-γ) := by
  rw [div_rpow hyt.le hy0.le]; ring

/-- LS, Exercise 8.14(c)(iii), p. 317: at `t + 1` the one-period bond pays `1` in both states
and the two-period bond is worth `p₁(s_{t+1})`; the payoff matrix `[1 p₁(0); 1 p₁(1)]` is
invertible, so the two bonds span the two one-period Arrow securities, iff `p₁(0) ≠ p₁(1)`. -/
theorem exercise_8_14_c (p0 p1 : ℝ) :
    (!![1, p0; 1, p1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ↔ p0 ≠ p1 := by
  rw [Matrix.det_fin_two_of, sub_ne_zero]
  constructor
  · intro h h'; exact h (by rw [h']; ring)
  · intro h h'; exact h (by linarith)

/-- LS, Exercise 8.14(c), p. 317: the one-period bond price is
`p₁(s) = β Σ_{s'} π(s'|s) (y(s')/y(s))^{−γ}`; without aggregate uncertainty (`y` constant) it is
`β` in both states, so the two bonds do not span the Arrow securities. -/
theorem exercise_8_14_c_no_aggregate {β γ y : ℝ} (hy : 0 < y) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : ∀ s, ∑ s', P s s' = 1) (s : Fin 2) :
    β * ∑ s', P s s' * (y / y) ^ (-γ) = β ∧
      (!![1, β; 1, β] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  refine ⟨?_, by simp [Matrix.det_fin_two_of]⟩
  rw [div_self hy.ne', one_rpow]
  simp [hP s]

/-- LS, Exercise 8.14(d), p. 317: with `s = 1, 0, 1, 0, …` and `q_t = βᵗ (y_t/y₀)^{−γ}`
(`q_t = βᵗ` at even and `βᵗ x` at odd dates, `x = (ȳ⁰/ȳ¹)^{−γ}`), type 1's endowment
(`ȳ¹` at even dates) is worth `ȳ¹/(1 − β²)` and type 0's (`ȳ⁰` at odd dates)
`x ȳ⁰ β/(1 − β²)`. -/
theorem exercise_8_14_d_wealth {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x y0 y1 : ℝ) :
    HasSum (fun t ↦ β ^ t * (if t % 2 = 1 then 0 else y1)) (y1 * (1 - β ^ 2)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * ls_ex89y2 (x * y0) t) (x * y0 * (β * (1 - β ^ 2)⁻¹)) :=
  ⟨ls_hasSum_even hβ0 hβ1 y1, ls_hasSum_odd hβ0 hβ1 (x * y0)⟩

/-- LS, Exercise 8.14(d), p. 317: type 1's share is
`α₁ = W¹/(W⁰ + W¹) = 1/(1 + β (ȳ⁰/ȳ¹)^{1−γ})`. -/
theorem exercise_8_14_d_share {β γ y0 y1 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hy0 : 0 < y0)
    (hy1 : 0 < y1) :
    y1 * (1 - β ^ 2)⁻¹ / ((y0 / y1) ^ (-γ) * y0 * (β * (1 - β ^ 2)⁻¹) + y1 * (1 - β ^ 2)⁻¹) =
      1 / (1 + β * (y0 / y1) ^ (1 - γ)) := by
  have h2 : 0 < 1 - β ^ 2 := by nlinarith
  have hr : 0 < y0 / y1 := div_pos hy0 hy1
  have e : (y0 / y1) ^ (1 - γ) = (y0 / y1) ^ (-γ) * (y0 / y1) := by
    rw [show 1 - γ = -γ + 1 by ring, rpow_add_one hr.ne']
  have hx := rpow_pos_of_pos hr (-γ)
  rw [e]
  field_simp
  ring

/-- LS, Exercise 8.14(d), p. 317: if `γ ≤ 1`, type 1 (whose endowment `ȳ¹ > ȳ⁰` comes first)
always consumes the larger share, `α₁ > 1/2`. -/
theorem exercise_8_14_d_le_one {β γ y0 y1 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hy0 : 0 < y0)
    (hy01 : y0 < y1) (hγ : γ ≤ 1) : 1 / 2 < 1 / (1 + β * (y0 / y1) ^ (1 - γ)) := by
  have hr : 0 < y0 / y1 := div_pos hy0 (hy0.trans hy01)
  have hr1 : y0 / y1 < 1 := (div_lt_one (hy0.trans hy01)).mpr hy01
  have hx : (y0 / y1) ^ (1 - γ) ≤ 1 := rpow_le_one hr.le hr1.le (by linarith)
  have hx0 := rpow_pos_of_pos hr (1 - γ)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- LS, Exercise 8.14(d), p. 317: for `γ > 1` type 1 need not consume the larger share. With
`γ = 2`, `β = 1/2`, `ȳ⁰ = 1`, `ȳ¹ = 4`: `β (ȳ⁰/ȳ¹)^{1−γ} = 2`, so `α₁ = 1/3 < 1/2`. -/
theorem exercise_8_14_d_counterexample :
    1 / (1 + (1 / 2 : ℝ) * (1 / 4) ^ (1 - (2 : ℝ))) = 1 / 3 := by
  rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]
  norm_num

/-- LS, Exercise 8.14(e), p. 317: for `γ > 1`, `u(c) = c^{1−γ}/(1−γ) → −∞` as `c ↓ 0`; autarky,
with zero consumption in every even period, is infinitely bad, so type 0 never defaults (for
`γ = 1`, `log c → −∞` likewise). -/
theorem exercise_8_14_e_never {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun c : ℝ ↦ c ^ (1 - γ) / (1 - γ)) (𝓝[>] 0) atBot ∧
      Tendsto log (𝓝[>] 0) atBot := by
  refine ⟨?_, tendsto_log_nhdsGT_zero⟩
  have h := tendsto_rpow_neg_nhdsGT_zero (y := 1 - γ) (by linarith)
  have e : ∀ c : ℝ, c ^ (1 - γ) / (1 - γ) = c ^ (1 - γ) * (1 - γ)⁻¹ := fun c ↦ div_eq_mul_inv _ _
  simp_rw [e]
  exact h.atTop_mul_const_of_neg (inv_lt_zero.mpr (by linarith))

/-- LS, Exercise 8.14(e), p. 317: for `0 < γ < 1` (`ρ = 1 − γ`), from `t = 1` the contract gives
`α₀ȳ⁰` at odd and `α₀ȳ¹` at even dates, autarky `ȳ⁰` and `0`; their values are
`α₀^ρ(ȳ⁰^ρ + β ȳ¹^ρ)/(ρ(1 − β²))` and `ȳ⁰^ρ/(ρ(1 − β²))`. -/
theorem exercise_8_14_e_values {β ρ a0 y0 y1 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ : 0 < ρ)
    (ha0 : 0 ≤ a0) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) :
    HasSum (fun k : ℕ ↦ β ^ k *
        ((if k % 2 = 1 then a0 * y1 else a0 * y0) ^ ρ / ρ))
      (a0 ^ ρ * (y0 ^ ρ + β * y1 ^ ρ) / (ρ * (1 - β ^ 2))) ∧
      HasSum (fun k : ℕ ↦ β ^ k * ((if k % 2 = 1 then 0 else y0) ^ ρ / ρ))
        (y0 ^ ρ / (ρ * (1 - β ^ 2))) := by
  have h2 : 0 < 1 - β ^ 2 := by nlinarith
  have hz : (0 : ℝ) ^ ρ = 0 := zero_rpow hρ.ne'
  constructor
  · have h := (ls_hasSum_even hβ0 hβ1 ((a0 * y0) ^ ρ / ρ)).add
      (ls_hasSum_odd hβ0 hβ1 ((a0 * y1) ^ ρ / ρ))
    convert h using 1
    · funext k; simp only [ls_ex89y2]; split_ifs <;> ring
    · rw [mul_rpow ha0 hy0, mul_rpow ha0 hy1]; field_simp
  · convert ls_hasSum_even hβ0 hβ1 (y0 ^ ρ / ρ) using 1
    · funext k; split_ifs <;> simp [hz]
    · field_simp

/-- LS, Exercise 8.14(e), p. 317: type 0 can gain by defaulting. With `γ = 1/2`, `β = 1/4`,
`ȳ⁰ = 1`, `ȳ¹ = 4`: `α₀ = 1 − α₁ = 1/9` and the contract value
`α₀^{1/2}(1 + β · 4^{1/2}) = 1/2` is below the autarky value `1^{1/2} = 1`. -/
theorem exercise_8_14_e_default :
    1 - 1 / (1 + (1 / 4 : ℝ) * (1 / 4) ^ (1 - (1 / 2 : ℝ))) = 1 / 9 ∧
      (1 / 9 : ℝ) ^ (1 / 2 : ℝ) * ((1 : ℝ) ^ (1 / 2 : ℝ) + 1 / 4 * (4 : ℝ) ^ (1 / 2 : ℝ)) =
        1 / 2 ∧ (1 / 2 : ℝ) < (1 : ℝ) ^ (1 / 2 : ℝ) := by
  have s4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
  have s14 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [div_rpow (by norm_num) (by norm_num), s4, one_rpow]
  have s9 : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
    rw [div_rpow (by norm_num) (by norm_num), one_rpow,
      show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s14]; norm_num
  · rw [s9, one_rpow, s4]; norm_num
  · rw [one_rpow]; norm_num

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 8.15, 8.16, 8.18 and 8.19: diverse beliefs

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.15, 8.16, 8.18, 8.19, pp. 317–322.

Exercise 8.16 (`I` log consumers with beliefs `πⁱ`, Pareto weights `λᵢ`):
* (a) `cⁱ_t = λᵢπⁱ_t/(Σⱼ λⱼπʲ_t) · Y_t` solves the Pareto problem history by history
  (`exercise_8_16_a`);
* (b) shares are the same at two histories iff all likelihood ratios `πⁱ/π¹` are
  (`exercise_8_16_b`): complete risk sharing iff the consumers' beliefs are proportional;
* (c) with `Y_t(sᵗ) = Y_t(s̃ᵗ)` the allocation is the same iff the likelihood ratios are
  (`exercise_8_16_c`);
* (d)–(e) the prices `q⁰_t = βᵗ Σⱼ λⱼπʲ_t/Y_t = βᵗ λᵢ πⁱ_t/cⁱ_t` (for every `i`) support the
  allocation, with date-`t` wealth `βᵗ λᵢ`, i.e. initial wealth `λᵢ/(1 − β)` (`exercise_8_16_d`,
  `exercise_8_16_e`);
* (f) as `λ₂/λ₁ → ∞`, the price kernel `(λ₁π¹ + λ₂π²)/(λ₁ + λ₂)` tends to consumer 2's beliefs
  (`exercise_8_16_f`).

Two-history economies (`s₀ = .5`; history 1: `s = 1` from date 1 on, history 2: `s = 0`):
* Exercise 8.15 (beliefs `(1/3, 2/3)` and `(2/3, 1/3)`, `y¹ = s`, `y² = 1 − s`): wealth shares are
  `1/2` each, prices `q_t = βᵗ/2` on each history, consumer 1 consumes `1/2`, then `1/3` on
  history 1 and `2/3` on history 2; first-order conditions, budgets, the Arrow prices `β/2` and
  the date-1 holdings `−2/(3(1 − β))`, `2/(3(1 − β))` are verified (`exercise_8_15_b`); the
  allocation is Pareto optimal with weights `(1/2, 1/2)` (`exercise_8_15_c`).
* Exercise 8.18 (consumer 1 is sure of history 1, consumer 2 of history 2, `y¹ = s`): the Pareto
  allocation gives each consumer everything on the history he believes in (`exercise_8_18_a`); an
  equilibrium exists and is autarky, with prices `βᵗ/2` (`exercise_8_18_c`).
* Exercise 8.19 (same beliefs, `y¹ = 1 − s`): an equilibrium exists, with the same allocation and
  prices; consumer 1 sells his whole endowment on history 2, and his date-1 debt there,
  `1/(1 − β)`, equals his natural debt limit (`exercise_8_19_c`).
Zero-probability histories are handled by `ls_log_optimal`, which allows zero weights.
-/

namespace LS.CompleteMarkets

open Finset Real Filter Topology

variable {ι : Type*} [Fintype ι]

/-- LS, Exercise 8.16(a), p. 318: at every history, `cⁱ = λᵢπⁱ Y/Σⱼ λⱼπʲ` maximises
`Σᵢ λᵢ πⁱ log cⁱ` subject to `Σᵢ cⁱ ≤ Y` (the Pareto problem is separable across histories). -/
theorem exercise_8_16_a {lam pr c : ι → ℝ} {Y : ℝ} (hlam : ∀ i, 0 < lam i) (hpr : ∀ i, 0 ≤ pr i)
    (hA : 0 < ∑ i, lam i * pr i) (hY : 0 < Y) (hc : ∀ i, 0 ≤ c i)
    (hcpos : ∀ i, 0 < pr i → 0 < c i) (hfeas : ∑ i, c i ≤ Y) :
    ∑ i, lam i * pr i * log (c i) ≤
      ∑ i, lam i * pr i * log (lam i * pr i * Y / ∑ j, lam j * pr j) :=
  ls_log_pareto_node (fun i ↦ mul_nonneg (hlam i).le (hpr i)) hA hY hc
    (fun i h ↦ hcpos i (pos_of_mul_pos_right h (hlam i).le)) hfeas

/-- The Pareto share `λᵢπⁱ/Σⱼ λⱼπʲ` of consumer `i`. -/
noncomputable def ls_share (lam pr : ι → ℝ) (i : ι) : ℝ := lam i * pr i / ∑ j, lam j * pr j

theorem ls_share_eq_ratio {lam pr : ι → ℝ} (i₀ : ι) (hpr : ∀ i, 0 < pr i) (i : ι) :
    ls_share lam pr i = lam i * (pr i / pr i₀) / ∑ j, lam j * (pr j / pr i₀) := by
  have h0 := (hpr i₀).ne'
  have e : ∑ j, lam j * (pr j / pr i₀) = (∑ j, lam j * pr j) / pr i₀ := by
    rw [Finset.sum_div]; exact sum_congr rfl fun j _ ↦ by ring
  rw [e, ls_share, mul_div_assoc', div_div_div_cancel_right₀ h0]

/-- LS, Exercise 8.16(b), p. 318: at two histories with positive beliefs, every consumer's
share of the aggregate endowment is the same iff every likelihood ratio `πⁱ/π¹` is the same. So
the Pareto plan shares risk completely (constant shares) iff all consumers' beliefs are
proportional to one another, i.e. (being probabilities) equal. -/
theorem exercise_8_16_b {lam pr pr' : ι → ℝ} (i₀ : ι) (hlam : ∀ i, 0 < lam i)
    (hpr : ∀ i, 0 < pr i) (hpr' : ∀ i, 0 < pr' i) :
    (∀ i, ls_share lam pr i = ls_share lam pr' i) ↔
      ∀ i, pr i / pr i₀ = pr' i / pr' i₀ := by
  have hS : ∀ q : ι → ℝ, (∀ i, 0 < q i) → 0 < ∑ j, lam j * q j := fun q hq ↦
    (mul_pos (hlam i₀) (hq i₀)).trans_le
      (single_le_sum (fun j _ ↦ (mul_pos (hlam j) (hq j)).le) (mem_univ i₀))
  constructor
  · intro h i
    have hi := h i
    have h0 := h i₀
    simp only [ls_share] at hi h0
    have a := hS pr hpr; have b := hS pr' hpr'
    have := hlam i; have := hlam i₀; have := hpr i₀; have := hpr' i₀
    have hq : lam i * pr i / (lam i₀ * pr i₀) = lam i * pr' i / (lam i₀ * pr' i₀) := by
      rw [← div_div_div_cancel_right₀ a.ne', hi, h0, div_div_div_cancel_right₀ b.ne']
    field_simp at hq ⊢
    nlinarith [hq]
  · intro h i
    rw [ls_share_eq_ratio i₀ hpr, ls_share_eq_ratio i₀ hpr']
    simp only [h]

/-- LS, Exercise 8.16(c), p. 318: if `Y_t(sᵗ) = Y_t(s̃ᵗ)`, the Pareto allocation is the same at
the two histories iff all likelihood ratios are the same there. -/
theorem exercise_8_16_c {lam pr pr' : ι → ℝ} (i₀ : ι) (hlam : ∀ i, 0 < lam i)
    (hpr : ∀ i, 0 < pr i) (hpr' : ∀ i, 0 < pr' i) {Y : ℝ} (hY : 0 < Y) :
    (∀ i, ls_share lam pr i * Y = ls_share lam pr' i * Y) ↔
      ∀ i, pr i / pr i₀ = pr' i / pr' i₀ := by
  rw [← exercise_8_16_b i₀ hlam hpr hpr']
  exact forall_congr' fun i ↦ mul_left_inj' hY.ne'

/-- LS, Exercise 8.16(e), p. 319: the price `q⁰_t = βᵗ Σⱼ λⱼπʲ_t/Y_t` equals
`βᵗ λᵢ πⁱ_t/cⁱ_t` for every consumer `i` with `πⁱ_t > 0`: it is consumer `i`'s first-order
condition `βᵗ πⁱ_t u'(cⁱ_t) = μᵢ q⁰_t` with `μᵢ = 1/λᵢ`. -/
theorem exercise_8_16_e {lam pr : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Y bt : ℝ} (hY : 0 < Y)
    (hA : 0 < ∑ j, lam j * pr j) (i : ι) (hi : 0 < pr i) :
    bt * (∑ j, lam j * pr j) / Y = bt * lam i * pr i / (ls_share lam pr i * Y) := by
  have := hlam i
  simp only [ls_share]
  field_simp

/-- LS, Exercise 8.16(d), p. 319: at these prices consumer `i`'s date-`t` consumption costs
`Σ_{sᵗ} q⁰_t cⁱ_t = βᵗ λᵢ` (beliefs sum to one), so the time-0 wealth `λᵢ/(1 − β)` makes the
Pareto allocation a competitive equilibrium. -/
theorem exercise_8_16_d {N : Type*} [Fintype N] {lam : ι → ℝ} {pr : ι → N → ℝ} {Y : N → ℝ}
    (hY : ∀ s, 0 < Y s) (hA : ∀ s, 0 < ∑ j, lam j * pr j s) (hpr1 : ∀ i, ∑ s, pr i s = 1)
    (bt : ℝ) (i : ι) :
    ∑ s, bt * (∑ j, lam j * pr j s) / Y s * (ls_share lam (fun j ↦ pr j s) i * Y s) =
      bt * lam i := by
  have h : ∀ s, bt * (∑ j, lam j * pr j s) / Y s * (ls_share lam (fun j ↦ pr j s) i * Y s) =
      bt * lam i * pr i s := by
    intro s
    have := (hY s).ne'; have := (hA s).ne'
    simp only [ls_share]; field_simp
  simp only [h, ← mul_sum, hpr1, mul_one]

/-- LS, Exercise 8.16(f), p. 319: with two consumers, as `κ = λ₂/λ₁ → ∞` the normalised price
kernel `(π¹ + κπ²)/(1 + κ)` converges to consumer 2's beliefs `π²`. -/
theorem exercise_8_16_f (p1 p2 : ℝ) :
    Tendsto (fun κ : ℝ ↦ (p1 + κ * p2) / (1 + κ)) atTop (𝓝 p2) := by
  have h1 : Tendsto (fun κ : ℝ ↦ (p1 - p2) / (1 + κ)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_add p2
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  have : 1 + κ ≠ 0 := by linarith
  field_simp
  ring

/-- LS, Exercise 8.15(b), p. 318: the equilibrium. Wealth shares `w₁ = w₂ = 1/2`; on each
history the price is `q_t = βᵗ (w₁π¹ + w₂π²) = βᵗ/2`; consumer 1 consumes `π¹(h)`, i.e. `1/3` on
history 1 and `2/3` on history 2 (and `1/2` at date 0). Verified: consumer 1's first-order
conditions `βᵗ π¹(h) = μ₁ q_t c¹` (`μ₁ = 2`) on both histories, consumer 2's likewise; his budget
`1/2 + β/(2(1 − β)) = 1/2 + β/(2(1 − β))` (value of consumption `= ` value of endowment, which is
`1` on history 1); the Arrow prices at date 0 are `β/2`, his date-1 holdings `a(h) = (c¹(h) −
y¹(h))/(1 − β)` are `−2/(3(1 − β))` and `2/(3(1 − β))`, and the date-0 sequential budget holds. -/
theorem exercise_8_15_b {β : ℝ} (hβ1 : β < 1) (bt : ℝ) :
    let p1 : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let p2 : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let c1 : Fin 2 → ℝ := fun h ↦ (1 / 2) * p1 h / ((1 / 2) * p1 h + (1 / 2) * p2 h)
    let y1 : Fin 2 → ℝ := ![1, 0]
    let a1 : Fin 2 → ℝ := fun h ↦ (c1 h - y1 h) / (1 - β)
    (∀ h, (1 / 2) * p1 h + (1 / 2) * p2 h = 1 / 2) ∧ c1 0 = 1 / 3 ∧ c1 1 = 2 / 3 ∧
      (∀ h, bt * p1 h = 2 * (bt / 2) * c1 h) ∧ (∀ h, bt * p2 h = 2 * (bt / 2) * (1 - c1 h)) ∧
      ∑ h, (1 / 2) * c1 h = ∑ h, (1 / 2) * y1 h ∧
      1 / 2 + ∑ h, β / 2 * a1 h = 1 / 2 ∧ a1 0 = -(2 / (3 * (1 - β))) ∧
      a1 1 = 2 / (3 * (1 - β)) := by
  intro p1 p2 c1 y1 a1
  have h : 1 - β ≠ 0 := by linarith
  have hc0 : c1 0 = 1 / 3 := by simp [c1, p1, p2]; norm_num
  have hc1 : c1 1 = 2 / 3 := by simp [c1, p1, p2]; norm_num
  refine ⟨fun h ↦ ?_, hc0, hc1, fun h ↦ ?_, fun h ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases h <;> simp [p1, p2] <;> norm_num
  · fin_cases h
    · simp only [Fin.zero_eta, hc0]; simp [p1]; ring
    · simp only [Fin.mk_one, hc1]; simp [p1]; ring
  · fin_cases h
    · simp only [Fin.zero_eta, hc0]; simp [p2]; ring
    · simp only [Fin.mk_one, hc1]; simp [p2]; ring
  · simp [Fin.sum_univ_two, hc0, hc1, y1]; norm_num
  · simp only [Fin.sum_univ_two, a1, hc0, hc1, y1]; simp; field_simp; ring
  · simp only [a1, hc0, y1]; simp; field_simp; ring
  · simp only [a1, hc1, y1]; simp; field_simp

/-- LS, Exercise 8.15(c), p. 318: the equilibrium allocation is Pareto optimal: at every
history it solves the planner's problem with weights `λ = (1/2, 1/2)` (`exercise_8_16_a`), the
allocation `c¹ = λ₁π¹/(λ₁π¹ + λ₂π²)` being the one computed in `exercise_8_15_b`. -/
theorem exercise_8_15_c {pr : Fin 2 → ℝ} (hpr : ∀ i, 0 < pr i) {c : Fin 2 → ℝ}
    (hc : ∀ i, 0 < c i) (hfeas : c 0 + c 1 ≤ 1) :
    ∑ i, (1 / 2 : ℝ) * pr i * log (c i) ≤
      ∑ i, (1 / 2 : ℝ) * pr i * log ((1 / 2) * pr i * 1 / ∑ j, (1 / 2 : ℝ) * pr j) :=
  exercise_8_16_a (fun _ ↦ by norm_num) (fun i ↦ (hpr i).le)
    (by simp [Fin.sum_univ_two]; linarith [hpr 0, hpr 1]) one_pos (fun i ↦ (hc i).le)
    (fun i _ ↦ hc i) (by simpa [Fin.sum_univ_two] using hfeas)

/-- LS, Exercise 8.18(a), p. 321: with beliefs `π¹ = (1, 0)` and `π² = (0, 1)` on the two
histories, the Pareto allocation at dates `t ≥ 1` gives consumer 1 everything on history 1 and
nothing on history 2, for any weights; at date 0 the shares are `λ₁/(λ₁ + λ₂)`. -/
theorem exercise_8_18_a {l1 l2 : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) :
    l1 * 1 / (l1 * 1 + l2 * 0) = 1 ∧ l1 * 0 / (l1 * 0 + l2 * 1) = 0 ∧
      l1 * 1 / (l1 * 1 + l2 * 1) = l1 / (l1 + l2) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> simp

/-- LS, Exercise 8.18(b)–(c), p. 321: an equilibrium exists, and it is autarky. With prices
`q₀ = 1`, `q_t(h) = βᵗ/2` (`t ≥ 1`) and `c¹ = y¹ = (1/2; 1 on history 1, 0 on history 2)`,
`c² = y²`, the first-order conditions `βᵗ πⁱ(h) = μᵢ q_t(h) cⁱ_t(h)` of `ls_log_optimal` hold with
`μᵢ = 2` at every node, including the zero-probability ones (both sides `0`), and consumption is
positive wherever the consumer's weight is; budgets hold trivially (no trade). The one-period
Arrow prices at date 0 are `β/2`. -/
theorem exercise_8_18_c (bt : ℝ) :
    let p1 : Fin 2 → ℝ := ![1, 0]
    let p2 : Fin 2 → ℝ := ![0, 1]
    let c1 : Fin 2 → ℝ := ![1, 0]
    (1 : ℝ) = 2 * 1 * (1 / 2) ∧ (∀ h, bt * p1 h = 2 * (bt / 2) * c1 h) ∧
      (∀ h, bt * p2 h = 2 * (bt / 2) * (1 - c1 h)) ∧ (∀ h, 0 < p1 h → 0 < c1 h) ∧
      ∀ h, 0 < p2 h → 0 < 1 - c1 h := by
  intro p1 p2 c1
  refine ⟨by norm_num, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    fin_cases h <;> simp [p1, p2, c1] <;> ring

/-- LS, Exercise 8.19(b)–(c), p. 322: an equilibrium exists. With `y¹ = 1 − s` (`0` on history 1,
`1` on history 2) the prices and allocation of `exercise_8_18_c` remain an equilibrium:
consumer 1's budget `1/2 + Σ_{t≥1} βᵗ/2 · 1 = 1/2 + Σ_{t≥1} βᵗ/2 · 1` holds (he sells his whole
history-2 endowment for history-1 consumption); with Arrow securities his date-1 holdings are
`1/(1 − β)` on history 1 and `−1/(1 − β)` on history 2, the latter exactly his natural debt
limit there (the value of his endowment `1` forever), and the date-0 budget
`1/2 + (β/2)(a(1) + a(2)) = 1/2` holds. -/
theorem exercise_8_19_c {β : ℝ} (hβ1 : β < 1) :
    let c1 : Fin 2 → ℝ := ![1, 0]
    let y1 : Fin 2 → ℝ := ![0, 1]
    let a1 : Fin 2 → ℝ := fun h ↦ (c1 h - y1 h) / (1 - β)
    ∑ h, (1 / 2 : ℝ) * c1 h = ∑ h, (1 / 2 : ℝ) * y1 h ∧ a1 0 = 1 / (1 - β) ∧
      a1 1 = -(1 / (1 - β)) ∧ a1 1 = -(y1 1 / (1 - β)) ∧ 1 / 2 + ∑ h, β / 2 * a1 h = 1 / 2 := by
  intro c1 y1 a1
  have h : 1 - β ≠ 0 := by linarith
  refine ⟨by simp [Fin.sum_univ_two, c1, y1], by simp [a1, c1, y1], ?_, ?_, ?_⟩
  · simp [a1, c1, y1]; ring
  · simp [a1, c1, y1]; ring
  · simp [Fin.sum_univ_two, a1, c1, y1]; ring

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 8.22 and 8.23: heterogeneous beliefs again; the recursive Pareto problem

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.22–8.23, pp. 323–325.

Exercise 8.22 (two log consumers with i.i.d. beliefs `αⁱ`, weights `λ, 1 − λ`; consumer 2 knows
the truth, consumer 1 does not):
* (a) the Pareto allocation `ls_logAlloc` gives
  `c²_t = (1 − λ)L²_t/(λ + (1 − λ)L²_t) · y_t`, `L²_t = π²_t/π¹_t` (`exercise_8_22_a`);
* (b) Arrow prices `Q̃(s'|sᵗ) = q⁰_{t+1}/q⁰_t` with `q⁰_t = βᵗ(λπ¹_t + (1 − λ)π²_t)/y_t` are
  `Q̃ = β (y_t/y(s')) (σ¹_t α¹(s') + σ²_t α²(s'))`, `σⁱ_t = cⁱ_t/y_t` the consumption shares
  (`exercise_8_22_b`);
* (c)–(d) almost surely `c¹_t → 0` (Appendix B) and
  `Q̃(s'|sᵗ) − β (y_t/y(s')) α²(s') → 0`: in the tail, prices are those of a representative
  consumer with the true beliefs (`exercise_8_22_c`). The sense is almost-sure convergence on
  the i.i.d. path space; the assumptions are `α² = ` truth, `α¹ ≠ α²`, both positive, `y > 0`.

Exercise 8.23 (the recursive Pareto problem of §8.12 with beliefs `Π¹, Π²`):
* (d) the first-order conditions: the derivative of the Lagrangian in `c_s` is
  `−u₂'(1 − c_s)Π²_s + θ u₁'(c_s)Π¹_s` and in `w_s` it is `βP'(w_s)Π²_s + θβΠ¹_s`
  (`exercise_8_23_d`), so they read `u₂'(1 − c_s)/u₁'(c_s) = θ Π¹_s/Π²_s` and
  `P'(w_s) = −θ Π¹_s/Π²_s`;
* (e) with `P` strictly concave (`P'` strictly decreasing) and `u₁', u₂'` positive and strictly
  decreasing, both `c_s` and `w_s` are strictly increasing in the likelihood ratio `Π¹_s/Π²_s`
  (`exercise_8_23_e`); with the envelope condition `P'(v) = −θ`, states with `Π¹_s/Π²_s > 1` get
  `w_s > v` and states with `Π¹_s/Π²_s < 1` get `w_s < v` (`exercise_8_23_e_envelope`).
* (f) Promised values drift towards the consumer who assigns the higher probability to the
  realised state; along the truth this is the mechanism of Appendix B (narrative, see
  `ls_blume_easley`).

Correction. Exercise 8.23(c) prints the sum as `Σ_{i=s}^S`; it is `Σ_{s=1}^S`.
-/

namespace LS.CompleteMarkets

open MeasureTheory Filter Topology Finset Real

variable {S : Type*} [Fintype S]

omit [Fintype S] in
/-- LS, Exercise 8.22(a), p. 324: in the two-consumer logarithmic allocation with weights
`λ, 1 − λ`, consumer 2 consumes `(1 − λ)L/(λ + (1 − λ)L) · y_t` with `L = π²_t/π¹_t`. -/
theorem exercise_8_22_a {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {bel : Fin 2 → S → ℝ}
    (hbel : ∀ i s, 0 < bel i s) (Y : S → ℝ) (t : ℕ) (ω : ℕ → S) :
    ls_logAlloc ![lam, 1 - lam] bel Y 1 t ω =
      (1 - lam) * (ls_histProb (bel 1) t ω / ls_histProb (bel 0) t ω) /
        (lam + (1 - lam) * (ls_histProb (bel 1) t ω / ls_histProb (bel 0) t ω)) * Y (ω t) := by
  have h0 := ls_histProb_pos (hbel 0) t ω
  have h1 := ls_histProb_pos (hbel 1) t ω
  have : 0 < 1 - lam := by linarith
  simp only [ls_logAlloc, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-- LS, Exercise 8.22(b), p. 324: with i.i.d. beliefs, `πⁱ_{t+1} = πⁱ_t αⁱ(s')`, the Arrow price
`Q̃ = q⁰_{t+1}/q⁰_t`, `q⁰_t = βᵗ(λπ¹_t + (1 − λ)π²_t)/y_t`, equals
`β (y_t/y') (σ¹ α¹(s') + σ² α²(s'))` with the shares `σ¹ = λπ¹_t/(λπ¹_t + (1 − λ)π²_t)`,
`σ² = 1 − σ¹`. -/
theorem exercise_8_22_b {β lam p1 p2 a1 a2 yt y' : ℝ} (hβ : 0 < β) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hp1 : 0 < p1) (hp2 : 0 < p2) (hyt : 0 < yt) (hy' : 0 < y') (t : ℕ) :
    β ^ (t + 1) * (lam * (p1 * a1) + (1 - lam) * (p2 * a2)) / y' /
        (β ^ t * (lam * p1 + (1 - lam) * p2) / yt) =
      β * (yt / y') * (lam * p1 / (lam * p1 + (1 - lam) * p2) * a1 +
        (1 - lam) * p2 / (lam * p1 + (1 - lam) * p2) * a2) := by
  have : 0 < 1 - lam := by linarith
  have hd : 0 < lam * p1 + (1 - lam) * p2 := by positivity
  rw [pow_succ]
  field_simp

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- LS, Exercise 8.22(c)–(d), p. 324: if consumer 2's beliefs are the truth and consumer 1's are
not, then almost surely the Arrow prices converge to those of a representative consumer with the
true beliefs: `Q̃_t(s'|sᵗ) − β (y_t/y(s')) α²(s') → 0`, where
`Q̃_t = β (y_t/y(s')) (σ¹_t α¹(s') + σ²_t α²(s'))` and `σⁱ_t = cⁱ_t/y_t`. -/
theorem exercise_8_22_c (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∀ s, 0 < μ.real {s})
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {bel : Fin 2 → S → ℝ} (hbel : ∀ i s, 0 < bel i s)
    (hbel1 : ∀ i, ∑ s, bel i s = 1) (htrue : bel 1 = fun s ↦ μ.real {s})
    (hwrong : bel 0 ≠ fun s ↦ μ.real {s}) {Y : S → ℝ} (hY : ∀ s, 0 < Y s) {β : ℝ} (s' : S) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ β * (Y (ω t) / Y s') *
          (ls_logAlloc ![lam, 1 - lam] bel Y 0 t ω / Y (ω t) * bel 0 s' +
            ls_logAlloc ![lam, 1 - lam] bel Y 1 t ω / Y (ω t) * bel 1 s') -
          β * (Y (ω t) / Y s') * bel 1 s') atTop (𝓝 0) := by
  have hlam : ∀ i, 0 < (![lam, 1 - lam] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp <;> linarith
  filter_upwards [ls_logAlloc_wrong_beliefs_vanish μ hμ hlam hbel hbel1 hY 1 htrue 0 hwrong]
    with ω hω
  have hlim : Tendsto (fun t ↦ β * (bel 0 s' - bel 1 s') / Y s' *
      ls_logAlloc ![lam, 1 - lam] bel Y 0 t ω) atTop (𝓝 0) := by
    simpa using hω.const_mul (β * (bel 0 s' - bel 1 s') / Y s')
  refine hlim.congr fun t ↦ ?_
  have hfeas := ls_logAlloc_feasible hlam hbel Y t ω
  rw [Fin.sum_univ_two] at hfeas
  have hYt := hY (ω t)
  have hYs := hY s'
  have e1 : ls_logAlloc ![lam, 1 - lam] bel Y 1 t ω =
      Y (ω t) - ls_logAlloc ![lam, 1 - lam] bel Y 0 t ω := by linarith
  rw [e1]
  field_simp
  ring

/-- LS, Exercise 8.23(d), p. 325: the derivatives of the Lagrangian
`Σ_s [u₂(1 − c_s) + βP(w_s)]Π²_s + θ(Σ_s [u₁(c_s) + βw_s]Π¹_s − v)` in `c_s` and `w_s`. -/
theorem exercise_8_23_d {u1 u2 P : ℝ → ℝ} {du1 du2 dP β θ p1 p2 c w : ℝ}
    (h1 : HasDerivAt u1 du1 c) (h2 : HasDerivAt u2 du2 (1 - c)) (hP : HasDerivAt P dP w) :
    HasDerivAt (fun x ↦ (u2 (1 - x) + β * P w) * p2 + θ * ((u1 x + β * w) * p1))
        (-du2 * p2 + θ * du1 * p1) c ∧
      HasDerivAt (fun x ↦ (u2 (1 - c) + β * P x) * p2 + θ * ((u1 c + β * x) * p1))
        (β * dP * p2 + θ * β * p1) w := by
  constructor
  · have hin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub 1
    have hc : HasDerivAt (fun x ↦ u2 (1 - x)) (du2 * -1) c := h2.comp c hin
    have := ((hc.add_const (β * P w)).mul_const p2).add
      (((h1.add_const (β * w)).mul_const p1).const_mul θ)
    convert this using 1; ring
  · have := (((hP.const_mul β).const_add (u2 (1 - c))).mul_const p2).add
      ((((hasDerivAt_id w).const_mul β).const_add (u1 c)).mul_const p1 |>.const_mul θ)
    convert this using 1
    · funext x; simp only [Pi.add_apply, id]
    · ring

/-- `c ↦ u₂'(1 − c)/u₁'(c)` is strictly increasing when `u₁', u₂'` are positive and strictly
decreasing on `(0, ∞)`, on `0 < c < 1`. -/
theorem ls_ex823_ratio_strictMono {du1 du2 : ℝ → ℝ} (hd1 : ∀ x, 0 < x → 0 < du1 x)
    (hd2 : ∀ x, 0 < x → 0 < du2 x)
    (ha1 : StrictAntiOn du1 (Set.Ioi 0)) (ha2 : StrictAntiOn du2 (Set.Ioi 0)) {c c' : ℝ}
    (hc : 0 < c) (hc' : c' < 1) (hcc : c < c') : du2 (1 - c) / du1 c < du2 (1 - c') / du1 c' := by
  have hc'0 : 0 < c' := hc.trans hcc
  have hc1 : c < 1 := hcc.trans hc'
  have e1 : du1 c' < du1 c := ha1 (Set.mem_Ioi.mpr hc) (Set.mem_Ioi.mpr hc'0) hcc
  have e2 : du2 (1 - c) < du2 (1 - c') :=
    ha2 (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have p1 := hd1 c hc
  have p1' := hd1 c' hc'0
  have p2 := hd2 (1 - c) (by linarith)
  rw [div_lt_div_iff₀ p1 p1']
  nlinarith

/-- LS, Exercise 8.23(e), p. 325: if the first-order conditions
`u₂'(1 − c_s)/u₁'(c_s) = θ r_s` and `P'(w_s) = −θ r_s` (`r_s = Π¹_s/Π²_s`, `θ > 0`) hold at two
states with `r_s < r_{s'}`, with `P'` strictly decreasing and `u₁', u₂'` positive and strictly
decreasing, then `c_s < c_{s'}` and `w_s < w_{s'}`. -/
theorem exercise_8_23_e {du1 du2 dP : ℝ → ℝ} (hd1 : ∀ x, 0 < x → 0 < du1 x)
    (hd2 : ∀ x, 0 < x → 0 < du2 x)
    (ha1 : StrictAntiOn du1 (Set.Ioi 0)) (ha2 : StrictAntiOn du2 (Set.Ioi 0))
    (hP : StrictAnti dP) {θ r r' c c' w w' : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hc1 : c < 1)
    (hc' : 0 < c') (hfc : du2 (1 - c) / du1 c = θ * r)
    (hfc' : du2 (1 - c') / du1 c' = θ * r') (hfw : dP w = -(θ * r)) (hfw' : dP w' = -(θ * r'))
    (hrr : r < r') : c < c' ∧ w < w' := by
  constructor
  · by_contra h
    replace h := not_lt.mp h
    rcases h.eq_or_lt with h | h
    · subst h; nlinarith
    · have := ls_ex823_ratio_strictMono hd1 hd2 ha1 ha2 hc' hc1 h
      nlinarith
  · by_contra h
    replace h := not_lt.mp h
    have := hP.antitone h
    nlinarith

/-- LS, Exercise 8.23(e), p. 325, with the envelope condition `P'(v) = −θ`: a state with
`Π¹_s/Π²_s > 1` gets a continuation value `w_s > v`, one with `Π¹_s/Π²_s < 1` gets `w_s < v`
(`P'` strictly decreasing, `θ > 0`). -/
theorem exercise_8_23_e_envelope {dP : ℝ → ℝ} (hP : StrictAnti dP) {θ r v w : ℝ} (hθ : 0 < θ)
    (henv : dP v = -θ) (hfw : dP w = -(θ * r)) : (1 < r → v < w) ∧ (r < 1 → w < v) := by
  constructor
  · intro hr
    by_contra h; replace h := not_lt.mp h
    have := hP.antitone h
    nlinarith
  · intro hr
    by_contra h; replace h := not_lt.mp h
    have := hP.antitone h
    nlinarith

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 8.24, 8.26 and 8.28: recovering probabilities from prices

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.24, 8.26, 8.28, pp. 325–330.

A representative consumer with CRRA utility and consumption `c(s)` that is a function of the
Markov state: the Arrow prices are `Q_{ij} = β P_{ij} (c_j/c_i)^{−γ}` (`ls_recoveryQ`).

Exercise 8.24:
* (a)–(b) as Exercise 8.25(a)–(b) (`exercise_8_25_a`, `exercise_8_25_b`);
* (c) `Q_{ij} = β P_{ij} (c_i/c_j)^γ`, and `e_i = c_i^γ` is a positive eigenvector, `Q e = β e`
  (`exercise_8_24_c`);
* (d) `β` is the Perron root of `Q`: `ρ(Q) = β` (`exercise_8_24_d_perron`), because
  `Q = D⁻¹(βP)D` with `D = diag(c^{−γ})` is similar to `βP`, whose rows sum to `β`; so `Q` alone
  determines `β`, and then (two states) `P_{ii} = Q_{ii}/β`, `P_{ij} = 1 − P_{ii}`: two economies
  with the same `Q` have the same `β` and `P`, whatever their `γ` and consumption levels
  (`exercise_8_24_d`).

Exercise 8.26:
* (a) the stochastic discount factor `m(i, j) = β (c_j/c_i)^{−γ}` prices every Arrow security,
  `Q_{ij} = P_{ij} m(i, j)`, and is the unique such factor on transitions of positive probability
  (`exercise_8_26_a`);
* (b) `p_{t,t+h}(i) = Σ_k (Q^h)_{ik}` with `p_{h+1} = Q p_h` (`exercise_8_4_g`);
* (c) the friend is wrong: if `c(1) = c(2)`, every stochastic `P` gives `p_{t,t+h} = β^h`
  (`exercise_8_26_c`), so bond prices cannot reveal `P₁₁, P₂₂` (`exercise_8_26_c_counterexample`:
  `P = I` and `P = [1/2 1/2; 1/2 1/2]`).

Exercise 8.28 (`P = [λ 1−λ; 1−δ δ]`, endowments `ȳ₁, ȳ₂`):
* (b)–(c) closed forms of `Q⁽¹⁾` (`ls_recoveryQ`) and `Q⁽²⁾ = (Q⁽¹⁾)²`
  (`exercise_8_28_c`);
* (d) the four prices `Q⁽¹⁾(1, ·)`, `Q⁽²⁾(1, ·)` observed at `s_t = s̄₁` determine `λ, δ, β`: two
  parameter vectors with the same four observations have the same `λ, δ, β`
  (`exercise_8_28_d`). The observations are one-period and two-period Arrow prices; `γ` and
  `ȳ₁, ȳ₂` are not separately identified (only `(ȳ₂/ȳ₁)^{−γ}` is).
-/

namespace LS.CompleteMarkets

open Finset Matrix Real SargentStachurski.OperatorsFixedPoints

/-- The Arrow prices of a representative-consumer economy with consumption `c(s)`:
`Q_{ij} = β P_{ij} c_j^{−γ}/c_i^{−γ}`. -/
noncomputable def ls_recoveryQ {S : Type*} (β γ : ℝ) (P : Matrix S S ℝ) (c : S → ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦ β * P i j * c j ^ (-γ) / c i ^ (-γ)

/-- LS, Exercise 8.24(c), p. 326: `Q_{ij} = β P_{ij} (c_i/c_j)^γ`, and `e_i = c_i^γ` is a
positive eigenvector of `Q` with eigenvalue `β`. -/
theorem exercise_8_24_c {S : Type*} [Fintype S] {β γ : ℝ} {P : Matrix S S ℝ}
    (hP1 : ∀ i, ∑ j, P i j = 1) {c : S → ℝ} (hc : ∀ i, 0 < c i) :
    (∀ i j, ls_recoveryQ β γ P c i j = β * P i j * (c i / c j) ^ γ) ∧
      ls_recoveryQ β γ P c *ᵥ (fun i ↦ c i ^ γ) = β • fun i ↦ c i ^ γ := by
  constructor
  · intro i j
    simp only [ls_recoveryQ, of_apply]
    rw [div_rpow (hc i).le (hc j).le, rpow_neg (hc j).le, rpow_neg (hc i).le]
    have := rpow_pos_of_pos (hc i) γ; have := rpow_pos_of_pos (hc j) γ
    field_simp
  · funext i
    simp only [mulVec, dotProduct, ls_recoveryQ, of_apply, Pi.smul_apply, smul_eq_mul]
    have h : ∀ j, β * P i j * c j ^ (-γ) / c i ^ (-γ) * c j ^ γ = β * c i ^ γ * P i j := by
      intro j
      rw [rpow_neg (hc j).le, rpow_neg (hc i).le]
      have := rpow_pos_of_pos (hc i) γ; have := rpow_pos_of_pos (hc j) γ
      field_simp
    simp only [h, ← mul_sum, hP1, mul_one]

/-- LS, Exercise 8.24(d), p. 326: `β` is the Perron root of the Arrow-price matrix,
`ρ(Q) = β`. `Q = D⁻¹ (βP) D` with `D = diag(c^{−γ})` is similar to `βP`, a nonnegative matrix whose
rows sum to `β`. -/
theorem exercise_8_24_d_perron {n : ℕ} [NeZero n] {β γ : ℝ} (hβ : 0 ≤ β)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) : specRad (ls_recoveryQ β γ P c) = β := by
  set d : Fin n → ℝ := fun i ↦ c i ^ (-γ)
  have hd : ∀ i, 0 < d i := fun i ↦ rpow_pos_of_pos (hc i) _
  have hQ : ls_recoveryQ β γ P c = diagonal (fun i ↦ (d i)⁻¹) * (β • P) * diagonal d := by
    ext i j
    simp only [ls_recoveryQ, of_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply,
      smul_eq_mul, d]
    have := (hd i).ne'
    field_simp
  have hmul : ∀ A B : Matrix (Fin n) (Fin n) ℝ, complexify (A * B) = complexify A * complexify B :=
    fun A B ↦ map_mul (Complex.ofRealHom.mapMatrix (m := Fin n)) A B
  have hone : complexify (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    map_one (Complex.ofRealHom.mapMatrix (m := Fin n))
  have hDD : diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'
  have hDD' : diagonal (fun i ↦ (d i)⁻¹) * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hd i).ne'
  let U : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨complexify (diagonal d), complexify (diagonal fun i ↦ (d i)⁻¹),
      by rw [← hmul, hDD, hone], by rw [← hmul, hDD', hone]⟩
  have hconj : complexify (ls_recoveryQ β γ P c) =
      (↑(U⁻¹) : Matrix (Fin n) (Fin n) ℂ) * complexify (β • P) *
        (↑U : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hQ, hmul, hmul]; rfl
  have hrad : specRad (ls_recoveryQ β γ P c) = specRad (β • P) := by
    unfold specRad
    rw [hconj, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      spectrum.units_conjugate']
  rw [hrad]
  exact specRad_eq_of_rowsum_eq (β • P) (fun i j ↦ mul_nonneg hβ (hP0 i j)) hβ
    (fun i ↦ by simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, hP1, mul_one])

/-- LS, Exercise 8.24(d), p. 326: with two states, the Arrow-price matrix determines `β` and
`P`, even without knowing `γ` or the consumption levels: two economies with the same `Q` have
the same `β` and the same `P`. -/
theorem exercise_8_24_d {β β' γ γ' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    {P P' : Matrix (Fin 2) (Fin 2) ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (hP0' : ∀ i j, 0 ≤ P' i j) (hP1' : ∀ i, ∑ j, P' i j = 1) {c c' : Fin 2 → ℝ}
    (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i)
    (hQ : ls_recoveryQ β γ P c = ls_recoveryQ β' γ' P' c') : β = β' ∧ P = P' := by
  have hb : β = β' := by
    rw [← exercise_8_24_d_perron hβ.le hP0 hP1 hc (γ := γ), hQ,
      exercise_8_24_d_perron hβ'.le hP0' hP1' hc']
  refine ⟨hb, ?_⟩
  subst hb
  have hdiag : ∀ i, P i i = P' i i := by
    intro i
    have h := congrFun (congrFun hQ i) i
    simp only [ls_recoveryQ, of_apply] at h
    have h1 := rpow_pos_of_pos (hc i) (-γ)
    have h2 := rpow_pos_of_pos (hc' i) (-γ')
    rw [mul_div_assoc, mul_div_assoc, div_self h1.ne', div_self h2.ne', mul_one, mul_one] at h
    exact mul_left_cancel₀ hβ.ne' h
  have hrow : ∀ i, P i 0 + P i 1 = P' i 0 + P' i 1 := fun i ↦ by
    have := hP1 i; have := hP1' i; simp only [Fin.sum_univ_two] at *; linarith
  ext i j
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · have := hrow 0; have := hdiag 0; simp only [Fin.zero_eta, Fin.mk_one]; linarith
  · have := hrow 1; have := hdiag 1; simp only [Fin.zero_eta, Fin.mk_one]; linarith
  · exact hdiag 1

/-- LS, Exercise 8.26(a), p. 327: the stochastic discount factor `m(i, j) = β (c_j/c_i)^{−γ}`
prices the Arrow securities, `Q_{ij} = P_{ij} m(i, j)`, and any `m'` with `Q_{ij} = P_{ij} m'(i, j)`
agrees with `m` on transitions of positive probability. -/
theorem exercise_8_26_a {S : Type*} {β γ : ℝ} {P : Matrix S S ℝ} {c : S → ℝ}
    (hc : ∀ i, 0 < c i) :
    (∀ i j, ls_recoveryQ β γ P c i j = P i j * (β * (c j / c i) ^ (-γ))) ∧
      ∀ m' : S → S → ℝ, (∀ i j, ls_recoveryQ β γ P c i j = P i j * m' i j) →
        ∀ i j, 0 < P i j → m' i j = β * (c j / c i) ^ (-γ) := by
  have key : ∀ i j, ls_recoveryQ β γ P c i j = P i j * (β * (c j / c i) ^ (-γ)) := by
    intro i j
    simp only [ls_recoveryQ, of_apply]
    rw [div_rpow (hc j).le (hc i).le]
    ring
  refine ⟨key, fun m' hm' i j hP ↦ ?_⟩
  have := (hm' i j).symm.trans (key i j)
  exact mul_left_cancel₀ hP.ne' this

/-- LS, Exercise 8.26(c), p. 327: if consumption is the same in every state, the price of an
`h`-period risk-free bond is `β^h` for every stochastic matrix `P`. -/
theorem exercise_8_26_c {S : Type*} [Fintype S] [DecidableEq S] {β γ : ℝ} {P : Matrix S S ℝ}
    (hP1 : ∀ i, ∑ j, P i j = 1) {c0 : ℝ} (hc0 : 0 < c0) (h : ℕ) (i : S) :
    ls_riskfreePrice (ls_recoveryQ β γ P fun _ ↦ c0) h i = β ^ h := by
  induction h generalizing i with
  | zero => exact (ls_riskfreePrice_succ _ 0 i).2
  | succ h ih =>
    rw [(ls_riskfreePrice_succ _ h i).1]
    have := rpow_pos_of_pos hc0 (-γ)
    have e : ∀ j, ls_recoveryQ β γ P (fun _ ↦ c0) i j *
        ls_riskfreePrice (ls_recoveryQ β γ P fun _ ↦ c0) h j = β ^ (h + 1) * P i j := by
      intro j
      rw [ih j]
      simp only [ls_recoveryQ, of_apply]
      field_simp
      ring
    rw [sum_congr rfl fun j _ ↦ e j, ← mul_sum, hP1, mul_one]

/-- LS, Exercise 8.26(c), p. 327: bond prices do not identify `P₁₁, P₂₂`. With constant
consumption, `P = I` and `P = [1/2 1/2; 1/2 1/2]` have different `P₁₁` and the same bond prices
`β^h` at every horizon and state. -/
theorem exercise_8_26_c_counterexample {β γ c0 : ℝ} (hc0 : 0 < c0) (h : ℕ) (i : Fin 2) :
    ls_riskfreePrice (ls_recoveryQ β γ (1 : Matrix (Fin 2) (Fin 2) ℝ) fun _ ↦ c0) h i =
        ls_riskfreePrice (ls_recoveryQ β γ (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] :
          Matrix (Fin 2) (Fin 2) ℝ) fun _ ↦ c0) h i ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] :
          Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  refine ⟨?_, by norm_num⟩
  rw [exercise_8_26_c (fun i ↦ ?_) hc0, exercise_8_26_c (fun i ↦ ?_) hc0]
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · simp [Matrix.one_apply]

/-- The transition matrix `[λ 1−λ; 1−δ δ]` of Exercises 8.27–8.28. -/
noncomputable def ls_ex828P (lam δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![lam, 1 - lam; 1 - δ, δ]

/-- LS, Exercise 8.28(b)–(c), pp. 329–330: with `r = (ȳ₂/ȳ₁)^{−γ}`, `Q⁽¹⁾ = β [λ (1−λ)r;
(1−δ)/r δ]` and `Q⁽²⁾ = (Q⁽¹⁾)²` has entries `β²(λ² + (1−λ)(1−δ))`, `β²(1−λ)(λ+δ) r`,
`β²(1−δ)(λ+δ)/r`, `β²(δ² + (1−λ)(1−δ))`. -/
theorem exercise_8_28_c {β γ lam δ : ℝ} {y : Fin 2 → ℝ} (hy : ∀ i, 0 < y i) :
    let r := y 1 ^ (-γ) / y 0 ^ (-γ)
    let Q := ls_recoveryQ β γ (ls_ex828P lam δ) y
    Q 0 0 = β * lam ∧ Q 0 1 = β * (1 - lam) * r ∧ Q 1 0 = β * (1 - δ) / r ∧ Q 1 1 = β * δ ∧
      (Q * Q) 0 0 = β ^ 2 * (lam ^ 2 + (1 - lam) * (1 - δ)) ∧
      (Q * Q) 0 1 = β ^ 2 * (1 - lam) * (lam + δ) * r ∧
      (Q * Q) 1 0 = β ^ 2 * (1 - δ) * (lam + δ) / r ∧
      (Q * Q) 1 1 = β ^ 2 * (δ ^ 2 + (1 - lam) * (1 - δ)) := by
  intro r Q
  have h0 := rpow_pos_of_pos (hy 0) (-γ)
  have h1 := rpow_pos_of_pos (hy 1) (-γ)
  have e00 : Q 0 0 = β * lam := by
    simp only [Q, ls_recoveryQ, ls_ex828P, of_apply]; simp; field_simp
  have e01 : Q 0 1 = β * (1 - lam) * r := by
    simp only [Q, ls_recoveryQ, ls_ex828P, of_apply, r]; simp; ring
  have e10 : Q 1 0 = β * (1 - δ) / r := by
    simp only [Q, ls_recoveryQ, ls_ex828P, of_apply, r]; simp; field_simp
  have e11 : Q 1 1 = β * δ := by
    simp only [Q, ls_recoveryQ, ls_ex828P, of_apply]; simp; field_simp
  have hr : r ≠ 0 := by simp only [r]; positivity
  refine ⟨e00, e01, e10, e11, ?_, ?_, ?_, ?_⟩
  · simp only [mul_apply, Fin.sum_univ_two, e00, e01, e10]; field_simp
  · simp only [mul_apply, Fin.sum_univ_two, e00, e01, e11]; field_simp
  · simp only [mul_apply, Fin.sum_univ_two, e00, e10, e11]; field_simp
  · simp only [mul_apply, Fin.sum_univ_two, e01, e10, e11]; field_simp; ring

/-- LS, Exercise 8.28(d), p. 330: the inverse problem. If two parameter vectors
`(λ, δ, β, γ, ȳ)` and `(λ', δ', β', γ', ȳ')` (with `λ, λ' < 1`, all in `(0, 1)`) give the same
observations `Q⁽¹⁾(1, 1), Q⁽¹⁾(1, 2), Q⁽²⁾(1, 1), Q⁽²⁾(1, 2)` at `s_t = s̄₁`, then `λ = λ'`,
`δ = δ'` and `β = β'`: row 1 of `Q⁽¹⁾` and `Q⁽²⁾` gives row 2 of `Q⁽¹⁾` (`exercise_8_25_b`),
and `Q⁽¹⁾` gives `β` (its Perron root) and `P` (`exercise_8_24_d`). -/
theorem exercise_8_28_d {β β' γ γ' lam lam' δ δ' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hl0' : 0 ≤ lam') (hl1' : lam' ≤ 1) (hd0' : 0 ≤ δ') (hd1' : δ' ≤ 1)
    {y y' : Fin 2 → ℝ} (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i)
    (h00 : ls_recoveryQ β γ (ls_ex828P lam δ) y 0 0 = ls_recoveryQ β' γ' (ls_ex828P lam' δ') y' 0 0)
    (h01 : ls_recoveryQ β γ (ls_ex828P lam δ) y 0 1 = ls_recoveryQ β' γ' (ls_ex828P lam' δ') y' 0 1)
    (h200 : (ls_recoveryQ β γ (ls_ex828P lam δ) y * ls_recoveryQ β γ (ls_ex828P lam δ) y) 0 0 =
      (ls_recoveryQ β' γ' (ls_ex828P lam' δ') y' * ls_recoveryQ β' γ' (ls_ex828P lam' δ') y') 0 0)
    (h201 : (ls_recoveryQ β γ (ls_ex828P lam δ) y * ls_recoveryQ β γ (ls_ex828P lam δ) y) 0 1 =
      (ls_recoveryQ β' γ' (ls_ex828P lam' δ') y' * ls_recoveryQ β' γ' (ls_ex828P lam' δ') y') 0 1) :
    lam = lam' ∧ δ = δ' ∧ β = β' := by
  have key : ∀ Q Q' : Matrix (Fin 2) (Fin 2) ℝ, Q 0 1 ≠ 0 → Q 0 0 = Q' 0 0 → Q 0 1 = Q' 0 1 →
      (Q * Q) 0 0 = (Q' * Q') 0 0 → (Q * Q) 0 1 = (Q' * Q') 0 1 → Q = Q' := by
    intro Q Q' hQ e00 e01 e200 e201
    have hQ' : Q' 0 1 ≠ 0 := e01 ▸ hQ
    have r0 : Q 1 0 = Q' 1 0 := by
      rw [exercise_8_25_b Q hQ 0, exercise_8_25_b Q' hQ' 0, e200, e00, e01]
    have r1 : Q 1 1 = Q' 1 1 := by
      rw [exercise_8_25_b Q hQ 1, exercise_8_25_b Q' hQ' 1, e201, e00, e01]
    ext i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact e01
    · exact r0
    · exact r1
  have hQ01 : ls_recoveryQ β γ (ls_ex828P lam δ) y 0 1 ≠ 0 := by
    rw [(exercise_8_28_c (β := β) (γ := γ) (lam := lam) (δ := δ) hy).2.1]
    have := rpow_pos_of_pos (hy 0) (-γ); have := rpow_pos_of_pos (hy 1) (-γ)
    have : 0 < 1 - lam := by linarith
    positivity
  have hQQ := key _ _ hQ01 h00 h01 h200 h201
  have hP0 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → ∀ i j, 0 ≤ ls_ex828P a b i j := by
    intro a b ha ha1 hb hb1 i j
    fin_cases i <;> fin_cases j <;> simp [ls_ex828P] <;> linarith
  have hP1 : ∀ a b : ℝ, ∀ i, ∑ j, ls_ex828P a b i j = 1 := by
    intro a b i
    fin_cases i <;> simp [ls_ex828P, Fin.sum_univ_two]
  obtain ⟨hb, hP⟩ := exercise_8_24_d hβ hβ' (hP0 lam δ hl0 hl1.le hd0 hd1) (hP1 lam δ)
    (hP0 lam' δ' hl0' hl1' hd0' hd1') (hP1 lam' δ') hy hy' hQQ
  refine ⟨?_, ?_, hb⟩
  · simpa [ls_ex828P] using congrFun (congrFun hP 0) 0
  · simpa [ls_ex828P] using congrFun (congrFun hP 1) 1

end LS.CompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 8.27: corners with Markov endowments

Ljungqvist and Sargent (LS), Chapter 8, Exercise 8.27, pp. 328–329.

Type 1 has linear utility `Σ βᵗ c¹_t π_t`, type 2 logarithmic utility `Σ βᵗ log(c²_t) π_t`;
consumption must be nonnegative.

* (a) The Pareto problem with weights `α, 1 − α` separates across histories into
  `max α c¹ + (1 − α) log c²` subject to `c¹ + c² ≤ Y`, `c¹ ≥ 0`. With `k = (1 − α)/α`:
  if `Y ≥ k` the solution is `c² = k`, `c¹ = Y − k` (`exercise_8_27_a_interior`); if `Y ≤ k`
  the constraint `c¹ ≥ 0` binds and type 2 consumes the whole aggregate endowment, `c² = Y`,
  `c¹ = 0` (`exercise_8_27_a_corner`). So the constraint binds exactly at histories with
  `y¹ + y² ≤ (1 − α)/α`.
* (c) Auxiliary assumption 1 (the constraints never bind): type 1's Euler equation gives the
  Arrow prices `Q(s'|s) = β P(s'|s)`; then type 2's Euler equation
  `Q(s'|s) = β P(s'|s) c²(s)/c²(s')` forces `c²(s') = c²(s)` on every transition of positive
  probability (`exercise_8_27_c_aux1`): type 2's consumption is constant, `c̄²`. Its holdings
  `a²(s) = c̄²/(1 − β) − v²(s)`, with `v² = y² + βPv²` the value of its endowment, satisfy the
  budget `c̄² + β Σ_{s'} P(s'|s) a²(s') = y²(s) + a²(s)` (`exercise_8_27_c_budget`).
* (c) Auxiliary assumption 2 (type 1's constraint always binds, `c¹ ≡ 0`): type 2 consumes the
  aggregate endowment, the Arrow prices are `Q(s'|s) = β P(s'|s) Y(s)/Y(s')`
  (`exercise_8_27_c_aux2_prices`), and type 1's budget `Σ q⁰ y¹ = Σ q⁰ c¹ = 0` with positive
  prices forces `y¹ = 0` at every node (`exercise_8_27_c_aux2`): the assumption is consistent only
  if type 1 owns nothing.
-/

namespace LS.CompleteMarkets

open Finset Real

/-- LS, Exercise 8.27(a), p. 328, interior case: with `k = (1 − α)/α ≤ Y`, the allocation
`c¹ = Y − k ≥ 0`, `c² = k` is feasible, and every feasible `(c¹, c²)` (`c² > 0`, `c¹ + c² ≤ Y`)
gives `α c¹ + (1 − α) log c² ≤ α(Y − k) + (1 − α) log k`. -/
theorem exercise_8_27_a_interior {α Y c1 c2 : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hY : (1 - α) / α ≤ Y) (hc2 : 0 < c2) (hfeas : c1 + c2 ≤ Y) :
    0 ≤ Y - (1 - α) / α ∧
      α * c1 + (1 - α) * log c2 ≤ α * (Y - (1 - α) / α) + (1 - α) * log ((1 - α) / α) := by
  refine ⟨by linarith, ?_⟩
  have hk : 0 < (1 - α) / α := div_pos (by linarith) hα0
  have e := mul_le_mul_of_nonneg_left (ls_ex1_log_le hc2 hk) (by linarith : (0 : ℝ) ≤ 1 - α)
  have k1 : (1 - α) * (c2 / ((1 - α) / α)) = α * c2 := by
    have : (1 - α) ≠ 0 := by linarith
    field_simp
  have k2 : α * ((1 - α) / α) = 1 - α := by field_simp
  nlinarith

/-- LS, Exercise 8.27(a), p. 328, corner: if `0 < Y ≤ (1 − α)/α`, then `c¹ = 0`, `c² = Y` is
optimal: every feasible `(c¹ ≥ 0, c² > 0)` gives `α c¹ + (1 − α) log c² ≤ (1 − α) log Y`. -/
theorem exercise_8_27_a_corner {α Y c1 c2 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hY0 : 0 < Y)
    (hY : Y ≤ (1 - α) / α) (hc1 : 0 ≤ c1) (hc2 : 0 < c2) (hfeas : c1 + c2 ≤ Y) :
    α * c1 + (1 - α) * log c2 ≤ α * 0 + (1 - α) * log Y := by
  have e := mul_le_mul_of_nonneg_left (ls_ex1_log_le hc2 hY0) (by linarith : (0 : ℝ) ≤ 1 - α)
  have hαY : α * Y ≤ 1 - α := by rwa [le_div_iff₀ hα0, mul_comm] at hY
  have k1 : (1 - α) * (c2 / Y) = (1 - α) / Y * c2 := by ring
  have k2 : α ≤ (1 - α) / Y := by rw [le_div_iff₀ hY0]; linarith
  have hc1' : c1 ≤ Y - c2 := by linarith
  have : α * c1 ≤ (1 - α) / Y * (Y - c2) :=
    calc α * c1 ≤ α * (Y - c2) := mul_le_mul_of_nonneg_left hc1' hα0.le
      _ ≤ (1 - α) / Y * (Y - c2) := mul_le_mul_of_nonneg_right k2 (by linarith)
  have k3 : (1 - α) / Y * Y = 1 - α := by field_simp
  nlinarith

/-- LS, Exercise 8.27(c), p. 329, auxiliary assumption 1: if type 1 is interior (its Euler
equation gives `Q(s'|s) = β P(s'|s)`) and type 2's Euler equation
`Q(s'|s) = β P(s'|s) c²(s)/c²(s')` holds, then `c²(s') = c²(s)` whenever `P(s'|s) > 0`. -/
theorem exercise_8_27_c_aux1 {β P Q c c' : ℝ} (hβ : 0 < β) (hP : 0 < P) (hc' : 0 < c')
    (h1 : Q = β * P) (h2 : Q = β * P * c / c') : c' = c := by
  have : β * P * c / c' = β * P := h2.symm.trans h1
  have hbP : 0 < β * P := mul_pos hβ hP
  field_simp at this
  nlinarith [this]

/-- LS, Exercise 8.27(c), p. 329, auxiliary assumption 1: with constant consumption `c̄²` and
Arrow prices `βP`, the holdings `a²(s) = c̄²/(1 − β) − v²(s)`, where `v² = y² + βPv²` is the
value of type 2's endowment, satisfy the period budget in every state. -/
theorem exercise_8_27_c_budget {S : Type*} [Fintype S] {β cbar : ℝ} (hβ1 : β < 1)
    {P : S → S → ℝ} (hP1 : ∀ s, ∑ s', P s s' = 1) {y v : S → ℝ}
    (hv : ∀ s, v s = y s + β * ∑ s', P s s' * v s') (s : S) :
    cbar + β * ∑ s', P s s' * (cbar / (1 - β) - v s') = y s + (cbar / (1 - β) - v s) := by
  have h : 1 - β ≠ 0 := by linarith
  have e : ∑ s', P s s' * (cbar / (1 - β) - v s') =
      cbar / (1 - β) - ∑ s', P s s' * v s' := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP1, one_mul]
  rw [e, hv s]
  field_simp
  ring

/-- LS, Exercise 8.27(c), p. 329, auxiliary assumption 2: if type 2 consumes the aggregate
endowment, its Euler equation gives the Arrow prices `Q(s'|s) = β P(s'|s) Y(s)/Y(s')`. -/
theorem exercise_8_27_c_aux2_prices {β P Ys Ys' : ℝ} (hY : 0 < Ys) (hY' : 0 < Ys') :
    β * P * (1 / Ys') / (1 / Ys) = β * P * Ys / Ys' := by
  field_simp

/-- LS, Exercise 8.27(c), p. 329, auxiliary assumption 2: if type 1 consumes nothing, its
budget says the value of its endowment `Σ q⁰ y¹` is zero; with positive prices and `y¹ ≥ 0` this
forces `y¹ = 0` at every node. -/
theorem exercise_8_27_c_aux2 {H : Type*} {q y1 : H → ℝ} (hq : ∀ x, 0 < q x) (hy : ∀ x, 0 ≤ y1 x)
    (hbud : HasSum (fun x ↦ q x * y1 x) 0) : ∀ x, y1 x = 0 := by
  have h := (hasSum_zero_iff_of_nonneg fun x ↦ mul_nonneg (hq x).le (hy x)).mp hbud
  intro x
  have := congrFun h x
  simp only [Pi.zero_apply, mul_eq_zero] at this
  rcases this with h' | h'
  · exact absurd h' (hq x).ne'
  · exact h'

end LS.CompleteMarkets

set_option linter.style.longLine false
#print axioms LS.CompleteMarkets.ls_tsum_list_split
#print axioms LS.CompleteMarkets.ls_tail
#print axioms LS.CompleteMarkets.ls_summable_tail
#print axioms LS.CompleteMarkets.ls_tail_rec
#print axioms LS.CompleteMarkets.ls_tail_root
#print axioms LS.CompleteMarkets.ls_tsum_dates
#print axioms LS.CompleteMarkets.ls_tail_dates
#print axioms LS.CompleteMarkets.ls_markovPr
#print axioms LS.CompleteMarkets.ls_chain
#print axioms LS.CompleteMarkets.ls_markovProb
#print axioms LS.CompleteMarkets.eq_8_9_1
#print axioms LS.CompleteMarkets.ls_headD_append
#print axioms LS.CompleteMarkets.ls_markovPr_append
#print axioms LS.CompleteMarkets.eq_8_9_2
#print axioms LS.CompleteMarkets.ls_chain_homog
#print axioms LS.CompleteMarkets.ls_markov_property
#print axioms LS.CompleteMarkets.ls_chain_sum
#print axioms LS.CompleteMarkets.ls_markov_marginal
#print axioms LS.CompleteMarkets.ls_markovPr_sum
#print axioms LS.CompleteMarkets.ls_Assumption
#print axioms LS.CompleteMarkets.ls_assumption_of_miao
#print axioms LS.CompleteMarkets.ls_assumption_sqrt
#print axioms LS.CompleteMarkets.ls_differentiableAt
#print axioms LS.CompleteMarkets.ls_strictAntiOn_deriv
#print axioms LS.CompleteMarkets.ls_deriv_pos
#print axioms LS.CompleteMarkets.eq_8_2_1
#print axioms LS.CompleteMarkets.ls_FeasibleLe
#print axioms LS.CompleteMarkets.ls_feasible_le_dominated
#print axioms LS.CompleteMarkets.ls_efficient_iff
#print axioms LS.CompleteMarkets.ls_planner_smul
#print axioms LS.CompleteMarkets.ls_planner_foc
#print axioms LS.CompleteMarkets.ls_w_pos
#print axioms LS.CompleteMarkets.eq_8_4_2
#print axioms LS.CompleteMarkets.eq_8_4_3
#print axioms LS.CompleteMarkets.eq_8_4_4
#print axioms LS.CompleteMarkets.eq_8_4_5
#print axioms LS.CompleteMarkets.ls_foc_aggregate_unique
#print axioms LS.CompleteMarkets.proposition_1
#print axioms LS.CompleteMarkets.proposition_1_fn
#print axioms LS.CompleteMarkets.eq_8_5_1
#print axioms LS.CompleteMarkets.eq_8_5_3
#print axioms LS.CompleteMarkets.eq_8_5_4
#print axioms LS.CompleteMarkets.ls_mu_normalisation
#print axioms LS.CompleteMarkets.eq_8_5_5
#print axioms LS.CompleteMarkets.eq_8_5_6
#print axioms LS.CompleteMarkets.eq_8_5_7
#print axioms LS.CompleteMarkets.ls_equilibrium_solves_planner
#print axioms LS.CompleteMarkets.ls_shadow_price_eq
#print axioms LS.CompleteMarkets.proposition_2
#print axioms LS.CompleteMarkets.ls_pareto_weights_unique
#print axioms LS.CompleteMarkets.ls_first_welfare
#print axioms LS.CompleteMarkets.ls_second_welfare
#print axioms LS.CompleteMarkets.ls_negishi_fixed_point
#print axioms LS.CompleteMarkets.ls_negishi_step3
#print axioms LS.CompleteMarkets.ls_negishi_scale
#print axioms LS.CompleteMarkets.eq_8_6_1
#print axioms LS.CompleteMarkets.ls_crra_shares
#print axioms LS.CompleteMarkets.ls_crra_planner_shares
#print axioms LS.CompleteMarkets.ls_share_strictMono_weight
#print axioms LS.CompleteMarkets.eq_8_6_2
#print axioms LS.CompleteMarkets.ls_budget_binds
#print axioms LS.CompleteMarkets.ls_alpha_wealth_share
#print axioms LS.CompleteMarkets.ls_tsum_w
#print axioms LS.CompleteMarkets.ls_w_L1
#print axioms LS.CompleteMarkets.eq_8_6_3
#print axioms LS.CompleteMarkets.eq_8_6_4
#print axioms LS.CompleteMarkets.ls_example2_sum
#print axioms LS.CompleteMarkets.ls_fn7_permanent_income
#print axioms LS.CompleteMarkets.ls_ex3P
#print axioms LS.CompleteMarkets.ls_ex3Prob
#print axioms LS.CompleteMarkets.ls_ex3Path
#print axioms LS.CompleteMarkets.ls_ex3Path_head
#print axioms LS.CompleteMarkets.ls_ex3_pr
#print axioms LS.CompleteMarkets.ls_ex3_prices
#print axioms LS.CompleteMarkets.ls_ex3_mean
#print axioms LS.CompleteMarkets.eq_8_6_5a
#print axioms LS.CompleteMarkets.eq_8_6_5b
#print axioms LS.CompleteMarkets.ls_ex3_consumption
#print axioms LS.CompleteMarkets.ls_ex3_first_richer
#print axioms LS.CompleteMarkets.ls_ex3Economy
#print axioms LS.CompleteMarkets.ls_zeroProbAlloc
#print axioms LS.CompleteMarkets.proposition_2_zero_probability_counterexample
#print axioms LS.CompleteMarkets.eq_8_7_1
#print axioms LS.CompleteMarkets.eq_8_7_1_arbitrage
#print axioms LS.CompleteMarkets.eq_8_7_2
#print axioms LS.CompleteMarkets.ls_tailPrice
#print axioms LS.CompleteMarkets.eq_8_7_4
#print axioms LS.CompleteMarkets.eq_8_7_5
#print axioms LS.CompleteMarkets.eq_8_7_6
#print axioms LS.CompleteMarkets.eq_8_7_7
#print axioms LS.CompleteMarkets.eq_8_7_8
#print axioms LS.CompleteMarkets.eq_8_7_9
#print axioms LS.CompleteMarkets.ls_q_nonneg
#print axioms LS.CompleteMarkets.ls_q_pos
#print axioms LS.CompleteMarkets.ls_q_zero
#print axioms LS.CompleteMarkets.ls_pr_append_zero
#print axioms LS.CompleteMarkets.ls_summable_qsub
#print axioms LS.CompleteMarkets.ls_Upsilon
#print axioms LS.CompleteMarkets.ls_debtLimit
#print axioms LS.CompleteMarkets.ls_Qtilde
#print axioms LS.CompleteMarkets.ls_Upsilon_root
#print axioms LS.CompleteMarkets.ls_Upsilon_sum
#print axioms LS.CompleteMarkets.ls_debtLimit_nonneg
#print axioms LS.CompleteMarkets.eq_8_8_6
#print axioms LS.CompleteMarkets.eq_8_8_8
#print axioms LS.CompleteMarkets.ls_fn10
#print axioms LS.CompleteMarkets.eq_8_8_9
#print axioms LS.CompleteMarkets.eq_8_8_10
#print axioms LS.CompleteMarkets.ls_sequential_budget
#print axioms LS.CompleteMarkets.ls_sequential_budget_root
#print axioms LS.CompleteMarkets.ls_ctilde_eq
#print axioms LS.CompleteMarkets.ls_portfolio_clearing
#print axioms LS.CompleteMarkets.ls_tighter_limit
#print axioms LS.CompleteMarkets.ls_debt_limit_slack
#print axioms LS.CompleteMarkets.ls_binding_limit_zero
#print axioms LS.CompleteMarkets.ls_subProb
#print axioms LS.CompleteMarkets.ls_subEconomy
#print axioms LS.CompleteMarkets.ls_sub_U
#print axioms LS.CompleteMarkets.proposition_3
#print axioms LS.CompleteMarkets.proposition_3_affordable
#print axioms LS.CompleteMarkets.ls_dates_succ
#print axioms LS.CompleteMarkets.ls_dates_tail
#print axioms LS.CompleteMarkets.ls_sequential_to_AD_budget
#print axioms LS.CompleteMarkets.ls_sequential_optimal
#print axioms LS.CompleteMarkets.ls_SequentialEquilibrium
#print axioms LS.CompleteMarkets.ls_equivalence
#print axioms LS.CompleteMarkets.ls_markov_condPr_one
#print axioms LS.CompleteMarkets.eq_8_9_3
#print axioms LS.CompleteMarkets.eq_8_9_3_fn
#print axioms LS.CompleteMarkets.eq_8_9_4
#print axioms LS.CompleteMarkets.ls_markov_pr_cons
#print axioms LS.CompleteMarkets.ls_Qtilde_markov
#print axioms LS.CompleteMarkets.proposition_4
#print axioms LS.CompleteMarkets.ls_ratio_ne_zero
#print axioms LS.CompleteMarkets.eq_8_9_5
#print axioms LS.CompleteMarkets.eq_8_9_6
#print axioms LS.CompleteMarkets.ls_debtLimit_rec
#print axioms LS.CompleteMarkets.eq_8_9_13
#print axioms LS.CompleteMarkets.ls_fixed_beta_stochastic
#print axioms LS.CompleteMarkets.ls_eq_8_9_13_unique
#print axioms LS.CompleteMarkets.ls_eq_8_9_13_inverse
#print axioms LS.CompleteMarkets.ls_recursive_budget
#print axioms LS.CompleteMarkets.eq_8_9_8_value
#print axioms LS.CompleteMarkets.ls_ex4P
#print axioms LS.CompleteMarkets.ls_ex4P_nonneg
#print axioms LS.CompleteMarkets.ls_ex4P_sum
#print axioms LS.CompleteMarkets.ls_ex4Prob
#print axioms LS.CompleteMarkets.ls_ex4y
#print axioms LS.CompleteMarkets.ls_ex4Node
#print axioms LS.CompleteMarkets.ls_ex4_pr_path
#print axioms LS.CompleteMarkets.ls_ex4_subtree
#print axioms LS.CompleteMarkets.ls_ex4_mean
#print axioms LS.CompleteMarkets.ls_ex4y_mem
#print axioms LS.CompleteMarkets.ls_ex4_endowment_value
#print axioms LS.CompleteMarkets.ls_ex4_equilibrium
#print axioms LS.CompleteMarkets.ls_ex4_prices
#print axioms LS.CompleteMarkets.ls_ex4Economy
#print axioms LS.CompleteMarkets.ls_ex4Economy_equilibrium
#print axioms LS.CompleteMarkets.ls_ex4_ratio
#print axioms LS.CompleteMarkets.ls_ex4_arrow_prices
#print axioms LS.CompleteMarkets.ls_ex4_wealth
#print axioms LS.CompleteMarkets.ls_ex4_wealth_early
#print axioms LS.CompleteMarkets.ls_ex4_portfolios
#print axioms LS.CompleteMarkets.ls_ex4_sequential
#print axioms LS.CompleteMarkets.eq_8_10_3
#print axioms LS.CompleteMarkets.eq_8_10_2
#print axioms LS.CompleteMarkets.eq_8_10_5
#print axioms LS.CompleteMarkets.eq_8_10_6
#print axioms LS.CompleteMarkets.ls_riskfreePrice
#print axioms LS.CompleteMarkets.ls_riskfreePrice_succ
#print axioms LS.CompleteMarkets.eq_8_11_1
#print axioms LS.CompleteMarkets.ls_fn15_gross
#print axioms LS.CompleteMarkets.ls_fn15_printed
#print axioms LS.CompleteMarkets.ls_unbundle_square
#print axioms LS.CompleteMarkets.eq_8_11_2
#print axioms LS.CompleteMarkets.eq_8_11_3
#print axioms LS.CompleteMarkets.eq_8_11_3_min_norm
#print axioms LS.CompleteMarkets.ls_rp_recursion
#print axioms LS.CompleteMarkets.ls_U_const
#print axioms LS.CompleteMarkets.ls_rp_jensen
#print axioms LS.CompleteMarkets.ls_rp_mean_zero
#print axioms LS.CompleteMarkets.ls_rp_frontier
#print axioms LS.CompleteMarkets.ls_rp_P
#print axioms LS.CompleteMarkets.ls_rp_inv
#print axioms LS.CompleteMarkets.ls_rp_P_eq
#print axioms LS.CompleteMarkets.ls_rp_P_strictConcave
#print axioms LS.CompleteMarkets.ls_rp_ws_eq_v
#print axioms LS.CompleteMarkets.ls_rp_ratio_injective
#print axioms LS.CompleteMarkets.eq_8_12_4
#print axioms LS.CompleteMarkets.eq_8_A_1
#print axioms LS.CompleteMarkets.ls_continuation_weights
#print axioms LS.CompleteMarkets.ls_weight_tendsto_zero
#print axioms LS.CompleteMarkets.ls_impatient_consumption_tendsto_zero
#print axioms LS.CompleteMarkets.ls_most_patient_consumes_all
#print axioms LS.CompleteMarkets.ls_path_lln
#print axioms LS.CompleteMarkets.ls_sum_tendsto_atTop_of_avg
#print axioms LS.CompleteMarkets.ls_sum_tendsto_atBot_of_avg
#print axioms LS.CompleteMarkets.ls_path_sum_atTop
#print axioms LS.CompleteMarkets.ls_ent
#print axioms LS.CompleteMarkets.ls_ent_nonneg
#print axioms LS.CompleteMarkets.ls_ent_self
#print axioms LS.CompleteMarkets.ls_ent_pos
#print axioms LS.CompleteMarkets.ls_ent_eq_zero_iff
#print axioms LS.CompleteMarkets.ls_ent_sub
#print axioms LS.CompleteMarkets.ls_jensen_log
#print axioms LS.CompleteMarkets.ls_jensen_log_strict
#print axioms LS.CompleteMarkets.ls_histProb
#print axioms LS.CompleteMarkets.ls_histProb_pos
#print axioms LS.CompleteMarkets.ls_log_histProb_ratio
#print axioms LS.CompleteMarkets.eq_8_B_2
#print axioms LS.CompleteMarkets.ls_belief_continuation_weights
#print axioms LS.CompleteMarkets.ls_belief_continuation_foc
#print axioms LS.CompleteMarkets.ls_belief_AD_iff_planner
#print axioms LS.CompleteMarkets.eq_8_B_3
#print axioms LS.CompleteMarkets.eq_8_B_3_log
#print axioms LS.CompleteMarkets.ls_avg_succ
#print axioms LS.CompleteMarkets.ls_lln_loglik
#print axioms LS.CompleteMarkets.eq_8_B_4
#print axioms LS.CompleteMarkets.ls_blume_easley
#print axioms LS.CompleteMarkets.ls_best_beliefs_consumes_all
#print axioms LS.CompleteMarkets.ls_logAlloc
#print axioms LS.CompleteMarkets.ls_logAlloc_pos
#print axioms LS.CompleteMarkets.ls_logAlloc_feasible
#print axioms LS.CompleteMarkets.ls_logAlloc_foc
#print axioms LS.CompleteMarkets.ls_logAlloc_wrong_beliefs_vanish
#print axioms LS.CompleteMarkets.ls_bellmanRHS
#print axioms LS.CompleteMarkets.ls_vhat
#print axioms LS.CompleteMarkets.ls_bellmanRHS_eq
#print axioms LS.CompleteMarkets.ls_log_saving_ineq
#print axioms LS.CompleteMarkets.ls_footnote21_argmax
#print axioms LS.CompleteMarkets.ls_footnote21_unique
#print axioms LS.CompleteMarkets.ls_footnote21_value
#print axioms LS.CompleteMarkets.eq_8_C_5a
#print axioms LS.CompleteMarkets.eq_8_C_6_sum
#print axioms LS.CompleteMarkets.eq_8_C_6
#print axioms LS.CompleteMarkets.ls_log_rule_euler
#print axioms LS.CompleteMarkets.eq_8_C_8
#print axioms LS.CompleteMarkets.ls_xi
#print axioms LS.CompleteMarkets.eq_8_C_9
#print axioms LS.CompleteMarkets.ls_xi_const
#print axioms LS.CompleteMarkets.eq_8_C_11
#print axioms LS.CompleteMarkets.ls_xi_log
#print axioms LS.CompleteMarkets.eq_8_C_13_step
#print axioms LS.CompleteMarkets.eq_8_C_13
#print axioms LS.CompleteMarkets.ls_sum_measureReal_singleton
#print axioms LS.CompleteMarkets.ls_xiY
#print axioms LS.CompleteMarkets.ls_xiLimit
#print axioms LS.CompleteMarkets.ls_xiY_pos
#print axioms LS.CompleteMarkets.ls_mean_log_xiY
#print axioms LS.CompleteMarkets.eq_8_C_14
#print axioms LS.CompleteMarkets.ls_xiLimit_true_neg
#print axioms LS.CompleteMarkets.ls_xiLimit_near_neg
#print axioms LS.CompleteMarkets.ls_beker_chattopadhyay
#print axioms LS.CompleteMarkets.ls_bc_ratio_diverges
#print axioms LS.CompleteMarkets.ls_bc_true_beliefs
#print axioms LS.CompleteMarkets.ls_bc_near
#print axioms LS.CompleteMarkets.ls_bc_instance
#print axioms LS.CompleteMarkets.eq_8_C_15
#print axioms LS.CompleteMarkets.ls_date_value
#print axioms LS.CompleteMarkets.eq_8_C_16
#print axioms LS.CompleteMarkets.eq_8_C_17
#print axioms LS.CompleteMarkets.ls_beneficial_asset
#print axioms LS.CompleteMarkets.ls_beneficial_node
#print axioms LS.CompleteMarkets.ls_beneficial_date0
#print axioms LS.CompleteMarkets.ls_ex1_log_le
#print axioms LS.CompleteMarkets.ls_familyW
#print axioms LS.CompleteMarkets.ls_familyLagrangian
#print axioms LS.CompleteMarkets.exercise_8_1_a
#print axioms LS.CompleteMarkets.ls_family_interior
#print axioms LS.CompleteMarkets.ls_family_corner
#print axioms LS.CompleteMarkets.exercise_8_1_b
#print axioms LS.CompleteMarkets.exercise_8_2_b
#print axioms LS.CompleteMarkets.ls_familyValue
#print axioms LS.CompleteMarkets.exercise_8_1_c
#print axioms LS.CompleteMarkets.exercise_8_2_c
#print axioms LS.CompleteMarkets.ls_family_worker_opt
#print axioms LS.CompleteMarkets.ls_family_decentralise
#print axioms LS.CompleteMarkets.exercise_8_1_e
#print axioms LS.CompleteMarkets.exercise_8_2_e
#print axioms LS.CompleteMarkets.exercise_8_1_f
#print axioms LS.CompleteMarkets.exercise_8_2_f
#print axioms LS.CompleteMarkets.ls_concave_tangent
#print axioms LS.CompleteMarkets.ls_repValue
#print axioms LS.CompleteMarkets.exercise_8_3_max
#print axioms LS.CompleteMarkets.exercise_8_3_concave
#print axioms LS.CompleteMarkets.exercise_8_3_deriv
#print axioms LS.CompleteMarkets.ls_log_optimal
#print axioms LS.CompleteMarkets.ls_linear_optimal
#print axioms LS.CompleteMarkets.ls_concave_const_optimal
#print axioms LS.CompleteMarkets.ls_hasSum_mod
#print axioms LS.CompleteMarkets.ls_ex85y1
#print axioms LS.CompleteMarkets.ls_ex85_value1
#print axioms LS.CompleteMarkets.exercise_8_5_b
#print axioms LS.CompleteMarkets.exercise_8_5_c
#print axioms LS.CompleteMarkets.ls_ex89y2
#print axioms LS.CompleteMarkets.ls_hasSum_odd
#print axioms LS.CompleteMarkets.ls_hasSum_even
#print axioms LS.CompleteMarkets.exercise_8_9_b
#print axioms LS.CompleteMarkets.exercise_8_9_optimal
#print axioms LS.CompleteMarkets.exercise_8_9_c
#print axioms LS.CompleteMarkets.exercise_8_9_e
#print axioms LS.CompleteMarkets.exercise_8_10_b
#print axioms LS.CompleteMarkets.ls_ex810q
#print axioms LS.CompleteMarkets.exercise_8_10_d
#print axioms LS.CompleteMarkets.exercise_8_10_e
#print axioms LS.CompleteMarkets.ls_growthQ
#print axioms LS.CompleteMarkets.exercise_8_4_b
#print axioms LS.CompleteMarkets.exercise_8_6_b
#print axioms LS.CompleteMarkets.exercise_8_4_g
#print axioms LS.CompleteMarkets.exercise_8_4_g_two
#print axioms LS.CompleteMarkets.exercise_8_6_g
#print axioms LS.CompleteMarkets.ls_ex86_v_fixed
#print axioms LS.CompleteMarkets.exercise_8_6_d
#print axioms LS.CompleteMarkets.exercise_8_6_d_numbers
#print axioms LS.CompleteMarkets.exercise_8_20_e
#print axioms LS.CompleteMarkets.exercise_8_20_f
#print axioms LS.CompleteMarkets.exercise_8_25_a
#print axioms LS.CompleteMarkets.exercise_8_25_b
#print axioms LS.CompleteMarkets.exercise_8_25_d
#print axioms LS.CompleteMarkets.exercise_8_25_d_instance
#print axioms LS.CompleteMarkets.exercise_8_25_P_identified
#print axioms LS.CompleteMarkets.ls_log_pareto_node
#print axioms LS.CompleteMarkets.exercise_8_7_b
#print axioms LS.CompleteMarkets.exercise_8_7_d
#print axioms LS.CompleteMarkets.exercise_8_7_theta
#print axioms LS.CompleteMarkets.ls_ex87Q
#print axioms LS.CompleteMarkets.exercise_8_7_h
#print axioms LS.CompleteMarkets.exercise_8_7_i
#print axioms LS.CompleteMarkets.exercise_8_7_j
#print axioms LS.CompleteMarkets.exercise_8_7_k
#print axioms LS.CompleteMarkets.ls_ex813P
#print axioms LS.CompleteMarkets.ls_ex813y1
#print axioms LS.CompleteMarkets.exercise_8_13_aggregate
#print axioms LS.CompleteMarkets.exercise_8_13_euler
#print axioms LS.CompleteMarkets.exercise_8_13_debt_limits
#print axioms LS.CompleteMarkets.exercise_8_13_b
#print axioms LS.CompleteMarkets.exercise_8_13_c
#print axioms LS.CompleteMarkets.exercise_8_17_e
#print axioms LS.CompleteMarkets.ls_ex817w
#print axioms LS.CompleteMarkets.exercise_8_17_h
#print axioms LS.CompleteMarkets.exercise_8_17_i
#print axioms LS.CompleteMarkets.ls_convex_tangent
#print axioms LS.CompleteMarkets.exercise_8_8_b
#print axioms LS.CompleteMarkets.exercise_8_8_b_quadratic
#print axioms LS.CompleteMarkets.exercise_8_8_b_numbers
#print axioms LS.CompleteMarkets.exercise_8_8_c
#print axioms LS.CompleteMarkets.exercise_8_8_d
#print axioms LS.CompleteMarkets.exercise_8_11_bond
#print axioms LS.CompleteMarkets.exercise_8_11_prob
#print axioms LS.CompleteMarkets.exercise_8_11_rep
#print axioms LS.CompleteMarkets.exercise_8_12
#print axioms LS.CompleteMarkets.exercise_8_21_hint2
#print axioms LS.CompleteMarkets.exercise_8_21_hint1
#print axioms LS.CompleteMarkets.exercise_8_21_hint3
#print axioms LS.CompleteMarkets.exercise_8_21
#print axioms LS.CompleteMarkets.exercise_8_14_a
#print axioms LS.CompleteMarkets.exercise_8_14_b
#print axioms LS.CompleteMarkets.exercise_8_14_c
#print axioms LS.CompleteMarkets.exercise_8_14_c_no_aggregate
#print axioms LS.CompleteMarkets.exercise_8_14_d_wealth
#print axioms LS.CompleteMarkets.exercise_8_14_d_share
#print axioms LS.CompleteMarkets.exercise_8_14_d_le_one
#print axioms LS.CompleteMarkets.exercise_8_14_d_counterexample
#print axioms LS.CompleteMarkets.exercise_8_14_e_never
#print axioms LS.CompleteMarkets.exercise_8_14_e_values
#print axioms LS.CompleteMarkets.exercise_8_14_e_default
#print axioms LS.CompleteMarkets.exercise_8_16_a
#print axioms LS.CompleteMarkets.ls_share
#print axioms LS.CompleteMarkets.ls_share_eq_ratio
#print axioms LS.CompleteMarkets.exercise_8_16_b
#print axioms LS.CompleteMarkets.exercise_8_16_c
#print axioms LS.CompleteMarkets.exercise_8_16_e
#print axioms LS.CompleteMarkets.exercise_8_16_d
#print axioms LS.CompleteMarkets.exercise_8_16_f
#print axioms LS.CompleteMarkets.exercise_8_15_b
#print axioms LS.CompleteMarkets.exercise_8_15_c
#print axioms LS.CompleteMarkets.exercise_8_18_a
#print axioms LS.CompleteMarkets.exercise_8_18_c
#print axioms LS.CompleteMarkets.exercise_8_19_c
#print axioms LS.CompleteMarkets.exercise_8_22_a
#print axioms LS.CompleteMarkets.exercise_8_22_b
#print axioms LS.CompleteMarkets.exercise_8_22_c
#print axioms LS.CompleteMarkets.exercise_8_23_d
#print axioms LS.CompleteMarkets.ls_ex823_ratio_strictMono
#print axioms LS.CompleteMarkets.exercise_8_23_e
#print axioms LS.CompleteMarkets.exercise_8_23_e_envelope
#print axioms LS.CompleteMarkets.ls_recoveryQ
#print axioms LS.CompleteMarkets.exercise_8_24_c
#print axioms LS.CompleteMarkets.exercise_8_24_d_perron
#print axioms LS.CompleteMarkets.exercise_8_24_d
#print axioms LS.CompleteMarkets.exercise_8_26_a
#print axioms LS.CompleteMarkets.exercise_8_26_c
#print axioms LS.CompleteMarkets.exercise_8_26_c_counterexample
#print axioms LS.CompleteMarkets.ls_ex828P
#print axioms LS.CompleteMarkets.exercise_8_28_c
#print axioms LS.CompleteMarkets.exercise_8_28_d
#print axioms LS.CompleteMarkets.exercise_8_27_a_interior
#print axioms LS.CompleteMarkets.exercise_8_27_a_corner
#print axioms LS.CompleteMarkets.exercise_8_27_c_aux1
#print axioms LS.CompleteMarkets.exercise_8_27_c_budget
#print axioms LS.CompleteMarkets.exercise_8_27_c_aux2_prices
#print axioms LS.CompleteMarkets.exercise_8_27_c_aux2
