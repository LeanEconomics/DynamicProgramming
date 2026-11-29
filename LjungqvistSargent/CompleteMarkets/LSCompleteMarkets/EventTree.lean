/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import CompleteMarkets.POEventTree
import CompleteMarkets.RDTree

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
