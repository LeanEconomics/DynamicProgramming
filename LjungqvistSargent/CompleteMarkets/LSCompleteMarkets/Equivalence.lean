/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Sequential
import Mathlib.Topology.Algebra.InfiniteSum.Real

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
