/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.EventTree
import CompleteMarkets.POPareto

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
