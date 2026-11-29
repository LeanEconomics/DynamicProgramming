/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.ArrowDebreu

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
