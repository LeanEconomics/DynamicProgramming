/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Pareto
import CompleteMarkets.POTimeZero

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
