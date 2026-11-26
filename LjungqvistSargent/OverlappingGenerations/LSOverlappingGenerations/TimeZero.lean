/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.LogSaving
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Endowments, preferences and time-0 trading

LS, §§9.1–9.2.3, pp. 332–336. Time `t = 1, 2, …`; agent `i ≥ 1` lives at `i` and `i + 1` with
utility `u(cᵢⁱ) + u(c_{i+1}ⁱ)` (9.1.1a); the initial old agent `0` lives at date 1 (9.1.1b).

**Conventions.** Book indexing throughout: functions `ℕ → ℝ` read at `t ≥ 1` only. Generation
`i`'s endowment is `yy i = yᵢⁱ` and `yo (i + 1) = y_{i+1}ⁱ`; `yo 1 = y₁⁰` is the initial old's.
Consumption is `cy i = cᵢⁱ` (young at `i`) and `co t = c_t^{t−1}` (old at `t`). Prices `q t = q_t⁰`.
**Period-1 free disposal** (p. 332): in `lsT0Equilibrium … T` markets clear with equality at
`t ≥ 2` but only with `≤` at `t = 1`, and the initial old consume `y₁⁰ + T`; `T = 0` is the book's
definition (the initial old's budget `q₁(c₁⁰ − y₁⁰) ≤ 0` forces `c₁⁰ = y₁⁰`, `ls_initial_old`),
`T > 0` a giveaway from the clearinghouse (footnote 5, p. 336; the converse proposition, p. 345).

Results. The household problem (`lsHouseholdOpt`); the first-order conditions (9.2.2) are
necessary (`eq_9_2_2`) and, for concave `u`, sufficient (`ls_opt_of_foc`); the budget binds
(`ls_budget_binds`); the offer curve (9.2.5) characterises the optimum (`eq_9_2_5`). For the
endowment (9.2.4): equilibrium H (`ls_equilibriumH`) with excess supply at `t = 1`
(`ls_equilibriumH_slack`); equilibrium L (`ls_equilibriumL`) with `α = u'(ε)/u'(1 − ε) > 1`
(`ls_alphaL_gt_one`); H Pareto dominates L (`ls_H_dominates_L`); the aggregate endowment has
infinite value at L's prices (`ls_L_infinite_value`); giving the unconsumed date-1 goods to the
initial old improves on H (`ls_H_giveaway`). Gale's equations (9.2.6) (`eq_9_2_6`) and the price
recursion `q_{i+1} = qᵢ u'(c_{i+1}ⁱ)/u'(cᵢⁱ)` (`ls_gale_price`).

**Correction** (p. 336). The book recovers prices from `qᵢ⁰ = u'(cᵢⁱ)`. That is wrong: (9.2.2)
gives `qᵢ⁰ = u'(cᵢⁱ)/μᵢ` with generation-specific multipliers, so only the ratios
`q_{i+1}/qᵢ = u'(c_{i+1}ⁱ)/u'(cᵢⁱ)` are determined (`ls_gale_price`). For the autarkic
equilibrium L with log utility, `qᵢ = u'(cᵢⁱ) = 1/(1 − ε)` is constant, and these prices do not
support the allocation (`ls_gale_price_counterexample`).

All general-`u` results take `u` concave (strictly where needed) with positive derivative `u'` on
`(0, ∞)`; log utility is an instance (`ls_log_hyps`, `ls_equilibriumH_log`, `ls_equilibriumL_log`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, §9.2, (9.2.1), p. 333: `(x, y) = (cᵢⁱ, c_{i+1}ⁱ)` solves household `i`'s problem at prices
`(q₁, q₂) = (qᵢ⁰, q_{i+1}⁰)` with endowment `(e₁, e₂)`: positive, affordable, and no affordable
positive bundle gives higher `u x' + u y'`. -/
def lsHouseholdOpt (u : ℝ → ℝ) (q₁ q₂ e₁ e₂ x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ q₁ * x + q₂ * y ≤ q₁ * e₁ + q₂ * e₂ ∧
    ∀ x' y', 0 < x' → 0 < y' → q₁ * x' + q₂ * y' ≤ q₁ * e₁ + q₂ * e₂ →
      u x' + u y' ≤ u x + u y

/-- LS, (9.2.3), p. 333: feasibility `cₜᵗ + cₜ^{t−1} ≤ yₜᵗ + yₜ^{t−1}` for all `t ≥ 1`. -/
def lsFeasible (yy yo cy co : ℕ → ℝ) : Prop := ∀ t ≥ 1, cy t + co t ≤ yy t + yo t

/-- LS, §9.2, p. 332: a time-0 competitive equilibrium in which the initial old consume
`y₁⁰ + T` (`T = 0`: the book's definition; `T > 0`: a giveaway), every household `i ≥ 1` optimises,
markets clear at every `t ≥ 2`, and the clearinghouse may throw goods away at `t = 1`. -/
def lsT0Equilibrium (u : ℝ → ℝ) (yy yo q cy co : ℕ → ℝ) (T : ℝ) : Prop :=
  (∀ t ≥ 1, 0 < q t) ∧ co 1 = yo 1 + T ∧
    (∀ i ≥ 1, lsHouseholdOpt u (q i) (q (i + 1)) (yy i) (yo (i + 1)) (cy i) (co (i + 1))) ∧
    (∀ t ≥ 2, cy t + co t = yy t + yo t) ∧ cy 1 + co 1 ≤ yy 1 + yo 1

/-- LS, p. 333: an allocation is stationary if `cᵢⁱ = c_y` and `c_{i+1}ⁱ = c_o` for all `i ≥ 1`
(`c₁⁰` is not restricted). -/
def lsStationary (cy co : ℕ → ℝ) (c_y c_o : ℝ) : Prop := ∀ i ≥ 1, cy i = c_y ∧ co (i + 1) = c_o

/-- LS, p. 337: the initial old's budget `q₁(c₁⁰ − y₁⁰) ≤ 0` has largest element `c₁⁰ = y₁⁰`. -/
theorem ls_initial_old {q y : ℝ} (hq : 0 < q) : IsGreatest {c | q * (c - y) ≤ 0} y :=
  ⟨by simp, fun c hc => by
    by_contra h
    push Not at h
    have : 0 < q * (c - y) := mul_pos hq (by linarith)
    exact absurd hc (not_le.2 this)⟩

/-- LS, (9.2.3), p. 333: an equilibrium allocation is feasible. -/
theorem eq_9_2_3_of_equilibrium {u : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {T : ℝ}
    (he : lsT0Equilibrium u yy yo q cy co T) : lsFeasible yy yo cy co := by
  intro t ht
  rcases Nat.lt_or_ge t 2 with h | h
  · obtain rfl : t = 1 := by omega
    exact he.2.2.2.2
  · exact (he.2.2.2.1 t h).le

/-- The tangent line of a concave function lies above it: `u z ≤ u x + u'(x)(z − x)`. -/
theorem ls_concave_tangent {u : ℝ → ℝ} {d x z : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hx : 0 < x) (hz : 0 < z) (hd : HasDerivAt u d x) : u z ≤ u x + d * (z - x) := by
  rcases lt_trichotomy x z with h | rfl | h
  · have := hc.slope_le_of_hasDerivAt hx hz h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := hc.le_slope_of_hasDerivAt hz hx h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-- **Sufficiency of the first-order conditions** (LS, (9.2.2), p. 333). With `u` concave,
a positive bundle on the budget line with `μq₁ = u'(x)`, `μq₂ = u'(y)`, `μ ≥ 0`, is optimal. -/
theorem ls_opt_of_foc {u u' : ℝ → ℝ} {q₁ q₂ e₁ e₂ x y μ : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hx : 0 < x) (hy : 0 < y) (hμ : 0 ≤ μ)
    (h1 : μ * q₁ = u' x) (h2 : μ * q₂ = u' y) (hb : q₁ * x + q₂ * y = q₁ * e₁ + q₂ * e₂) :
    lsHouseholdOpt u q₁ q₂ e₁ e₂ x y := by
  refine ⟨hx, hy, hb.le, fun x' y' hx' hy' hb' => ?_⟩
  have t1 := ls_concave_tangent hc hx hx' (hd x hx)
  have t2 := ls_concave_tangent hc hy hy' (hd y hy)
  rw [← h1] at t1
  rw [← h2] at t2
  have : μ * (q₁ * (x' - x) + q₂ * (y' - y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  nlinarith

/-- **Necessity of the first-order conditions** (LS, (9.2.2a)–(9.2.2b), p. 333). At an optimum
with `u` differentiable at `x`, `y` and `u'(x) > 0`, there is `μ > 0` with `μqᵢ⁰ = u'(cᵢⁱ)` and
`μq_{i+1}⁰ = u'(c_{i+1}ⁱ)`: perturbing along the budget line, `s ↦ u(x + q₂s) + u(y − q₁s)` has a
local maximum at `0`. -/
theorem eq_9_2_2 {u : ℝ → ℝ} {q₁ q₂ e₁ e₂ x y dx dy : ℝ} (hq₁ : 0 < q₁)
    (h : lsHouseholdOpt u q₁ q₂ e₁ e₂ x y) (hdx : HasDerivAt u dx x) (hdy : HasDerivAt u dy y)
    (hpos : 0 < dx) : ∃ μ, 0 < μ ∧ μ * q₁ = dx ∧ μ * q₂ = dy := by
  obtain ⟨hx, hy, hb, hopt⟩ := h
  set φ : ℝ → ℝ := fun s => u (x + q₂ * s) + u (y - q₁ * s) with hφ
  have e1 : Tendsto (fun s : ℝ => x + q₂ * s) (𝓝 0) (𝓝 x) := by
    have := (tendsto_const_nhds (x := x)).add ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul q₂)
    simpa using this
  have e2 : Tendsto (fun s : ℝ => y - q₁ * s) (𝓝 0) (𝓝 y) := by
    have := (tendsto_const_nhds (x := y)).sub ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul q₁)
    simpa using this
  have hmax : IsLocalMax φ 0 := by
    filter_upwards [e1.eventually (lt_mem_nhds hx), e2.eventually (lt_mem_nhds hy)] with s h1 h2
    have := hopt _ _ h1 h2 (by nlinarith)
    simpa [hφ] using this
  have d1 : HasDerivAt (fun s : ℝ => x + q₂ * s) q₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul q₂).const_add x
  have d2 : HasDerivAt (fun s : ℝ => y - q₁ * s) (-q₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul q₁).const_sub y
  have dφ : HasDerivAt φ (dx * q₂ + dy * (-q₁)) 0 :=
    (hdx.comp_of_eq 0 d1 (by simp)).add (hdy.comp_of_eq 0 d2 (by simp))
  have h0 := hmax.hasDerivAt_eq_zero dφ
  refine ⟨dx / q₁, div_pos hpos hq₁, by field_simp, ?_⟩
  field_simp
  linarith

/-- A function with positive derivative on `(0, ∞)` is strictly increasing there. -/
theorem ls_strictMonoOn_of_deriv {u u' : ℝ → ℝ} (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hp : ∀ c, 0 < c → 0 < u' c) : StrictMonoOn u (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun c hc => (hd c hc).continuousAt.continuousWithinAt
  · intro c hc
    rw [interior_Ioi] at hc
    rw [(hd c hc).deriv]
    exact hp c hc

/-- LS, p. 333: with `u` strictly increasing the budget binds at an optimum. -/
theorem ls_budget_binds {u : ℝ → ℝ} {q₁ q₂ e₁ e₂ x y : ℝ} (hu : StrictMonoOn u (Set.Ioi 0))
    (hq₁ : 0 < q₁) (h : lsHouseholdOpt u q₁ q₂ e₁ e₂ x y) :
    q₁ * x + q₂ * y = q₁ * e₁ + q₂ * e₂ := by
  obtain ⟨hx, hy, hb, hopt⟩ := h
  by_contra hne
  have hlt : q₁ * x + q₂ * y < q₁ * e₁ + q₂ * e₂ := lt_of_le_of_ne hb hne
  set δ := (q₁ * e₁ + q₂ * e₂ - (q₁ * x + q₂ * y)) / q₁ with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) hq₁
  have h1 := hopt (x + δ) y (by linarith) hy (by
    rw [hδ, mul_add, mul_div_cancel₀ _ hq₁.ne']; linarith)
  have h2 : u x < u (x + δ) := hu (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  linarith

/-- Prices can be normalised: `(q₁, q₂)` and `(1, q₂/q₁)` give the same problem. -/
theorem ls_householdOpt_normalise {u : ℝ → ℝ} {q₁ q₂ e₁ e₂ x y : ℝ} (hq₁ : 0 < q₁) :
    lsHouseholdOpt u q₁ q₂ e₁ e₂ x y ↔ lsHouseholdOpt u 1 (q₂ / q₁) e₁ e₂ x y := by
  have key : ∀ a b, q₁ * a + q₂ * b ≤ q₁ * e₁ + q₂ * e₂ ↔
      1 * a + q₂ / q₁ * b ≤ 1 * e₁ + q₂ / q₁ * e₂ := by
    intro a b
    rw [← mul_le_mul_iff_of_pos_left hq₁]
    constructor <;> intro h <;> [skip; skip] <;> (field_simp at h ⊢; linarith)
  unfold lsHouseholdOpt
  simp only [key]

/-- **The offer curve** (LS, (9.2.5), p. 335). With `u` concave, differentiable with `u' > 0`,
and `α = q_{i+1}⁰/qᵢ⁰ > 0`, the household's optimum is the solution of
`cᵢⁱ + αc_{i+1}ⁱ = yᵢⁱ + αy_{i+1}ⁱ` and `u'(c_{i+1}ⁱ)/u'(cᵢⁱ) = α`. -/
theorem eq_9_2_5 {u u' : ℝ → ℝ} {α e₁ e₂ x y : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c) :
    lsHouseholdOpt u 1 α e₁ e₂ x y ↔
      0 < x ∧ 0 < y ∧ x + α * y = e₁ + α * e₂ ∧ u' y / u' x = α := by
  constructor
  · intro h
    have hb := ls_budget_binds (ls_strictMonoOn_of_deriv hd hp) one_pos h
    obtain ⟨μ, hμ, h1, h2⟩ := eq_9_2_2 one_pos h (hd x h.1) (hd y h.2.1) (hp x h.1)
    refine ⟨h.1, h.2.1, by simpa using hb, ?_⟩
    rw [← h1, ← h2, mul_one, mul_div_cancel_left₀ _ hμ.ne']
  · rintro ⟨hx, hy, hb, hα⟩
    have hux := hp x hx
    refine ls_opt_of_foc hc hd hx hy hux.le (by ring) ?_ (by linarith)
    rw [← hα]; field_simp

/-- LS, (9.2.4), p. 333: young endowment `yᵢⁱ = 1 − ε`. -/
noncomputable def lsYoungEndow (ε : ℝ) : ℕ → ℝ := fun _ => 1 - ε

/-- LS, (9.2.4), p. 333: old endowment `y_{i+1}ⁱ = ε` (also `y₁⁰ = ε`). -/
noncomputable def lsOldEndow (ε : ℝ) : ℕ → ℝ := fun _ => ε

/-- Equilibrium H's old consumption: `c₁⁰ = ε` and `c_{i+1}ⁱ = ½`. -/
noncomputable def lsHOld (ε : ℝ) : ℕ → ℝ := fun t => if t ≤ 1 then ε else 1 / 2

/-- **Equilibrium H** (LS, p. 333). With `u` concave and `u' > 0`, `qₜ⁰ = 1`, `cᵢⁱ = c_{i+1}ⁱ = ½`,
`c₁⁰ = ε` is a time-0 equilibrium of (9.2.4). -/
theorem ls_equilibriumH {u u' : ℝ → ℝ} {ε : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c)
    (hε2 : ε < 1 / 2) :
    lsT0Equilibrium u (lsYoungEndow ε) (lsOldEndow ε) (fun _ => 1) (fun _ => 1 / 2)
      (lsHOld ε) 0 := by
  refine ⟨fun _ _ => one_pos, by simp [lsHOld, lsOldEndow], fun i hi => ?_, fun t ht => ?_, ?_⟩
  · have e : lsHOld ε (i + 1) = 1 / 2 := by simp [lsHOld]; omega
    rw [e]
    exact ls_opt_of_foc hc hd (by norm_num) (by norm_num) (hp _ (by norm_num)).le
      (mul_one _) (mul_one _) (by norm_num [lsYoungEndow, lsOldEndow])
  · have e : lsHOld ε t = 1 / 2 := by simp [lsHOld]; omega
    rw [e]; norm_num [lsYoungEndow, lsOldEndow]
  · simp [lsHOld, lsYoungEndow, lsOldEndow]; linarith

/-- LS, p. 334: in equilibrium H, (9.2.3) holds with strict inequality at `t = 1`. -/
theorem ls_equilibriumH_slack {ε : ℝ} (hε2 : ε < 1 / 2) :
    (fun _ : ℕ => (1 : ℝ) / 2) 1 + lsHOld ε 1 < lsYoungEndow ε 1 + lsOldEndow ε 1 := by
  simp [lsHOld, lsYoungEndow, lsOldEndow]; linarith

/-- LS, p. 334: with `u` strictly concave, `α = u'(ε)/u'(1 − ε) > 1` for `0 < ε < ½`. -/
theorem ls_alphaL_gt_one {u u' : ℝ → ℝ} {ε : ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) : 1 < u' ε / u' (1 - ε) := by
  have h1 : ε < 1 - ε := by linarith
  have h2 := hc.slope_lt_of_hasDerivAt (Set.mem_Ioi.2 hε) (Set.mem_Ioi.2 (by linarith)) h1
    (hd ε hε)
  have h3 := hc.lt_slope_of_hasDerivAt (Set.mem_Ioi.2 hε) (Set.mem_Ioi.2 (by linarith)) h1
    (hd (1 - ε) (by linarith))
  rw [one_lt_div (hp _ (by linarith))]
  linarith

/-- **Equilibrium L** (LS, p. 334). With `u` concave and `u' > 0`, autarky `cₜⁱ = yₜⁱ` with
`q₁⁰ = 1`, `q_{t+1}⁰/qₜ⁰ = α = u'(ε)/u'(1 − ε)` (`qₜ⁰ = α^{t−1}`) is a time-0 equilibrium. -/
theorem ls_equilibriumL {u u' : ℝ → ℝ} {ε : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) :
    lsT0Equilibrium u (lsYoungEndow ε) (lsOldEndow ε)
      (fun t => (u' ε / u' (1 - ε)) ^ (t - 1)) (lsYoungEndow ε) (lsOldEndow ε) 0 := by
  have hy : 0 < u' (1 - ε) := hp _ (by linarith)
  have hα : 0 < u' ε / u' (1 - ε) := div_pos (hp ε hε) hy
  refine ⟨fun t _ => pow_pos hα _, by simp [lsOldEndow], fun i hi => ?_, fun t _ => rfl, le_rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ls_opt_of_foc hc hd (by simp [lsYoungEndow]; linarith) (by simp [lsOldEndow]; linarith)
    (div_pos hy (pow_pos hα j)).le ?_ ?_ rfl
  · simp [lsYoungEndow]; field_simp
  · simp only [lsOldEndow]; rw [pow_succ]; field_simp

/-- **H Pareto dominates L** (LS, §9.2.2, p. 334). With `u` strictly concave every generation
`i ≥ 1` is strictly better off in H (`2u(½) > u(1 − ε) + u(ε)`); the initial old consume `ε` in
both. -/
theorem ls_H_dominates_L {u : ℝ → ℝ} {ε : ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    u (1 - ε) + u ε < u (1 / 2) + u (1 / 2) ∧ lsHOld ε 1 = lsOldEndow ε 1 := by
  refine ⟨?_, by simp [lsHOld, lsOldEndow]⟩
  have := hc.2 (Set.mem_Ioi.2 (show (0 : ℝ) < 1 - ε by linarith)) (Set.mem_Ioi.2 hε)
    (by linarith : (1 - ε) ≠ ε) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • (1 - ε) + (1 / 2 : ℝ) • ε = 1 / 2 := by simp [smul_eq_mul]; ring
  rw [e, smul_eq_mul, smul_eq_mul] at this
  linarith

/-- **L violates the finite-value hypothesis of the first welfare theorem** (LS, p. 334). At L's
prices `qₜ⁰ = α^{t−1}`, `α ≥ 1`, the value `Σₜ qₜ⁰(yₜᵗ + yₜ^{t−1})` of the aggregate endowment is
infinite. -/
theorem ls_L_infinite_value {α ε : ℝ} (hα : 1 ≤ α) :
    ¬ Summable (fun t : ℕ => α ^ (t - 1) * (lsYoungEndow ε t + lsOldEndow ε t)) := by
  intro hs
  have h := hs.tendsto_atTop_zero
  simp only [lsYoungEndow, lsOldEndow, sub_add_cancel, mul_one] at h
  have hge : ∀ t : ℕ, 1 ≤ α ^ (t - 1) := fun t => one_le_pow₀ hα
  have := ge_of_tendsto h (Eventually.of_forall hge)
  linarith

/-- LS, p. 334: equilibrium H leaves `½ − ε` of the date-1 good unconsumed; giving it to the
initial old (`c₁⁰ = ½`) is feasible, makes them strictly better off, and leaves every later
generation's allocation unchanged. -/
theorem ls_H_giveaway {ε : ℝ} (hε2 : ε < 1 / 2) :
    lsFeasible (lsYoungEndow ε) (lsOldEndow ε) (fun _ => 1 / 2) (fun _ => 1 / 2) ∧
      lsHOld ε 1 < 1 / 2 ∧ ∀ t ≥ 2, lsHOld ε t = 1 / 2 := by
  refine ⟨fun t _ => by norm_num [lsYoungEndow, lsOldEndow], by simp [lsHOld]; linarith,
    fun t ht => by simp [lsHOld]; omega⟩

/-- **Gale's machine** (LS, (9.2.6), p. 336). In an equilibrium, each `(cᵢⁱ, c_{i+1}ⁱ)` lies on the
offer curve at `αᵢ = q_{i+1}⁰/qᵢ⁰` (9.2.6a) and `cᵢⁱ + cᵢ^{i−1} = yᵢⁱ + yᵢ^{i−1}` for `i ≥ 2`
(9.2.6b). -/
theorem eq_9_2_6 {u u' : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {T : ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hp : ∀ c, 0 < c → 0 < u' c) (he : lsT0Equilibrium u yy yo q cy co T) :
    (∀ i ≥ 1, cy i + q (i + 1) / q i * co (i + 1) = yy i + q (i + 1) / q i * yo (i + 1) ∧
      u' (co (i + 1)) / u' (cy i) = q (i + 1) / q i) ∧
      ∀ i ≥ 2, cy i + co i = yy i + yo i := by
  refine ⟨fun i hi => ?_, he.2.2.2.1⟩
  have h := (ls_householdOpt_normalise (he.1 i hi)).1 (he.2.2.1 i hi)
  obtain ⟨-, -, h1, h2⟩ := (eq_9_2_5 hc hd hp).1 h
  exact ⟨h1, h2⟩

/-- **Equilibrium prices, corrected** (LS, p. 336). In an equilibrium
`q_{i+1}⁰ = qᵢ⁰ · u'(c_{i+1}ⁱ)/u'(cᵢⁱ)`: (9.2.2) determines price ratios, not `qᵢ⁰ = u'(cᵢⁱ)`. -/
theorem ls_gale_price {u u' : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {T : ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hp : ∀ c, 0 < c → 0 < u' c) (he : lsT0Equilibrium u yy yo q cy co T) :
    ∀ i ≥ 1, q (i + 1) = q i * (u' (co (i + 1)) / u' (cy i)) := by
  intro i hi
  rw [((eq_9_2_6 hc hd hp he).1 i hi).2]
  field_simp [(he.1 i hi).ne']

/-- Log utility satisfies the hypotheses: strictly concave on `(0, ∞)` with derivative
`c⁻¹ > 0`. -/
theorem ls_log_hyps :
    StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (∀ c : ℝ, 0 < c → HasDerivAt Real.log c⁻¹ c) ∧ ∀ c : ℝ, 0 < c → 0 < c⁻¹ :=
  ⟨strictConcaveOn_log_Ioi, fun _ hc => Real.hasDerivAt_log hc.ne', fun _ hc => inv_pos.2 hc⟩

/-- Equilibrium H for log utility (LS, p. 333). -/
theorem ls_equilibriumH_log {ε : ℝ} (hε2 : ε < 1 / 2) :
    lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) (fun _ => 1) (fun _ => 1 / 2)
      (lsHOld ε) 0 :=
  ls_equilibriumH ls_log_hyps.1.concaveOn ls_log_hyps.2.1 ls_log_hyps.2.2 hε2

/-- Equilibrium L for log utility (LS, p. 334): `α = u'(ε)/u'(1 − ε) = (1 − ε)/ε`. -/
theorem ls_equilibriumL_log {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε)
      (fun t => ((1 - ε) / ε) ^ (t - 1)) (lsYoungEndow ε) (lsOldEndow ε) 0 := by
  have h := ls_equilibriumL (u' := fun c => c⁻¹) ls_log_hyps.1.concaveOn ls_log_hyps.2.1
    ls_log_hyps.2.2 hε hε2
  have e : ε⁻¹ / (1 - ε)⁻¹ = (1 - ε) / ε := by field_simp
  simpa only [e] using h

/-- **The book's price formula fails** (LS, p. 336; correction). For log utility and the
autarkic allocation of equilibrium L, the prices `qᵢ⁰ = u'(cᵢⁱ) = 1/(1 − ε)` do not support it:
at `α = 1` the young demand `½ ≠ 1 − ε`. -/
theorem ls_gale_price_counterexample {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ¬ lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) (fun i => (lsYoungEndow ε i)⁻¹)
      (lsYoungEndow ε) (lsOldEndow ε) 0 := by
  intro he
  have hq : (0 : ℝ) < (1 - ε)⁻¹ := inv_pos.2 (by linarith)
  have h := (ls_householdOpt_normalise hq).1 (he.2.2.1 1 le_rfl)
  simp only [lsYoungEndow, lsOldEndow, div_self hq.ne'] at h
  obtain ⟨hx, hy, hb, hopt⟩ := h
  have := (ls_log_saving (e₁ := 1 - ε) (e₂ := ε) one_pos hx hy (by linarith)).1
    (fun x' y' hx' hy' hb' =>
    hopt x' y' hx' hy' (by linarith))
  linarith [this.1]

end LS.OverlappingGenerations
