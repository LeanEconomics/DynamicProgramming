import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic
import JobSearch.Contractions
import RecursiveContracts.HAModel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import JobSearch.BellmanOperator
import JobSearch.ContinuationValue
import Mathlib.Analysis.Complex.ExponentialBounds
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Basics: the employed value, convexity tools, the Hopenhayn–Nicolini hazard

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §23.2, pp. 988–989 and
§23.2.5, p. 994.

* (23.2.2): an employed worker's value `V^e = u(w)/(1 − β)` is the discounted sum of `u(w)`
  (`eq_23_2_2`).
* Tools used throughout the chapter: a concave function lies below its tangent line
  (`ui_concave_tangent`); for a convex cost function `C` a strictly smaller derivative means a
  strictly smaller argument (`ui_lt_of_deriv_lt`), and for a strictly convex `C` equal derivatives
  mean equal arguments (`ui_eq_of_deriv_eq`); for a strictly concave utility `u`, a smaller
  `1/u′(c)` means smaller consumption (`ui_lt_of_inv_deriv_lt`).
* The hazard `p(a) = 1 − exp(−ra)` used by Hopenhayn and Nicolini (p. 994) satisfies the
  chapter's assumptions: `p(0) = 0`, `p(a) ∈ [0, 1]` for `a ≥ 0`, `p` strictly increasing and
  strictly concave, `p′(a) = r e^{−ra}` (`ui_hnP_zero`, `ui_hnP_mem`, `ui_hnP_strictMono`,
  `ui_hnP_strictConcave`, `ui_hnP_hasDerivAt`).
-/

namespace LS.UnemploymentInsurance

open Real

/-- The value of an employed worker, (23.2.2): `V^e = u(w)/(1 − β)`. -/
noncomputable def ui_Ve (u : ℝ → ℝ) (w β : ℝ) : ℝ := u w / (1 - β)

/-- LS, (23.2.2), p. 989: once employed the worker sets `a = 0` and earns `u(w)` forever, so
`∑ βᵗ u(w) = u(w)/(1 − β) = V^e`. -/
theorem eq_23_2_2 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℝ → ℝ) (w : ℝ) :
    HasSum (fun t : ℕ => β ^ t * u w) (ui_Ve u w β) := by
  have h := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (u w)
  have hne : (1 - β) ≠ 0 := by linarith
  convert h using 1
  rw [ui_Ve]
  field_simp

/-- A concave function lies below its tangent line: `f b ≤ f a + f′(a)(b − a)` for `a, b ∈ S`. -/
theorem ui_concave_tangent {S : Set ℝ} {f : ℝ → ℝ} {d a b : ℝ} (hf : ConcaveOn ℝ S f)
    (ha : a ∈ S) (hb : b ∈ S) (hd : HasDerivAt f d a) : f b ≤ f a + d * (b - a) := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have h := hf.slope_le_of_hasDerivAt ha hb hab hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith
  · subst hab
    simp
  · have h := hf.le_slope_of_hasDerivAt hb ha hab hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith

/-- For a convex differentiable `C` on `S`, `C′(x) < C′(y)` forces `x < y`. -/
theorem ui_lt_of_deriv_lt {S : Set ℝ} {C dC : ℝ → ℝ} (hC : ConvexOn ℝ S C)
    (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : dC x < dC y) : x < y := by
  by_contra hxy
  have hmono := hC.monotoneOn_deriv (fun z hz => (hd z hz).differentiableAt)
  have := hmono hy hx (not_lt.1 hxy)
  rw [(hd y hy).deriv, (hd x hx).deriv] at this
  linarith

/-- For a strictly convex differentiable `C` on `S`, `C′(x) = C′(y)` forces `x = y`. -/
theorem ui_eq_of_deriv_eq {S : Set ℝ} {C dC : ℝ → ℝ} (hC : StrictConvexOn ℝ S C)
    (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : dC x = dC y) : x = y := by
  have hmono := hC.strictMonoOn_deriv (fun z hz => (hd z hz).differentiableAt)
  refine hmono.injOn hx hy ?_
  rw [(hd x hx).deriv, (hd y hy).deriv, h]

/-- For a strictly concave differentiable `u` on `S` with `u′ > 0`, `1/u′(x) < 1/u′(y)` forces
`x < y`. -/
theorem ui_lt_of_inv_deriv_lt {S : Set ℝ} {u du : ℝ → ℝ} (hu : StrictConcaveOn ℝ S u)
    (hd : ∀ x ∈ S, HasDerivAt u (du x) x) (hpos : ∀ x ∈ S, 0 < du x) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (h : 1 / du x < 1 / du y) : x < y := by
  have hanti := hu.strictAntiOn_deriv (fun z hz => (hd z hz).differentiableAt)
  have hlt : du y < du x := by
    have h1 := hpos x hx
    have h2 := hpos y hy
    rwa [one_div_lt_one_div h1 h2] at h
  by_contra hxy
  rcases (not_lt.1 hxy).lt_or_eq with hyx | hyx
  · have := hanti hy hx hyx
    rw [(hd y hy).deriv, (hd x hx).deriv] at this
    linarith
  · subst hyx
    exact lt_irrefl _ hlt

/-- For a strictly concave differentiable `u` on `S` with `u′ > 0`, `1/u′(x) = 1/u′(y)` forces
`x = y`. -/
theorem ui_eq_of_inv_deriv_eq {S : Set ℝ} {u du : ℝ → ℝ} (hu : StrictConcaveOn ℝ S u)
    (hd : ∀ x ∈ S, HasDerivAt u (du x) x) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (h : 1 / du x = 1 / du y) : x = y := by
  have hanti := hu.strictAntiOn_deriv (fun z hz => (hd z hz).differentiableAt)
  refine hanti.injOn hx hy ?_
  rw [(hd x hx).deriv, (hd y hy).deriv]
  have h' := congrArg (fun z => 1 / z) h
  simpa using h'

/-- For a strictly concave differentiable `u` on `S` with `u′ > 0`, `1/u′(x) ≤ 1/u′(y)` forces
`x ≤ y`. -/
theorem ui_le_of_inv_deriv_le {S : Set ℝ} {u du : ℝ → ℝ} (hu : StrictConcaveOn ℝ S u)
    (hd : ∀ x ∈ S, HasDerivAt u (du x) x) (hpos : ∀ x ∈ S, 0 < du x) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (h : 1 / du x ≤ 1 / du y) : x ≤ y := by
  rcases h.lt_or_eq with h | h
  · exact (ui_lt_of_inv_deriv_lt hu hd hpos hx hy h).le
  · exact (ui_eq_of_inv_deriv_eq hu hd hx hy h).le

/-- For a strictly concave differentiable `f` on `S`, `f′(y) < f′(x)` forces `x < y`. -/
theorem ui_lt_of_deriv_gt {S : Set ℝ} {f df : ℝ → ℝ} (hf : StrictConcaveOn ℝ S f)
    (hd : ∀ x ∈ S, HasDerivAt f (df x) x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : df y < df x) : x < y := by
  have hanti := hf.strictAntiOn_deriv (fun z hz => (hd z hz).differentiableAt)
  by_contra hxy
  rcases (not_lt.1 hxy).lt_or_eq with hyx | hyx
  · have := hanti hy hx hyx
    rw [(hd y hy).deriv, (hd x hx).deriv] at this
    linarith
  · subst hyx
    exact lt_irrefl _ h

/-- For a strictly concave differentiable `f` on `S`, `f′(x) = f′(y)` forces `x = y`. -/
theorem ui_eq_of_deriv_eq_concave {S : Set ℝ} {f df : ℝ → ℝ} (hf : StrictConcaveOn ℝ S f)
    (hd : ∀ x ∈ S, HasDerivAt f (df x) x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : df x = df y) : x = y := by
  have hanti := hf.strictAntiOn_deriv (fun z hz => (hd z hz).differentiableAt)
  refine hanti.injOn hx hy ?_
  rw [(hd x hx).deriv, (hd y hy).deriv, h]

/-- The Hopenhayn–Nicolini hazard `p(a) = 1 − exp(−ra)` (LS, p. 994). -/
noncomputable def ui_hnP (r a : ℝ) : ℝ := 1 - Real.exp (-(r * a))

/-- LS, p. 994: the hazard `p(a) = 1 − exp(−ra)` has `p(0) = 0`. -/
theorem ui_hnP_zero (r : ℝ) : ui_hnP r 0 = 0 := by
  simp [ui_hnP]

/-- LS, p. 994: `p′(a) = r exp(−ra)`. -/
theorem ui_hnP_hasDerivAt (r a : ℝ) :
    HasDerivAt (ui_hnP r) (r * Real.exp (-(r * a))) a := by
  have h : HasDerivAt (fun x => -(r * x)) (-(r * 1)) a :=
    ((hasDerivAt_id a).const_mul r).neg
  have h2 := (h.exp).const_sub 1
  convert h2 using 1
  · rfl
  · ring

/-- LS, p. 988 (assumption on `p`) for the hazard of p. 994: `p(a) ∈ [0, 1]` for `a ≥ 0`
when `r ≥ 0`. -/
theorem ui_hnP_mem {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    0 ≤ ui_hnP r a ∧ ui_hnP r a ≤ 1 := by
  have h1 : Real.exp (-(r * a)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h2 : 0 < Real.exp (-(r * a)) := Real.exp_pos _
  unfold ui_hnP
  constructor <;> linarith

/-- LS, p. 988 for the hazard of p. 994: `p` is strictly increasing when `r > 0`. -/
theorem ui_hnP_strictMono {r : ℝ} (hr : 0 < r) : StrictMono (ui_hnP r) := by
  intro x y hxy
  unfold ui_hnP
  have : Real.exp (-(r * y)) < Real.exp (-(r * x)) := by
    rw [Real.exp_lt_exp]
    nlinarith
  linarith

/-- LS, p. 988 for the hazard of p. 994: `p` is strictly concave when `r > 0`. -/
theorem ui_hnP_strictConcave {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ Set.univ (ui_hnP r) := by
  have hcont : Continuous (ui_hnP r) := by
    unfold ui_hnP
    fun_prop
  refine StrictAnti.strictConcaveOn_univ_of_deriv hcont ?_
  intro x y hxy
  rw [(ui_hnP_hasDerivAt r x).deriv, (ui_hnP_hasDerivAt r y).deriv]
  have : Real.exp (-(r * y)) < Real.exp (-(r * x)) := by
    rw [Real.exp_lt_exp]
    nlinarith
  exact mul_lt_mul_of_pos_left this hr

end LS.UnemploymentInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The autarky problem

LS, §23.2.1, p. 989. An unemployed worker without insurance consumes `u(0)`, searches with
effort `a ≥ 0`, and finds a permanent job next period with probability `p(a)`. The Bellman
equation (23.2.3) is `V^u = max_{a ≥ 0} {u(0) − a + β[p(a)V^e + (1 − p(a))V^u]}`.

* The right side is the operator `ui_autT`; it is a contraction of modulus `β` on `ℝ`
  (`ui_autT_contraction`), so (23.2.3) has a unique solution `V_aut` and the iterates converge
  to it at rate `βᵏ` (`eq_23_2_3`). The proof reuses the Banach theorem of Sargent and
  Stachurski's `JobSearch` (`SargentStachurski.JobSearch.IsContractionOn.banach`).
* `u(0)/(1 − β) ≤ V_aut ≤ V^e`, strictly below `V^e` when `u(0) < (1 − β)V^e`
  (`ui_Vaut_bounds`).
* (23.2.4): for concave differentiable `p` and `V^u ≤ V^e`, effort `a ≥ 0` is optimal iff
  `βp′(a)(V^e − V^u) ≤ 1` with equality if `a > 0` (`eq_23_2_4`); sufficiency and necessity
  are both proved.
* The iterative algorithm of p. 989 (solve (23.2.4) for `a_j` at `V_j`, then evaluate (23.2.3)):
  it is iteration of `ui_autT` and converges to `V_aut` (`ui_autarky_algorithm`).
-/

namespace LS.UnemploymentInsurance

open Filter Topology

/-- The unemployed worker's objective in (23.2.3) at effort `a` and continuation `x`:
`u(0) − a + β[p(a)V^e + (1 − p(a))x]`. -/
def ui_searchObj (u0 β Ve : ℝ) (p : ℝ → ℝ) (x a : ℝ) : ℝ :=
  u0 - a + β * (p a * Ve + (1 - p a) * x)

/-- The right side of the Bellman equation (23.2.3): `x ↦ sup_{a ≥ 0}` of the objective. -/
noncomputable def ui_autT (u0 β Ve : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨆ a : Set.Ici (0 : ℝ), ui_searchObj u0 β Ve p x a

/-- The objective of (23.2.3) is bounded above by `u(0) + β max{V^e, x}`. -/
theorem ui_searchObj_le {u0 β Ve x a : ℝ} {p : ℝ → ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hp0 : 0 ≤ p a) (hp1 : p a ≤ 1) : ui_searchObj u0 β Ve p x a ≤ u0 + β * max Ve x := by
  unfold ui_searchObj
  have h1 : p a * Ve ≤ p a * max Ve x := mul_le_mul_of_nonneg_left (le_max_left _ _) hp0
  have h2 : (1 - p a) * x ≤ (1 - p a) * max Ve x :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have h3 : β * (p a * Ve + (1 - p a) * x) ≤ β * max Ve x := by
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hβ
    linarith
  linarith

/-- The objective set of (23.2.3) is bounded above. -/
theorem ui_searchObj_bdd {u0 β Ve x : ℝ} {p : ℝ → ℝ} (hβ : 0 ≤ β)
    (hp : ∀ a, 0 ≤ a → 0 ≤ p a ∧ p a ≤ 1) :
    BddAbove (Set.range fun a : Set.Ici (0 : ℝ) => ui_searchObj u0 β Ve p x a) := by
  refine ⟨u0 + β * max Ve x, ?_⟩
  rintro _ ⟨⟨a, ha⟩, rfl⟩
  exact ui_searchObj_le hβ ha (hp a ha).1 (hp a ha).2

/-- A maximiser of the objective attains the supremum: `T(x)` is the value at an optimal `a`. -/
theorem ui_autT_eq_of_max {u0 β Ve x a : ℝ} {p : ℝ → ℝ} (hβ : 0 ≤ β)
    (hp : ∀ a, 0 ≤ a → 0 ≤ p a ∧ p a ≤ 1) (ha : 0 ≤ a)
    (hmax : ∀ b, 0 ≤ b → ui_searchObj u0 β Ve p x b ≤ ui_searchObj u0 β Ve p x a) :
    ui_autT u0 β Ve p x = ui_searchObj u0 β Ve p x a := by
  apply le_antisymm
  · exact ciSup_le fun b => hmax b b.2
  · exact le_ciSup (f := fun b : Set.Ici (0 : ℝ) => ui_searchObj u0 β Ve p x b)
      (ui_searchObj_bdd hβ hp) ⟨a, ha⟩

/-- One half of the contraction estimate: `T(x) ≤ T(y) + β|x − y|`. -/
theorem ui_autT_le {u0 β Ve : ℝ} {p : ℝ → ℝ} (hβ : 0 ≤ β)
    (hp : ∀ a, 0 ≤ a → 0 ≤ p a ∧ p a ≤ 1) (x y : ℝ) :
    ui_autT u0 β Ve p x ≤ ui_autT u0 β Ve p y + β * |x - y| := by
  have hne : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.2 le_rfl⟩⟩
  refine ciSup_le fun a => ?_
  have hy : ui_searchObj u0 β Ve p y a ≤ ui_autT u0 β Ve p y :=
    le_ciSup (f := fun b : Set.Ici (0 : ℝ) => ui_searchObj u0 β Ve p y b)
      (ui_searchObj_bdd hβ hp) a
  obtain ⟨h0, h1⟩ := hp a a.2
  have hxy : (1 - p a) * (x - y) ≤ |x - y| := by
    have := le_abs_self (x - y)
    have := abs_nonneg (x - y)
    nlinarith
  have hdiff : ui_searchObj u0 β Ve p x a =
      ui_searchObj u0 β Ve p y a + β * ((1 - p a) * (x - y)) := by
    unfold ui_searchObj
    ring
  rw [hdiff]
  have := mul_le_mul_of_nonneg_left hxy hβ
  linarith

/-- LS, (23.2.3), p. 989: the right side of the autarky Bellman equation is a contraction of
modulus `β` on `ℝ`. -/
theorem ui_autT_contraction {u0 β Ve : ℝ} {p : ℝ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : ∀ a, 0 ≤ a → 0 ≤ p a ∧ p a ≤ 1) :
    SargentStachurski.JobSearch.IsContractionOn (ui_autT u0 β Ve p) Set.univ β where
  mapsTo := fun _ _ => Set.mem_univ _
  nonneg := hβ0
  lt_one := hβ1
  norm_sub_le := by
    intro x _ y _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_le_iff]
    have h1 := ui_autT_le (u0 := u0) (Ve := Ve) hβ0 hp x y
    have h2 := ui_autT_le (u0 := u0) (Ve := Ve) hβ0 hp y x
    rw [abs_sub_comm] at h2
    constructor <;> linarith

/-- LS, (23.2.3), p. 989: the autarky Bellman equation has a unique solution `V_aut`, and the
iterates `Tᵏ(x)` converge to it from every `x` with `|Tᵏ(x) − V_aut| ≤ βᵏ |x − V_aut|`. -/
theorem eq_23_2_3 {u0 β Ve : ℝ} {p : ℝ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : ∀ a, 0 ≤ a → 0 ≤ p a ∧ p a ≤ 1) :
    ∃ V, V = ui_autT u0 β Ve p V ∧ (∀ V', V' = ui_autT u0 β Ve p V' → V' = V) ∧
      ∀ x (k : ℕ), |(ui_autT u0 β Ve p)^[k] x - V| ≤ β ^ k * |x - V| := by
  obtain ⟨V, -, hfix, huniq, hrate⟩ :=
    (ui_autT_contraction (u0 := u0) (Ve := Ve) hβ0 hβ1 hp).banach isClosed_univ
      Set.univ_nonempty
  refine ⟨V, hfix.eq.symm, fun V' hV' => huniq V' (Set.mem_univ _) hV'.symm, ?_⟩
  intro x k
  have := hrate x (Set.mem_univ _) k
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this

/-- LS, p. 989: bounds on the autarky value. A solution `V` of (23.2.3) satisfies
`u(0)/(1 − β) ≤ V ≤ V^e` when `u(0) ≤ (1 − β)V^e`, and `V < V^e` when `u(0) < (1 − β)V^e`. -/
theorem ui_Vaut_bounds {u0 β Ve V : ℝ} {p : ℝ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : ∀ a, 0 ≤ a → 0 ≤ p a ∧ p a ≤ 1) (hp0 : p 0 = 0) (hV : V = ui_autT u0 β Ve p V) :
    u0 / (1 - β) ≤ V ∧ (u0 ≤ (1 - β) * Ve → V ≤ Ve) ∧ (u0 < (1 - β) * Ve → V < Ve) := by
  have hpos : 0 < 1 - β := by linarith
  have hlow : u0 + β * V ≤ V := by
    have h := le_ciSup (f := fun b : Set.Ici (0 : ℝ) => ui_searchObj u0 β Ve p V b)
      (ui_searchObj_bdd hβ0 hp) ⟨0, Set.mem_Ici.2 le_rfl⟩
    change ui_searchObj u0 β Ve p V 0 ≤ ui_autT u0 β Ve p V at h
    rw [← hV] at h
    unfold ui_searchObj at h
    rw [hp0] at h
    linarith
  have hup : V ≤ u0 + β * max Ve V := by
    conv_lhs => rw [hV]
    exact ciSup_le fun a => ui_searchObj_le hβ0 a.2 (hp a a.2).1 (hp a a.2).2
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith
  · intro hu
    by_contra hlt
    rw [not_le] at hlt
    rw [max_eq_right hlt.le] at hup
    nlinarith
  · intro hu
    by_contra hlt
    rw [not_lt] at hlt
    rw [max_eq_right hlt] at hup
    nlinarith

/-- The objective of (23.2.3) as an affine function of `p(a)`. -/
theorem ui_searchObj_eq (u0 β Ve x a : ℝ) (p : ℝ → ℝ) :
    ui_searchObj u0 β Ve p x a = u0 + β * x - a + β * (Ve - x) * p a := by
  unfold ui_searchObj
  ring

/-- The derivative of the objective of (23.2.3) in effort: `−1 + βp′(a)(V^e − x)`. -/
theorem ui_searchObj_hasDerivAt {u0 β Ve x a d : ℝ} {p : ℝ → ℝ} (hd : HasDerivAt p d a) :
    HasDerivAt (fun b => ui_searchObj u0 β Ve p x b) (-1 + β * d * (Ve - x)) a := by
  have h : HasDerivAt (fun b => u0 + β * x - b + β * (Ve - x) * p b)
      (-1 + β * (Ve - x) * d) a :=
    ((hasDerivAt_id a).const_sub (u0 + β * x)).add (hd.const_mul (β * (Ve - x)))
  have hfun : (fun b => ui_searchObj u0 β Ve p x b) =
      fun b => u0 + β * x - b + β * (Ve - x) * p b := funext fun b => ui_searchObj_eq _ _ _ _ _ _
  rw [hfun]
  convert h using 1
  ring

/-- LS, (23.2.4), p. 989: the first-order condition of the autarky problem characterises the
optimal effort. If `p` is concave on `[0, ∞)` with derivative `p′` there and `x ≤ V^e`, then
`a ≥ 0` maximises the objective of (23.2.3) iff `βp′(a)(V^e − x) ≤ 1`, with equality if
`a > 0`. -/
theorem eq_23_2_4 {u0 β Ve x a : ℝ} {p dp : ℝ → ℝ} (hβ : 0 ≤ β) (hx : x ≤ Ve)
    (hpc : ConcaveOn ℝ (Set.Ici 0) p) (hdp : ∀ b, 0 ≤ b → HasDerivAt p (dp b) b) (ha : 0 ≤ a) :
    (∀ b, 0 ≤ b → ui_searchObj u0 β Ve p x b ≤ ui_searchObj u0 β Ve p x a) ↔
      (β * dp a * (Ve - x) ≤ 1 ∧ (0 < a → β * dp a * (Ve - x) = 1)) := by
  constructor
  · intro hmax
    have hd := ui_searchObj_hasDerivAt (u0 := u0) (β := β) (Ve := Ve) (x := x) (hdp a ha)
    have hle : β * dp a * (Ve - x) ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have hD : 0 < -1 + β * dp a * (Ve - x) := by linarith
      have ht := hasDerivAt_iff_tendsto_slope.1 hd
      have hsub : 𝓝[Set.Ioi a] a ≤ 𝓝[≠] a :=
        nhdsWithin_mono _ fun y hy => ne_of_gt (Set.mem_Ioi.1 hy)
      have hev : ∀ᶠ y in 𝓝[Set.Ioi a] a,
          0 < slope (fun b => ui_searchObj u0 β Ve p x b) a y :=
        (ht.mono_left hsub).eventually (lt_mem_nhds hD)
      obtain ⟨y, hy, hya⟩ := (hev.and self_mem_nhdsWithin).exists
      have hya' : a < y := hya
      rw [slope_def_field, lt_div_iff₀ (by linarith)] at hy
      have := hmax y (by linarith)
      linarith
    refine ⟨hle, fun hpos => ?_⟩
    have hloc : IsLocalMax (fun b => ui_searchObj u0 β Ve p x b) a := by
      filter_upwards [Ici_mem_nhds hpos] with b hb
      exact hmax b hb
    have h0 := hloc.hasDerivAt_eq_zero hd
    linarith
  · rintro ⟨hle, heq⟩ b hb
    have htan := ui_concave_tangent hpc (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) (hdp a ha)
    rw [ui_searchObj_eq, ui_searchObj_eq]
    have hk : 0 ≤ β * (Ve - x) := mul_nonneg hβ (by linarith)
    have h1 := mul_le_mul_of_nonneg_left htan hk
    have key : β * (Ve - x) * p b - b ≤ β * (Ve - x) * p a - a +
        (b - a) * (β * dp a * (Ve - x) - 1) := by nlinarith
    rcases ha.lt_or_eq with hpos | hzero
    · rw [heq hpos] at key
      linarith
    · subst hzero
      have : b * (β * dp 0 * (Ve - x) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hb (by linarith)
      linarith

/-- LS, p. 989, the iterative algorithm: given `V_j`, solve (23.2.4) for `a_j`, then set
`V_{j+1}` to the right side of (23.2.3) at `(a_j, V_j)`. Started from `V_0 ≤ V^e` (with
`u(0) ≤ (1 − β)V^e`), every step is an application of the Bellman operator, so `V_j → V_aut`
for the unique solution `V_aut` of (23.2.3). -/
theorem ui_autarky_algorithm {u0 β Ve Vaut : ℝ} {p dp : ℝ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : ∀ a, 0 ≤ a → 0 ≤ p a ∧ p a ≤ 1) (hpc : ConcaveOn ℝ (Set.Ici 0) p)
    (hdp : ∀ b, 0 ≤ b → HasDerivAt p (dp b) b) (hu0 : u0 ≤ (1 - β) * Ve)
    (hVaut : Vaut = ui_autT u0 β Ve p Vaut) (V a : ℕ → ℝ) (hV0 : V 0 ≤ Ve)
    (ha : ∀ j, 0 ≤ a j) (hfoc : ∀ j, β * dp (a j) * (Ve - V j) ≤ 1 ∧
      (0 < a j → β * dp (a j) * (Ve - V j) = 1))
    (hstep : ∀ j, V (j + 1) = ui_searchObj u0 β Ve p (V j) (a j)) :
    Tendsto V atTop (𝓝 Vaut) := by
  have hT : ∀ j, V j ≤ Ve ∧ V (j + 1) = ui_autT u0 β Ve p (V j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hV0, ?_⟩
      rw [hstep 0, ui_autT_eq_of_max hβ0 hp (ha 0)
        ((eq_23_2_4 hβ0 hV0 hpc hdp (ha 0)).2 (hfoc 0))]
    | succ n ih =>
      have hle : V (n + 1) ≤ Ve := by
        rw [ih.2]
        refine ciSup_le fun b => ?_
        have h := ui_searchObj_le (u0 := u0) (Ve := Ve) (x := V n) hβ0 b.2 (hp b b.2).1
          (hp b b.2).2
        rw [max_eq_left ih.1] at h
        nlinarith
      refine ⟨hle, ?_⟩
      rw [hstep (n + 1), ui_autT_eq_of_max hβ0 hp (ha (n + 1))
        ((eq_23_2_4 hβ0 hle hpc hdp (ha (n + 1))).2 (hfoc (n + 1)))]
  have hiter : ∀ j, V j = (ui_autT u0 β Ve p)^[j] (V 0) := by
    intro j
    induction j with
    | zero => rfl
    | succ n ih =>
      rw [(hT n).2, ih, Function.iterate_succ_apply']
  have hconv := (ui_autT_contraction (u0 := u0) (Ve := Ve) hβ0 hβ1 hp).tendsto_iterate_fixedPt
    (Set.mem_univ (V 0)) (Set.mem_univ Vaut) (show Function.IsFixedPt _ Vaut from hVaut.symm)
  exact hconv.congr fun j => (hiter j).symm

end LS.UnemploymentInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Unemployment insurance with full information, and the incentive problem

LS, §23.2.2–§23.2.3, pp. 990–991. The agency observes and controls consumption `c` and search
effort `a`. The cost function solves (23.2.5) `C(V) = min {c + β[1 − p(a)]C(V^u)}` subject to
promise keeping (23.2.6) `V ≤ u(c) − a + β{p(a)V^e + [1 − p(a)]V^u}`.

* The Lagrangian `ui_fiLagr` and its three partial derivatives; setting them to zero gives
  (23.2.7a) `θ = 1/u′(c)`, (23.2.7b) `C(V^u) = θ[1/(βp′(a)) − (V^e − V^u)]` and (23.2.7c)
  `C′(V^u) = θ` (`eq_23_2_7a`, `eq_23_2_7b`, `eq_23_2_7c`), and an interior minimiser of the
  Lagrangian satisfies all three (`eq_23_2_7`).
* The envelope condition `C′(V) = θ` (`ui_fi_envelope`), from a general minimisation form of the
  envelope theorem (`ui_envelope_min`) that reuses Miao's `ha_envelope`.
* Strict convexity of `C` then gives `V^u = V` (`ui_fi_Vu_eq_V`), and along a spell the promised
  value, consumption and effort are all constant (`ui_fi_constant_spell`).
* Smoothing across states: with `V^u = V` and `c = w`, promise keeping gives
  `V = V^e − a/(1 − β + βp(a))`, so `V = V^e` iff `a = 0` (`ui_fi_smoothing`).
* §23.2.3: if the scheme is costly, `C(V^u) > 0`, then `[βp′(a)]⁻¹ > V^e − V^u`; a worker left
  to choose effort given `(c, V^u)` strictly prefers every effort below the prescribed one to
  any effort above it, and some lower effort to the prescribed one (`ui_incentive_problem`).

Departure: the book assumes `C` strictly convex and differentiable (p. 990). Here these are
explicit hypotheses; see `docs/corrections.md`.
-/

namespace LS.UnemploymentInsurance

open Filter Topology

/-- The Lagrangian of (23.2.5)–(23.2.6) with multiplier `θ` on promise keeping:
`c + β(1 − p(a))C(V^u) − θ[u(c) − a + β(p(a)V^e + (1 − p(a))V^u) − V]`. -/
def ui_fiLagr (β Ve V θ : ℝ) (u p C : ℝ → ℝ) (c a Vu : ℝ) : ℝ :=
  c + β * (1 - p a) * C Vu - θ * (u c - a + β * (p a * Ve + (1 - p a) * Vu) - V)

/-- LS, (23.2.7a), p. 990: the derivative of the Lagrangian in `c` is `1 − θu′(c)`; it vanishes
iff `θ = 1/u′(c)`. -/
theorem eq_23_2_7a {β Ve V θ c a Vu du : ℝ} {u p C : ℝ → ℝ} (hu : HasDerivAt u du c)
    (hdu : du ≠ 0) :
    HasDerivAt (fun x => ui_fiLagr β Ve V θ u p C x a Vu) (1 - θ * du) c ∧
      (1 - θ * du = 0 ↔ θ = 1 / du) := by
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id c).add_const (β * (1 - p a) * C Vu)).sub
      ((hu.sub_const (a - β * (p a * Ve + (1 - p a) * Vu) + V)).const_mul θ)
    have e : (fun x => ui_fiLagr β Ve V θ u p C x a Vu) = fun x =>
        id x + β * (1 - p a) * C Vu - θ * (u x - (a - β * (p a * Ve + (1 - p a) * Vu) + V)) := by
      funext x
      simp only [ui_fiLagr, id]
      ring
    rw [e]
    convert h using 1
  · constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring

/-- LS, (23.2.7b), p. 990: the derivative of the Lagrangian in `a` is
`−βp′(a)C(V^u) + θ[1 − βp′(a)(V^e − V^u)]`; it vanishes iff
`C(V^u) = θ[1/(βp′(a)) − (V^e − V^u)]` (when `βp′(a) ≠ 0`). -/
theorem eq_23_2_7b {β Ve V θ c a Vu dp : ℝ} {u p C : ℝ → ℝ} (hp : HasDerivAt p dp a)
    (hβp : β * dp ≠ 0) :
    HasDerivAt (fun x => ui_fiLagr β Ve V θ u p C c x Vu)
        (-(β * dp * C Vu) + θ * (1 - β * dp * (Ve - Vu))) a ∧
      (-(β * dp * C Vu) + θ * (1 - β * dp * (Ve - Vu)) = 0 ↔
        C Vu = θ * (1 / (β * dp) - (Ve - Vu))) := by
  refine ⟨?_, ?_⟩
  · have h1 := (hp.const_mul (β * (Ve - Vu))).sub (hasDerivAt_id a)
    have h2 := ((hp.const_mul (β * C Vu)).const_sub (c + β * C Vu)).sub
      ((h1.add_const (u c + β * Vu - V)).const_mul θ)
    have e : (fun x => ui_fiLagr β Ve V θ u p C c x Vu) = fun x =>
        c + β * C Vu - β * C Vu * p x -
          θ * (β * (Ve - Vu) * p x - id x + (u c + β * Vu - V)) := by
      funext x
      simp only [ui_fiLagr, id]
      ring
    rw [e]
    convert h2 using 1
    ring
  · have e : θ * (1 / (β * dp) - (Ve - Vu)) = θ * (1 - β * dp * (Ve - Vu)) / (β * dp) := by
      obtain ⟨hb, hd⟩ := mul_ne_zero_iff.1 hβp
      rw [eq_div_iff hβp]
      field_simp
    rw [e, eq_div_iff hβp]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h

/-- LS, (23.2.7c), p. 990: the derivative of the Lagrangian in `V^u` is
`β(1 − p(a))(C′(V^u) − θ)`; it vanishes iff `C′(V^u) = θ` (when `β(1 − p(a)) ≠ 0`). -/
theorem eq_23_2_7c {β Ve V θ c a Vu dC : ℝ} {u p C : ℝ → ℝ} (hC : HasDerivAt C dC Vu)
    (hβp : β * (1 - p a) ≠ 0) :
    HasDerivAt (fun x => ui_fiLagr β Ve V θ u p C c a x) (β * (1 - p a) * (dC - θ)) Vu ∧
      (β * (1 - p a) * (dC - θ) = 0 ↔ dC = θ) := by
  refine ⟨?_, ?_⟩
  · have h := ((hC.const_mul (β * (1 - p a))).const_add c).sub
      (((hasDerivAt_id Vu).const_mul (β * (1 - p a))).add_const
        (u c - a + β * p a * Ve - V) |>.const_mul θ)
    have e : (fun x => ui_fiLagr β Ve V θ u p C c a x) = fun x =>
        c + β * (1 - p a) * C x -
          θ * (β * (1 - p a) * id x + (u c - a + β * p a * Ve - V)) := by
      funext x
      simp only [ui_fiLagr, id]
      ring
    rw [e]
    convert h using 1
    ring
  · constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hβp
      · linarith
    · intro h
      rw [h, sub_self, mul_zero]

/-- LS, (23.2.7a)–(23.2.7c), p. 990: at an interior solution, a minimiser of the Lagrangian in
each of `c`, `a`, `V^u` satisfies the three first-order conditions. -/
theorem eq_23_2_7 {β Ve V θ c a Vu du dp dC : ℝ} {u p C : ℝ → ℝ} (hu : HasDerivAt u du c)
    (hp : HasDerivAt p dp a) (hC : HasDerivAt C dC Vu) (hdu : du ≠ 0) (hβp : β * dp ≠ 0)
    (hβ1p : β * (1 - p a) ≠ 0)
    (hminc : IsLocalMin (fun x => ui_fiLagr β Ve V θ u p C x a Vu) c)
    (hmina : IsLocalMin (fun x => ui_fiLagr β Ve V θ u p C c x Vu) a)
    (hminV : IsLocalMin (fun x => ui_fiLagr β Ve V θ u p C c a x) Vu) :
    θ = 1 / du ∧ C Vu = θ * (1 / (β * dp) - (Ve - Vu)) ∧ dC = θ := by
  obtain ⟨h1, e1⟩ := eq_23_2_7a (β := β) (Ve := Ve) (V := V) (θ := θ) (a := a) (Vu := Vu)
    (p := p) (C := C) hu hdu
  obtain ⟨h2, e2⟩ := eq_23_2_7b (Ve := Ve) (V := V) (θ := θ) (c := c) (Vu := Vu) (u := u)
    (C := C) hp hβp
  obtain ⟨h3, e3⟩ := eq_23_2_7c (Ve := Ve) (V := V) (θ := θ) (c := c) (u := u) hC hβ1p
  exact ⟨e1.1 (hminc.hasDerivAt_eq_zero h1), e2.1 (hmina.hasDerivAt_eq_zero h2),
    e3.1 (hminV.hasDerivAt_eq_zero h3)⟩

/-- The envelope theorem for a cost-minimisation problem, from Miao's `ha_envelope` applied to
`−cost` and `−C`. Contracts `x ∈ X` have cost `cost x`, an equality constraint `G x = 0` with
multiplier `η` and promised utility `K x ≥ v` with multiplier `θ ≥ 0`. If every `C(v′)` is
attained by a feasible contract, the contract `xs` attaining `C(V)` minimises the Lagrangian
`cost − θ(K − V) − ηG`, and complementary slackness holds, then `C′(V) = θ`. -/
theorem ui_envelope_min {X : Type*} (cost G K : X → ℝ) (C : ℝ → ℝ) (xs : X) {V dC η θ : ℝ}
    (hC : HasDerivAt C dC V) (hθ : 0 ≤ θ)
    (hfeas : ∀ v', ∃ x, G x = 0 ∧ v' ≤ K x ∧ cost x ≤ C v')
    (hsaddle : ∀ x, cost xs - θ * (K xs - V) - η * G xs ≤ cost x - θ * (K x - V) - η * G x)
    (hval : cost xs = C V) (hG : G xs = 0) (hcs : θ * (K xs - V) = 0) : dC = θ := by
  have h := Miao.RecursiveContracts.ha_envelope (fun x => -cost x) G K (fun v => -C v) xs
    (μ := η) hC.neg hθ (fun v' => by
      obtain ⟨x, h1, h2, h3⟩ := hfeas v'
      exact ⟨x, h1, h2, by linarith⟩)
    (fun x => by have := hsaddle x; linarith) (by rw [hval]) hG hcs
  linarith

/-- LS, p. 990: the envelope condition `C′(V) = θ` for the full-information problem
(23.2.5)–(23.2.6): if `C` solves the Bellman equation with attainment, the solution
`(c, a, V^u)` minimises the Lagrangian with `θ ≥ 0`, and promise keeping binds or `θ = 0`. -/
theorem ui_fi_envelope {β Ve V θ dC : ℝ} {u p C : ℝ → ℝ} {xs : ℝ × ℝ × ℝ}
    (hC : HasDerivAt C dC V) (hθ : 0 ≤ θ)
    (hfeas : ∀ v', ∃ x : ℝ × ℝ × ℝ,
      v' ≤ u x.1 - x.2.1 + β * (p x.2.1 * Ve + (1 - p x.2.1) * x.2.2) ∧
        x.1 + β * (1 - p x.2.1) * C x.2.2 ≤ C v')
    (hsaddle : ∀ x : ℝ × ℝ × ℝ, ui_fiLagr β Ve V θ u p C xs.1 xs.2.1 xs.2.2 ≤
      ui_fiLagr β Ve V θ u p C x.1 x.2.1 x.2.2)
    (hval : xs.1 + β * (1 - p xs.2.1) * C xs.2.2 = C V)
    (hcs : θ * (u xs.1 - xs.2.1 + β * (p xs.2.1 * Ve + (1 - p xs.2.1) * xs.2.2) - V) = 0) :
    dC = θ := by
  refine ui_envelope_min (η := 0) (fun x : ℝ × ℝ × ℝ => x.1 + β * (1 - p x.2.1) * C x.2.2)
    (fun _ => 0) (fun x => u x.1 - x.2.1 + β * (p x.2.1 * Ve + (1 - p x.2.1) * x.2.2)) C xs
    hC hθ (fun v' => ?_) (fun x => ?_) hval rfl hcs
  · obtain ⟨x, h1, h2⟩ := hfeas v'
    exact ⟨x, rfl, h1, h2⟩
  · have := hsaddle x
    simp only [ui_fiLagr] at this
    linarith

/-- LS, p. 990: the envelope condition `C′(V) = θ` and (23.2.7c) `C′(V^u) = θ` imply, by strict
convexity of `C`, that `V^u = V`. -/
theorem ui_fi_Vu_eq_V {S : Set ℝ} {C dC : ℝ → ℝ} {V Vu θ : ℝ} (hC : StrictConvexOn ℝ S C)
    (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) (hV : V ∈ S) (hVu : Vu ∈ S) (henv : dC V = θ)
    (hfoc : dC Vu = θ) : Vu = V :=
  ui_eq_of_deriv_eq hC hd hVu hV (by rw [henv, hfoc])

/-- LS, pp. 990–991: under full information the continuation value stays constant over the whole
spell of unemployment, and consumption and search effort are "fully smoothed": along a path
satisfying the envelope condition and (23.2.7a)–(23.2.7c) in every period, `V_t = V_0`,
`c_t = c_0` and `a_t = a_0` for all `t`. -/
theorem ui_fi_constant_spell {S U : Set ℝ} {C dC u du p dp : ℝ → ℝ} {β Ve : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ x ∈ S, HasDerivAt C (dC x) x)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hdupos : ∀ x ∈ U, 0 < du x) (hp : StrictConcaveOn ℝ (Set.Ici 0) p)
    (hdp : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt p (dp x) x) (hβ : β ≠ 0)
    (V c a θ : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U) (ha : ∀ t, 0 ≤ a t)
    (h7a : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (h7b : ∀ t, C (V (t + 1)) = θ t * (1 / (β * dp (a t)) - (Ve - V (t + 1))))
    (h7c : ∀ t, dC (V (t + 1)) = θ t) :
    ∀ t, V t = V 0 ∧ c t = c 0 ∧ a t = a 0 := by
  have hVc : ∀ t, V t = V 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      exact ui_fi_Vu_eq_V hC hdC (hV n) (hV (n + 1)) (henv n) (h7c n)
  have hθ : ∀ t, θ t = θ 0 := fun t => by rw [← henv t, ← henv 0, hVc t]
  intro t
  refine ⟨hVc t, ?_, ?_⟩
  · exact ui_eq_of_inv_deriv_eq hu hdu (hc t) (hc 0) (by rw [← h7a, ← h7a, hθ t])
  · have hθ0 : θ 0 ≠ 0 := by
      rw [h7a 0]
      exact (one_div_pos.2 (hdupos _ (hc 0))).ne'
    have h1 := h7b t
    have h2 := h7b 0
    rw [hVc (t + 1), hθ t] at h1
    rw [hVc 1] at h2
    have h3 : 1 / (β * dp (a t)) = 1 / (β * dp (a 0)) := by
      have := h1.symm.trans h2
      have := mul_left_cancel₀ hθ0 this
      linarith
    have h4 : β * dp (a t) = β * dp (a 0) := by
      have := congrArg (fun z => 1 / z) h3
      simpa using this
    exact ui_eq_of_deriv_eq_concave hp hdp (ha t) (ha 0) (mul_left_cancel₀ hβ h4)

/-- LS, p. 991: "the worker's consumption is not smoothed across states of employment and
unemployment unless `V = V^e`", in its exact form. With `V^u = V` (full information), promise
keeping (23.2.6) at equality, and full smoothing `c = w` with `V^e = u(w)/(1 − β)`, the promised
value is `V = V^e − a/(1 − β + βp(a))`; hence `V = V^e` iff the agency also asks for no search,
`a = 0`. -/
theorem ui_fi_smoothing {β V a w : ℝ} {u p : ℝ → ℝ} (hβ1 : β < 1) (hp : 0 ≤ p a)
    (hβ0 : 0 ≤ β)
    (hPK : V = u w - a + β * (p a * ui_Ve u w β + (1 - p a) * V)) :
    V = ui_Ve u w β - a / (1 - β + β * p a) ∧ (V = ui_Ve u w β ↔ a = 0) := by
  have hpos : 0 < 1 - β := by linarith
  have hD : 0 < 1 - β + β * p a := by nlinarith
  have hVe : u w = (1 - β) * ui_Ve u w β := by
    unfold ui_Ve
    field_simp
  have key : (1 - β + β * p a) * V = (1 - β + β * p a) * ui_Ve u w β - a := by
    rw [hVe] at hPK
    linarith
  have h1 : V = ui_Ve u w β - a / (1 - β + β * p a) := by
    field_simp
    linarith
  refine ⟨h1, ?_⟩
  constructor
  · intro h
    rw [h] at h1
    have : a / (1 - β + β * p a) = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hD.ne'
  · intro h
    rw [h1, h, zero_div, sub_zero]

/-- LS, §23.2.3, p. 991, the incentive problem. Under (23.2.7a)–(23.2.7b) with `u′(c) > 0` and a
costly scheme `C(V^u) > 0`, the prescribed effort satisfies `[βp′(a)]⁻¹ > V^e − V^u`. A worker
who is guaranteed `(c, V^u)` and chooses effort himself, with concave `p` and `V^u ≤ V^e`, then
(i) does strictly worse with any effort above `a`, and (ii) if `a > 0`, does strictly better with
some effort in `[0, a)`: he would lower `a`. -/
theorem ui_incentive_problem {β Ve Vu θ a du dp u0 : ℝ} {C p dpf : ℝ → ℝ} (hβ : 0 < β)
    (hdu : 0 < du) (hdp : 0 < dp) (hVu : Vu ≤ Ve) (ha : 0 ≤ a) (h7a : θ = 1 / du)
    (h7b : C Vu = θ * (1 / (β * dp) - (Ve - Vu))) (hcost : 0 < C Vu)
    (hpc : ConcaveOn ℝ (Set.Ici 0) p) (hdpf : ∀ b, 0 ≤ b → HasDerivAt p (dpf b) b)
    (hdpa : dpf a = dp) :
    Ve - Vu < 1 / (β * dp) ∧
      (∀ b, a < b → ui_searchObj u0 β Ve p Vu b < ui_searchObj u0 β Ve p Vu a) ∧
      (0 < a → ∃ b, 0 ≤ b ∧ b < a ∧ ui_searchObj u0 β Ve p Vu a < ui_searchObj u0 β Ve p Vu b) := by
  have hθ : 0 < θ := by rw [h7a]; exact one_div_pos.2 hdu
  have hlt : Ve - Vu < 1 / (β * dp) := by
    have : 0 < 1 / (β * dp) - (Ve - Vu) := by
      have := hcost
      rw [h7b] at this
      exact pos_of_mul_pos_right this hθ.le
    linarith
  have hneg : β * dp * (Ve - Vu) < 1 := by
    have hbd : 0 < β * dp := mul_pos hβ hdp
    have := mul_lt_mul_of_pos_left hlt hbd
    rwa [mul_one_div_cancel hbd.ne'] at this
  refine ⟨hlt, ?_, ?_⟩
  · intro b hab
    have htan := ui_concave_tangent hpc (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (by linarith))
      (hdpf a ha)
    rw [ui_searchObj_eq, ui_searchObj_eq]
    rw [hdpa] at htan
    have hk : 0 ≤ β * (Ve - Vu) := mul_nonneg hβ.le (by linarith)
    have h1 := mul_le_mul_of_nonneg_left htan hk
    nlinarith
  · intro hpos
    have hd := ui_searchObj_hasDerivAt (u0 := u0) (β := β) (Ve := Ve) (x := Vu) (hdpf a ha)
    rw [hdpa] at hd
    have hD : -1 + β * dp * (Ve - Vu) < 0 := by linarith
    have ht := hasDerivAt_iff_tendsto_slope.1 hd
    have hsub : 𝓝[<] a ≤ 𝓝[≠] a :=
      nhdsWithin_mono _ fun y hy => ne_of_lt (Set.mem_Iio.1 hy)
    have hev : ∀ᶠ y in 𝓝[<] a, slope (fun b => ui_searchObj u0 β Ve p Vu b) a y < 0 :=
      (ht.mono_left hsub).eventually (gt_mem_nhds hD)
    obtain ⟨y, hy, hya⟩ := (hev.and (Ioo_mem_nhdsLT hpos)).exists
    refine ⟨y, hya.1.le, hya.2, ?_⟩
    rw [slope_def_field, div_neg_iff] at hy
    rcases hy with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith [hya.2]
    · linarith

end LS.UnemploymentInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Unemployment insurance with asymmetric information

LS, §23.2.4, pp. 992–993 (Shavell–Weiss, Hopenhayn–Nicolini). The agency controls `c` but not
`a`; the worker chooses `a` by (23.2.4), which under the first-order approach becomes the
equality constraint `βp′(a)(V^e − V^u) = 1` with multiplier `η`.

* The Lagrangian `ui_heLagr` and its partial derivatives give (23.2.8a) `θ = 1/u′(c)`, (23.2.8b)
  `C(V^u) = θ[1/(βp′(a)) − (V^e − V^u)] − η(p″(a)/p′(a))(V^e − V^u)` and (23.2.8c)
  `C′(V^u) = θ − ηp′(a)/(1 − p(a))` (`eq_23_2_8a`, `eq_23_2_8b`, `eq_23_2_8c`, `eq_23_2_8`);
  with the incentive constraint the first term of (23.2.8b) vanishes (`eq_23_2_8b_ic`).
* The envelope condition `C′(V) = θ` (`ui_he_envelope`).
* `C(V^u) > 0` and `p″ < 0` give `η > 0` (`ui_he_eta_pos`); then `C′(V^u) < C′(V)` and, by
  convexity of `C`, `V^u < V` (`ui_he_Vu_lt_V`).
* Duration dependence: along a spell the promised value and consumption fall and search effort
  rises, strictly, in every period (`ui_he_duration`).
* The benchmark `p′(a) = 0`: then `V^u = V` (`ui_he_flat_benchmark`).
* Non-vacuity: a closed-form path satisfying every hypothesis of `ui_he_duration`, with
  `u = log`, `p(a) = 1 − e^{−a}`, `β = 1/2`, `C(V) = −1/V` and `V_t = −4·(√2)ᵗ`
  (`ui_he_instance`).

Departure: as in the book (following Hopenhayn and Nicolini), strict convexity and
differentiability of `C` and the first-order approach are assumptions; here they are explicit
hypotheses, and `ui_he_instance` shows they are jointly satisfiable.
-/

namespace LS.UnemploymentInsurance

/-- The Lagrangian of the asymmetric-information problem: the full-information Lagrangian minus
`η[βp′(a)(V^e − V^u) − 1]`, the first-order incentive constraint (23.2.4). -/
def ui_heLagr (β Ve V θ η : ℝ) (u p dp C : ℝ → ℝ) (c a Vu : ℝ) : ℝ :=
  ui_fiLagr β Ve V θ u p C c a Vu - η * (β * dp a * (Ve - Vu) - 1)

/-- LS, (23.2.8a), p. 992: the derivative in `c` is `1 − θu′(c)`; it vanishes iff
`θ = 1/u′(c)`. -/
theorem eq_23_2_8a {β Ve V θ η c a Vu du : ℝ} {u p dp C : ℝ → ℝ} (hu : HasDerivAt u du c)
    (hdu : du ≠ 0) :
    HasDerivAt (fun x => ui_heLagr β Ve V θ η u p dp C x a Vu) (1 - θ * du) c ∧
      (1 - θ * du = 0 ↔ θ = 1 / du) := by
  obtain ⟨h, e⟩ := eq_23_2_7a (β := β) (Ve := Ve) (V := V) (θ := θ) (a := a) (Vu := Vu)
    (p := p) (C := C) hu hdu
  exact ⟨by simpa [ui_heLagr] using h.sub_const (η * (β * dp a * (Ve - Vu) - 1)), e⟩

/-- LS, (23.2.8b), p. 992, first equality: the derivative in `a` is
`−βp′C(V^u) + θ[1 − βp′(V^e − V^u)] − ηβp″(V^e − V^u)`; it vanishes iff
`C(V^u) = θ[1/(βp′) − (V^e − V^u)] − η(p″/p′)(V^e − V^u)`. -/
theorem eq_23_2_8b {β Ve V θ η c a Vu dpa ddpa : ℝ} {u p dp C : ℝ → ℝ}
    (hp : HasDerivAt p dpa a) (hdp : HasDerivAt dp ddpa a) (hβp : β * dpa ≠ 0) :
    HasDerivAt (fun x => ui_heLagr β Ve V θ η u p dp C c x Vu)
        (-(β * dpa * C Vu) + θ * (1 - β * dpa * (Ve - Vu)) - η * (β * ddpa * (Ve - Vu))) a ∧
      (-(β * dpa * C Vu) + θ * (1 - β * dpa * (Ve - Vu)) - η * (β * ddpa * (Ve - Vu)) = 0 ↔
        C Vu = θ * (1 / (β * dpa) - (Ve - Vu)) - η * (ddpa / dpa) * (Ve - Vu)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, -⟩ := eq_23_2_7b (Ve := Ve) (V := V) (θ := θ) (c := c) (Vu := Vu) (u := u)
      (C := C) hp hβp
    have h2 := h.sub (((hdp.const_mul (β * (Ve - Vu))).sub_const 1).const_mul η)
    have e : (fun x => ui_heLagr β Ve V θ η u p dp C c x Vu) = fun x =>
        ui_fiLagr β Ve V θ u p C c x Vu - η * (β * (Ve - Vu) * dp x - 1) := by
      funext x
      simp only [ui_heLagr]
      ring
    rw [e]
    convert h2 using 1
    ring
  · obtain ⟨hb, hd⟩ := mul_ne_zero_iff.1 hβp
    have e : θ * (1 / (β * dpa) - (Ve - Vu)) - η * (ddpa / dpa) * (Ve - Vu) =
        (θ * (1 - β * dpa * (Ve - Vu)) - η * (β * ddpa * (Ve - Vu))) / (β * dpa) := by
      rw [eq_div_iff hβp]
      field_simp
    rw [e, eq_div_iff hβp]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h

/-- LS, (23.2.8b), p. 993, second equality: with the incentive constraint at equality,
`βp′(a)(V^e − V^u) = 1`, the first-order condition reads `C(V^u) = −η(p″/p′)(V^e − V^u)`. -/
theorem eq_23_2_8b_ic {β Ve Vu θ η dpa ddpa CVu : ℝ}
    (h8b : CVu = θ * (1 / (β * dpa) - (Ve - Vu)) - η * (ddpa / dpa) * (Ve - Vu))
    (hIC : β * dpa * (Ve - Vu) = 1) : CVu = -η * (ddpa / dpa) * (Ve - Vu) := by
  have hβp : β * dpa ≠ 0 := by
    intro h
    rw [h, zero_mul] at hIC
    exact zero_ne_one hIC
  have : 1 / (β * dpa) = Ve - Vu := by
    rw [div_eq_iff hβp]
    linarith
  rw [h8b, this]
  ring

/-- LS, (23.2.8c), p. 993: the derivative in `V^u` is `β(1 − p(a))(C′(V^u) − θ) + ηβp′(a)`; it
vanishes iff `C′(V^u) = θ − ηp′(a)/(1 − p(a))` (when `β(1 − p(a)) ≠ 0`). -/
theorem eq_23_2_8c {β Ve V θ η c a Vu dC : ℝ} {u p dp C : ℝ → ℝ} (hC : HasDerivAt C dC Vu)
    (hβp : β * (1 - p a) ≠ 0) :
    HasDerivAt (fun x => ui_heLagr β Ve V θ η u p dp C c a x)
        (β * (1 - p a) * (dC - θ) + η * (β * dp a)) Vu ∧
      (β * (1 - p a) * (dC - θ) + η * (β * dp a) = 0 ↔
        dC = θ - η * dp a / (1 - p a)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, -⟩ := eq_23_2_7c (Ve := Ve) (V := V) (θ := θ) (c := c) (u := u) hC hβp
    have h2 := h.sub ((((hasDerivAt_id Vu).const_mul (-(β * dp a))).add_const
      (β * dp a * Ve - 1)).const_mul η)
    have e : (fun x => ui_heLagr β Ve V θ η u p dp C c a x) = fun x =>
        ui_fiLagr β Ve V θ u p C c a x - η * (-(β * dp a) * id x + (β * dp a * Ve - 1)) := by
      funext x
      simp only [ui_heLagr, id]
      ring
    rw [e]
    convert h2 using 1
    ring
  · obtain ⟨hb, hd⟩ := mul_ne_zero_iff.1 hβp
    have e : θ - η * dp a / (1 - p a) =
        (β * (1 - p a) * θ - η * (β * dp a)) / (β * (1 - p a)) := by
      rw [eq_div_iff hβp]
      field_simp
    rw [e, eq_div_iff hβp]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

/-- LS, (23.2.8a)–(23.2.8c), pp. 992–993: an interior minimiser of the Lagrangian in each of
`c`, `a`, `V^u` satisfies the three first-order conditions. -/
theorem eq_23_2_8 {β Ve V θ η c a Vu du dpa ddpa dC : ℝ} {u p dp C : ℝ → ℝ}
    (hu : HasDerivAt u du c) (hp : HasDerivAt p dpa a) (hdp : HasDerivAt dp ddpa a)
    (hC : HasDerivAt C dC Vu) (hdu : du ≠ 0) (hβp : β * dpa ≠ 0)
    (hβ1p : β * (1 - p a) ≠ 0)
    (hminc : IsLocalMin (fun x => ui_heLagr β Ve V θ η u p dp C x a Vu) c)
    (hmina : IsLocalMin (fun x => ui_heLagr β Ve V θ η u p dp C c x Vu) a)
    (hminV : IsLocalMin (fun x => ui_heLagr β Ve V θ η u p dp C c a x) Vu) :
    θ = 1 / du ∧ C Vu = θ * (1 / (β * dpa) - (Ve - Vu)) - η * (ddpa / dpa) * (Ve - Vu) ∧
      dC = θ - η * dp a / (1 - p a) := by
  obtain ⟨h1, e1⟩ := eq_23_2_8a (β := β) (Ve := Ve) (V := V) (θ := θ) (η := η) (a := a)
    (Vu := Vu) (p := p) (dp := dp) (C := C) hu hdu
  obtain ⟨h2, e2⟩ := eq_23_2_8b (Ve := Ve) (V := V) (θ := θ) (η := η) (c := c) (Vu := Vu)
    (u := u) (C := C) hp hdp hβp
  obtain ⟨h3, e3⟩ := eq_23_2_8c (Ve := Ve) (V := V) (θ := θ) (η := η) (c := c) (u := u)
    (dp := dp) hC hβ1p
  exact ⟨e1.1 (hminc.hasDerivAt_eq_zero h1), e2.1 (hmina.hasDerivAt_eq_zero h2),
    e3.1 (hminV.hasDerivAt_eq_zero h3)⟩

/-- LS, p. 993: the envelope condition `C′(V) = θ` for the asymmetric-information problem, with
promise keeping at equality and the first-order incentive constraint as an equality constraint
with multiplier `η`. -/
theorem ui_he_envelope {β Ve V θ η dC : ℝ} {u p dp C : ℝ → ℝ} {xs : ℝ × ℝ × ℝ}
    (hC : HasDerivAt C dC V) (hθ : 0 ≤ θ)
    (hfeas : ∀ v', ∃ x : ℝ × ℝ × ℝ, β * dp x.2.1 * (Ve - x.2.2) - 1 = 0 ∧
      v' ≤ u x.1 - x.2.1 + β * (p x.2.1 * Ve + (1 - p x.2.1) * x.2.2) ∧
        x.1 + β * (1 - p x.2.1) * C x.2.2 ≤ C v')
    (hsaddle : ∀ x : ℝ × ℝ × ℝ, ui_heLagr β Ve V θ η u p dp C xs.1 xs.2.1 xs.2.2 ≤
      ui_heLagr β Ve V θ η u p dp C x.1 x.2.1 x.2.2)
    (hval : xs.1 + β * (1 - p xs.2.1) * C xs.2.2 = C V)
    (hIC : β * dp xs.2.1 * (Ve - xs.2.2) - 1 = 0)
    (hcs : θ * (u xs.1 - xs.2.1 + β * (p xs.2.1 * Ve + (1 - p xs.2.1) * xs.2.2) - V) = 0) :
    dC = θ := by
  refine ui_envelope_min (η := η) (fun x : ℝ × ℝ × ℝ => x.1 + β * (1 - p x.2.1) * C x.2.2)
    (fun x => β * dp x.2.1 * (Ve - x.2.2) - 1)
    (fun x => u x.1 - x.2.1 + β * (p x.2.1 * Ve + (1 - p x.2.1) * x.2.2)) C xs
    hC hθ hfeas (fun x => ?_) hval hIC hcs
  have := hsaddle x
  simp only [ui_heLagr, ui_fiLagr] at this
  linarith

/-- LS, p. 993: "as long as the insurance scheme is associated with costs, so that
`C(V^u) > 0`, first-order condition (23.2.8b) implies that the multiplier `η` is strictly
positive" (with `p″(a) < 0`, `p′(a) > 0` and the incentive constraint at equality). -/
theorem ui_he_eta_pos {β Ve Vu η dpa ddpa CVu : ℝ} (hβ : 0 < β) (hdp : 0 < dpa)
    (hddp : ddpa < 0) (hcost : 0 < CVu) (hIC : β * dpa * (Ve - Vu) = 1)
    (h8b : CVu = -η * (ddpa / dpa) * (Ve - Vu)) : 0 < η := by
  have hgap : 0 < Ve - Vu := by
    by_contra h
    have : β * dpa * (Ve - Vu) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hβ hdp).le (not_lt.1 h)
    linarith
  have hr : ddpa / dpa < 0 := div_neg_of_neg_of_pos hddp hdp
  by_contra hη
  have : -η * (ddpa / dpa) * (Ve - Vu) ≤ 0 := by
    have h1 : 0 ≤ -η := by linarith [not_lt.1 hη]
    have h2 : -η * (ddpa / dpa) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hr.le
    exact mul_nonpos_of_nonpos_of_nonneg h2 hgap.le
  linarith

/-- LS, p. 993: (23.2.8c) and the envelope condition give `C′(V^u) < C′(V)`, so convexity of
`C` gives `V^u < V`. -/
theorem ui_he_Vu_lt_V {S : Set ℝ} {C dC : ℝ → ℝ} {V Vu θ η dpa pa : ℝ} (hC : ConvexOn ℝ S C)
    (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) (hV : V ∈ S) (hVu : Vu ∈ S) (hη : 0 < η)
    (hdp : 0 < dpa) (hp1 : pa < 1) (henv : dC V = θ) (h8c : dC Vu = θ - η * dpa / (1 - pa)) :
    dC Vu < dC V ∧ Vu < V := by
  have hlt : dC Vu < dC V := by
    rw [henv, h8c]
    have : 0 < η * dpa / (1 - pa) := div_pos (mul_pos hη hdp) (by linarith)
    linarith
  exact ⟨hlt, ui_lt_of_deriv_lt hC hd hVu hV hlt⟩

/-- LS, p. 993, duration dependence: "the consumption of the unemployed worker must decrease as
the duration of the unemployment spell lengthens", and "search effort `a` rises as `V^u` falls".
Along a path where each period satisfies (23.2.8a)–(23.2.8c), the envelope condition, the
incentive constraint at equality and `C(V_{t+1}) > 0`, with `C` convex, `u` strictly concave,
`p` strictly concave with `p′ > 0`, `p″ < 0` and `p < 1`: the promised value and consumption
strictly fall and effort strictly rises every period. -/
theorem ui_he_duration {S U : Set ℝ} {C dC u du p dp : ℝ → ℝ} {β Ve : ℝ}
    (hC : ConvexOn ℝ S C) (hdC : ∀ x ∈ S, HasDerivAt C (dC x) x)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hdupos : ∀ x ∈ U, 0 < du x) (hp : StrictConcaveOn ℝ (Set.Ici 0) p)
    (hdp : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt p (dp x) x)
    (hdppos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < dp x) (hp1 : ∀ x ∈ Set.Ici (0 : ℝ), p x < 1)
    (hβ : 0 < β) (V c a θ η ddp : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U)
    (ha : ∀ t, 0 ≤ a t) (h8a : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (hIC : ∀ t, β * dp (a t) * (Ve - V (t + 1)) = 1)
    (h8b : ∀ t, C (V (t + 1)) = -η t * (ddp t / dp (a t)) * (Ve - V (t + 1)))
    (h8c : ∀ t, dC (V (t + 1)) = θ t - η t * dp (a t) / (1 - p (a t)))
    (hcost : ∀ t, 0 < C (V (t + 1))) (hddp : ∀ t, ddp t < 0) :
    ∀ t, V (t + 1) < V t ∧ c (t + 1) < c t ∧ a t < a (t + 1) := by
  have hVdec : ∀ t, V (t + 1) < V t ∧ dC (V (t + 1)) < θ t := by
    intro t
    have hη := ui_he_eta_pos hβ (hdppos _ (ha t)) (hddp t) (hcost t) (hIC t) (h8b t)
    obtain ⟨h1, h2⟩ := ui_he_Vu_lt_V hC hdC (hV t) (hV (t + 1)) hη (hdppos _ (ha t))
      (hp1 _ (ha t)) (henv t) (h8c t)
    exact ⟨h2, by rw [← henv t]; exact h1⟩
  intro t
  refine ⟨(hVdec t).1, ?_, ?_⟩
  · have h := (hVdec t).2
    rw [henv (t + 1), h8a (t + 1), h8a t] at h
    exact ui_lt_of_inv_deriv_lt hu hdu hdupos (hc (t + 1)) (hc t) h
  · have hx1 : 0 < Ve - V (t + 1) := by
      by_contra h
      have : β * dp (a t) * (Ve - V (t + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hβ (hdppos _ (ha t))).le (not_lt.1 h)
      linarith [hIC t]
    have hx12 : Ve - V (t + 1) < Ve - V (t + 1 + 1) := by linarith [(hVdec (t + 1)).1]
    have hdplt : dp (a (t + 1)) < dp (a t) := by
      have e1 := hIC t
      have e2 := hIC (t + 1)
      have hpos0 := hdppos _ (ha t)
      have hpos1 := hdppos _ (ha (t + 1))
      by_contra hge
      have hge' : dp (a t) ≤ dp (a (t + 1)) := not_lt.1 hge
      have : β * dp (a t) * (Ve - V (t + 1)) < β * dp (a (t + 1)) * (Ve - V (t + 1 + 1)) := by
        have h1 : β * dp (a t) ≤ β * dp (a (t + 1)) := mul_le_mul_of_nonneg_left hge' hβ.le
        have h2 : 0 < β * dp (a (t + 1)) := mul_pos hβ hpos1
        calc β * dp (a t) * (Ve - V (t + 1)) ≤ β * dp (a (t + 1)) * (Ve - V (t + 1)) :=
              mul_le_mul_of_nonneg_right h1 hx1.le
          _ < β * dp (a (t + 1)) * (Ve - V (t + 1 + 1)) := mul_lt_mul_of_pos_left hx12 h2
      linarith
    exact ui_lt_of_deriv_gt hp hdp (ha t) (ha (t + 1)) hdplt

/-- LS, p. 993: "If `p′(a) = 0`, then (23.2.8c) and the strict convexity of `C` imply that
`V^u = V`": there is then no reason for consumption to fall. -/
theorem ui_he_flat_benchmark {S : Set ℝ} {C dC : ℝ → ℝ} {V Vu θ η pa : ℝ}
    (hC : StrictConvexOn ℝ S C) (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) (hV : V ∈ S)
    (hVu : Vu ∈ S) (henv : dC V = θ) (h8c : dC Vu = θ - η * 0 / (1 - pa)) : Vu = V :=
  ui_fi_Vu_eq_V hC hd hV hVu henv (by rw [h8c]; simp)

/-- The cost function of the instance, `C(V) = −1/V` on `V < 0`, is convex. -/
theorem ui_he_inst_convex : ConvexOn ℝ (Set.Iio 0) (fun x : ℝ => -(1 / x)) := by
  have hd : ∀ x ∈ Set.Iio (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / x)) (1 / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := (Set.mem_Iio.1 hx).ne
    have h := (hasDerivAt_inv hx0).neg
    have e : (fun x : ℝ => -(1 / x)) = -fun y => y⁻¹ := by
      funext y
      simp
    rw [e]
    convert h using 1
    simp
  refine MonotoneOn.convexOn_of_deriv (convex_Iio 0) ?_ ?_ ?_
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Iio]
    intro x hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Iio]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hx' : x < 0 := hx
    have hy' : y < 0 := hy
    have h1 : 0 < y ^ 2 := by nlinarith
    have h2 : y ^ 2 ≤ x ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le h1 h2

/-- Non-vacuity of `ui_he_duration`: with `u = log`, `p(a) = 1 − e^{−a}`, `β = 1/2`, `V^e = 0`
(`w = 1`), `C(V) = −1/V`, `V_t = −y_t` with `y_t = 4(√2)ᵗ`, `c_t = θ_t = 1/y_t²`,
`a_t = log(y_{t+1}/2)`, `η_t = 1/y_{t+1}²` and `p″(a_t) = −e^{−a_t}`, every hypothesis of
`ui_he_duration` holds. -/
theorem ui_he_instance :
    let q : ℝ := Real.sqrt 2
    let y : ℕ → ℝ := fun t => 4 * q ^ t
    let dp : ℝ → ℝ := fun x => 1 * Real.exp (-(1 * x))
    ConvexOn ℝ (Set.Iio 0) (fun x : ℝ => -(1 / x)) ∧
      (∀ x ∈ Set.Iio (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / x)) (1 / x ^ 2) x) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt Real.log (x⁻¹) x) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < x⁻¹) ∧
      StrictConcaveOn ℝ (Set.Ici 0) (ui_hnP 1) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (ui_hnP 1) (dp x) x) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), 0 < dp x) ∧ (∀ x ∈ Set.Ici (0 : ℝ), ui_hnP 1 x < 1) ∧
      ∀ t : ℕ, -y t ∈ Set.Iio 0 ∧ 1 / y t ^ 2 ∈ Set.Ioi 0 ∧
        0 ≤ Real.log (y (t + 1) / 2) ∧
        1 / y t ^ 2 = 1 / (1 / y t ^ 2)⁻¹ ∧ 1 / (-y t) ^ 2 = 1 / y t ^ 2 ∧
        1 / 2 * dp (Real.log (y (t + 1) / 2)) * (0 - -y (t + 1)) = 1 ∧
        -(1 / -y (t + 1)) = -(1 / y (t + 1) ^ 2) *
          ((-Real.exp (-Real.log (y (t + 1) / 2))) / dp (Real.log (y (t + 1) / 2))) *
          (0 - -y (t + 1)) ∧
        1 / (-y (t + 1)) ^ 2 = 1 / y t ^ 2 - 1 / y (t + 1) ^ 2 *
          dp (Real.log (y (t + 1) / 2)) / (1 - ui_hnP 1 (Real.log (y (t + 1) / 2))) ∧
        0 < -(1 / -y (t + 1)) ∧ -Real.exp (-Real.log (y (t + 1) / 2)) < 0 := by
  intro q y dp
  have hq : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq1 : 1 ≤ q := by
    rw [Real.one_le_sqrt]
    norm_num
  have hy : ∀ t, 4 ≤ y t := by
    intro t
    have : 1 ≤ q ^ t := one_le_pow₀ hq1
    change 4 ≤ 4 * q ^ t
    linarith
  have hysucc : ∀ t, y (t + 1) ^ 2 = 2 * y t ^ 2 := by
    intro t
    change (4 * q ^ (t + 1)) ^ 2 = 2 * (4 * q ^ t) ^ 2
    calc (4 * q ^ (t + 1)) ^ 2 = 16 * (q ^ t) ^ 2 * q ^ 2 := by ring
      _ = 2 * (4 * q ^ t) ^ 2 := by rw [hq]; ring
  have hexp : ∀ t, Real.exp (-Real.log (y (t + 1) / 2)) = 2 / y (t + 1) := by
    intro t
    have hpos : 0 < y (t + 1) / 2 := by linarith [hy (t + 1)]
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp
  have hdpv : ∀ t, dp (Real.log (y (t + 1) / 2)) = 2 / y (t + 1) := by
    intro t
    change 1 * Real.exp (-(1 * Real.log (y (t + 1) / 2))) = _
    rw [one_mul, one_mul, hexp]
  refine ⟨ui_he_inst_convex, ?_, strictConcaveOn_log_Ioi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := (Set.mem_Iio.1 hx).ne
    have h := (hasDerivAt_inv hx0).neg
    have e : (fun x : ℝ => -(1 / x)) = -fun y => y⁻¹ := by
      funext y
      simp
    rw [e]
    convert h using 1
    simp
  · intro x hx
    exact Real.hasDerivAt_log (Set.mem_Ioi.1 hx).ne'
  · intro x hx
    exact inv_pos.2 hx
  · exact (ui_hnP_strictConcave one_pos).subset (Set.subset_univ _) (convex_Ici 0)
  · intro x _
    exact ui_hnP_hasDerivAt 1 x
  · intro x _
    change 0 < 1 * Real.exp (-(1 * x))
    positivity
  · intro x _
    unfold ui_hnP
    have := Real.exp_pos (-(1 * x))
    linarith
  · intro t
    have hy0 := hy t
    have hy1 := hy (t + 1)
    have hyt : 0 < y t := by linarith
    have hyt1 : 0 < y (t + 1) := by linarith
    have hp1 : ui_hnP 1 (Real.log (y (t + 1) / 2)) = 1 - 2 / y (t + 1) := by
      unfold ui_hnP
      rw [one_mul, hexp]
    refine ⟨by simp only [Set.mem_Iio]; linarith, by simp only [Set.mem_Ioi]; positivity,
      ?_, by simp, by rw [neg_sq], ?_, ?_, ?_, ?_, ?_⟩
    · exact Real.log_nonneg (by linarith)
    · rw [hdpv]
      field_simp
      ring
    · rw [hdpv, hexp]
      field_simp
      ring
    · rw [hdpv, hp1, neg_sq]
      have hy2 := hysucc t
      field_simp
      rw [hy2]
      ring
    · rw [div_neg, neg_neg]
      positivity
    · rw [hexp]
      have : 0 < 2 / y (t + 1) := by positivity
      linarith

end LS.UnemploymentInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Computational details: bounds and the one-variable Bellman equation

LS, §23.2.6, p. 995.

* The upper bound on continuation values: the worker's condition (23.2.4) reads
  `V^u ≥ V^e − [βp′(a)]⁻¹` with equality if `a > 0`; for strictly concave `p`, search effort is
  positive iff `V^u < V^e − [βp′(0)]⁻¹` (`ui_Vu_upper_bound`).
* (23.2.9): promise keeping at equality solved for consumption with an inverse `u⁻¹`
  (`eq_23_2_9`).
* (23.2.10): for `p(a) = 1 − exp(−ra)` the worker's optimal effort is unique and equals
  `max{0, log[rβ(V^e − V^u)]/r}` (`eq_23_2_10`).
* (23.2.11): promise keeping and the worker's optimal choice of effort hold iff `(c, a)` are the
  functions (23.2.9)–(23.2.10) of `(V, V^u)`, so the cost-minimisation over `(c, a, V^u)` reduces
  to a minimisation over `V^u` alone, objective by objective (`eq_23_2_11`,
  `eq_23_2_11_value`).

Not formalised: the lower bound `V_aut ≤ V^u` is presented as a natural choice of grid; the text
gives no argument for it.
-/

namespace LS.UnemploymentInsurance

/-- LS, p. 995: bounds on the continuation value. If `a ≥ 0` satisfies the worker's condition
(23.2.4) at `V^u`, then `V^u ≥ V^e − [βp′(a)]⁻¹` with equality if `a > 0`; and if `p` is
strictly concave on `[0, ∞)` with `p′ > 0` there, search effort is positive iff
`V^u < V^e − [βp′(0)]⁻¹`. -/
theorem ui_Vu_upper_bound {β Ve Vu a : ℝ} {p dp : ℝ → ℝ} (hβ : 0 < β)
    (hp : StrictConcaveOn ℝ (Set.Ici 0) p) (hdp : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt p (dp x) x)
    (hdppos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < dp x) (ha : 0 ≤ a)
    (hfoc : β * dp a * (Ve - Vu) ≤ 1 ∧ (0 < a → β * dp a * (Ve - Vu) = 1)) :
    Ve - 1 / (β * dp a) ≤ Vu ∧ (0 < a → Vu = Ve - 1 / (β * dp a)) ∧
      (0 < a ↔ Vu < Ve - 1 / (β * dp 0)) := by
  have hb : ∀ x ∈ Set.Ici (0 : ℝ), 0 < β * dp x := fun x hx => mul_pos hβ (hdppos x hx)
  have hba := hb a ha
  have h1 : Ve - 1 / (β * dp a) ≤ Vu := by
    have : Ve - Vu ≤ 1 / (β * dp a) := by
      rw [le_div_iff₀ hba]
      linarith [hfoc.1]
    linarith
  have h2 : 0 < a → Vu = Ve - 1 / (β * dp a) := by
    intro hpos
    have : Ve - Vu = 1 / (β * dp a) := by
      rw [eq_div_iff hba.ne']
      linarith [hfoc.2 hpos]
    linarith
  refine ⟨h1, h2, ⟨fun hpos => ?_, fun hlt => ?_⟩⟩
  · have hanti := hp.strictAntiOn_deriv (fun z hz => (hdp z hz).differentiableAt)
    have hlt := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) hpos
    rw [(hdp 0 (Set.mem_Ici.2 le_rfl)).deriv, (hdp a ha).deriv] at hlt
    have hb0 := hb 0 (Set.mem_Ici.2 le_rfl)
    have : 1 / (β * dp 0) < 1 / (β * dp a) :=
      one_div_lt_one_div_of_lt hba (mul_lt_mul_of_pos_left hlt hβ)
    rw [h2 hpos]
    linarith
  · by_contra hn
    have h0 : a = 0 := le_antisymm (not_lt.1 hn) ha
    subst h0
    linarith

/-- LS, (23.2.9), p. 995: with `u⁻¹` an inverse of the injective `u`, promise keeping (23.2.6) at
equality holds iff `c = u⁻¹(V + a − β[p(a)V^e + (1 − p(a))V^u])`. -/
theorem eq_23_2_9 {β Ve V Vu a c : ℝ} {u uinv p : ℝ → ℝ} (hinv : ∀ x, u (uinv x) = x)
    (hinj : Function.Injective u) :
    u c - a + β * (p a * Ve + (1 - p a) * Vu) = V ↔
      c = uinv (V + a - β * (p a * Ve + (1 - p a) * Vu)) := by
  constructor
  · intro h
    apply hinj
    rw [hinv]
    linarith
  · intro h
    rw [h, hinv]
    ring

/-- The effort (23.2.10) of the Hopenhayn–Nicolini hazard: `max{0, log[rβ(V^e − V^u)]/r}`. -/
noncomputable def ui_aHN (r β Ve Vu : ℝ) : ℝ := max 0 (Real.log (r * β * (Ve - Vu)) / r)

/-- LS, (23.2.10), p. 995: for `p(a) = 1 − exp(−ra)` with `r > 0`, `β > 0` and `V^u < V^e`, an
effort `a ≥ 0` is optimal for the worker iff `a = max{0, log[rβ(V^e − V^u)]/r}`; the optimal
effort is unique. -/
theorem eq_23_2_10 {r β Ve Vu u0 a : ℝ} (hr : 0 < r) (hβ : 0 < β) (hVu : Vu < Ve)
    (ha : 0 ≤ a) :
    (∀ b, 0 ≤ b → ui_searchObj u0 β Ve (ui_hnP r) Vu b ≤ ui_searchObj u0 β Ve (ui_hnP r) Vu a) ↔
      a = ui_aHN r β Ve Vu := by
  have hpc : ConcaveOn ℝ (Set.Ici 0) (ui_hnP r) :=
    ((ui_hnP_strictConcave hr).subset (Set.subset_univ _) (convex_Ici 0)).concaveOn
  rw [eq_23_2_4 hβ.le hVu.le hpc (fun b _ => ui_hnP_hasDerivAt r b) ha]
  set K := r * β * (Ve - Vu) with hK
  have hKpos : 0 < K := by
    have : 0 < Ve - Vu := by linarith
    positivity
  have hform : ∀ x, β * (r * Real.exp (-(r * x))) * (Ve - Vu) = K * Real.exp (-(r * x)) := by
    intro x
    rw [hK]
    ring
  rw [hform a]
  unfold ui_aHN
  rw [← hK]
  constructor
  · rintro ⟨hle, heq⟩
    rcases ha.lt_or_eq with hpos | hzero
    · have h1 := heq hpos
      have hra : r * a = Real.log K := by
        have : Real.exp (r * a) = K := by
          rw [Real.exp_neg] at h1
          field_simp at h1
          linarith
        rw [← this, Real.log_exp]
      have hval : Real.log K / r = a := by
        field_simp
        linarith
      rw [hval]
      exact (max_eq_right hpos.le).symm
    · subst hzero
      have hK1 : K ≤ 1 := by simpa using hle
      have : Real.log K / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hKpos.le hK1)
        hr.le
      exact (max_eq_left this).symm
  · intro h
    rcases le_or_gt (Real.log K / r) 0 with hl | hl
    · rw [max_eq_left hl] at h
      subst h
      have hK1 : K ≤ 1 := by
        have : Real.log K ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hl hr.le
          rwa [div_mul_cancel₀ _ hr.ne'] at this
        rwa [Real.log_nonpos_iff hKpos.le] at this
      refine ⟨by simpa using hK1, fun h0 => absurd h0 (lt_irrefl 0)⟩
    · rw [max_eq_right hl.le] at h
      have hexp : Real.exp (-(r * a)) = K⁻¹ := by
        rw [h, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log hKpos]
      rw [hexp, mul_inv_cancel₀ hKpos.ne']
      exact ⟨le_rfl, fun _ => rfl⟩

/-- LS, (23.2.11), p. 995: with `p(a) = 1 − exp(−ra)`, promise keeping (23.2.6) at equality
together with the worker's optimal choice of effort (the incentive constraint (23.2.4)) holds
iff effort and consumption are given by (23.2.10) and (23.2.9). -/
theorem eq_23_2_11 {r β Ve V Vu a c : ℝ} {u uinv : ℝ → ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hVu : Vu < Ve) (ha : 0 ≤ a) (hinv : ∀ x, u (uinv x) = x) (hinj : Function.Injective u) :
    (u c - a + β * (ui_hnP r a * Ve + (1 - ui_hnP r a) * Vu) = V ∧
      ∀ b, 0 ≤ b → ui_searchObj (u c) β Ve (ui_hnP r) Vu b ≤
        ui_searchObj (u c) β Ve (ui_hnP r) Vu a) ↔
      (a = ui_aHN r β Ve Vu ∧ c = uinv (V + ui_aHN r β Ve Vu -
        β * (ui_hnP r (ui_aHN r β Ve Vu) * Ve + (1 - ui_hnP r (ui_aHN r β Ve Vu)) * Vu))) := by
  rw [eq_23_2_10 hr hβ hVu ha, eq_23_2_9 hinv hinj]
  constructor
  · rintro ⟨hc, ha'⟩
    subst ha'
    exact ⟨rfl, hc⟩
  · rintro ⟨ha', hc⟩
    subst ha'
    exact ⟨hc, rfl⟩

/-- LS, (23.2.11), p. 995: on the constraint set, the objective of (23.2.5) equals the reduced
objective `u⁻¹(V + a − β[p(a)V^e + (1 − p(a))V^u]) + β[1 − p(a)]C(V^u)` with `a` from (23.2.10),
a function of `V^u` alone. -/
theorem eq_23_2_11_value {r β Ve V Vu a c : ℝ} {u uinv C : ℝ → ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hVu : Vu < Ve) (ha : 0 ≤ a) (hinv : ∀ x, u (uinv x) = x) (hinj : Function.Injective u)
    (hPK : u c - a + β * (ui_hnP r a * Ve + (1 - ui_hnP r a) * Vu) = V)
    (hIC : ∀ b, 0 ≤ b → ui_searchObj (u c) β Ve (ui_hnP r) Vu b ≤
        ui_searchObj (u c) β Ve (ui_hnP r) Vu a) :
    c + β * (1 - ui_hnP r a) * C Vu =
      uinv (V + ui_aHN r β Ve Vu - β * (ui_hnP r (ui_aHN r β Ve Vu) * Ve +
        (1 - ui_hnP r (ui_aHN r β Ve Vu)) * Vu)) +
        β * (1 - ui_hnP r (ui_aHN r β Ve Vu)) * C Vu := by
  obtain ⟨h1, h2⟩ := (eq_23_2_11 hr hβ hVu ha hinv hinj).1 ⟨hPK, hIC⟩
  rw [← h2, ← h1]

end LS.UnemploymentInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Zhao's multiple-spell model: setup, recursive contract, first-order conditions

LS, §23.3.1–§23.3.2, pp. 998–1001 (Zhao 2001). Fix the current employment state `s`. Outputs
`z` range over a finite type `Z` (one point when `s = u`), next period's state `s′` over a finite
type `T`. For the recommended effort `a` the output distribution is `pa z = π_z(z; s, a)` and the
transition is `qa z s′ = π_s(s′; z, s, a)`; `pt`, `qt` are the same objects at the alternative
effort `ã`.

* (23.3.2): the transition of `x_{t+1} = (z_t, s_{t+1})` factors as `π_z π_s` and is a probability
  distribution (`eq_23_3_2`); (23.3.3): Zhao's employment transitions (`zh_psU`, `zh_psE`,
  `eq_23_3_3`).
* (23.3.4) promise keeping and (23.3.5) incentive compatibility through the worker's value
  `zh_U`; the definition of a feasible contract (`zh_Feasible`); the planner's cost `zh_cost`;
  the two-part Bellman equation (23.3.6a)–(23.3.6b) (`zh_Psi`, `zh_C`, `eq_23_3_6a`,
  `eq_23_3_6b`).
* In the unemployed state the incentive constraint rearranges to
  `β(π_ue(a) − π_ue(ã))(w(0, e) − w(0, u)) ≥ φ(a) − φ(ã)` (`zh_IC_unemployed`).
* The Lagrangian of p. 1001 (`zh_Lagr`, equal to the book's per-output form by `zh_Lagr_eq_book`)
  and its partial derivatives in `c(z)` and `w(z, s′)`, giving (23.3.7a) and (23.3.7b)
  (`eq_23_3_7a`, `eq_23_3_7b`).
* The envelope conditions (23.3.8a) `Ψ_v = λ` and (23.3.8b) `C_v = Ψ_v(·, a*)` (`eq_23_3_8a`,
  `eq_23_3_8b`).

Correction: the ratio in (23.3.7b) is printed `π_s(s′; s, z, ã)/π_s(s′; z, s, a)` with the
arguments of the numerator swapped; the derivative gives `π_s(s′; z, s, ã)/π_s(s′; z, s, a)`.
-/

namespace LS.UnemploymentInsurance

open Finset

variable {Z T : Type*} [Fintype Z] [Fintype T]

/-- (23.3.2): the transition of `x′ = (z, s′)` factors as `π_z(z; s, a) π_s(s′; z, s, a)`. -/
def zh_trans (pz : Z → ℝ) (ps : Z → T → ℝ) (x : Z × T) : ℝ := pz x.1 * ps x.1 x.2

/-- LS, (23.3.2), p. 999: the factored transition is a probability distribution on `(z, s′)`
when `π_z` and each `π_s(·; z)` are. -/
theorem eq_23_3_2 {pz : Z → ℝ} {ps : Z → T → ℝ} (hpz : ∀ z, 0 ≤ pz z) (hps : ∀ z t, 0 ≤ ps z t)
    (hpz1 : ∑ z, pz z = 1) (hps1 : ∀ z, ∑ t, ps z t = 1) :
    (∀ x, 0 ≤ zh_trans pz ps x) ∧ ∑ x, zh_trans pz ps x = 1 := by
  refine ⟨fun x => mul_nonneg (hpz _) (hps _ _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [zh_trans, ← Finset.mul_sum, hps1, mul_one, hpz1]

/-- (23.3.3) for `s = u`: `π_s(e; 0, u, a) = π_ue(a)`, `π_s(u; 0, u, a) = 1 − π_ue(a)`
(`true` is employment). -/
def zh_psU (πue : ℝ → ℝ) (a : ℝ) (s' : Bool) : ℝ := if s' then πue a else 1 - πue a

/-- (23.3.3) for `s = e`: `π_s(u; y, e, a) = π_eu(y, a)`, `π_s(e; y, e, a) = 1 − π_eu(y, a)`. -/
def zh_psE (πeu : ℝ → ℝ → ℝ) (y a : ℝ) (s' : Bool) : ℝ := if s' then 1 - πeu y a else πeu y a

/-- LS, (23.3.3), p. 999: Zhao's employment transitions sum to one. -/
theorem eq_23_3_3 (πue : ℝ → ℝ) (πeu : ℝ → ℝ → ℝ) (y a : ℝ) :
    ∑ s', zh_psU πue a s' = 1 ∧ ∑ s', zh_psE πeu y a s' = 1 := by
  simp [zh_psU, zh_psE]

/-- The worker's expected value of a contract `(c(z), w(z, s′))` under the output distribution
`p` and transition `q`, before the effort cost: `∑_z p(z)[u(c(z)) + β ∑_{s′} q(z, s′) w(z, s′)]`;
(23.3.4) is `zh_U − φ(a) = v`. -/
def zh_U (p : Z → ℝ) (q : Z → T → ℝ) (u : ℝ → ℝ) (β : ℝ) (c : Z → ℝ) (w : Z → T → ℝ) : ℝ :=
  ∑ z, p z * (u (c z) + β * ∑ t, q z t * w z t)

/-- The planner's expected cost (23.3.6a) of a contract:
`∑_z π_z(z)[−z + c(z) + β ∑_{s′} π_s(s′; z) C(w(z, s′), s′)]`. -/
def zh_cost (y pa : Z → ℝ) (qa : Z → T → ℝ) (β : ℝ) (C : T → ℝ → ℝ) (c : Z → ℝ)
    (w : Z → T → ℝ) : ℝ :=
  ∑ z, pa z * (-y z + c z + β * ∑ t, qa z t * C t (w z t))

/-- LS, Definition, p. 1000: a contract is feasible with respect to `W` for `(v, s)` if it
delivers `v` (23.3.4), is incentive compatible against the alternative effort (23.3.5), and its
continuation values lie in `W_{s′}`. -/
def zh_Feasible (pa pt : Z → ℝ) (qa qt : Z → T → ℝ) (u : ℝ → ℝ) (β φa φt v : ℝ)
    (W : T → Set ℝ) (c : Z → ℝ) (w : Z → T → ℝ) : Prop :=
  zh_U pa qa u β c w - φa = v ∧ zh_U pt qt u β c w - φt ≤ zh_U pa qa u β c w - φa ∧
    ∀ z t, w z t ∈ W t

/-- (23.3.6a): `Ψ(v, s, a)`, the infimum of the cost over contracts feasible for `(v, s)` at
effort `a`. -/
noncomputable def zh_Psi (y pa pt : Z → ℝ) (qa qt : Z → T → ℝ) (u : ℝ → ℝ) (β φa φt v : ℝ)
    (W : T → Set ℝ) (C : T → ℝ → ℝ) : ℝ :=
  sInf ((fun x : (Z → ℝ) × (Z → T → ℝ) => zh_cost y pa qa β C x.1 x.2) ''
    {x | zh_Feasible pa pt qa qt u β φa φt v W x.1 x.2})

/-- (23.3.6b): `C(v, s) = min_{a ∈ {a_L, a_H}} Ψ(v, s, a)`. -/
noncomputable def zh_C (ΨL ΨH : ℝ) : ℝ := min ΨL ΨH

/-- LS, (23.3.6a), p. 1000: every feasible contract costs at least `Ψ(v, s, a)` (when costs of
feasible contracts are bounded below), and `Ψ` is attained by a feasible contract whose cost is
a lower bound for all feasible costs. -/
theorem eq_23_3_6a {y pa pt : Z → ℝ} {qa qt : Z → T → ℝ} {u : ℝ → ℝ} {β φa φt v : ℝ}
    {W : T → Set ℝ} {C : T → ℝ → ℝ}
    (hbdd : BddBelow ((fun x : (Z → ℝ) × (Z → T → ℝ) => zh_cost y pa qa β C x.1 x.2) ''
      {x | zh_Feasible pa pt qa qt u β φa φt v W x.1 x.2}))
    {c : Z → ℝ} {w : Z → T → ℝ} (hf : zh_Feasible pa pt qa qt u β φa φt v W c w) :
    zh_Psi y pa pt qa qt u β φa φt v W C ≤ zh_cost y pa qa β C c w ∧
      ((∀ c' w', zh_Feasible pa pt qa qt u β φa φt v W c' w' →
        zh_cost y pa qa β C c w ≤ zh_cost y pa qa β C c' w') →
        zh_Psi y pa pt qa qt u β φa φt v W C = zh_cost y pa qa β C c w) := by
  refine ⟨csInf_le hbdd ⟨(c, w), hf, rfl⟩, fun hmin => ?_⟩
  apply le_antisymm (csInf_le hbdd ⟨(c, w), hf, rfl⟩)
  refine le_csInf ⟨_, ⟨(c, w), hf, rfl⟩⟩ ?_
  rintro _ ⟨⟨c', w'⟩, hf', rfl⟩
  exact hmin c' w' hf'

/-- LS, (23.3.6b), p. 1000: `C(v, s)` is the smaller of `Ψ(v, s, a_L)` and `Ψ(v, s, a_H)`, and
`C(v, s) = Ψ(v, s, a_H)` iff inducing high effort is optimal. -/
theorem eq_23_3_6b (ΨL ΨH : ℝ) :
    zh_C ΨL ΨH ≤ ΨL ∧ zh_C ΨL ΨH ≤ ΨH ∧ (zh_C ΨL ΨH = ΨH ↔ ΨH ≤ ΨL) := by
  unfold zh_C
  exact ⟨min_le_left _ _, min_le_right _ _, min_eq_right_iff⟩

/-- LS, p. 1002: in the unemployed state (one output `z = 0`, transition (23.3.3)) the
effort-inducing constraint (23.3.5) is equivalent to
`β(π_ue(a) − π_ue(ã))(w(0, e) − w(0, u)) ≥ φ(a) − φ(ã)`. -/
theorem zh_IC_unemployed {πue : ℝ → ℝ} {u : ℝ → ℝ} {β a at' φa φt : ℝ} (c : Unit → ℝ)
    (w : Unit → Bool → ℝ) :
    zh_U (fun _ => 1) (fun _ => zh_psU πue at') u β c w - φt ≤
        zh_U (fun _ => 1) (fun _ => zh_psU πue a) u β c w - φa ↔
      φa - φt ≤ β * (πue a - πue at') * (w () true - w () false) := by
  simp only [zh_U, zh_psU, Fintype.sum_bool, Fintype.sum_unique, one_mul, ite_true,
    Bool.false_eq_true]
  simp only [ite_false]
  constructor <;> intro h <;> linarith

/-- The Lagrangian of p. 1001, with multiplier `λ` on promise keeping (23.3.4) and `ν` on the
effort-inducing constraint (23.3.5). -/
def zh_Lagr (y pa pt : Z → ℝ) (qa qt : Z → T → ℝ) (u : ℝ → ℝ) (β φa φt lam ν v : ℝ)
    (C : T → ℝ → ℝ) (c : Z → ℝ) (w : Z → T → ℝ) : ℝ :=
  zh_cost y pa qa β C c w - lam * (zh_U pa qa u β c w - φa - v) -
    ν * (zh_U pa qa u β c w - φa - (zh_U pt qt u β c w - φt))

/-- LS, p. 1001: `zh_Lagr` is the book's Lagrangian, written output by output with the
likelihood ratio `π_z(z; s, ã)/π_z(z; s, a)`, when both output distributions sum to one and
`π_z(z; s, a) > 0`. -/
theorem zh_Lagr_eq_book {y pa pt : Z → ℝ} {qa qt : Z → T → ℝ} {u : ℝ → ℝ}
    {β φa φt lam ν v : ℝ} {C : T → ℝ → ℝ} {c : Z → ℝ} {w : Z → T → ℝ} (hpa : ∀ z, pa z ≠ 0)
    (hpa1 : ∑ z, pa z = 1) (hpt1 : ∑ z, pt z = 1) :
    zh_Lagr y pa pt qa qt u β φa φt lam ν v C c w =
      ∑ z, pa z * ((-y z + c z + β * ∑ t, qa z t * C t (w z t)) -
        lam * (u (c z) + β * ∑ t, qa z t * w z t - φa - v) -
        ν * (u (c z) + β * ∑ t, qa z t * w z t - φa -
          pt z / pa z * (u (c z) + β * ∑ t, qt z t * w z t - φt))) := by
  have e1 : ∀ z, pa z * (pt z / pa z) = pt z := fun z => by field_simp [hpa z]
  have hsum : ∀ z, pa z * ((-y z + c z + β * ∑ t, qa z t * C t (w z t)) -
        lam * (u (c z) + β * ∑ t, qa z t * w z t - φa - v) -
        ν * (u (c z) + β * ∑ t, qa z t * w z t - φa -
          pt z / pa z * (u (c z) + β * ∑ t, qt z t * w z t - φt))) =
      pa z * (-y z + c z + β * ∑ t, qa z t * C t (w z t)) -
        lam * (pa z * (u (c z) + β * ∑ t, qa z t * w z t)) + lam * (φa + v) * pa z -
        ν * (pa z * (u (c z) + β * ∑ t, qa z t * w z t)) + ν * φa * pa z +
        ν * (pt z * (u (c z) + β * ∑ t, qt z t * w z t)) - ν * φt * pt z := by
    intro z
    have := e1 z
    linear_combination (ν * (u (c z) + β * ∑ t, qt z t * w z t - φt)) * this
  rw [Finset.sum_congr rfl fun z _ => hsum z]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hpa1, hpt1]
  unfold zh_Lagr zh_U zh_cost
  ring

/-- Derivative of a finite sum in one coordinate: only the `i₀` term moves. -/
theorem zh_hasDerivAt_sum_update {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → ℝ)
    (g : ι → ℝ) (i₀ : ι) {d : ℝ} (hf : HasDerivAt (f i₀) d (g i₀)) :
    HasDerivAt (fun x => ∑ i, f i (Function.update g i₀ x i)) d (g i₀) := by
  have e : (fun x => ∑ i, f i (Function.update g i₀ x i)) =
      fun x => f i₀ x + ∑ i ∈ Finset.univ.erase i₀, f i (g i) := by
    funext x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e]
  exact hf.add_const _

variable [DecidableEq Z] [DecidableEq T]

omit [DecidableEq T] in
/-- The worker's value `zh_U` as a function of `c(z₀)` has derivative `p(z₀)u′(c(z₀))`. -/
theorem zh_U_hasDerivAt_c {p : Z → ℝ} {q : Z → T → ℝ} {u : ℝ → ℝ} {β du : ℝ} (c : Z → ℝ)
    (w : Z → T → ℝ) (z₀ : Z) (hu : HasDerivAt u du (c z₀)) :
    HasDerivAt (fun x => zh_U p q u β (Function.update c z₀ x) w) (p z₀ * du) (c z₀) := by
  have h := zh_hasDerivAt_sum_update
    (fun z x => p z * (u x + β * ∑ t, q z t * w z t)) c z₀
    ((hu.add_const (β * ∑ t, q z₀ t * w z₀ t)).const_mul (p z₀))
  simpa only [mul_one, zh_U] using h

omit [DecidableEq T] in
/-- The planner's cost `zh_cost` as a function of `c(z₀)` has derivative `π_z(z₀)`. -/
theorem zh_cost_hasDerivAt_c {y pa : Z → ℝ} {qa : Z → T → ℝ} {β : ℝ} {C : T → ℝ → ℝ}
    (c : Z → ℝ) (w : Z → T → ℝ) (z₀ : Z) :
    HasDerivAt (fun x => zh_cost y pa qa β C (Function.update c z₀ x) w) (pa z₀) (c z₀) := by
  have h := zh_hasDerivAt_sum_update
    (fun z x => pa z * (-y z + x + β * ∑ t, qa z t * C t (w z t))) c z₀
    ((((hasDerivAt_id (c z₀)).const_add (-y z₀)).add_const
      (β * ∑ t, qa z₀ t * C t (w z₀ t))).const_mul (pa z₀))
  simpa only [mul_one, id, zh_cost] using h

/-- The worker's value `zh_U` as a function of `w(z₀, t₀)` has derivative `p(z₀)βq(z₀, t₀)`. -/
theorem zh_U_hasDerivAt_w {p : Z → ℝ} {q : Z → T → ℝ} {u : ℝ → ℝ} {β : ℝ} (c : Z → ℝ)
    (w : Z → T → ℝ) (z₀ : Z) (t₀ : T) :
    HasDerivAt (fun x => zh_U p q u β c (Function.update w z₀ (Function.update (w z₀) t₀ x)))
      (p z₀ * (β * q z₀ t₀)) (w z₀ t₀) := by
  have hin : HasDerivAt (fun x => ∑ t, q z₀ t * Function.update (w z₀) t₀ x t)
      (q z₀ t₀) (w z₀ t₀) := by
    have := zh_hasDerivAt_sum_update (fun t x => q z₀ t * x) (w z₀) t₀
      ((hasDerivAt_id (w z₀ t₀)).const_mul (q z₀ t₀))
    simpa only [mul_one, id] using this
  have hz : HasDerivAt (fun x => p z₀ * (u (c z₀) + β *
      ∑ t, q z₀ t * Function.update (w z₀) t₀ x t)) (p z₀ * (β * q z₀ t₀)) (w z₀ t₀) :=
    ((hin.const_mul β).const_add (u (c z₀))).const_mul (p z₀)
  have e : (fun x => zh_U p q u β c (Function.update w z₀ (Function.update (w z₀) t₀ x))) =
      fun x => p z₀ * (u (c z₀) + β * ∑ t, q z₀ t * Function.update (w z₀) t₀ x t) +
        ∑ z ∈ Finset.univ.erase z₀, p z * (u (c z) + β * ∑ t, q z t * w z t) := by
    funext x
    unfold zh_U
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  rw [e]
  exact hz.add_const _

/-- The planner's cost as a function of `w(z₀, t₀)` has derivative
`π_z(z₀)βπ_s(t₀; z₀)C_v(w(z₀, t₀), t₀)`. -/
theorem zh_cost_hasDerivAt_w {y pa : Z → ℝ} {qa : Z → T → ℝ} {β dC : ℝ} {C : T → ℝ → ℝ}
    (c : Z → ℝ) (w : Z → T → ℝ) (z₀ : Z) (t₀ : T) (hC : HasDerivAt (C t₀) dC (w z₀ t₀)) :
    HasDerivAt (fun x => zh_cost y pa qa β C c
      (Function.update w z₀ (Function.update (w z₀) t₀ x)))
      (pa z₀ * (β * (qa z₀ t₀ * dC))) (w z₀ t₀) := by
  have hin : HasDerivAt (fun x => ∑ t, qa z₀ t * C t (Function.update (w z₀) t₀ x t))
      (qa z₀ t₀ * dC) (w z₀ t₀) :=
    zh_hasDerivAt_sum_update (fun t x => qa z₀ t * C t x) (w z₀) t₀ (hC.const_mul (qa z₀ t₀))
  have hz : HasDerivAt (fun x => pa z₀ * (-y z₀ + c z₀ + β *
      ∑ t, qa z₀ t * C t (Function.update (w z₀) t₀ x t)))
      (pa z₀ * (β * (qa z₀ t₀ * dC))) (w z₀ t₀) :=
    ((hin.const_mul β).const_add (-y z₀ + c z₀)).const_mul (pa z₀)
  have e : (fun x => zh_cost y pa qa β C c
      (Function.update w z₀ (Function.update (w z₀) t₀ x))) =
      fun x => pa z₀ * (-y z₀ + c z₀ + β *
        ∑ t, qa z₀ t * C t (Function.update (w z₀) t₀ x t)) +
        ∑ z ∈ Finset.univ.erase z₀, pa z * (-y z + c z + β * ∑ t, qa z t * C t (w z t)) := by
    funext x
    unfold zh_cost
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  rw [e]
  exact hz.add_const _

omit [DecidableEq T] in
/-- LS, (23.3.7a), p. 1001: the derivative of the Lagrangian in `c(z)` is
`π_z(z; a)[1 − λu′] − ν[π_z(z; a) − π_z(z; ã)]u′`; it vanishes iff
`1/u′(c(z)) = λ + ν[1 − π_z(z; ã)/π_z(z; a)]`. -/
theorem eq_23_3_7a {y pa pt : Z → ℝ} {qa qt : Z → T → ℝ} {u : ℝ → ℝ} {β φa φt lam ν v du : ℝ}
    {C : T → ℝ → ℝ} (c : Z → ℝ) (w : Z → T → ℝ) (z₀ : Z) (hu : HasDerivAt u du (c z₀))
    (hdu : du ≠ 0) (hpa : pa z₀ ≠ 0) :
    HasDerivAt (fun x => zh_Lagr y pa pt qa qt u β φa φt lam ν v C (Function.update c z₀ x) w)
        (pa z₀ - lam * (pa z₀ * du) - ν * (pa z₀ * du - pt z₀ * du)) (c z₀) ∧
      (pa z₀ - lam * (pa z₀ * du) - ν * (pa z₀ * du - pt z₀ * du) = 0 ↔
        1 / du = lam + ν * (1 - pt z₀ / pa z₀)) := by
  refine ⟨?_, ?_⟩
  · have hUa := zh_U_hasDerivAt_c (p := pa) (q := qa) (β := β) c w z₀ hu
    have hUt := zh_U_hasDerivAt_c (p := pt) (q := qt) (β := β) c w z₀ hu
    have hc := zh_cost_hasDerivAt_c (y := y) (pa := pa) (qa := qa) (β := β) (C := C) c w z₀
    exact (hc.sub (((hUa.sub_const φa).sub_const v).const_mul lam)).sub
      (((hUa.sub_const φa).sub (hUt.sub_const φt)).const_mul ν)
  · have e : lam + ν * (1 - pt z₀ / pa z₀) = (lam * pa z₀ + ν * (pa z₀ - pt z₀)) / pa z₀ := by
      field_simp
    rw [e, div_eq_div_iff hdu hpa]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

/-- LS, (23.3.7b), p. 1001, corrected: the derivative of the Lagrangian in `w(z, s′)` vanishes iff
`C_v(w(z, s′), s′) = λ + ν[1 − π_z(z; ã)π_s(s′; z, ã)/(π_z(z; a)π_s(s′; z, a))]`. The book
prints the numerator as `π_s(s′; s, z, ã)` (arguments swapped). -/
theorem eq_23_3_7b {y pa pt : Z → ℝ} {qa qt : Z → T → ℝ} {u : ℝ → ℝ} {β φa φt lam ν v dC : ℝ}
    {C : T → ℝ → ℝ} (c : Z → ℝ) (w : Z → T → ℝ) (z₀ : Z) (t₀ : T)
    (hC : HasDerivAt (C t₀) dC (w z₀ t₀)) (hβ : β ≠ 0) (hpa : pa z₀ ≠ 0) (hqa : qa z₀ t₀ ≠ 0) :
    HasDerivAt (fun x => zh_Lagr y pa pt qa qt u β φa φt lam ν v C c
        (Function.update w z₀ (Function.update (w z₀) t₀ x)))
        (pa z₀ * (β * (qa z₀ t₀ * dC)) - lam * (pa z₀ * (β * qa z₀ t₀)) -
          ν * (pa z₀ * (β * qa z₀ t₀) - pt z₀ * (β * qt z₀ t₀))) (w z₀ t₀) ∧
      (pa z₀ * (β * (qa z₀ t₀ * dC)) - lam * (pa z₀ * (β * qa z₀ t₀)) -
          ν * (pa z₀ * (β * qa z₀ t₀) - pt z₀ * (β * qt z₀ t₀)) = 0 ↔
        dC = lam + ν * (1 - pt z₀ * qt z₀ t₀ / (pa z₀ * qa z₀ t₀))) := by
  refine ⟨?_, ?_⟩
  · have hUa := zh_U_hasDerivAt_w (p := pa) (q := qa) (u := u) (β := β) c w z₀ t₀
    have hUt := zh_U_hasDerivAt_w (p := pt) (q := qt) (u := u) (β := β) c w z₀ t₀
    have hc := zh_cost_hasDerivAt_w (y := y) (pa := pa) (qa := qa) (β := β) c w z₀ t₀ hC
    exact (hc.sub (((hUa.sub_const φa).sub_const v).const_mul lam)).sub
      (((hUa.sub_const φa).sub (hUt.sub_const φt)).const_mul ν)
  · have hk : pa z₀ * (β * qa z₀ t₀) ≠ 0 := mul_ne_zero hpa (mul_ne_zero hβ hqa)
    have e : lam + ν * (1 - pt z₀ * qt z₀ t₀ / (pa z₀ * qa z₀ t₀)) =
        (lam * (pa z₀ * (β * qa z₀ t₀)) + ν * (pa z₀ * (β * qa z₀ t₀) -
          pt z₀ * (β * qt z₀ t₀))) / (pa z₀ * (β * qa z₀ t₀)) := by
      field_simp
    rw [e, eq_div_iff hk]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

/-- LS, (23.3.8a), p. 1001: the envelope condition `Ψ_v(v, s, a) = λ(v, s, a)`, for contracts in
an abstract set `X` with cost `cost`, promised utility `K` (promise keeping `K ≥ v`) and
incentive residual `I ≥ 0`: if `Ψ(v′)` is attained by a feasible contract for every `v′`, the
contract `xs` attaining `Ψ(v)` minimises `cost − λ(K − v) − νI` with `λ, ν ≥ 0`, and both
complementary-slackness conditions hold, then `Ψ′(v) = λ`. -/
theorem eq_23_3_8a {X : Type*} (cost K I : X → ℝ) (Ψ : ℝ → ℝ) (xs : X) {v dΨ lam ν : ℝ}
    (hΨ : HasDerivAt Ψ dΨ v) (hlam : 0 ≤ lam) (hν : 0 ≤ ν)
    (hfeas : ∀ v', ∃ x, v' ≤ K x ∧ 0 ≤ I x ∧ cost x ≤ Ψ v')
    (hsaddle : ∀ x, cost xs - lam * (K xs - v) - ν * I xs ≤ cost x - lam * (K x - v) - ν * I x)
    (hval : cost xs = Ψ v) (hcs : lam * (K xs - v) = 0) (hcsI : ν * I xs = 0) : dΨ = lam := by
  refine ui_envelope_min (η := 0) (fun x => cost x - ν * I x) (fun _ => 0) K Ψ xs hΨ hlam
    (fun v' => ?_) (fun x => ?_) (by rw [hcsI, sub_zero, hval]) rfl hcs
  · obtain ⟨x, h1, h2, h3⟩ := hfeas v'
    exact ⟨x, rfl, h1, by nlinarith⟩
  · have := hsaddle x
    linarith

/-- LS, (23.3.8b), p. 1001: if `C(·, s) ≤ Ψ(·, s, a*)` everywhere with equality at `v` (the
optimal effort `a*` attains the minimum (23.3.6b)), and both are differentiable at `v`, then
`C_v(v, s) = Ψ_v(v, s, a*)`. -/
theorem eq_23_3_8b {Cs Ψa : ℝ → ℝ} {v dC dΨ : ℝ} (hC : HasDerivAt Cs dC v)
    (hΨ : HasDerivAt Ψa dΨ v) (hle : ∀ v', Cs v' ≤ Ψa v') (heq : Cs v = Ψa v) : dC = dΨ := by
  have hmin : IsLocalMin (fun v' => Ψa v' - Cs v') v :=
    Filter.Eventually.of_forall fun v' => by
      have := hle v'
      simp only [heq, sub_self]
      linarith
  have := hmin.hasDerivAt_eq_zero (hΨ.sub hC)
  linarith

end LS.UnemploymentInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Zhao's three propositions

LS, §23.3.3–§23.3.4, pp. 1002–1004. High effort `a_H` is induced, the alternative is `a_L`;
`λ`, `ν` are the multipliers of the Lagrangian of p. 1001.

* Unemployed state: (23.3.9a)–(23.3.9c) are (23.3.7) with one output and the transition (23.3.3)
  (`eq_23_3_9`). Assumption 3 gives `(1 − π_ue(a_L))/(1 − π_ue(a_H)) > 1 > π_ue(a_L)/π_ue(a_H)`
  (`zh_ratio_ineq`), hence (23.3.10) (`eq_23_3_10`). **Proposition** (benefits fall over a spell):
  (23.3.11) along a spell `c_u(t) > c_u(t + 1)` (`eq_23_3_11`), and (23.3.12) with convexity of
  `C(·, u)` the continuation values fall (`eq_23_3_12`). With a slack constraint (`ν = 0`)
  benefits are constant (`zh_unemployed_slack`): the binding constraint is what makes them fall.
  A closed-form path satisfies all hypotheses (`zh_unemployed_instance`).
* Employed state: under the monotone likelihood ratio property `d > 0` (`zh_d_pos`);
  (23.3.14a)–(23.3.14c) (`eq_23_3_14a`, `eq_23_3_14b`, `eq_23_3_14c`). **Proposition** (wages and
  continuation values increase with output) (`zh_proposition_employed`).
* **Proposition** (replacement rates): with output-dependent separation (23.3.15) holds
  (`eq_23_3_15`) and the replacement rate is 100% (`zh_replacement_full`); with effort-dependent
  separation (23.3.16) holds (`eq_23_3_16`) and the replacement rate is below 100%
  (`zh_replacement_partial`).

Corrections: the second equation labelled (23.3.13b) on p. 1003 is (23.3.13c) (as (23.3.14c)
cites it); in the proof of the replacement-rate proposition (p. 1004), `1/c_u(t+1)` should be
`1/u′(c_u(t+1))` (`zh_replacement_full`). "When search effort is high, the effort-inducing
constraint binds" is asserted, not derived; here `ν > 0` is a hypothesis.
-/

namespace LS.UnemploymentInsurance

/-- LS, (23.3.9a)–(23.3.9c), p. 1002: in the unemployed state there is one output (`π_z = 1`) and
the transition is (23.3.3), so (23.3.7) becomes `1/u′(c) = λ`,
`C_v(w(0, u), u) = λ + ν[1 − (1 − π_ue(ã))/(1 − π_ue(a))]` and
`C_v(w(0, e), e) = λ + ν[1 − π_ue(ã)/π_ue(a)]`. -/
theorem eq_23_3_9 {πue : ℝ → ℝ} {a at' lam ν du CvU CvE : ℝ}
    (h7a : 1 / du = lam + ν * (1 - (1 : ℝ) / 1))
    (h7bu : CvU = lam + ν * (1 - 1 * zh_psU πue at' false / (1 * zh_psU πue a false)))
    (h7be : CvE = lam + ν * (1 - 1 * zh_psU πue at' true / (1 * zh_psU πue a true))) :
    1 / du = lam ∧ CvU = lam + ν * (1 - (1 - πue at') / (1 - πue a)) ∧
      CvE = lam + ν * (1 - πue at' / πue a) := by
  simp only [zh_psU, one_mul, div_one, sub_self, mul_zero, add_zero, ite_true,
    Bool.false_eq_true, ite_false] at h7a h7bu h7be
  exact ⟨h7a, h7bu, h7be⟩

/-- LS, p. 1002: by Assumption 3, `(1 − π_ue(a_L))/(1 − π_ue(a_H)) > 1 > π_ue(a_L)/π_ue(a_H)`. -/
theorem zh_ratio_ineq {πL πH : ℝ} (hL : 0 < πL) (hLH : πL < πH) (hH : πH < 1) :
    1 < (1 - πL) / (1 - πH) ∧ πL / πH < 1 := by
  constructor
  · rw [one_lt_div (by linarith)]
    linarith
  · rw [div_lt_one (by linarith)]
    exact hLH

/-- LS, (23.3.10), p. 1002: with the effort-inducing constraint binding (`ν > 0`),
`C_v(w(0, e), e) > Ψ_v(v, u, a_H) > C_v(w(0, u), u)`. -/
theorem eq_23_3_10 {πL πH lam ν Ψv CvU CvE : ℝ} (hL : 0 < πL) (hLH : πL < πH) (hH : πH < 1)
    (hν : 0 < ν) (h8a : Ψv = lam) (h9b : CvU = lam + ν * (1 - (1 - πL) / (1 - πH)))
    (h9c : CvE = lam + ν * (1 - πL / πH)) : Ψv < CvE ∧ CvU < Ψv := by
  obtain ⟨h1, h2⟩ := zh_ratio_ineq hL hLH hH
  constructor
  · rw [h8a, h9c]
    have : 0 < ν * (1 - πL / πH) := mul_pos hν (by linarith)
    linarith
  · rw [h8a, h9b]
    have : ν * (1 - (1 - πL) / (1 - πH)) < 0 := mul_neg_of_pos_of_neg hν (by linarith)
    linarith

/-- LS, (23.3.11), p. 1002, **Proposition**: "to induce high search effort, unemployment benefits
must fall over an unemployment spell". Along a spell with `v_u(t + 1) = w(0, u)` at `t`,
(23.3.9a) `1/u′(c_u(t)) = λ_t`, the envelope conditions `C_v(v_u(t), u) = λ_t`, (23.3.9b) and
`ν_t > 0`: `1/u′(c_u(t)) = Ψ_v > C_v(v_u(t + 1), u) = 1/u′(c_u(t + 1))`, so `c_u(t) > c_u(t + 1)`
by strict concavity of `u`. -/
theorem eq_23_3_11 {U : Set ℝ} {u du dC : ℝ → ℝ} {πL πH : ℝ} (hu : StrictConcaveOn ℝ U u)
    (hdu : ∀ x ∈ U, HasDerivAt u (du x) x) (hdupos : ∀ x ∈ U, 0 < du x) (hL : 0 < πL)
    (hLH : πL < πH) (hH : πH < 1) (c lam ν v : ℕ → ℝ) (hc : ∀ t, c t ∈ U)
    (hν : ∀ t, 0 < ν t) (h9a : ∀ t, 1 / du (c t) = lam t) (henv : ∀ t, dC (v t) = lam t)
    (h9b : ∀ t, dC (v (t + 1)) = lam t + ν t * (1 - (1 - πL) / (1 - πH))) :
    ∀ t, dC (v (t + 1)) < 1 / du (c t) ∧ 1 / du (c (t + 1)) = dC (v (t + 1)) ∧
      c (t + 1) < c t := by
  intro t
  have hlt : dC (v (t + 1)) < 1 / du (c t) := by
    have h := (zh_ratio_ineq hL hLH hH).1
    rw [h9b t, h9a t]
    have : ν t * (1 - (1 - πL) / (1 - πH)) < 0 := mul_neg_of_pos_of_neg (hν t) (by linarith)
    linarith
  have heq : 1 / du (c (t + 1)) = dC (v (t + 1)) := by rw [h9a, henv]
  refine ⟨hlt, heq, ?_⟩
  exact ui_lt_of_inv_deriv_lt hu hdu hdupos (hc (t + 1)) (hc t) (by rw [heq]; exact hlt)

/-- LS, (23.3.12), p. 1002: `C_v(w(0, u), u) − C_v(v, u) = ν[1 − (1 − π_ue(a_L))/(1 − π_ue(a_H))]`,
which is negative when `ν > 0`; with `C(·, u)` convex, continuation values fall with the duration
of unemployment: `w(0, u) < v`. -/
theorem eq_23_3_12 {S : Set ℝ} {C dC : ℝ → ℝ} {πL πH lam ν v w0u : ℝ}
    (hC : ConvexOn ℝ S C) (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) (hv : v ∈ S) (hw : w0u ∈ S)
    (hL : 0 < πL) (hLH : πL < πH) (hH : πH < 1) (hν : 0 < ν) (henv : dC v = lam)
    (h9b : dC w0u = lam + ν * (1 - (1 - πL) / (1 - πH))) :
    dC w0u - dC v = ν * (1 - (1 - πL) / (1 - πH)) ∧ w0u < v := by
  have hdiff : dC w0u - dC v = ν * (1 - (1 - πL) / (1 - πH)) := by rw [h9b, henv]; ring
  refine ⟨hdiff, ui_lt_of_deriv_lt hC hd hw hv ?_⟩
  have h := (zh_ratio_ineq hL hLH hH).1
  have : ν * (1 - (1 - πL) / (1 - πH)) < 0 := mul_neg_of_pos_of_neg hν (by linarith)
  linarith

/-- LS, p. 1002, the converse direction: if the effort-inducing constraint is slack (`ν = 0`),
(23.3.9) and the envelope conditions give `c_u(t + 1) = c_u(t)`: benefits fall only because the
constraint binds. -/
theorem zh_unemployed_slack {U : Set ℝ} {u du dC : ℝ → ℝ} {R lamt v1 ct ct1 : ℝ}
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x) (hct : ct ∈ U)
    (hct1 : ct1 ∈ U) (h9a : 1 / du ct = lamt) (h9b : dC v1 = lamt + 0 * (1 - R))
    (henv : 1 / du ct1 = dC v1) : ct1 = ct :=
  ui_eq_of_inv_deriv_eq hu hdu hct1 hct (by rw [henv, h9b, h9a]; ring)

/-- Non-vacuity of `eq_23_3_11` and `eq_23_3_12`: with `u = log`, `π_ue(a_L) = 1/2`,
`π_ue(a_H) = 3/4` (ratio `2`), `C(·, u) = exp`, `c_u(t) = λ_t = 2^{−t}`, `ν_t = 2^{−t}/2` and
`v_u(t) = log 2^{−t}`, every hypothesis holds. -/
theorem zh_unemployed_instance :
    StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt Real.log (x⁻¹) x) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < x⁻¹) ∧ ConvexOn ℝ Set.univ Real.exp ∧
      (∀ x ∈ (Set.univ : Set ℝ), HasDerivAt Real.exp (Real.exp x) x) ∧
      ∀ t : ℕ, ((1 : ℝ) / 2) ^ t ∈ Set.Ioi 0 ∧ 0 < ((1 : ℝ) / 2) ^ t / 2 ∧
        1 / (((1 : ℝ) / 2) ^ t)⁻¹ = ((1 : ℝ) / 2) ^ t ∧
        Real.exp (Real.log (((1 : ℝ) / 2) ^ t)) = ((1 : ℝ) / 2) ^ t ∧
        Real.exp (Real.log (((1 : ℝ) / 2) ^ (t + 1))) = ((1 : ℝ) / 2) ^ t +
          ((1 : ℝ) / 2) ^ t / 2 * (1 - (1 - 1 / 2) / (1 - 3 / 4)) := by
  refine ⟨strictConcaveOn_log_Ioi, fun x hx => Real.hasDerivAt_log (Set.mem_Ioi.1 hx).ne',
    fun x hx => inv_pos.2 hx, convexOn_exp, fun x _ => Real.hasDerivAt_exp x, fun t => ?_⟩
  have hpos : (0 : ℝ) < (1 / 2) ^ t := by positivity
  refine ⟨hpos, by positivity, by simp, Real.exp_log hpos, ?_⟩
  rw [Real.exp_log (by positivity), pow_succ]
  norm_num
  ring

/-- LS, p. 1003: under Assumption 1 (the likelihood ratio `p(y; a_H)/p(y; a_L)` strictly
increasing in `y`, both probabilities positive), for `y > ỹ`,
`d = p(ỹ; a_L)/p(ỹ; a_H) − p(y; a_L)/p(y; a_H) > 0`. -/
theorem zh_d_pos {ι : Type*} [LinearOrder ι] {pH pL : ι → ℝ} (hH : ∀ i, 0 < pH i)
    (hL : ∀ i, 0 < pL i) (hmlrp : StrictMono fun i => pH i / pL i) {y yt : ι} (hy : yt < y) :
    0 < pL yt / pH yt - pL y / pH y := by
  have h := hmlrp hy
  simp only at h
  have e1 : pL yt / pH yt = 1 / (pH yt / pL yt) := by field_simp [(hH yt).ne', (hL yt).ne']
  have e2 : pL y / pH y = 1 / (pH y / pL y) := by field_simp [(hH y).ne', (hL y).ne']
  rw [e1, e2, sub_pos]
  exact one_div_lt_one_div_of_lt (div_pos (hH yt) (hL yt)) h

/-- LS, (23.3.14a), p. 1003: from (23.3.13a) at `y` and `ỹ` (recommended `a_H`, alternative
`a_L`), `1/u′(c(y)) − 1/u′(c(ỹ)) = ν d`. -/
theorem eq_23_3_14a {ι : Type*} {pH pL : ι → ℝ} {c : ι → ℝ} {du : ℝ → ℝ} {lam ν : ℝ}
    (h13a : ∀ i, 1 / du (c i) = lam + ν * (1 - pL i / pH i)) (y yt : ι) :
    1 / du (c y) - 1 / du (c yt) = ν * (pL yt / pH yt - pL y / pH y) := by
  rw [h13a, h13a]
  ring

/-- LS, (23.3.14b), p. 1003: from (23.3.13b) with separation ratio
`π_eu(y, a_L)/π_eu(y, a_H) = k` the same at every output (`k = 1` when separation depends on
output, `k = π_eu(a_L)/π_eu(a_H)` when it depends on effort),
`C_v(w(y, u), u) − C_v(w(ỹ, u), u) = ν k d`. -/
theorem eq_23_3_14b {ι : Type*} {pH pL πL πH : ι → ℝ} {wU : ι → ℝ} {dCu : ℝ → ℝ} {lam ν k : ℝ}
    (h13b : ∀ i, dCu (wU i) = lam + ν * (1 - pL i / pH i * (πL i / πH i)))
    (hk : ∀ i, πL i / πH i = k) (y yt : ι) :
    dCu (wU y) - dCu (wU yt) = ν * k * (pL yt / pH yt - pL y / pH y) := by
  rw [h13b, h13b, hk, hk]
  ring

/-- LS, (23.3.14c), p. 1003: from (23.3.13c) (printed as a second (23.3.13b)) with
`(1 − π_eu(y, a_L))/(1 − π_eu(y, a_H)) = k′` the same at every output,
`C_v(w(y, e), e) − C_v(w(ỹ, e), e) = ν k′ d`. -/
theorem eq_23_3_14c {ι : Type*} {pH pL πL πH : ι → ℝ} {wE : ι → ℝ} {dCe : ℝ → ℝ}
    {lam ν k' : ℝ}
    (h13c : ∀ i, dCe (wE i) = lam + ν * (1 - pL i / pH i * ((1 - πL i) / (1 - πH i))))
    (hk : ∀ i, (1 - πL i) / (1 - πH i) = k') (y yt : ι) :
    dCe (wE y) - dCe (wE yt) = ν * k' * (pL yt / pH yt - pL y / pH y) := by
  rw [h13c, h13c, hk, hk]
  ring

/-- LS, p. 1003, **Proposition**: "to induce high work effort, wages and continuation values
increase with current output". Under Assumption 1, `ν > 0`, (23.3.13a)–(23.3.13c) with
separation ratios constant across outputs (`k, k′ > 0`), `u` strictly concave and `C(·, u)`,
`C(·, e)` convex: for `ỹ < y`, `c(ỹ) < c(y)`, `w(ỹ, u) < w(y, u)` and `w(ỹ, e) < w(y, e)`. -/
theorem zh_proposition_employed {ι : Type*} [LinearOrder ι] {pH pL πL πH : ι → ℝ}
    {c wU wE : ι → ℝ} {U SU SE : Set ℝ} {u du Cu dCu Ce dCe : ℝ → ℝ} {lam ν k k' : ℝ}
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hdupos : ∀ x ∈ U, 0 < du x) (hCu : ConvexOn ℝ SU Cu)
    (hdCu : ∀ x ∈ SU, HasDerivAt Cu (dCu x) x) (hCe : ConvexOn ℝ SE Ce)
    (hdCe : ∀ x ∈ SE, HasDerivAt Ce (dCe x) x) (hc : ∀ i, c i ∈ U) (hwU : ∀ i, wU i ∈ SU)
    (hwE : ∀ i, wE i ∈ SE) (hH : ∀ i, 0 < pH i) (hL : ∀ i, 0 < pL i)
    (hmlrp : StrictMono fun i => pH i / pL i) (hν : 0 < ν) (hkpos : 0 < k) (hk'pos : 0 < k')
    (h13a : ∀ i, 1 / du (c i) = lam + ν * (1 - pL i / pH i))
    (h13b : ∀ i, dCu (wU i) = lam + ν * (1 - pL i / pH i * (πL i / πH i)))
    (h13c : ∀ i, dCe (wE i) = lam + ν * (1 - pL i / pH i * ((1 - πL i) / (1 - πH i))))
    (hk : ∀ i, πL i / πH i = k) (hk' : ∀ i, (1 - πL i) / (1 - πH i) = k') {y yt : ι}
    (hy : yt < y) : c yt < c y ∧ wU yt < wU y ∧ wE yt < wE y := by
  have hd := zh_d_pos hH hL hmlrp hy
  refine ⟨?_, ?_, ?_⟩
  · have h := eq_23_3_14a h13a y yt
    have : 0 < ν * (pL yt / pH yt - pL y / pH y) := mul_pos hν hd
    exact ui_lt_of_inv_deriv_lt hu hdu hdupos (hc yt) (hc y) (by linarith)
  · have h := eq_23_3_14b h13b hk y yt
    have : 0 < ν * k * (pL yt / pH yt - pL y / pH y) := mul_pos (mul_pos hν hkpos) hd
    exact ui_lt_of_deriv_lt hCu hdCu (hwU yt) (hwU y) (by linarith)
  · have h := eq_23_3_14c h13c hk' y yt
    have : 0 < ν * k' * (pL yt / pH yt - pL y / pH y) := mul_pos (mul_pos hν hk'pos) hd
    exact ui_lt_of_deriv_lt hCe hdCe (hwE yt) (hwE y) (by linarith)

/-- LS, (23.3.15), p. 1003: if the separation rate depends on output only,
`π_eu(y, a_L) = π_eu(y, a_H)`, then (23.3.13a)–(23.3.13c) give
`1/u′(c(y)) = C_v(w(y, u), u) = C_v(w(y, e), e)`. -/
theorem eq_23_3_15 {pHy pLy πLy πHy lam ν cinv CvU CvE : ℝ} (hπ : πLy = πHy) (hπ0 : πHy ≠ 0)
    (hπ1 : 1 - πHy ≠ 0) (h13a : cinv = lam + ν * (1 - pLy / pHy))
    (h13b : CvU = lam + ν * (1 - pLy / pHy * (πLy / πHy)))
    (h13c : CvE = lam + ν * (1 - pLy / pHy * ((1 - πLy) / (1 - πHy)))) :
    cinv = CvU ∧ CvU = CvE := by
  rw [hπ, div_self hπ0, mul_one] at h13b
  rw [hπ, div_self hπ1, mul_one] at h13c
  exact ⟨by rw [h13a, h13b], by rw [h13b, h13c]⟩

/-- LS, p. 1004, **Proposition** (first part), corrected: with output-dependent separation the
replacement rate immediately after a job loss is 100%. From (23.3.15),
`1/u′(c_e(t)) = C_v(v_{u,t+1}, u)`, and by the envelope condition and (23.3.9a) next period
`C_v(v_{u,t+1}, u) = 1/u′(c_u(t+1))` (the book prints `1/c_u(t+1)`), so `c_e(t) = c_u(t+1)`. -/
theorem zh_replacement_full {U : Set ℝ} {u du : ℝ → ℝ} {ce cu1 Cv : ℝ}
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x) (hce : ce ∈ U)
    (hcu1 : cu1 ∈ U) (hce0 : 0 < ce) (h15 : 1 / du ce = Cv) (henv : Cv = 1 / du cu1) :
    ce = cu1 ∧ cu1 / ce = 1 := by
  have h := ui_eq_of_inv_deriv_eq hu hdu hce hcu1 (h15.trans henv)
  subst h
  exact ⟨rfl, div_self hce0.ne'⟩

/-- LS, (23.3.16), p. 1004: if the separation rate depends on effort only,
`1/u′(c(y)) − C_v(w(y, u), u) = ν (p(y; a_L)/p(y; a_H))[π_eu(a_L)/π_eu(a_H) − 1]`. -/
theorem eq_23_3_16 {pHy pLy πL πH lam ν cinv CvU : ℝ} (h13a : cinv = lam + ν * (1 - pLy / pHy))
    (h13b : CvU = lam + ν * (1 - pLy / pHy * (πL / πH))) :
    cinv - CvU = ν * (pLy / pHy) * (πL / πH - 1) := by
  rw [h13a, h13b]
  ring

/-- LS, p. 1004, **Proposition** (second part): with effort-dependent separation and Assumption 2
(`π_eu(a_L) > π_eu(a_H) > 0`), the right side of (23.3.16) is positive, so
`1/u′(c_e(t)) > C_v(v_u(t + 1), u) = 1/u′(c_u(t + 1))` and `c_u(t + 1) < c_e(t)`: the replacement
rate is below 100%. -/
theorem zh_replacement_partial {U : Set ℝ} {u du : ℝ → ℝ} {pHy pLy πL πH lam ν ce cu1 Cv : ℝ}
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hdupos : ∀ x ∈ U, 0 < du x) (hce : ce ∈ U) (hcu1 : cu1 ∈ U) (hν : 0 < ν) (hpH : 0 < pHy)
    (hpL : 0 < pLy) (hπH : 0 < πH) (hπ : πH < πL)
    (h13a : 1 / du ce = lam + ν * (1 - pLy / pHy))
    (h13b : Cv = lam + ν * (1 - pLy / pHy * (πL / πH))) (henv : Cv = 1 / du cu1) :
    Cv < 1 / du ce ∧ cu1 < ce := by
  have h16 := eq_23_3_16 h13a h13b
  have hk : 1 < πL / πH := by rw [one_lt_div hπH]; exact hπ
  have hpos : 0 < ν * (pLy / pHy) * (πL / πH - 1) :=
    mul_pos (mul_pos hν (div_pos hpL hpH)) (by linarith)
  have hlt : Cv < 1 / du ce := by linarith
  exact ⟨hlt, ui_lt_of_inv_deriv_lt hu hdu hdupos hcu1 hce (by rw [← henv]; exact hlt)⟩

end LS.UnemploymentInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Uniform wage offers: tools for Exercise 23.3

LS, Exercise 23.3, p. 1006. Offers are uniform on `[w_L, w_H]` with `w_L < w_H`; `F(x) =
(x − w_L)/(w_H − w_L)` is the probability of an offer at most `x`. The worker accepts an offer
`w` for good and gets `u(w)/(1 − β)`.

* `wo_F`, `wo_E` (`E(x) = ∫_x^{w_H} u(w)/(1 − β) dF(w)`, the expected value from accepting an
  offer above `x`) and their derivatives (`wo_F_hasDerivAt`, `wo_E_hasDerivAt`).
* The reservation-wage function `wo_G(x) = u(x) − u(b) − β/((1 − β)(w_H − w_L)) ∫_x^{w_H}
  (u(w) − u(x)) dw`: it is continuous (`wo_G_continuousOn`) and strictly increasing
  (`wo_G_strictMonoOn`) on `[w_L, w_H]`.
* Splitting the expected value of `max{u(w)/(1 − β), Q}` at the reservation wage
  (`wo_integral_max_split`).
-/

namespace LS.UnemploymentInsurance

open MeasureTheory intervalIntegral

/-- The uniform distribution function on `[w_L, w_H]`. -/
noncomputable def wo_F (wL wH x : ℝ) : ℝ := (x - wL) / (wH - wL)

/-- The expected value of accepting offers above `x`: `∫_x^{w_H} u(w)/(1 − β) dF(w)`. -/
noncomputable def wo_E (u : ℝ → ℝ) (β wL wH x : ℝ) : ℝ :=
  (∫ w in x..wH, u w) / ((1 - β) * (wH - wL))

/-- The reservation-wage function of Exercise 23.3(a). -/
noncomputable def wo_G (u : ℝ → ℝ) (β wL wH b x : ℝ) : ℝ :=
  u x - u b - β / ((1 - β) * (wH - wL)) * ∫ w in x..wH, (u w - u x)

/-- `F′(x) = 1/(w_H − w_L)`. -/
theorem wo_F_hasDerivAt (wL wH x : ℝ) : HasDerivAt (wo_F wL wH) (1 / (wH - wL)) x := by
  unfold wo_F
  exact (((hasDerivAt_id x).sub_const wL).div_const (wH - wL)).congr_deriv (by simp)

/-- `E′(x) = −u(x)/((1 − β)(w_H − w_L))` at an interior offer `x ∈ (w_L, w_H)`, for `u`
continuous on `[w_L, w_H]`. -/
theorem wo_E_hasDerivAt {u : ℝ → ℝ} {β wL wH x : ℝ} (hu : ContinuousOn u (Set.Icc wL wH))
    (hx : x ∈ Set.Ioo wL wH) :
    HasDerivAt (wo_E u β wL wH) (-u x / ((1 - β) * (wH - wL))) x := by
  have hint : IntervalIntegrable u volume x wH :=
    (hu.mono (Set.uIcc_subset_Icc ⟨hx.1.le, hx.2.le⟩
      ⟨hx.1.le.trans hx.2.le, le_rfl⟩)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter u (nhds x) volume :=
    (hu.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hcont : ContinuousAt u x := hu.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have h := (integral_hasDerivAt_left hint hmeas hcont).div_const ((1 - β) * (wH - wL))
  unfold wo_E
  exact h

/-- `∫_x^{w_H} (u(w) − u(x)) dw = ∫_x^{w_H} u − (w_H − x)u(x)`. -/
theorem wo_integral_sub {u : ℝ → ℝ} {wL wH x : ℝ} (hu : ContinuousOn u (Set.Icc wL wH))
    (hx : x ∈ Set.Icc wL wH) :
    ∫ w in x..wH, (u w - u x) = (∫ w in x..wH, u w) - (wH - x) * u x := by
  have hint : IntervalIntegrable u volume x wH :=
    (hu.mono (Set.uIcc_subset_Icc hx ⟨hx.1.trans hx.2, le_rfl⟩)).intervalIntegrable
  rw [integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]

/-- The reservation-wage function is continuous on `[w_L, w_H]`. -/
theorem wo_G_continuousOn {u : ℝ → ℝ} {β wL wH b : ℝ} (hle : wL ≤ wH)
    (hu : ContinuousOn u (Set.Icc wL wH)) : ContinuousOn (wo_G u β wL wH b) (Set.Icc wL wH) := by
  have hI : ContinuousOn (fun x => ∫ w in wH..x, u w) (Set.Icc wL wH) := by
    have h := continuousOn_primitive_interval' (μ := volume)
      (hu.mono (Set.uIcc_subset_Icc ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩)).intervalIntegrable
      (Set.right_mem_uIcc (a := wL) (b := wH))
    rwa [Set.uIcc_of_le hle] at h
  have heq : Set.EqOn (wo_G u β wL wH b) (fun x => u x - u b - β / ((1 - β) * (wH - wL)) *
      (-(∫ w in wH..x, u w) - (wH - x) * u x)) (Set.Icc wL wH) := by
    intro x hx
    simp only [wo_G]
    rw [wo_integral_sub hu hx, integral_symm]
  refine ContinuousOn.congr ?_ heq
  exact ((hu.sub continuousOn_const).sub (continuousOn_const.mul
    (hI.neg.sub ((continuousOn_const.sub continuousOn_id).mul hu))))

/-- The reservation-wage function is strictly increasing on `[w_L, w_H]` when `u` is strictly
increasing and continuous there and `β ∈ [0, 1)`: the accepted offers' surplus
`∫_x^{w_H}(u(w) − u(x)) dw` falls as `x` rises. -/
theorem wo_G_strictMonoOn {u : ℝ → ℝ} {β wL wH b : ℝ} (hlt : wL < wH) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hu : ContinuousOn u (Set.Icc wL wH)) (hum : StrictMonoOn u (Set.Icc wL wH)) :
    StrictMonoOn (wo_G u β wL wH b) (Set.Icc wL wH) := by
  intro x hx y hy hxy
  have hk : 0 ≤ β / ((1 - β) * (wH - wL)) :=
    div_nonneg hβ0 (mul_nonneg (by linarith) (by linarith))
  have huxy := hum hx hy hxy
  have hint : ∀ s ∈ Set.Icc wL wH, ∀ t ∈ Set.Icc wL wH, ∀ c : ℝ,
      IntervalIntegrable (fun w => u w - c) volume s t := by
    intro s hs t ht c
    exact ((hu.sub continuousOn_const).mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable
  have hwH : wH ∈ Set.Icc wL wH := ⟨hlt.le, le_rfl⟩
  have hsplit : ∫ w in x..wH, (u w - u x) =
      (∫ w in x..y, (u w - u x)) + ∫ w in y..wH, (u w - u x) :=
    (integral_add_adjacent_intervals (hint x hx y hy _) (hint y hy wH hwH _)).symm
  have h1 : 0 ≤ ∫ w in x..y, (u w - u x) := by
    refine integral_nonneg hxy.le fun w hw => ?_
    have hwI : w ∈ Set.Icc wL wH := ⟨hx.1.trans hw.1, hw.2.trans hy.2⟩
    have := hum.monotoneOn hx hwI hw.1
    linarith
  have h2 : ∫ w in y..wH, (u w - u y) ≤ ∫ w in y..wH, (u w - u x) := by
    refine integral_mono_on hy.2 (hint y hy wH hwH _) (hint y hy wH hwH _) fun w _ => ?_
    linarith
  have hbr : ∫ w in y..wH, (u w - u y) ≤ ∫ w in x..wH, (u w - u x) := by linarith
  simp only [wo_G]
  have := mul_le_mul_of_nonneg_left hbr hk
  linarith

/-- Splitting at the reservation wage: for `x̄ ∈ [w_L, w_H]` and `Q = u(x̄)/(1 − β)`,
`∫_{w_L}^{w_H} max{u(w)/(1 − β), Q} dw = (x̄ − w_L)Q + ∫_{x̄}^{w_H} u(w)/(1 − β) dw`, since
offers below `x̄` are worth `Q` (rejected) and offers above are accepted. -/
theorem wo_integral_max_split {u : ℝ → ℝ} {β wL wH xb : ℝ} (hβ1 : β < 1)
    (hu : ContinuousOn u (Set.Icc wL wH)) (hum : MonotoneOn u (Set.Icc wL wH))
    (hxb : xb ∈ Set.Icc wL wH) :
    ∫ w in wL..wH, max (u w / (1 - β)) (u xb / (1 - β)) =
      (xb - wL) * (u xb / (1 - β)) + (∫ w in xb..wH, u w) / (1 - β) := by
  have hpos : 0 < 1 - β := by linarith
  have hcont : ContinuousOn (fun w => max (u w / (1 - β)) (u xb / (1 - β))) (Set.Icc wL wH) :=
    (hu.div_const _).sup continuousOn_const
  have hwL : wL ∈ Set.Icc wL wH := ⟨le_rfl, hxb.1.trans hxb.2⟩
  have hwH : wH ∈ Set.Icc wL wH := ⟨hxb.1.trans hxb.2, le_rfl⟩
  rw [← integral_add_adjacent_intervals (b := xb)
    ((hcont.mono (Set.uIcc_subset_Icc hwL hxb)).intervalIntegrable)
    ((hcont.mono (Set.uIcc_subset_Icc hxb hwH)).intervalIntegrable)]
  have e1 : ∫ w in wL..xb, max (u w / (1 - β)) (u xb / (1 - β)) =
      ∫ _ in wL..xb, u xb / (1 - β) := by
    refine integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hxb.1] at hw
    have hwI : w ∈ Set.Icc wL wH := ⟨hw.1, hw.2.trans hxb.2⟩
    have := hum hwI hxb hw.2
    exact max_eq_right (div_le_div_of_nonneg_right this hpos.le)
  have e2 : ∫ w in xb..wH, max (u w / (1 - β)) (u xb / (1 - β)) =
      ∫ w in xb..wH, u w / (1 - β) := by
    refine integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hxb.2] at hw
    have hwI : w ∈ Set.Icc wL wH := ⟨hxb.1.trans hw.1, hw.2⟩
    have := hum hxb hwI hw.1
    exact max_eq_left (div_le_div_of_nonneg_right this hpos.le)
  rw [e1, e2, intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]

end LS.UnemploymentInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 23.2–23.6

LS, pp. 1005–1009. Exercise 23.1 is computational (programs for the autarky calibration and for
`C(V)`); the analytic ingredients it uses are `eq_23_2_3`, `eq_23_2_10` and `eq_23_2_11`.

* **23.2** (taxation after employment): the employed worker's value and the agency's revenue from
  a permanent tax, and the reduction to (23.2.5)–(23.2.6) without a tax (`exercise_23_2_a`);
  delivering `V^e` to an employed worker at least cost means constant consumption, so a permanent
  tax is optimal (`exercise_23_2_b`).
* **23.3** (unobservable wage offers, uniform on `[w_L, w_H]`): (a) the reservation-wage equation
  solves the Bellman equation (`exercise_23_3_a`), has at most one root (`exercise_23_3_a_unique`)
  and has one under a sign condition (`exercise_23_3_a_exists`); for finitely many offers the
  optimal policy is a reservation-wage rule by Sargent and Stachurski's job-search results
  (`exercise_23_3_a_discrete`, `exercise_23_3_a_discrete_mono`). (b) Full information: the
  first-order conditions (`exercise_23_3_b_foc`), constant consumption and reservation wage and a
  reservation wage below the worker's own choice (`exercise_23_3_b`, `exercise_23_3_b_constant`).
  (c) Hidden offers: first-order conditions (`exercise_23_3_c_foc`), `η > 0`
  (`exercise_23_3_c_eta_pos`), falling consumption and reservation wage
  (`exercise_23_3_c_duration`, instance `exercise_23_3_c_instance`).
* **23.4** (full insurance with a tax): the first-order conditions (`exercise_23_4_a`) and full
  smoothing `c = w − τ`, `V^u = V` (`exercise_23_4_smoothing`).
* **23.5** (two effort levels): (a) the incentive constraint is `β(π(a) − π(0))(V^e − V^u) ≥ a`,
  i.e. `V^u ≤ V̄` (`exercise_23_5_a`); (b) first-order conditions (`exercise_23_5_b_foc`), falling
  benefits when `ν > 0` (`exercise_23_5_b`), and the correction that they fall at most once
  (`exercise_23_5_b_once`, instance `exercise_23_5_b_instance`); (c) with `π(a) = π(0)` no
  contract induces search and benefits are constant (`exercise_23_5_c`); (d) the tax version
  (`exercise_23_5_d`); (e) the multiplier is positive in every period and the tax rises strictly
  with duration (`exercise_23_5_e_nu_pos`, `exercise_23_5_e`, instance `exercise_23_5_e_instance`).
* **23.6** (partially observed effort): (a) the Bellman objects, the `d = 0` case
  (`exercise_23_6_a`) and monotonicity of the incentive constraint in `d`
  (`exercise_23_6_a_mono`); (b) under the first-order approach a slope of the observed-effort
  continuation schedule satisfies the local incentive condition at any allocation
  (`exercise_23_6_b_local`), and harsher punishments relax the global constraint
  (`exercise_23_6_b_punish`).
-/

namespace LS.UnemploymentInsurance

open MeasureTheory intervalIntegral

/-! ## Exercise 23.2 -/

/-- The agency's objective when it can tax the employed worker: the employed worker consumes
`c^e = w − τ` forever, costing the agency `(c^e − w)/(1 − β)`. -/
noncomputable def ex_taxObj (β : ℝ) (p C : ℝ → ℝ) (c a Vu ce w : ℝ) : ℝ :=
  c + β * ((1 - p a) * C Vu + p a * ((ce - w) / (1 - β)))

/-- Promise keeping with a tax: `u(c) − a + β[p(a)u(c^e)/(1 − β) + (1 − p(a))V^u]`. -/
noncomputable def ex_taxPK (β : ℝ) (p u : ℝ → ℝ) (c a Vu ce : ℝ) : ℝ :=
  u c - a + β * (p a * (u ce / (1 - β)) + (1 - p a) * Vu)

/-- LS, Exercise 23.2, p. 1005: with a permanent tax `τ = w − c^e` the employed worker's value
is `∑ βᵗu(c^e) = u(c^e)/(1 − β)` and the agency's net cost is `∑ βᵗ(c^e − w) = (c^e − w)/(1 − β)`;
the functional equation becomes `min {c + β[(1 − p(a))C(V^u) + p(a)(c^e − w)/(1 − β)]}` with
promise keeping `ex_taxPK`, and with no tax (`c^e = w`) it is (23.2.5)–(23.2.6). -/
theorem exercise_23_2_a {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p C u : ℝ → ℝ) (c a Vu ce w : ℝ) :
    HasSum (fun t : ℕ => β ^ t * (ce - w)) ((ce - w) / (1 - β)) ∧
      HasSum (fun t : ℕ => β ^ t * u ce) (u ce / (1 - β)) ∧
      ex_taxObj β p C c a Vu w w = c + β * (1 - p a) * C Vu ∧
      ex_taxPK β p u c a Vu w = u c - a + β * (p a * ui_Ve u w β + (1 - p a) * Vu) := by
  have hne : (1 - β) ≠ 0 := by linarith
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hg.mul_right (ce - w) using 1
    field_simp
  · convert hg.mul_right (u ce) using 1
    field_simp
  · simp only [ex_taxObj, sub_self, zero_div, mul_zero, add_zero]
    ring
  · simp only [ex_taxPK, ui_Ve]

/-- LS, Exercise 23.2, p. 1005: after reemployment it is optimal to give constant consumption.
If `u` is concave on `S` and differentiable at `c̄ ∈ S` with `u′(c̄) > 0`, any consumption path
`c_t ∈ S` that delivers `V^e = u(c̄)/(1 − β)` costs at least `c̄/(1 − β)`; so delivering `V^e` by a
constant tax `τ = w − c̄` is cheapest. -/
theorem exercise_23_2_b {S : Set ℝ} {u : ℝ → ℝ} {β cbar du X : ℝ} (hβ0 : 0 ≤ β)
    (hu : ConcaveOn ℝ S u) (hcbar : cbar ∈ S) (hdu : HasDerivAt u du cbar) (hdupos : 0 < du)
    (c : ℕ → ℝ) (hc : ∀ t, c t ∈ S)
    (hval : HasSum (fun t => β ^ t * u (c t)) (u cbar / (1 - β)))
    (hcost : HasSum (fun t => β ^ t * c t) X) (hβ1 : β < 1) : cbar / (1 - β) ≤ X := by
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  have hrhs : HasSum (fun t => β ^ t * u cbar + du * (β ^ t * c t - β ^ t * cbar))
      ((1 - β)⁻¹ * u cbar + du * (X - (1 - β)⁻¹ * cbar)) :=
    (hg.mul_right (u cbar)).add ((hcost.sub (hg.mul_right cbar)).mul_left du)
  have hle := hasSum_le (fun t => by
    have htan := ui_concave_tangent hu hcbar (hc t) hdu
    have hbt : 0 ≤ β ^ t := pow_nonneg hβ0 t
    have := mul_le_mul_of_nonneg_left htan hbt
    nlinarith) hval hrhs
  have hk : 0 ≤ du * (X - (1 - β)⁻¹ * cbar) := by
    rw [div_eq_mul_inv, mul_comm] at hle
    linarith
  have := (mul_nonneg_iff_of_pos_left hdupos).1 hk
  rw [div_eq_mul_inv, mul_comm]
  linarith

/-! ## Exercise 23.3 -/

/-- LS, Exercise 23.3(a), p. 1006: the reservation-wage equation. If `w̄ ∈ [w_L, w_H]` solves
`u(w̄) − u(b) = β/((1 − β)(w_H − w_L)) ∫_{w̄}^{w_H} (u(w) − u(w̄)) dw`, then `Q = u(w̄)/(1 − β)`
solves the Bellman equation for the value of continuing to search with benefit `b`,
`Q = u(b) + β ∫ max{u(w)/(1 − β), Q} dF(w)`, and an offer is accepted iff `w ≥ w̄`. -/
theorem exercise_23_3_a {u : ℝ → ℝ} {β wL wH b wb : ℝ} (hlt : wL < wH) (hβ1 : β < 1)
    (hu : ContinuousOn u (Set.Icc wL wH)) (hum : StrictMonoOn u (Set.Icc wL wH))
    (hwb : wb ∈ Set.Icc wL wH) (hG : wo_G u β wL wH b wb = 0) :
    u wb / (1 - β) = u b + β * (1 / (wH - wL)) *
        ∫ w in wL..wH, max (u w / (1 - β)) (u wb / (1 - β)) ∧
      ∀ w ∈ Set.Icc wL wH, (u wb / (1 - β) ≤ u w / (1 - β) ↔ wb ≤ w) := by
  have hpos : 0 < 1 - β := by linarith
  have hD : 0 < wH - wL := by linarith
  refine ⟨?_, fun w hw => ?_⟩
  · rw [wo_integral_max_split hβ1 hu hum.monotoneOn hwb]
    simp only [wo_G] at hG
    rw [wo_integral_sub hu hwb] at hG
    set I := ∫ w in wb..wH, u w
    field_simp at hG ⊢
    linear_combination hG
  · rw [div_le_div_iff_of_pos_right hpos]
    exact hum.le_iff_le hwb hw

/-- LS, Exercise 23.3(a): the reservation wage is unique, since the reservation-wage function is
strictly increasing on `[w_L, w_H]`. -/
theorem exercise_23_3_a_unique {u : ℝ → ℝ} {β wL wH b w₁ w₂ : ℝ} (hlt : wL < wH)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hu : ContinuousOn u (Set.Icc wL wH))
    (hum : StrictMonoOn u (Set.Icc wL wH)) (h₁ : w₁ ∈ Set.Icc wL wH)
    (h₂ : w₂ ∈ Set.Icc wL wH) (hG₁ : wo_G u β wL wH b w₁ = 0) (hG₂ : wo_G u β wL wH b w₂ = 0) :
    w₁ = w₂ :=
  (wo_G_strictMonoOn (b := b) hlt hβ0 hβ1 hu hum).injOn h₁ h₂ (hG₁.trans hG₂.symm)

/-- LS, Exercise 23.3(a): a reservation wage in `[w_L, w_H]` exists when the reservation-wage
function changes sign, `G(w_L) ≤ 0 ≤ G(w_H)` (here `G(w_H) = u(w_H) − u(b)`). -/
theorem exercise_23_3_a_exists {u : ℝ → ℝ} {β wL wH b : ℝ} (hle : wL ≤ wH)
    (hu : ContinuousOn u (Set.Icc wL wH)) (hL : wo_G u β wL wH b wL ≤ 0)
    (hH : 0 ≤ wo_G u β wL wH b wH) :
    (∃ wb ∈ Set.Icc wL wH, wo_G u β wL wH b wb = 0) ∧ wo_G u β wL wH b wH = u wH - u b := by
  refine ⟨?_, by simp [wo_G]⟩
  obtain ⟨wb, hwb, h⟩ := intermediate_value_Icc hle (wo_G_continuousOn hle hu) ⟨hL, hH⟩
  exact ⟨wb, hwb, h⟩

/-- LS, Exercise 23.3(a) with finitely many offers, by Sargent and Stachurski's McCall model: if
the utility of offer `w` is `u(o(w))` with `u` strictly increasing and the flow utility while
searching is `u(b)` (so the `JobSearch` model has `wage = u ∘ o`, `c = u(b)`), then a policy is
optimal iff it accepts exactly the offers with `o(w) ≥ ŵ`, where `u(ŵ)` is the reservation
utility `(1 − β)h*`. -/
theorem exercise_23_3_a_discrete {W : Type*} [Fintype W] (m : SargentStachurski.JobSearch.Model W)
    {u : ℝ → ℝ} (o : W → ℝ) (hum : StrictMono u) (hw : ∀ w, m.wage w = u (o w)) {wh : ℝ}
    (hwh : u wh = m.reservationWage) (σ : SargentStachurski.JobSearch.Model.Policy W) :
    m.IsGreedy m.vstar σ ↔ ∀ w, σ w = true ↔ wh ≤ o w := by
  rw [m.isGreedy_vstar_iff]
  refine forall_congr' fun w => ?_
  rw [hw, ← hwh, hum.le_iff_le]

/-- LS, Exercise 23.3(a): a higher benefit raises the reservation utility (Sargent and
Stachurski's comparative static, applied with `c = u(b)`). -/
theorem exercise_23_3_a_discrete_mono {W : Type*} [Fintype W]
    (m m' : SargentStachurski.JobSearch.Model W) (hw : m.wage = m'.wage) (hφ : m.φ = m'.φ)
    (hβ : m.β = m'.β) (hc : m.c ≤ m'.c) : m.reservationWage ≤ m'.reservationWage :=
  m.reservationWage_le_of_c_le m' hw hφ hβ hc

/-- The full-information Lagrangian of Exercise 23.3(b): the agency chooses consumption `c`, the
reservation wage `x` and the continuation value `V^u`; the worker stays unemployed with
probability `F(x)`. -/
noncomputable def ex_wbLagr (β wL wH V θ : ℝ) (u C : ℝ → ℝ) (c x Vu : ℝ) : ℝ :=
  c + β * wo_F wL wH x * C Vu -
    θ * (u c + β * (wo_F wL wH x * Vu + wo_E u β wL wH x) - V)

/-- LS, Exercise 23.3(b): the first-order conditions under full information. At an interior
reservation wage `x ∈ (w_L, w_H)`, the derivatives of the Lagrangian in `c`, `x`, `V^u` vanish
iff `θ = 1/u′(c)`, `C(V^u) = θ[V^u − u(x)/(1 − β)]` and `C′(V^u) = θ`. -/
theorem exercise_23_3_b_foc {u C : ℝ → ℝ} {β wL wH V θ c x Vu du dC : ℝ} (hlt : wL < wH)
    (hβ0 : β ≠ 0) (hβ1 : β < 1) (hu : ContinuousOn u (Set.Icc wL wH)) (hx : x ∈ Set.Ioo wL wH)
    (huc : HasDerivAt u du c) (hdu : du ≠ 0) (hC : HasDerivAt C dC Vu) :
    HasDerivAt (fun y => ex_wbLagr β wL wH V θ u C y x Vu) (1 - θ * du) c ∧
      HasDerivAt (fun y => ex_wbLagr β wL wH V θ u C c y Vu)
        (1 / (wH - wL) * (β * C Vu) -
          θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL))))) x ∧
      HasDerivAt (fun y => ex_wbLagr β wL wH V θ u C c x y)
        (β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x)) Vu ∧
      (1 - θ * du = 0 ↔ θ = 1 / du) ∧
      (1 / (wH - wL) * (β * C Vu) -
          θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)))) = 0 ↔
        C Vu = θ * (Vu - u x / (1 - β))) ∧
      (β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x) = 0 ↔ dC = θ) := by
  have hD : wH - wL ≠ 0 := by linarith
  have hb : 1 - β ≠ 0 := by linarith
  have hF : wo_F wL wH x ≠ 0 := by
    unfold wo_F
    exact div_ne_zero (by linarith [hx.1]) hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id c).add_const (β * wo_F wL wH x * C Vu)).sub
      ((huc.add_const (β * (wo_F wL wH x * Vu + wo_E u β wL wH x) - V)).const_mul θ)
    convert h using 1
    funext y
    simp only [ex_wbLagr, id, Pi.sub_apply]
    ring
  · have h := (((wo_F_hasDerivAt wL wH x).mul_const (β * C Vu)).const_add c).sub
      (((((wo_F_hasDerivAt wL wH x).mul_const Vu).add (wo_E_hasDerivAt (β := β) hu hx)).const_mul
        β).const_add (u c) |>.sub_const V |>.const_mul θ)
    convert h using 1
    funext y
    simp only [ex_wbLagr, Pi.sub_apply, Pi.add_apply]
    ring
  · have h := ((hC.const_mul (β * wo_F wL wH x)).const_add c).sub
      ((((hasDerivAt_id Vu).const_mul (β * wo_F wL wH x)).add_const
        (u c + β * wo_E u β wL wH x - V)).const_mul θ)
    convert h using 1
    · funext y
      simp only [ex_wbLagr, id, Pi.sub_apply]
      ring
    · ring
  · constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  · have e : 1 / (wH - wL) * (β * C Vu) -
        θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)))) =
        β / (wH - wL) * (C Vu - θ * (Vu - u x / (1 - β))) := by
      field_simp
      ring
    rw [e, mul_eq_zero, sub_eq_zero]
    have : β / (wH - wL) ≠ 0 := div_ne_zero hβ0 hD
    simp [this]
  · have e : β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x) = β * wo_F wL wH x * (dC - θ) := by
      ring
    rw [e, mul_eq_zero, sub_eq_zero]
    simp [hβ0, hF]

/-- LS, Exercise 23.3(b): under full information `V^u = V` (envelope condition, (b)'s first-order
condition for `V^u` and strict convexity of `C`), and when the scheme is costly the agency sets a
reservation wage below the worker's own: `u(x)/(1 − β) < V^u`, while a worker with continuation
value `V^u` would accept only offers with `u(w)/(1 − β) ≥ V^u`. -/
theorem exercise_23_3_b {S : Set ℝ} {C dC u : ℝ → ℝ} {β V Vu θ x : ℝ}
    (hC : StrictConvexOn ℝ S C) (hd : ∀ y ∈ S, HasDerivAt C (dC y) y) (hV : V ∈ S)
    (hVu : Vu ∈ S) (henv : dC V = θ) (hfoc : dC Vu = θ) (hθ : 0 < θ)
    (hres : C Vu = θ * (Vu - u x / (1 - β))) (hcost : 0 < C Vu) :
    Vu = V ∧ u x / (1 - β) < Vu := by
  refine ⟨ui_fi_Vu_eq_V hC hd hV hVu henv hfoc, ?_⟩
  rw [hres] at hcost
  have := pos_of_mul_pos_right hcost hθ.le
  linarith

/-- LS, Exercise 23.3(b): under full information consumption and the reservation wage are
constant over the spell. -/
theorem exercise_23_3_b_constant {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β wL wH : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hdupos : ∀ y ∈ U, 0 < du y) (hum : StrictMonoOn u (Set.Icc wL wH)) (hβ1 : β < 1)
    (V c x θ : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U) (hx : ∀ t, x t ∈ Set.Icc wL wH)
    (hθdef : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (hfoc : ∀ t, dC (V (t + 1)) = θ t)
    (hres : ∀ t, C (V (t + 1)) = θ t * (V (t + 1) - u (x t) / (1 - β))) :
    ∀ t, V t = V 0 ∧ c t = c 0 ∧ x t = x 0 := by
  have hVc : ∀ t, V t = V 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih => rw [← ih]; exact ui_fi_Vu_eq_V hC hdC (hV n) (hV (n + 1)) (henv n) (hfoc n)
  have hθ : ∀ t, θ t = θ 0 := fun t => by rw [← henv t, ← henv 0, hVc t]
  have hθ0 : θ 0 ≠ 0 := by rw [hθdef 0]; exact (one_div_pos.2 (hdupos _ (hc 0))).ne'
  intro t
  refine ⟨hVc t, ui_eq_of_inv_deriv_eq hu hdu (hc t) (hc 0) (by rw [← hθdef, ← hθdef, hθ t]), ?_⟩
  have h1 := hres t
  have h2 := hres 0
  rw [hVc (t + 1), hθ t] at h1
  rw [hVc 1] at h2
  have h3 := mul_left_cancel₀ hθ0 (h1.symm.trans h2)
  have hb : 1 - β ≠ 0 := by linarith
  have h4 : u (x t) = u (x 0) := by
    have : u (x t) / (1 - β) = u (x 0) / (1 - β) := by linarith
    rwa [div_left_inj' hb] at this
  exact hum.injOn (hx t) (hx 0) h4

/-- The asymmetric-information Lagrangian of Exercise 23.3(c): the worker sets his own
reservation wage, `u(x) = (1 − β)V^u`, with multiplier `η`. -/
noncomputable def ex_wcLagr (β wL wH V θ η : ℝ) (u C : ℝ → ℝ) (c x Vu : ℝ) : ℝ :=
  ex_wbLagr β wL wH V θ u C c x Vu - η * (u x - (1 - β) * Vu)

/-- LS, Exercise 23.3(c): the first-order conditions in `x` and `V^u` with hidden offers: the
derivatives are those of (b) minus `ηu′(x)` and plus `η(1 − β)`; the second vanishes iff
`C′(V^u) = θ − η(1 − β)/(βF(x))`. -/
theorem exercise_23_3_c_foc {u C : ℝ → ℝ} {β wL wH V θ η c x Vu dux dC : ℝ} (hlt : wL < wH)
    (hβ0 : β ≠ 0) (hu : ContinuousOn u (Set.Icc wL wH)) (hx : x ∈ Set.Ioo wL wH)
    (hux : HasDerivAt u dux x) (hC : HasDerivAt C dC Vu) :
    HasDerivAt (fun y => ex_wcLagr β wL wH V θ η u C c y Vu)
        (1 / (wH - wL) * (β * C Vu) -
          θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)))) - η * dux) x ∧
      HasDerivAt (fun y => ex_wcLagr β wL wH V θ η u C c x y)
        (β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x) + η * (1 - β)) Vu ∧
      (β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x) + η * (1 - β) = 0 ↔
        dC = θ - η * (1 - β) / (β * wo_F wL wH x)) := by
  have hD : wH - wL ≠ 0 := by linarith
  have hF : wo_F wL wH x ≠ 0 := by
    unfold wo_F
    exact div_ne_zero (by linarith [hx.1]) hD
  refine ⟨?_, ?_, ?_⟩
  · have hF' := (wo_F_hasDerivAt wL wH x)
    have hE := wo_E_hasDerivAt (β := β) hu hx
    have h := ((((hF'.mul_const (β * C Vu)).const_add c).sub
      (((((hF'.mul_const Vu).add hE).const_mul β).const_add (u c)).sub_const V |>.const_mul θ))).sub
      ((hux.sub_const ((1 - β) * Vu)).const_mul η)
    convert h using 1
    funext y
    simp only [ex_wcLagr, ex_wbLagr, Pi.sub_apply, Pi.add_apply]
    ring
  · have h := (((hC.const_mul (β * wo_F wL wH x)).const_add c).sub
      ((((hasDerivAt_id Vu).const_mul (β * wo_F wL wH x)).add_const
        (u c + β * wo_E u β wL wH x - V)).const_mul θ)).sub
      ((((hasDerivAt_id Vu).const_mul (1 - β)).const_sub (u x)).const_mul η)
    convert h using 1
    · funext y
      simp only [ex_wcLagr, ex_wbLagr, id, Pi.sub_apply]
      ring
    · ring
  · have hk : β * wo_F wL wH x ≠ 0 := mul_ne_zero hβ0 hF
    have e : θ - η * (1 - β) / (β * wo_F wL wH x) =
        (θ * (β * wo_F wL wH x) - η * (1 - β)) / (β * wo_F wL wH x) := by
      field_simp
    rw [e, eq_div_iff hk]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

/-- LS, Exercise 23.3(c): with hidden offers the incentive constraint `u(x) = (1 − β)V^u` kills the
`θ` term of the first-order condition for `x`, leaving `βC(V^u)/(w_H − w_L) = ηu′(x)`; a costly
scheme `C(V^u) > 0` therefore has `η > 0`. -/
theorem exercise_23_3_c_eta_pos {u C : ℝ → ℝ} {β wL wH θ η x Vu dux : ℝ} (hlt : wL < wH)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hdux : 0 < dux) (hcost : 0 < C Vu)
    (hIC : u x = (1 - β) * Vu)
    (hfoc : 1 / (wH - wL) * (β * C Vu) -
      θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)))) - η * dux = 0) :
    0 < η := by
  have hD : 0 < wH - wL := by linarith
  have hb : 0 < 1 - β := by linarith
  have h0 : 1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)) = 0 := by
    rw [hIC]
    field_simp
    ring
  rw [h0, mul_zero, mul_zero, sub_zero] at hfoc
  have hpos : 0 < 1 / (wH - wL) * (β * C Vu) := by positivity
  have : 0 < η * dux := by linarith
  exact pos_of_mul_pos_left this hdux.le

/-- LS, Exercise 23.3(c): "the optimal time profile of the unemployed worker's consumption".
Along a spell with the envelope condition, the first-order condition for `V^u` of
`exercise_23_3_c_foc`, `η_t > 0` (`exercise_23_3_c_eta_pos`) and the incentive constraint
`u(x_t) = (1 − β)V_{t+1}`, with `C` convex, `u` strictly concave in consumption and strictly
increasing on the offers: promised values, consumption and the reservation wage all fall
strictly. -/
theorem exercise_23_3_c_duration {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β wL wH : ℝ}
    (hC : ConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hdupos : ∀ y ∈ U, 0 < du y) (hum : StrictMonoOn u (Set.Icc wL wH)) (hβ0 : 0 < β)
    (hβ1 : β < 1) (V c x θ η : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U)
    (hx : ∀ t, x t ∈ Set.Icc wL wH) (hθdef : ∀ t, θ t = 1 / du (c t))
    (henv : ∀ t, dC (V t) = θ t)
    (hfoc : ∀ t, dC (V (t + 1)) = θ t - η t * (1 - β) / (β * wo_F wL wH (x t)))
    (hη : ∀ t, 0 < η t) (hF : ∀ t, 0 < wo_F wL wH (x t))
    (hIC : ∀ t, u (x t) = (1 - β) * V (t + 1)) :
    ∀ t, V (t + 1) < V t ∧ c (t + 1) < c t ∧ x (t + 1) < x t := by
  have hb : 0 < 1 - β := by linarith
  have hstep : ∀ t, dC (V (t + 1)) < dC (V t) := by
    intro t
    rw [hfoc t, henv t]
    have : 0 < η t * (1 - β) / (β * wo_F wL wH (x t)) :=
      div_pos (mul_pos (hη t) hb) (mul_pos hβ0 (hF t))
    linarith
  have hVd : ∀ t, V (t + 1) < V t := fun t => ui_lt_of_deriv_lt hC hdC (hV _) (hV _) (hstep t)
  intro t
  refine ⟨hVd t, ?_, ?_⟩
  · have h := hstep t
    rw [henv, henv, hθdef, hθdef] at h
    exact ui_lt_of_inv_deriv_lt hu hdu hdupos (hc _) (hc _) h
  · have h : u (x (t + 1)) < u (x t) := by
      rw [hIC, hIC]
      exact mul_lt_mul_of_pos_left (hVd (t + 1)) hb
    exact (hum.lt_iff_lt (hx _) (hx _)).1 h

/-- Non-vacuity of `exercise_23_3_c_duration`: `u = log`, `β = 1/2`, offers uniform on `[1, 2]`,
`C = exp`, `V_t = 1/(t + 1)`, `x_t = e^{V_{t+1}/2}`, `c_t = θ_t = e^{V_t}` and
`η_t = (e^{V_t} − e^{V_{t+1}})(x_t − 1)` satisfy every hypothesis. -/
theorem exercise_23_3_c_instance :
    let V : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1)
    let x : ℕ → ℝ := fun t => Real.exp (V (t + 1) / 2)
    let η : ℕ → ℝ := fun t => (Real.exp (V t) - Real.exp (V (t + 1))) * (x t - 1)
    StrictMonoOn Real.log (Set.Icc 1 2) ∧ ∀ t : ℕ, x t ∈ Set.Icc (1 : ℝ) 2 ∧
      Real.exp (V t) ∈ Set.Ioi (0 : ℝ) ∧ Real.exp (V t) = 1 / (Real.exp (V t))⁻¹ ∧
      Real.exp (V (t + 1)) = Real.exp (V t) - η t * (1 - 1 / 2) / (1 / 2 * wo_F 1 2 (x t)) ∧
      0 < η t ∧ 0 < wo_F 1 2 (x t) ∧ Real.log (x t) = (1 - 1 / 2) * V (t + 1) := by
  intro V x η
  have hVpos : ∀ t, 0 < V t := fun t => by
    change 0 < 1 / ((t : ℝ) + 1)
    positivity
  have hVle : ∀ t, V (t + 1) ≤ 1 / 2 := by
    intro t
    change 1 / (((t + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  have hVlt : ∀ t, V (t + 1) < V t := by
    intro t
    change 1 / (((t + 1 : ℕ) : ℝ) + 1) < 1 / ((t : ℝ) + 1)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  have hx1 : ∀ t, 1 < x t := fun t => by
    change 1 < Real.exp (V (t + 1) / 2)
    exact Real.one_lt_exp_iff.2 (by linarith [hVpos (t + 1)])
  have hx2 : ∀ t, x t ≤ 2 := by
    intro t
    change Real.exp (V (t + 1) / 2) ≤ 2
    have h2 : Real.exp (V (t + 1) / 2) ≤ Real.exp (Real.log 2) :=
      Real.exp_le_exp.2 (by linarith [hVle t, Real.log_two_gt_d9])
    rwa [Real.exp_log (by norm_num)] at h2
  refine ⟨Real.strictMonoOn_log.mono fun y hy => lt_of_lt_of_le one_pos hy.1, fun t => ?_⟩
  have hF : wo_F 1 2 (x t) = x t - 1 := by unfold wo_F; norm_num
  have hηpos : 0 < η t :=
    mul_pos (by linarith [Real.exp_lt_exp.2 (hVlt t)]) (by linarith [hx1 t])
  refine ⟨⟨(hx1 t).le, hx2 t⟩, Real.exp_pos _, by simp, ?_, hηpos, by rw [hF]; linarith [hx1 t],
    ?_⟩
  · rw [hF]
    have : x t - 1 ≠ 0 := by linarith [hx1 t]
    change Real.exp (V (t + 1)) = Real.exp (V t) -
      (Real.exp (V t) - Real.exp (V (t + 1))) * (x t - 1) * (1 - 1 / 2) / (1 / 2 * (x t - 1))
    field_simp
    ring
  · change Real.log (Real.exp (V (t + 1) / 2)) = _
    rw [Real.log_exp]
    ring

/-! ## Exercise 23.4 -/

/-- The full-information Lagrangian of Exercise 23.4: the agency also chooses the tax `τ` paid
by the worker once employed, who then consumes `w − τ` forever. -/
noncomputable def ex_fullTaxLagr (β V θ w : ℝ) (u p C : ℝ → ℝ) (c a τ Vu : ℝ) : ℝ :=
  c + β * ((1 - p a) * C Vu - p a * τ / (1 - β)) -
    θ * (u c - a + β * (p a * (u (w - τ) / (1 - β)) + (1 - p a) * Vu) - V)

/-- LS, Exercise 23.4(a), p. 1007: the Bellman equation is
`C(V) = min_{c, a, τ, V^u} {c + β[(1 − p(a))C(V^u) − p(a)τ/(1 − β)]}` subject to
`V ≤ u(c) − a + β[p(a)u(w − τ)/(1 − β) + (1 − p(a))V^u]`. Its Lagrangian is the full-information
Lagrangian with `V^e = u(w − τ)/(1 − β)` less the tax revenue, so the conditions for `c`, `a`,
`V^u` are (23.2.7a)–(23.2.7c); the derivative in `τ` is
`−βp(a)/(1 − β) + θβp(a)u′(w − τ)/(1 − β)`, which vanishes iff `θ = 1/u′(w − τ)`. -/
theorem exercise_23_4_a {β V θ w c a τ Vu du : ℝ} {u p C : ℝ → ℝ} (hβ1 : β < 1)
    (hu : HasDerivAt u du (w - τ)) (hdu : du ≠ 0) (hk : β * p a ≠ 0) :
    ex_fullTaxLagr β V θ w u p C c a τ Vu =
        ui_fiLagr β (u (w - τ) / (1 - β)) V θ u p C c a Vu - β * p a * τ / (1 - β) ∧
      HasDerivAt (fun t => ex_fullTaxLagr β V θ w u p C c a t Vu)
        (-(β * p a / (1 - β)) + θ * (β * p a / (1 - β) * du)) τ ∧
      (-(β * p a / (1 - β)) + θ * (β * p a / (1 - β) * du) = 0 ↔ θ = 1 / du) := by
  have hb : 1 - β ≠ 0 := by linarith
  have hk' : β * p a / (1 - β) ≠ 0 := div_ne_zero hk hb
  refine ⟨?_, ?_, ?_⟩
  · simp only [ex_fullTaxLagr, ui_fiLagr]
    ring
  · have hcomp : HasDerivAt (fun t => u (w - t)) (-du) τ := by
      have := HasDerivAt.comp τ (h₂ := u) hu ((hasDerivAt_id τ).const_sub w)
      rw [mul_neg_one] at this
      exact this
    have h := (((hasDerivAt_id τ).const_mul (β * p a / (1 - β))).const_sub
      (c + β * (1 - p a) * C Vu)).sub (((hcomp.const_mul (β * p a / (1 - β))).const_add
        (u c - a + β * (1 - p a) * Vu - V)).const_mul θ)
    convert h using 1
    · funext t
      simp only [ex_fullTaxLagr, id, Pi.sub_apply]
      ring
    · ring
  · constructor
    · intro h
      have : β * p a / (1 - β) * (θ * du - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hk'
      · field_simp
        linarith
    · intro h
      rw [h]
      field_simp
      ring

/-- LS, Exercise 23.4: full insurance. The first-order conditions `θ = 1/u′(c)` and
`θ = 1/u′(w − τ)` give `c = w − τ` (consumption fully smoothed across employment states), and the
envelope condition with `C′(V^u) = θ` gives `V^u = V`. -/
theorem exercise_23_4_smoothing {S U : Set ℝ} {C dC u du : ℝ → ℝ} {w τ c θ V Vu : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y) (hc : c ∈ U)
    (hτ : w - τ ∈ U) (hV : V ∈ S) (hVu : Vu ∈ S) (hθc : θ = 1 / du c)
    (hθτ : θ = 1 / du (w - τ)) (henv : dC V = θ) (hfoc : dC Vu = θ) : c = w - τ ∧ Vu = V :=
  ⟨ui_eq_of_inv_deriv_eq hu hdu hc hτ (hθc.symm.trans hθτ), ui_fi_Vu_eq_V hC hdC hV hVu henv hfoc⟩

/-! ## Exercise 23.5 -/

/-- LS, Exercise 23.5(a), p. 1008: with two effort levels `{0, a}`, the incentive constraint
`u(c) − a + β[π(a)V^e + (1 − π(a))V^u] ≥ u(c) + β[π(0)V^e + (1 − π(0))V^u]` is equivalent to
`β(π(a) − π(0))(V^e − V^u) ≥ a`, and, when `β(π(a) − π(0)) > 0`, to
`V^u ≤ V̄ = V^e − a/(β(π(a) − π(0)))`: it bounds the continuation value and does not involve `c`. -/
theorem exercise_23_5_a {β πa π0 a Ve Vu uc : ℝ} :
    (uc + β * (π0 * Ve + (1 - π0) * Vu) ≤ uc - a + β * (πa * Ve + (1 - πa) * Vu) ↔
      a ≤ β * (πa - π0) * (Ve - Vu)) ∧
      (0 < β * (πa - π0) → (a ≤ β * (πa - π0) * (Ve - Vu) ↔ Vu ≤ Ve - a / (β * (πa - π0)))) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun hk => ?_⟩
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hk]
  constructor <;> intro h <;> linarith

/-- The Lagrangian of Exercise 23.5(b): the full-information Lagrangian with `p ≡ π(a)` less
`ν[β(π(a) − π(0))(V^e − V^u) − a]`. -/
def ex_twoLagr (β πa π0 a Ve V θ ν : ℝ) (u C : ℝ → ℝ) (c Vu : ℝ) : ℝ :=
  ui_fiLagr β Ve V θ u (fun _ => πa) C c a Vu - ν * (β * (πa - π0) * (Ve - Vu) - a)

/-- LS, Exercise 23.5(b): the first-order conditions. The derivative in `c` vanishes iff
`θ = 1/u′(c)`, and the derivative in `V^u`, `β(1 − π(a))(C′(V^u) − θ) + νβ(π(a) − π(0))`,
vanishes iff `C′(V^u) = θ − ν(π(a) − π(0))/(1 − π(a))`. -/
theorem exercise_23_5_b_foc {β πa π0 a Ve V θ ν c Vu du dC : ℝ} {u C : ℝ → ℝ}
    (huc : HasDerivAt u du c) (hdu : du ≠ 0) (hC : HasDerivAt C dC Vu) (hβ : β ≠ 0)
    (hπ1 : πa ≠ 1) :
    HasDerivAt (fun y => ex_twoLagr β πa π0 a Ve V θ ν u C y Vu) (1 - θ * du) c ∧
      (1 - θ * du = 0 ↔ θ = 1 / du) ∧
      HasDerivAt (fun y => ex_twoLagr β πa π0 a Ve V θ ν u C c y)
        (β * (1 - πa) * (dC - θ) + ν * (β * (πa - π0))) Vu ∧
      (β * (1 - πa) * (dC - θ) + ν * (β * (πa - π0)) = 0 ↔
        dC = θ - ν * ((πa - π0) / (1 - πa))) := by
  have hb : 1 - πa ≠ 0 := sub_ne_zero.2 (Ne.symm hπ1)
  have hk : β * (1 - πa) ≠ 0 := mul_ne_zero hβ hb
  obtain ⟨h1, e1⟩ := eq_23_2_7a (β := β) (Ve := Ve) (V := V) (θ := θ) (a := a) (Vu := Vu)
    (p := fun _ => πa) (C := C) huc hdu
  obtain ⟨h3, -⟩ := eq_23_2_7c (Ve := Ve) (V := V) (θ := θ) (c := c) (a := a) (u := u)
    (p := fun _ => πa) hC hk
  refine ⟨by simpa [ex_twoLagr] using h1.sub_const (ν * (β * (πa - π0) * (Ve - Vu) - a)), e1,
    ?_, ?_⟩
  · have h := h3.sub ((((hasDerivAt_id Vu).const_mul (-(β * (πa - π0)))).add_const
      (β * (πa - π0) * Ve - a)).const_mul ν)
    convert h using 1
    · funext y
      simp only [ex_twoLagr, id, Pi.sub_apply]
      ring
    · ring
  · have e : θ - ν * ((πa - π0) / (1 - πa)) =
        (β * (1 - πa) * θ - ν * (β * (πa - π0))) / (β * (1 - πa)) := by
      field_simp
    rw [e, eq_div_iff hk]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

/-- LS, Exercise 23.5(b): if the incentive multiplier is positive, `C′(V^u) < C′(V)`, so
`V^u < V` and next period's consumption is lower: benefits decline. -/
theorem exercise_23_5_b {S U : Set ℝ} {C dC u du : ℝ → ℝ} {πa π0 V Vu θ θ' ν c c' : ℝ}
    (hC : ConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hdupos : ∀ y ∈ U, 0 < du y) (hV : V ∈ S) (hVu : Vu ∈ S) (hc : c ∈ U) (hc' : c' ∈ U)
    (hπ : π0 < πa) (hπ1 : πa < 1) (hν : 0 < ν) (hθ : θ = 1 / du c) (henv : dC V = θ)
    (hfoc : dC Vu = θ - ν * ((πa - π0) / (1 - πa))) (hθ' : θ' = 1 / du c') (henv' : dC Vu = θ') :
    Vu < V ∧ c' < c := by
  have hlt : dC Vu < dC V := by
    rw [hfoc, henv]
    have : 0 < ν * ((πa - π0) / (1 - πa)) := mul_pos hν (div_pos (by linarith) (by linarith))
    linarith
  refine ⟨ui_lt_of_deriv_lt hC hdC hVu hV hlt, ?_⟩
  rw [henv', hθ', henv, hθ] at hlt
  exact ui_lt_of_inv_deriv_lt hu hdu hdupos hc' hc hlt

/-- LS, Exercise 23.5(b), corrected: benefits fall at most once. Since the incentive constraint is
`V^u ≤ V̄` and does not involve consumption, along a spell satisfying the envelope condition,
the first-order condition `C′(V_{t+1}) = θ_t − ν_tκ` (`κ = (π(a) − π(0))/(1 − π(a)) > 0`), the
constraint and complementary slackness, with `C` strictly convex: the multiplier is zero from
period 1 on, the promised value and consumption are constant from period 1 on, `c_1 ≤ c_0`, and
`c_1 < c_0` iff `ν_0 > 0`. "Benefits decline as the duration of unemployment grows" holds only in
this weak sense. -/
theorem exercise_23_5_b_once {S U : Set ℝ} {C dC u du : ℝ → ℝ} {κ Vbar : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hdupos : ∀ y ∈ U, 0 < du y) (hκ : 0 < κ) (V c θ ν : ℕ → ℝ) (hV : ∀ t, V t ∈ S)
    (hc : ∀ t, c t ∈ U) (hθ : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (hfoc : ∀ t, dC (V (t + 1)) = θ t - ν t * κ) (hν : ∀ t, 0 ≤ ν t)
    (hcs : ∀ t, ν t * (Vbar - V (t + 1)) = 0) (hIC : ∀ t, V (t + 1) ≤ Vbar) :
    (∀ t, 1 ≤ t → V t = V 1 ∧ c t = c 1) ∧ c 1 ≤ c 0 ∧ (c 1 < c 0 ↔ 0 < ν 0) := by
  have hν0 : ∀ t, 1 ≤ t → ν t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < ν t := lt_of_le_of_ne (hν t) (Ne.symm hne)
    have hbind : V (t + 1) = Vbar := by
      rcases mul_eq_zero.1 (hcs t) with h | h
      · exact absurd h hne
      · linarith
    have hlt : dC (V (t + 1)) < dC (V t) := by
      rw [hfoc, henv]
      have := mul_pos hpos hκ
      linarith
    have h1 := ui_lt_of_deriv_lt hC.convexOn hdC (hV _) (hV _) hlt
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have := hIC k
    linarith
  have hstep : ∀ t, 1 ≤ t → V (t + 1) = V t := fun t ht =>
    ui_fi_Vu_eq_V hC hdC (hV t) (hV (t + 1)) (henv t) (by rw [hfoc, hν0 t ht]; ring)
  have hVc : ∀ t, 1 ≤ t → V t = V 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstep n hn, ih]
  have hθ10 : θ 1 = θ 0 - ν 0 * κ := by rw [← henv 1, hfoc 0]
  refine ⟨fun t ht => ⟨hVc t ht, ui_eq_of_inv_deriv_eq hu hdu (hc t) (hc 1)
    (by rw [← hθ, ← hθ, ← henv, ← henv, hVc t ht])⟩, ?_, ?_⟩
  · refine ui_le_of_inv_deriv_le hu hdu hdupos (hc 1) (hc 0) ?_
    rw [← hθ, ← hθ, hθ10]
    have := mul_nonneg (hν 0) hκ.le
    linarith
  · constructor
    · intro hlt
      by_contra hn
      have h0 : ν 0 = 0 := le_antisymm (not_lt.1 hn) (hν 0)
      have : c 1 = c 0 := ui_eq_of_inv_deriv_eq hu hdu (hc 1) (hc 0)
        (by rw [← hθ, ← hθ, hθ10, h0]; ring)
      linarith
    · intro hpos
      refine ui_lt_of_inv_deriv_lt hu hdu hdupos (hc 1) (hc 0) ?_
      rw [← hθ, ← hθ, hθ10]
      have := mul_pos hpos hκ
      linarith

/-- Non-vacuity of `exercise_23_5_b_once`, and the single drop: `C(V) = V²/2`, `u = log`,
`κ = 1`, `V̄ = 1`, `V_t = c_t = θ_t` equal to `2` at `t = 0` and `1` afterwards, `ν_0 = 1`,
`ν_t = 0` for `t ≥ 1`; consumption falls from `2` to `1` and then stays at `1`. -/
theorem exercise_23_5_b_instance :
    let c : ℕ → ℝ := fun t => if t = 0 then 2 else 1
    let ν : ℕ → ℝ := fun t => if t = 0 then 1 else 0
    StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2 / 2) ∧
      (∀ x ∈ (Set.univ : Set ℝ), HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x) ∧
      (∀ t, c t ∈ Set.Ioi (0 : ℝ) ∧ c t = 1 / (c t)⁻¹ ∧ c (t + 1) = c t - ν t * 1 ∧
        0 ≤ ν t ∧ ν t * (1 - c (t + 1)) = 0 ∧ c (t + 1) ≤ 1) ∧ c 1 < c 0 ∧ c 2 = c 1 := by
  intro c ν
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
    intro x
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1
    simp
  refine ⟨?_, fun x _ => hd x, fun t => ?_, by simp [c], by simp [c]⟩
  · refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) ?_
    intro x y hxy
    rw [(hd x).deriv, (hd y).deriv]
    exact hxy
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp [c, ν]
      norm_num
    · have h1 : t ≠ 0 := Nat.pos_iff_ne_zero.1 h
      simp [c, ν, h1]

/-- LS, Exercise 23.5(c): if `π(a) = π(0)`, the incentive constraint `β(π(a) − π(0))(V^e − V^u)
≥ a` fails for every `V^u` since `a > 0`: no contract induces search. With no effort to induce
(`ν = 0`), the first-order and envelope conditions give `V^u = V` and constant benefits. -/
theorem exercise_23_5_c {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β πa π0 a Ve κ V Vu θ θ' c c' : ℝ}
    (hπ : πa = π0) (ha : 0 < a) (hC : StrictConvexOn ℝ S C)
    (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y) (hu : StrictConcaveOn ℝ U u)
    (hdu : ∀ y ∈ U, HasDerivAt u (du y) y) (hV : V ∈ S) (hVu : Vu ∈ S) (hc : c ∈ U)
    (hc' : c' ∈ U) (hθ : θ = 1 / du c) (henv : dC V = θ) (hfoc : dC Vu = θ - 0 * κ)
    (hθ' : θ' = 1 / du c') (henv' : dC Vu = θ') :
    ¬ a ≤ β * (πa - π0) * (Ve - Vu) ∧ Vu = V ∧ c' = c := by
  refine ⟨?_, ui_fi_Vu_eq_V hC hdC hV hVu henv (by rw [hfoc]; ring), ?_⟩
  · rw [hπ, sub_self, mul_zero, zero_mul]
    exact not_le.2 ha
  · exact ui_eq_of_inv_deriv_eq hu hdu hc' hc (by rw [← hθ', ← hθ, ← henv', hfoc]; ring)

/-- The Lagrangian of Exercise 23.5(d): the agency also sets the tax `τ`, so the value of
employment is `u(w − τ)/(1 − β)` and enters both promise keeping and the incentive constraint. -/
noncomputable def ex_twoTaxLagr (β πa π0 a V θ ν w : ℝ) (u C : ℝ → ℝ) (c τ Vu : ℝ) : ℝ :=
  c + β * ((1 - πa) * C Vu - πa * τ / (1 - β)) -
    θ * (u c - a + β * (πa * (u (w - τ) / (1 - β)) + (1 - πa) * Vu) - V) -
    ν * (β * (πa - π0) * (u (w - τ) / (1 - β) - Vu) - a)

/-- LS, Exercise 23.5(d), p. 1008: the Bellman equation with a tax is
`C(V) = min {c + β[(1 − π(a))C(V^u) − π(a)τ/(1 − β)]}` subject to promise keeping with
`V^e = u(w − τ)/(1 − β)` and the incentive constraint `β(π(a) − π(0))(u(w − τ)/(1 − β) − V^u) ≥ a`
(the equivalence is `exercise_23_5_a` with this `V^e`). The derivative of the Lagrangian in `τ`
vanishes iff `1/u′(w − τ) = θ + ν(π(a) − π(0))/π(a)`. -/
theorem exercise_23_5_d {β πa π0 a V θ ν w c τ Vu du : ℝ} {u C : ℝ → ℝ} (hβ0 : β ≠ 0)
    (hβ1 : β < 1) (hπa : πa ≠ 0) (hu : HasDerivAt u du (w - τ)) (hdu : du ≠ 0) :
    HasDerivAt (fun t => ex_twoTaxLagr β πa π0 a V θ ν w u C c t Vu)
        (-(β * πa / (1 - β)) + θ * (β * πa / (1 - β) * du) +
          ν * (β * (πa - π0) / (1 - β) * du)) τ ∧
      (-(β * πa / (1 - β)) + θ * (β * πa / (1 - β) * du) +
          ν * (β * (πa - π0) / (1 - β) * du) = 0 ↔
        1 / du = θ + ν * ((πa - π0) / πa)) := by
  have hb : 1 - β ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have hcomp : HasDerivAt (fun t => u (w - t)) (-du) τ := by
      have := HasDerivAt.comp τ (h₂ := u) hu ((hasDerivAt_id τ).const_sub w)
      rw [mul_neg_one] at this
      exact this
    have h := ((((hasDerivAt_id τ).const_mul (β * πa / (1 - β))).const_sub
      (c + β * (1 - πa) * C Vu)).sub (((hcomp.const_mul (β * πa / (1 - β))).const_add
        (u c - a + β * (1 - πa) * Vu - V)).const_mul θ)).sub
      (((hcomp.const_mul (β * (πa - π0) / (1 - β))).sub_const
        (β * (πa - π0) * Vu + a)).const_mul ν)
    convert h using 1
    · funext t
      simp only [ex_twoTaxLagr, id, Pi.sub_apply]
      ring
    · ring
  · have e1 : -(β * πa / (1 - β)) + θ * (β * πa / (1 - β) * du) +
        ν * (β * (πa - π0) / (1 - β) * du) =
        β / (1 - β) * (du * (θ * πa + ν * (πa - π0)) - πa) := by ring
    have e2 : θ + ν * ((πa - π0) / πa) = (θ * πa + ν * (πa - π0)) / πa := by
      field_simp
    have hk : β / (1 - β) ≠ 0 := div_ne_zero hβ0 hb
    rw [e1, e2, mul_eq_zero, div_eq_div_iff hdu hπa]
    constructor
    · rintro (h | h)
      · exact absurd h hk
      · linarith
    · intro h
      right
      linarith

/-- LS, Exercise 23.5(e): with a tax the incentive multiplier is positive in every period. If
`ν = 0`, the first-order conditions would give `w − τ = c` and `V^u = V`, and promise keeping
would give `(1 − β + βπ(a))(V^e − V) = a`; the incentive constraint
`β(π(a) − π(0))(V^e − V) ≥ a` would then need `β(π(a) − π(0)) ≥ 1 − β + βπ(a)`, which fails. -/
theorem exercise_23_5_e_nu_pos {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β πa π0 a w V Vu c τ θ ν : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hπ0 : 0 ≤ π0) (hπa : π0 < πa) (ha : 0 < a) (hV : V ∈ S) (hVu : Vu ∈ S)
    (hc : c ∈ U) (hτ : w - τ ∈ U) (hθ : θ = 1 / du c) (henv : dC V = θ)
    (hfτ : 1 / du (w - τ) = θ + ν * ((πa - π0) / πa))
    (hfV : dC Vu = θ - ν * ((πa - π0) / (1 - πa))) (hν : 0 ≤ ν)
    (hIC : a ≤ β * (πa - π0) * (u (w - τ) / (1 - β) - Vu))
    (hPK : V = u c - a + β * (πa * (u (w - τ) / (1 - β)) + (1 - πa) * Vu)) : 0 < ν := by
  by_contra hn
  have h0 : ν = 0 := le_antisymm (not_lt.1 hn) hν
  rw [h0, zero_mul, add_zero] at hfτ
  rw [h0, zero_mul, sub_zero] at hfV
  have hce : w - τ = c := ui_eq_of_inv_deriv_eq hu hdu hτ hc (by rw [hfτ, hθ])
  have hVV : Vu = V := ui_fi_Vu_eq_V hC hdC hV hVu henv hfV
  rw [hce, hVV] at hIC
  rw [hce, hVV] at hPK
  set E := u c / (1 - β) with hE
  have hb : 0 < 1 - β := by linarith
  have huc : u c = (1 - β) * E := by rw [hE]; field_simp
  have hD : 0 < 1 - β + β * πa := by nlinarith
  have hkey : (1 - β + β * πa) * (E - V) = a := by rw [huc] at hPK; linarith
  have hEV : 0 < E - V := by
    by_contra h
    have : (1 - β + β * πa) * (E - V) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD.le (not_lt.1 h)
    linarith
  have hlt : β * (πa - π0) < 1 - β + β * πa := by nlinarith
  have := mul_lt_mul_of_pos_right hlt hEV
  linarith

/-- LS, Exercise 23.5(e), p. 1008: "show how the tax `τ` responds to the duration of
unemployment": it rises strictly. Along a spell satisfying the first-order conditions of (d),
the envelope condition, promise keeping, the incentive constraint and complementary slackness,
with `C` strictly convex and `u` strictly concave and increasing: in every period `ν_t > 0`, the
incentive constraint binds, `V_{t+1} < V_t`, and `τ_t < τ_{t+1}`. -/
theorem exercise_23_5_e {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β πa π0 a w : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hum : StrictMonoOn u U) (hβ0 : 0 < β) (hβ1 : β < 1) (hπ0 : 0 ≤ π0) (hπa : π0 < πa)
    (hπ1 : πa < 1) (ha : 0 < a) (V c τ θ ν : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U)
    (hτ : ∀ t, w - τ t ∈ U) (hθ : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (hfτ : ∀ t, 1 / du (w - τ t) = θ t + ν t * ((πa - π0) / πa))
    (hfV : ∀ t, dC (V (t + 1)) = θ t - ν t * ((πa - π0) / (1 - πa))) (hν : ∀ t, 0 ≤ ν t)
    (hcs : ∀ t, ν t * (β * (πa - π0) * (u (w - τ t) / (1 - β) - V (t + 1)) - a) = 0)
    (hIC : ∀ t, a ≤ β * (πa - π0) * (u (w - τ t) / (1 - β) - V (t + 1)))
    (hPK : ∀ t, V t = u (c t) - a + β * (πa * (u (w - τ t) / (1 - β)) + (1 - πa) * V (t + 1))) :
    ∀ t, 0 < ν t ∧ V (t + 1) < V t ∧ τ t < τ (t + 1) := by
  have hνpos : ∀ t, 0 < ν t := fun t =>
    exercise_23_5_e_nu_pos hC hdC hu hdu hβ0 hβ1 hπ0 hπa ha (hV t) (hV (t + 1)) (hc t) (hτ t)
      (hθ t) (henv t) (hfτ t) (hfV t) (hν t) (hIC t) (hPK t)
  have hk : 0 < β * (πa - π0) := mul_pos hβ0 (by linarith)
  have hbind : ∀ t, u (w - τ t) / (1 - β) = V (t + 1) + a / (β * (πa - π0)) := by
    intro t
    rcases mul_eq_zero.1 (hcs t) with h | h
    · exact absurd h (hνpos t).ne'
    · have : β * (πa - π0) * (u (w - τ t) / (1 - β) - V (t + 1)) = a := by linarith
      have h2 : u (w - τ t) / (1 - β) - V (t + 1) = a / (β * (πa - π0)) := by
        rw [eq_div_iff hk.ne']
        linear_combination this
      linarith
  have hVd : ∀ t, V (t + 1) < V t := by
    intro t
    refine ui_lt_of_deriv_lt hC.convexOn hdC (hV _) (hV _) ?_
    rw [hfV, henv]
    have : 0 < ν t * ((πa - π0) / (1 - πa)) :=
      mul_pos (hνpos t) (div_pos (by linarith) (by linarith))
    linarith
  intro t
  refine ⟨hνpos t, hVd t, ?_⟩
  have hb : 0 < 1 - β := by linarith
  have h1 : u (w - τ (t + 1)) < u (w - τ t) := by
    have := hbind t
    have := hbind (t + 1)
    have h2 : u (w - τ (t + 1)) / (1 - β) < u (w - τ t) / (1 - β) := by
      linarith [hVd (t + 1)]
    exact (div_lt_div_iff_of_pos_right hb).1 h2
  have := (hum.lt_iff_lt (hτ _) (hτ _)).1 h1
  linarith

/-- Non-vacuity of `exercise_23_5_e`, a closed-form path with a rising tax: `β = π(a) = 1/2`,
`π(0) = 0`, `a = (log 6)/2`, `w = 1`, `u = log`, `C(V) = 4e^{V/2}`, `c_t = θ_t = 2^{−t}`,
`ν_t = c_t/2`, employed consumption `w − τ_t = 3c_t/2` and `V_t = 2 log c_t − 2 log 2`. Every
hypothesis of `exercise_23_5_e` holds (the incentive constraint binds), and
`τ_t = 1 − (3/2)2^{−t}` rises. -/
theorem exercise_23_5_e_instance :
    let c : ℕ → ℝ := fun t => (1 / 2) ^ t
    let V : ℕ → ℝ := fun t => 2 * Real.log (c t) - 2 * Real.log 2
    let τ : ℕ → ℝ := fun t => 1 - 3 / 2 * c t
    let a : ℝ := Real.log 6 / 2
    StrictConvexOn ℝ Set.univ (fun x : ℝ => 4 * Real.exp (x / 2)) ∧
      (∀ x ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun x : ℝ => 4 * Real.exp (x / 2)) (2 * Real.exp (x / 2)) x) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt Real.log (x⁻¹) x) ∧
      StrictMonoOn Real.log (Set.Ioi 0) ∧ 0 < a ∧
      ∀ t : ℕ, c t ∈ Set.Ioi (0 : ℝ) ∧ 1 - τ t ∈ Set.Ioi (0 : ℝ) ∧ c t = 1 / (c t)⁻¹ ∧
        2 * Real.exp (V t / 2) = c t ∧
        1 / (1 - τ t)⁻¹ = c t + c t / 2 * ((1 / 2 - 0) / (1 / 2)) ∧
        2 * Real.exp (V (t + 1) / 2) = c t - c t / 2 * ((1 / 2 - 0) / (1 - 1 / 2)) ∧
        0 ≤ c t / 2 ∧
        c t / 2 * (1 / 2 * (1 / 2 - 0) * (Real.log (1 - τ t) / (1 - 1 / 2) - V (t + 1)) - a) = 0 ∧
        a ≤ 1 / 2 * (1 / 2 - 0) * (Real.log (1 - τ t) / (1 - 1 / 2) - V (t + 1)) ∧
        V t = Real.log (c t) - a + 1 / 2 * (1 / 2 * (Real.log (1 - τ t) / (1 - 1 / 2)) +
          (1 - 1 / 2) * V (t + 1)) ∧
        τ t < τ (t + 1) := by
  intro c V τ a
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 4 * Real.exp (x / 2)) (2 * Real.exp (x / 2)) x := by
    intro x
    have := (((hasDerivAt_id' x).div_const 2).exp).const_mul 4
    convert this using 1
    ring
  have hcpos : ∀ t, 0 < c t := fun t => by positivity
  have hcs : ∀ t, c (t + 1) = c t / 2 := fun t => by
    change (1 / 2 : ℝ) ^ (t + 1) = (1 / 2) ^ t / 2
    rw [pow_succ]
    ring
  have hVt : ∀ t, V t = 2 * Real.log (c t) - 2 * Real.log 2 := fun t => rfl
  have hτt : ∀ t, 1 - τ t = 3 / 2 * c t := fun t => by
    change 1 - (1 - 3 / 2 * c t) = _
    ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have ha : a = (Real.log 2 + Real.log 3) / 2 := by
    change Real.log 6 / 2 = _
    rw [h6]
  refine ⟨?_, fun x _ => hd x, strictConcaveOn_log_Ioi,
    fun x hx => Real.hasDerivAt_log (Set.mem_Ioi.1 hx).ne', Real.strictMonoOn_log,
    by rw [ha]; positivity, fun t => ?_⟩
  · refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) ?_
    intro x y hxy
    rw [(hd x).deriv, (hd y).deriv]
    have : Real.exp (x / 2) < Real.exp (y / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  · have hc0 := hcpos t
    have hL1 : Real.log (c (t + 1)) = Real.log (c t) - Real.log 2 := by
      rw [hcs, Real.log_div hc0.ne' (by norm_num)]
    have hL32 : Real.log (1 - τ t) = Real.log 3 - Real.log 2 + Real.log (c t) := by
      rw [hτt, Real.log_mul (by norm_num) hc0.ne', Real.log_div (by norm_num) (by norm_num)]
    have hexpV' : ∀ r, Real.exp (V r / 2) = c r / 2 := by
      intro r
      rw [hVt, show (2 * Real.log (c r) - 2 * Real.log 2) / 2 = Real.log (c r) - Real.log 2 by
        ring, Real.exp_sub, Real.exp_log (hcpos r), Real.exp_log (by norm_num)]
    have hexpV := hexpV' t
    have hexpV1 : Real.exp (V (t + 1) / 2) = c t / 4 := by
      rw [hexpV', hcs]
      ring
    have hτlt : τ t < τ (t + 1) := by
      change 1 - 3 / 2 * c t < 1 - 3 / 2 * c (t + 1)
      rw [hcs]
      linarith
    refine ⟨hc0, by rw [hτt]; exact Set.mem_Ioi.2 (by positivity), by simp, by rw [hexpV]; ring,
      by rw [hτt]; field_simp; ring, by rw [hexpV1]; ring, by positivity, ?_, ?_, ?_, hτlt⟩
    · rw [hL32, hVt (t + 1), hL1, ha]
      ring
    · rw [hL32, hVt (t + 1), hL1, ha]
      apply le_of_eq
      ring
    · rw [hL32, hVt (t + 1), hL1, ha, hVt t]
      ring

/-! ## Exercise 23.6 -/

/-- Exercise 23.6: the worker's payoff from search effort `b` (net of `u(c)`) when the agency,
with probability `d`, observes the effort of an unsuccessful searcher and then awards the
effort-contingent continuation value `V_o(b)`; otherwise the continuation value is `V^u`. -/
def ex_detPayoff (β Ve d Vu : ℝ) (p Vo : ℝ → ℝ) (b : ℝ) : ℝ :=
  -b + β * (p b * Ve + (1 - p b) * (d * Vo b + (1 - d) * Vu))

/-- Exercise 23.6: the agency's cost `c + β(1 − p(a))[dC(V_o(a)) + (1 − d)C(V^u)]`. -/
def ex_detCost (β d : ℝ) (p C Vo : ℝ → ℝ) (c a Vu : ℝ) : ℝ :=
  c + β * (1 - p a) * (d * C (Vo a) + (1 - d) * C Vu)

/-- LS, Exercise 23.6(a), p. 1009: the Bellman equation is `C(V) = min ex_detCost` over
`(c, a, V^u, V_o(·))` subject to promise keeping `V = u(c) + ex_detPayoff(a)` and the incentive
constraint `ex_detPayoff(b) ≤ ex_detPayoff(a)` for all `b ≥ 0`. With `d = 0` it is the
Hopenhayn–Nicolini problem: the payoff is the objective of (23.2.3) and the cost that of
(23.2.5). -/
theorem exercise_23_6_a (β Ve Vu c a b : ℝ) (p C Vo : ℝ → ℝ) :
    ex_detPayoff β Ve 0 Vu p Vo b = ui_searchObj 0 β Ve p Vu b ∧
      ex_detCost β 0 p C Vo c a Vu = c + β * (1 - p a) * C Vu := by
  constructor
  · simp only [ex_detPayoff, ui_searchObj]
    ring
  · simp only [ex_detCost]
    ring

/-- LS, Exercise 23.6(a): detection helps. If observed searchers get at most `V^u` and a
compliant one gets exactly `V^u` (`V_o ≤ V^u`, `V_o(a) = V^u`), then a contract that is incentive
compatible with detection probability `d` stays so for every `d′ ≥ d`; in particular every
contract feasible without detection (`d = 0`) is feasible with detection. -/
theorem exercise_23_6_a_mono {β Ve Vu a d d' : ℝ} {p Vo : ℝ → ℝ} (hβ : 0 ≤ β)
    (hp1 : ∀ b, 0 ≤ b → p b ≤ 1) (hpun : ∀ b, Vo b ≤ Vu) (hrec : Vo a = Vu) (hdd : d ≤ d')
    (hIC : ∀ b, 0 ≤ b → ex_detPayoff β Ve d Vu p Vo b ≤ ex_detPayoff β Ve d Vu p Vo a) :
    ∀ b, 0 ≤ b → ex_detPayoff β Ve d' Vu p Vo b ≤ ex_detPayoff β Ve d' Vu p Vo a := by
  intro b hb
  have hdiff : ∀ x, ex_detPayoff β Ve d' Vu p Vo x =
      ex_detPayoff β Ve d Vu p Vo x + β * (1 - p x) * ((d' - d) * (Vo x - Vu)) := by
    intro x
    simp only [ex_detPayoff]
    ring
  rw [hdiff, hdiff, hrec, sub_self, mul_zero, mul_zero, add_zero]
  have h1 : 0 ≤ β * (1 - p b) := mul_nonneg hβ (by linarith [hp1 b hb])
  have h2 : (d' - d) * (Vo b - Vu) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hpun b])
  have := mul_nonpos_of_nonneg_of_nonpos h1 h2
  linarith [hIC b hb]

/-- LS, Exercise 23.6(b): the first-order approach breaks down with partial observation. The
payoff has derivative `−1 + β[p′(a)(V^e − dV_o(a) − (1 − d)V^u) + (1 − p(a))dV_o′(a)]`, so for
any `d > 0` and any `(a, V^u)` with `p(a) < 1` an affine schedule `V_o(b) = V^u + s(b − a)`
(no reward on the equilibrium path) satisfies the local incentive condition at `a`: under the
first-order approach the agency could implement any effort, including the full-information
allocation, at no cost, so the local condition cannot characterise the optimal contract. -/
theorem exercise_23_6_b_local {β Ve d Vu a dp : ℝ} {p : ℝ → ℝ} (hp : HasDerivAt p dp a)
    (hβ : β ≠ 0) (hd : d ≠ 0) (hpa : p a ≠ 1) :
    ∃ s : ℝ, HasDerivAt (ex_detPayoff β Ve d Vu p (fun b => Vu + s * (b - a))) 0 a := by
  have hk : β * (1 - p a) * d ≠ 0 := mul_ne_zero (mul_ne_zero hβ (sub_ne_zero.2 (Ne.symm hpa))) hd
  refine ⟨(1 - β * dp * (Ve - Vu)) / (β * (1 - p a) * d), ?_⟩
  set s := (1 - β * dp * (Ve - Vu)) / (β * (1 - p a) * d) with hs
  have hVo : HasDerivAt (fun b => Vu + s * (b - a)) s a := by
    have := (((hasDerivAt_id a).sub_const a).const_mul s).const_add Vu
    simpa using this
  have h := (hasDerivAt_id a).neg.add (((hp.mul_const Ve).add
    (((hp.const_sub 1).mul ((hVo.const_mul d).add_const ((1 - d) * Vu))))).const_mul β)
  have hval : -1 + β * (dp * Ve + (-dp * (d * (Vu + s * (a - a)) + (1 - d) * Vu) +
      (1 - p a) * (d * s))) = 0 := by
    rw [hs]
    field_simp
    ring
  rw [← hval]
  convert h using 1
  funext b
  simp only [ex_detPayoff, id, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]

/-- LS, Exercise 23.6(b): harsher punishment of detected deviations relaxes the incentive
constraint. If `V_o′ ≤ V_o` everywhere, with equality at the recommended effort, and `d ≥ 0`,
every contract incentive compatible under `V_o` is incentive compatible under `V_o′`. -/
theorem exercise_23_6_b_punish {β Ve d Vu a : ℝ} {p Vo Vo' : ℝ → ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (hp1 : ∀ b, 0 ≤ b → p b ≤ 1) (hon : Vo' a = Vo a) (hoff : ∀ b, Vo' b ≤ Vo b)
    (hIC : ∀ b, 0 ≤ b → ex_detPayoff β Ve d Vu p Vo b ≤ ex_detPayoff β Ve d Vu p Vo a) :
    ∀ b, 0 ≤ b → ex_detPayoff β Ve d Vu p Vo' b ≤ ex_detPayoff β Ve d Vu p Vo' a := by
  intro b hb
  have hdiff : ∀ x, ex_detPayoff β Ve d Vu p Vo' x =
      ex_detPayoff β Ve d Vu p Vo x + β * (1 - p x) * (d * (Vo' x - Vo x)) := by
    intro x
    simp only [ex_detPayoff]
    ring
  rw [hdiff, hdiff, hon, sub_self, mul_zero, mul_zero, add_zero]
  have h1 : 0 ≤ β * (1 - p b) := mul_nonneg hβ (by linarith [hp1 b hb])
  have h2 : d * (Vo' b - Vo b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd (by linarith [hoff b])
  have := mul_nonpos_of_nonneg_of_nonpos h1 h2
  linarith [hIC b hb]

end LS.UnemploymentInsurance

set_option linter.style.longLine false
#print axioms LS.UnemploymentInsurance.ui_Ve
#print axioms LS.UnemploymentInsurance.eq_23_2_2
#print axioms LS.UnemploymentInsurance.ui_concave_tangent
#print axioms LS.UnemploymentInsurance.ui_lt_of_deriv_lt
#print axioms LS.UnemploymentInsurance.ui_eq_of_deriv_eq
#print axioms LS.UnemploymentInsurance.ui_lt_of_inv_deriv_lt
#print axioms LS.UnemploymentInsurance.ui_eq_of_inv_deriv_eq
#print axioms LS.UnemploymentInsurance.ui_le_of_inv_deriv_le
#print axioms LS.UnemploymentInsurance.ui_lt_of_deriv_gt
#print axioms LS.UnemploymentInsurance.ui_eq_of_deriv_eq_concave
#print axioms LS.UnemploymentInsurance.ui_hnP
#print axioms LS.UnemploymentInsurance.ui_hnP_zero
#print axioms LS.UnemploymentInsurance.ui_hnP_hasDerivAt
#print axioms LS.UnemploymentInsurance.ui_hnP_mem
#print axioms LS.UnemploymentInsurance.ui_hnP_strictMono
#print axioms LS.UnemploymentInsurance.ui_hnP_strictConcave
#print axioms LS.UnemploymentInsurance.ui_searchObj
#print axioms LS.UnemploymentInsurance.ui_autT
#print axioms LS.UnemploymentInsurance.ui_searchObj_le
#print axioms LS.UnemploymentInsurance.ui_searchObj_bdd
#print axioms LS.UnemploymentInsurance.ui_autT_eq_of_max
#print axioms LS.UnemploymentInsurance.ui_autT_le
#print axioms LS.UnemploymentInsurance.ui_autT_contraction
#print axioms LS.UnemploymentInsurance.eq_23_2_3
#print axioms LS.UnemploymentInsurance.ui_Vaut_bounds
#print axioms LS.UnemploymentInsurance.ui_searchObj_eq
#print axioms LS.UnemploymentInsurance.ui_searchObj_hasDerivAt
#print axioms LS.UnemploymentInsurance.eq_23_2_4
#print axioms LS.UnemploymentInsurance.ui_autarky_algorithm
#print axioms LS.UnemploymentInsurance.ui_fiLagr
#print axioms LS.UnemploymentInsurance.eq_23_2_7a
#print axioms LS.UnemploymentInsurance.eq_23_2_7b
#print axioms LS.UnemploymentInsurance.eq_23_2_7c
#print axioms LS.UnemploymentInsurance.eq_23_2_7
#print axioms LS.UnemploymentInsurance.ui_envelope_min
#print axioms LS.UnemploymentInsurance.ui_fi_envelope
#print axioms LS.UnemploymentInsurance.ui_fi_Vu_eq_V
#print axioms LS.UnemploymentInsurance.ui_fi_constant_spell
#print axioms LS.UnemploymentInsurance.ui_fi_smoothing
#print axioms LS.UnemploymentInsurance.ui_incentive_problem
#print axioms LS.UnemploymentInsurance.ui_heLagr
#print axioms LS.UnemploymentInsurance.eq_23_2_8a
#print axioms LS.UnemploymentInsurance.eq_23_2_8b
#print axioms LS.UnemploymentInsurance.eq_23_2_8b_ic
#print axioms LS.UnemploymentInsurance.eq_23_2_8c
#print axioms LS.UnemploymentInsurance.eq_23_2_8
#print axioms LS.UnemploymentInsurance.ui_he_envelope
#print axioms LS.UnemploymentInsurance.ui_he_eta_pos
#print axioms LS.UnemploymentInsurance.ui_he_Vu_lt_V
#print axioms LS.UnemploymentInsurance.ui_he_duration
#print axioms LS.UnemploymentInsurance.ui_he_flat_benchmark
#print axioms LS.UnemploymentInsurance.ui_he_inst_convex
#print axioms LS.UnemploymentInsurance.ui_he_instance
#print axioms LS.UnemploymentInsurance.ui_Vu_upper_bound
#print axioms LS.UnemploymentInsurance.eq_23_2_9
#print axioms LS.UnemploymentInsurance.ui_aHN
#print axioms LS.UnemploymentInsurance.eq_23_2_10
#print axioms LS.UnemploymentInsurance.eq_23_2_11
#print axioms LS.UnemploymentInsurance.eq_23_2_11_value
#print axioms LS.UnemploymentInsurance.zh_trans
#print axioms LS.UnemploymentInsurance.eq_23_3_2
#print axioms LS.UnemploymentInsurance.zh_psU
#print axioms LS.UnemploymentInsurance.zh_psE
#print axioms LS.UnemploymentInsurance.eq_23_3_3
#print axioms LS.UnemploymentInsurance.zh_U
#print axioms LS.UnemploymentInsurance.zh_cost
#print axioms LS.UnemploymentInsurance.zh_Feasible
#print axioms LS.UnemploymentInsurance.zh_Psi
#print axioms LS.UnemploymentInsurance.zh_C
#print axioms LS.UnemploymentInsurance.eq_23_3_6a
#print axioms LS.UnemploymentInsurance.eq_23_3_6b
#print axioms LS.UnemploymentInsurance.zh_IC_unemployed
#print axioms LS.UnemploymentInsurance.zh_Lagr
#print axioms LS.UnemploymentInsurance.zh_Lagr_eq_book
#print axioms LS.UnemploymentInsurance.zh_hasDerivAt_sum_update
#print axioms LS.UnemploymentInsurance.zh_U_hasDerivAt_c
#print axioms LS.UnemploymentInsurance.zh_cost_hasDerivAt_c
#print axioms LS.UnemploymentInsurance.zh_U_hasDerivAt_w
#print axioms LS.UnemploymentInsurance.zh_cost_hasDerivAt_w
#print axioms LS.UnemploymentInsurance.eq_23_3_7a
#print axioms LS.UnemploymentInsurance.eq_23_3_7b
#print axioms LS.UnemploymentInsurance.eq_23_3_8a
#print axioms LS.UnemploymentInsurance.eq_23_3_8b
#print axioms LS.UnemploymentInsurance.eq_23_3_9
#print axioms LS.UnemploymentInsurance.zh_ratio_ineq
#print axioms LS.UnemploymentInsurance.eq_23_3_10
#print axioms LS.UnemploymentInsurance.eq_23_3_11
#print axioms LS.UnemploymentInsurance.eq_23_3_12
#print axioms LS.UnemploymentInsurance.zh_unemployed_slack
#print axioms LS.UnemploymentInsurance.zh_unemployed_instance
#print axioms LS.UnemploymentInsurance.zh_d_pos
#print axioms LS.UnemploymentInsurance.eq_23_3_14a
#print axioms LS.UnemploymentInsurance.eq_23_3_14b
#print axioms LS.UnemploymentInsurance.eq_23_3_14c
#print axioms LS.UnemploymentInsurance.zh_proposition_employed
#print axioms LS.UnemploymentInsurance.eq_23_3_15
#print axioms LS.UnemploymentInsurance.zh_replacement_full
#print axioms LS.UnemploymentInsurance.eq_23_3_16
#print axioms LS.UnemploymentInsurance.zh_replacement_partial
#print axioms LS.UnemploymentInsurance.wo_F
#print axioms LS.UnemploymentInsurance.wo_E
#print axioms LS.UnemploymentInsurance.wo_G
#print axioms LS.UnemploymentInsurance.wo_F_hasDerivAt
#print axioms LS.UnemploymentInsurance.wo_E_hasDerivAt
#print axioms LS.UnemploymentInsurance.wo_integral_sub
#print axioms LS.UnemploymentInsurance.wo_G_continuousOn
#print axioms LS.UnemploymentInsurance.wo_G_strictMonoOn
#print axioms LS.UnemploymentInsurance.wo_integral_max_split
#print axioms LS.UnemploymentInsurance.ex_taxObj
#print axioms LS.UnemploymentInsurance.ex_taxPK
#print axioms LS.UnemploymentInsurance.exercise_23_2_a
#print axioms LS.UnemploymentInsurance.exercise_23_2_b
#print axioms LS.UnemploymentInsurance.exercise_23_3_a
#print axioms LS.UnemploymentInsurance.exercise_23_3_a_unique
#print axioms LS.UnemploymentInsurance.exercise_23_3_a_exists
#print axioms LS.UnemploymentInsurance.exercise_23_3_a_discrete
#print axioms LS.UnemploymentInsurance.exercise_23_3_a_discrete_mono
#print axioms LS.UnemploymentInsurance.ex_wbLagr
#print axioms LS.UnemploymentInsurance.exercise_23_3_b_foc
#print axioms LS.UnemploymentInsurance.exercise_23_3_b
#print axioms LS.UnemploymentInsurance.exercise_23_3_b_constant
#print axioms LS.UnemploymentInsurance.ex_wcLagr
#print axioms LS.UnemploymentInsurance.exercise_23_3_c_foc
#print axioms LS.UnemploymentInsurance.exercise_23_3_c_eta_pos
#print axioms LS.UnemploymentInsurance.exercise_23_3_c_duration
#print axioms LS.UnemploymentInsurance.exercise_23_3_c_instance
#print axioms LS.UnemploymentInsurance.ex_fullTaxLagr
#print axioms LS.UnemploymentInsurance.exercise_23_4_a
#print axioms LS.UnemploymentInsurance.exercise_23_4_smoothing
#print axioms LS.UnemploymentInsurance.exercise_23_5_a
#print axioms LS.UnemploymentInsurance.ex_twoLagr
#print axioms LS.UnemploymentInsurance.exercise_23_5_b_foc
#print axioms LS.UnemploymentInsurance.exercise_23_5_b
#print axioms LS.UnemploymentInsurance.exercise_23_5_b_once
#print axioms LS.UnemploymentInsurance.exercise_23_5_b_instance
#print axioms LS.UnemploymentInsurance.exercise_23_5_c
#print axioms LS.UnemploymentInsurance.ex_twoTaxLagr
#print axioms LS.UnemploymentInsurance.exercise_23_5_d
#print axioms LS.UnemploymentInsurance.exercise_23_5_e_nu_pos
#print axioms LS.UnemploymentInsurance.exercise_23_5_e
#print axioms LS.UnemploymentInsurance.exercise_23_5_e_instance
#print axioms LS.UnemploymentInsurance.ex_detPayoff
#print axioms LS.UnemploymentInsurance.ex_detCost
#print axioms LS.UnemploymentInsurance.exercise_23_6_a
#print axioms LS.UnemploymentInsurance.exercise_23_6_a_mono
#print axioms LS.UnemploymentInsurance.exercise_23_6_b_local
#print axioms LS.UnemploymentInsurance.exercise_23_6_b_punish
