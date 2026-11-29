/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSUnemploymentInsurance.Basics
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic
import JobSearch.Contractions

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
