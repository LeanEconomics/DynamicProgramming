/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSUnemploymentInsurance.FullInformation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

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
