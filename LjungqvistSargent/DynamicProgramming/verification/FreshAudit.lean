import DeterministicDP.Concavity
import DeterministicDP.ValueDifferentiability
import DeterministicDP.Envelope
import DeterministicDP.BoundedReturns
import LSFunctionalAnalysis.PolicyImprovement
import PolicyIterationNewton.Rates
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import HMBasicModels.LogExample
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import StochasticDP.BoundedReturns
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sequential problems and the Bellman equation

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §3.1, §3.1.1, §3.1.3 and
§3.1.4 (pp. 105–112). The chapter states its results informally and cites Stokey, Lucas and
Prescott (SLP) for them; here they are proved, the SLP parts by importing SLP Chapter 4.

* **The four findings** (p. 107). Under SLP's Assumptions 4.3, 4.4, 4.7 and 4.8 the Bellman
  equation (3.1.5) has a unique bounded continuous solution, it is strictly concave, it is the
  value (3.1.3) of the sequence problem, iterations (3.1.10) converge to it from any bounded
  continuous `V₀` at rate `βⁿ`, and the policy is a unique continuous function generating optimal
  plans (`findings_1_2_3`, `eq_3_1_2_optimal`); off corners `V` is differentiable (`finding_4`).
  Finding 1 needs strict concavity of `r`: with `r ≡ 0` (concave) and a convex compact constraint
  set the unique solution is `V ≡ 0`, not strictly concave (`finding_1_counterexample`). The book's
  set `{(x_{t+1}, x_t)}` cannot be compact when `x_t` ranges over all of `ℝ`
  (`graph_not_compact`).
* **First-order and envelope conditions** in normed spaces: (3.1.7) (`eq_3_1_7`), (3.1.8)
  (`eq_3_1_8`), and (3.1.9) from them when `g₁ = 0` (`eq_3_1_9`). Footnote 4: (3.1.9) without a
  differentiable policy, from differentiability of `V` (`eq_3_1_9_fermat`) or from concavity of
  `V` by Benveniste–Scheinkman (`eq_3_1_9_concave`).
* **Howard's improvement algorithm** (pp. 108–109): steps 1–3 on finite action sets, the value of a
  policy as the discounted sum, monotone improvement and convergence (`howard_algorithm`).
  Footnote 6: policy iteration is Newton's method (`fn_6_newton`); it converges at least linearly,
  and quadratically under a Lipschitz condition on the greedy transitions (`fn_6_rates`). The
  unqualified "converges quadratically" is a departure (see the corrections).
* **Euler equations** (§3.1.3, §3.1.4): `r₂(x_t, u_t) + βr₁(x_{t+1}, u_{t+1})g′(u_t) = 0`
  (`euler_3_1_3`); the Ramsey problem: (3.1.16) (`eq_3_1_16`), the first-order condition
  (`eq_3_1_15_foc`), (3.1.17) (`eq_3_1_17`) and `1 = βu′(c_{t+1})/u′(c_t) f′(k_{t+1})`
  (`eq_3_1_17_ratio`).
-/

namespace LS.DynamicProgramming

open Filter Topology BoundedContinuousFunction

/-! ### The four findings (p. 107) -/

open StokeyLucasPrescott.DeterministicDP in
/-- LS, §3.1, findings 1–3, p. 107 (SLP Theorems 4.2–4.9). With a convex state space `S`, a
nonempty, compact-valued, continuous, convex constraint `Γ`, and a bounded, continuous, strictly
concave return `F` (SLP Assumptions 4.3, 4.4, 4.7, 4.8): the Bellman equation (3.1.5) has a unique
bounded continuous solution `v`; `v` is strictly concave; `v` is the value (3.1.3) of the sequence
problem; the iterations (3.1.10) converge to `v` from any bounded continuous `V₀` at rate `βⁿ`;
and the maximiser of the right side of (3.1.5) is a unique, continuous policy function. -/
theorem findings_1_2_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {hS : Convex ℝ S} [Nonempty S] {Γ : S → Set S} {F : S × S → ℝ} {β : ℝ}
    (h43 : Assumption43 Γ) (h44 : Assumption44 Γ F β) (h47 : Assumption47 hS Γ F)
    (h48 : Assumption48 hS Γ) :
    ∃ v : S →ᵇ ℝ, bellman h43 h44 v = v ∧ (∀ w, bellman h43 h44 w = w → w = v) ∧
      IsStrictConcaveS hS v ∧ (fun x => (v x : EReal)) = vstar Γ (curryF F) β ∧
      (∀ v₀ (n : ℕ), dist ((bellman h43 h44)^[n] v₀) v ≤ β ^ n * dist v₀ v) ∧
      UniqueArgmax Γ (obj F β v) ∧ Continuous (argmaxFn Γ (obj F β v)) := by
  obtain ⟨v, hfix, huniq, hrate, -⟩ := theorem_4_6 h43 h44
  obtain ⟨hconc, hU, -, hcont⟩ := theorem_4_8 h43 h44 h47 h48 hfix
  exact ⟨v, hfix, huniq, hconc, fixedPoint_eq_vstar h43 h44 hfix, hrate, hU, hcont⟩

open StokeyLucasPrescott.DeterministicDP in
/-- LS, (3.1.2) and finding 3, pp. 105–107 (SLP p. 80): the recursive solution. A plan generated
by iterating the policy, `x_{t+1}` a maximiser of the right side of (3.1.5) at `x_t`, attains the
value (3.1.3). -/
theorem eq_3_1_2_optimal {X : Type*} [MetricSpace X] {Γ : X → Set X} {F : X × X → ℝ} {β : ℝ}
    (h43 : Assumption43 Γ) (h44 : Assumption44 Γ F β) {v : X →ᵇ ℝ}
    (hfix : bellman h43 h44 v = v) {x₀ : X} {x : ℕ → X} (h0 : x 0 = x₀)
    (hgen : ∀ t, x (t + 1) ∈ argmax (obj F β v) Γ (x t)) :
    total (curryF F) β x = vstar Γ (curryF F) β x₀ :=
  policy_plan_optimal h43 h44 hfix h0 hgen

open StokeyLucasPrescott.DeterministicDP in
/-- LS, §3.1, finding 4, p. 107 (SLP Theorem 4.11): off corners the value function is
differentiable. At an interior state `x₀` whose optimal choice is interior, `v` is differentiable
at `x₀` with derivative that of `x ↦ F(x, g(x₀))`, the Benveniste–Scheinkman formula (3.1.9). -/
theorem finding_4 {l : ℕ} {S : Set (Fin l → ℝ)} {hS : Convex ℝ S} [Nonempty S] {Γ : S → Set S}
    {F : S × S → ℝ} {β : ℝ} (h43 : Assumption43 Γ) (h44 : Assumption44 Γ F β)
    (h47 : Assumption47 hS Γ F) (h48 : Assumption48 hS Γ) {v : S →ᵇ ℝ}
    (hfix : bellman h43 h44 v = v) {x₀ : S} (hint : S ∈ 𝓝 x₀.1)
    (hg : (argmaxFn Γ (obj F β v) x₀).1 ∈ interior (Subtype.val '' Γ x₀))
    {DF : (Fin l → ℝ) →L[ℝ] ℝ}
    (hF : HasFDerivAt (liftS fun x => F (x, argmaxFn Γ (obj F β v) x₀)) DF x₀.1) :
    HasFDerivAt (liftS v) DF x₀.1 :=
  theorem_4_11 h43 h44 h47 h48 hfix hint hg hF

/-- LS, §3.1, finding 1, p. 107: **"a unique strictly concave solution" needs strict concavity of
`r`.** On the state space `[0, 1]` with `x_{t+1} = g(x_t, u_t) = x_t`, the return `r ≡ 0` is
concave, the set `{(x_{t+1}, x_t) : x_{t+1} ≤ g(x_t, u_t)}` is convex and compact, every solution
of the Bellman equation (3.1.5) vanishes, and the solution `V ≡ 0` is not strictly concave. -/
theorem finding_1_counterexample {β : ℝ} (hβ1 : β < 1) :
    ConcaveOn ℝ Set.univ (fun _ : ℝ × ℝ => (0 : ℝ)) ∧
      Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ≤ p.2} ∧
      IsCompact {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ≤ p.2} ∧
      (∀ V : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, V x = ⨆ _u : ℝ, ((0 : ℝ) + β * V x)) →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, V x = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) = ⨆ _u : ℝ, ((0 : ℝ) + β * 0)) ∧
      ¬ StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨concaveOn_const 0 convex_univ, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    obtain ⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩, hp3⟩ := hp
    obtain ⟨⟨hq1, hq1'⟩, ⟨hq2, hq2'⟩, hq3⟩ := hq
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Set.mem_Icc]
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hC : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
    have := hK.inter_right hC
    convert this using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod]
    tauto
  · intro V hV x hx
    have h := hV x hx
    rw [ciSup_const] at h
    nlinarith
  · intro x _
    rw [ciSup_const]
    ring
  · intro h
    have := h.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
      (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
      (by norm_num)
    simp at this

/-- LS, §3.1, p. 105: the assumption that `{(x_{t+1}, x_t) : x_{t+1} ≤ g(x_t, u_t)}` is compact
cannot hold when the state ranges over all of `ℝ`: any set of pairs `(x′, x)` containing a pair for
every `x ∈ ℝ` is not compact. -/
theorem graph_not_compact {S : Set (ℝ × ℝ)} (h : ∀ x : ℝ, ∃ x', (x', x) ∈ S) : ¬ IsCompact S := by
  intro hS
  have himg : Prod.snd '' S = Set.univ := by
    ext x
    obtain ⟨x', hx'⟩ := h x
    exact ⟨fun _ => trivial, fun _ => ⟨(x', x), hx', rfl⟩⟩
  have := hS.image continuous_snd
  rw [himg] at this
  exact noncompact_univ ℝ this

/-! ### First-order and envelope conditions (pp. 107–108) -/

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
  [NormedSpace ℝ U]

/-- LS, (3.1.7), p. 107: **the first-order condition.** If `u` maximises
`u′ ↦ r(x, u′) + βV(g(x, u′))` locally, `r` and `g` are differentiable at `(x, u)` and `V` at
`g(x, u)`, then `r₂(x, u) + βV′(g(x, u)) g₂(x, u) = 0`, with `r₂ = Dr ∘ inr`, `g₂ = Dg ∘ inr`. -/
theorem eq_3_1_7 {r : E × U → ℝ} {g : E × U → E} {V : E → ℝ} {β : ℝ} {x : E} {u : U}
    {Dr : E × U →L[ℝ] ℝ} {Dg : E × U →L[ℝ] E} {DV : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r Dr (x, u)) (hg : HasFDerivAt g Dg (x, u))
    (hdV : HasFDerivAt V DV (g (x, u)))
    (hmax : IsLocalMax (fun u' => r (x, u') + β * V (g (x, u'))) u) :
    Dr.comp (ContinuousLinearMap.inr ℝ E U) +
      β • DV.comp (Dg.comp (ContinuousLinearMap.inr ℝ E U)) = 0 := by
  have hp := hasFDerivAt_prodMk_right (𝕜 := ℝ) x u
  have h1 : HasFDerivAt (fun u' => r (x, u')) (Dr.comp (ContinuousLinearMap.inr ℝ E U)) u :=
    hr.comp u hp
  have h2 : HasFDerivAt (fun u' => V (g (x, u')))
      (DV.comp (Dg.comp (ContinuousLinearMap.inr ℝ E U))) u :=
    hdV.comp u (hg.comp u hp)
  exact hmax.hasFDerivAt_eq_zero (h1.add (h2.const_smul β))

/-- LS, (3.1.8), p. 107: **the envelope condition with a differentiable policy.** If
`V(y) = r(y, h(y)) + βV(g(y, h(y)))` for all `y` (3.1.6), `h` is differentiable at `x`, `r` and
`g` at `(x, h(x))`, and `V` at `x` and at `g(x, h(x))`, then
`V′(x) = r₁ + r₂h′ + βV′(g)(g₁ + g₂h′)`. -/
theorem eq_3_1_8 {r : E × U → ℝ} {g : E × U → E} {V : E → ℝ} {h : E → U} {β : ℝ} {x : E}
    {Dr : E × U →L[ℝ] ℝ} {Dg : E × U →L[ℝ] E} {DV DVx : E →L[ℝ] ℝ} {Dh : E →L[ℝ] U}
    (hh : HasFDerivAt h Dh x) (hr : HasFDerivAt r Dr (x, h x)) (hg : HasFDerivAt g Dg (x, h x))
    (hdV : HasFDerivAt V DV (g (x, h x))) (hdVx : HasFDerivAt V DVx x)
    (hbell : ∀ y, V y = r (y, h y) + β * V (g (y, h y))) :
    DVx = Dr.comp (ContinuousLinearMap.inl ℝ E U) +
      (Dr.comp (ContinuousLinearMap.inr ℝ E U)).comp Dh +
      β • DV.comp (Dg.comp (ContinuousLinearMap.inl ℝ E U) +
        (Dg.comp (ContinuousLinearMap.inr ℝ E U)).comp Dh) := by
  have hp : HasFDerivAt (fun y => (y, h y)) ((ContinuousLinearMap.id ℝ E).prod Dh) x :=
    (hasFDerivAt_id x).prodMk hh
  have h1 := hr.comp x hp
  have h2 := hdV.comp x (hg.comp x hp)
  have hsum : HasFDerivAt (fun y => r (y, h y) + β * V (g (y, h y)))
      (Dr.comp ((ContinuousLinearMap.id ℝ E).prod Dh) +
        β • DV.comp (Dg.comp ((ContinuousLinearMap.id ℝ E).prod Dh))) x :=
    h1.add (h2.const_smul β)
  have hfun : V = fun y => r (y, h y) + β * V (g (y, h y)) := funext hbell
  rw [← hfun] at hsum
  rw [hdVx.unique hsum]
  ext v
  have e : ((v, Dh v) : E × U) = (v, 0) + (0, Dh v) := by simp
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, smul_eq_mul]
  rw [e, map_add, map_add, map_add, mul_add]

/-- LS, (3.1.9), p. 107: **Benveniste–Scheinkman from (3.1.7) and (3.1.8).** When only `u`
enters the transition, `g₁ = 0`, substituting the first-order condition (3.1.7) at `u = h(x)` into
(3.1.8) gives `V′(x) = r₁(x, h(x))`. -/
theorem eq_3_1_9 {r : E × U → ℝ} {g : E × U → E} {V : E → ℝ} {h : E → U} {β : ℝ} {x : E}
    {Dr : E × U →L[ℝ] ℝ} {Dg : E × U →L[ℝ] E} {DV DVx : E →L[ℝ] ℝ} {Dh : E →L[ℝ] U}
    (hh : HasFDerivAt h Dh x) (hr : HasFDerivAt r Dr (x, h x)) (hg : HasFDerivAt g Dg (x, h x))
    (hdV : HasFDerivAt V DV (g (x, h x))) (hdVx : HasFDerivAt V DVx x)
    (hbell : ∀ y, V y = r (y, h y) + β * V (g (y, h y)))
    (hmax : IsLocalMax (fun u' => r (x, u') + β * V (g (x, u'))) (h x))
    (hg1 : Dg.comp (ContinuousLinearMap.inl ℝ E U) = 0) :
    DVx = Dr.comp (ContinuousLinearMap.inl ℝ E U) := by
  have h7 := eq_3_1_7 hr hg hdV hmax
  rw [eq_3_1_8 hh hr hg hdV hdVx hbell, hg1, zero_add]
  have : (Dr.comp (ContinuousLinearMap.inr ℝ E U)).comp Dh +
      β • DV.comp ((Dg.comp (ContinuousLinearMap.inr ℝ E U)).comp Dh) =
      (Dr.comp (ContinuousLinearMap.inr ℝ E U) +
        β • DV.comp (Dg.comp (ContinuousLinearMap.inr ℝ E U))).comp Dh := by
    ext v; simp
  rw [add_assoc, this, h7, ContinuousLinearMap.zero_comp, add_zero]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- LS, (3.1.9) and footnote 4, p. 107: **Benveniste–Scheinkman without a differentiable
policy.** Let `x̃ = g(u)` and `u₀ = h(x)` be optimal at `x`, so that
`V(x) = r(x, u₀) + βV(g(u₀))`, while `u₀` is feasible at states near `x`, so that
`r(y, u₀) + βV(g(u₀)) ≤ V(y)` there. If `V` is differentiable at `x` and `y ↦ r(y, u₀)` has
derivative `R₁` at `x`, then `V′(x) = R₁ = r₁(x, h(x))`. -/
theorem eq_3_1_9_fermat {r : E → U → ℝ} {g : U → E} {V : E → ℝ} {β : ℝ} {x : E} {u₀ : U}
    {DVx R₁ : E →L[ℝ] ℝ} (hdVx : HasFDerivAt V DVx x) (hr : HasFDerivAt (fun y => r y u₀) R₁ x)
    (hle : ∀ᶠ y in 𝓝 x, r y u₀ + β * V (g u₀) ≤ V y) (heq : V x = r x u₀ + β * V (g u₀)) :
    DVx = R₁ := by
  have hmin : IsLocalMin (fun y => V y - (r y u₀ + β * V (g u₀))) x := by
    filter_upwards [hle] with y hy
    simp only [heq, sub_self]
    linarith
  have hd := hdVx.sub (hr.add_const (β * V (g u₀)))
  have := hmin.hasFDerivAt_eq_zero hd
  exact sub_eq_zero.1 this

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
open StokeyLucasPrescott.DeterministicDP in
/-- LS, footnote 4, p. 107 (Benveniste and Scheinkman 1979; SLP Theorem 4.10): **(3.1.9) with
differentiability of `V` derived, not assumed.** If `V` is concave on a neighbourhood `X` of `x`,
`u₀` is optimal at `x` and feasible near `x`, and `y ↦ r(y, u₀)` is differentiable at `x` with
derivative `R₁`, then `V` is differentiable at `x` and `V′(x) = R₁ = r₁(x, h(x))`. -/
theorem eq_3_1_9_concave {r : E → U → ℝ} {g : U → E} {V : E → ℝ} {β : ℝ} {x : E} {u₀ : U}
    {X : Set E} {R₁ : E →L[ℝ] ℝ} (hconc : ConcaveOn ℝ X V) (hX : X ∈ 𝓝 x)
    (hr : HasFDerivAt (fun y => r y u₀) R₁ x)
    (hle : ∀ᶠ y in 𝓝 x, r y u₀ + β * V (g u₀) ≤ V y) (heq : V x = r x u₀ + β * V (g u₀)) :
    HasFDerivAt V R₁ x :=
  theorem_4_10 hconc hX (hr.add_const (β * V (g u₀))) heq.symm hle

/-! ### Howard's improvement algorithm (pp. 108–109) and footnote 6 -/

open LS.FunctionalAnalysis in
/-- LS, §3.1.1, Howard's improvement algorithm, steps 1–3, pp. 108–109 (Appendix A, Theorem
A.2.1). On a discrete state space with finite nonempty action sets and bounded returns: step 1,
the value of operating forever with a policy `h_j` is `V_{h_j}(x) = ∑ βᵗ r(x_t, h_j(x_t))`;
step 2, a policy maximising the two-period problem against `V_{h_j}` improves on `h_j`; step 3,
the iteration's values increase and converge to the solution of the Bellman equation, at least at
rate `βᵏ`. -/
theorem howard_algorithm {X A : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (Uset : X → Finset A) (hU : ∀ x, (Uset x).Nonempty) (r : X → A → ℝ) (g : X → A → X) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (B : ℝ) (hr : ∀ x, ∀ u ∈ Uset x, |r x u| ≤ B)
    (h₀ : {μ : X → A // ∀ x, μ x ∈ Uset x}) :
    (∀ (μ : {μ : X → A // ∀ x, μ x ∈ Uset x}) x,
      (detSystem Uset hU r g hβ0 hβ1 B hr).value μ x =
        ∑' t, β ^ t * r (detPath g μ.1 x t) (μ.1 (detPath g μ.1 x t))) ∧
    (∀ k, (detSystem Uset hU r g hβ0 hβ1 B hr).value
        ((detSystem Uset hU r g hβ0 hβ1 B hr).policyIteration h₀ k) ≤
      (detSystem Uset hU r g hβ0 hβ1 B hr).value
        ((detSystem Uset hU r g hβ0 hβ1 B hr).policyIteration h₀ (k + 1))) ∧
    (∀ k, dist ((detSystem Uset hU r g hβ0 hβ1 B hr).value
        ((detSystem Uset hU r g hβ0 hβ1 B hr).policyIteration h₀ k))
        (detSystem Uset hU r g hβ0 hβ1 B hr).vstar ≤
      β ^ k * dist ((detSystem Uset hU r g hβ0 hβ1 B hr).value h₀)
        (detSystem Uset hU r g hβ0 hβ1 B hr).vstar) ∧
    (detSystem Uset hU r g hβ0 hβ1 B hr).T (detSystem Uset hU r g hβ0 hβ1 B hr).vstar =
      (detSystem Uset hU r g hβ0 hβ1 B hr).vstar := by
  set S := detSystem Uset hU r g hβ0 hβ1 B hr
  refine ⟨fun μ x => detValue_eq_tsum Uset hU r g hβ0 hβ1 B hr μ x,
    fun k => S.policyIteration_mono h₀ k, (S.policyIteration_tendsto h₀).1, S.vstar_fixed⟩

open DPExtensions.PolicyIterationNewton in
/-- LS, footnote 6, p. 109 (Puterman and Brumelle 1979): **policy iteration implements Newton's
method** on `Tv − v = 0`: with `σ = greedy(v)`, `(I − βP_σ)(v_σ − v) = Tv − v`. -/
theorem fn_6_newton {X Pol : Type*} [Fintype X] (M : PolicyModel X Pol) (v : X → ℝ) (x : X) :
    (M.vσ (M.greedy v) x - v x) -
        M.β * M.Pv (M.greedy v) (fun y => M.vσ (M.greedy v) y - v y) x =
      M.T v x - v x :=
  M.newton_identity v x

open DPExtensions.PolicyIterationNewton in
/-- LS, footnote 6, p. 109, corrected: **the rates of policy iteration.** The policy-iteration
values `v_k` always converge at least linearly, `‖v* − v_{k+1}‖ ≤ β‖v* − v_k‖`; they converge
quadratically, `(1 − β)‖v* − v_{k+1}‖ ≤ βL‖v* − v_k‖²`, when the greedy transitions are
`L`-Lipschitz in `v`. -/
theorem fn_6_rates {X Pol : Type*} [Fintype X] (M : PolicyModel X Pol) (σ₀ : Pol) (k : ℕ) :
    ‖M.vstar - M.piValue σ₀ (k + 1)‖ ≤ M.β * ‖M.vstar - M.piValue σ₀ k‖ ∧
      ∀ {L : ℝ}, (∀ v w x, ∑ y, |M.P (M.greedy v) x y - M.P (M.greedy w) x y| ≤ L * ‖v - w‖) →
        (1 - M.β) * ‖M.vstar - M.piValue σ₀ (k + 1)‖ ≤
          M.β * L * ‖M.vstar - M.piValue σ₀ k‖ ^ 2 :=
  ⟨M.linear_rate σ₀ k, fun hL => M.quadratic_rate hL σ₀ k⟩

/-! ### Euler equations (§3.1.3–§3.1.4, pp. 111–112) -/

/-- LS, §3.1.3, p. 111: **the Euler equation.** With `x̃ = g(u)`: if `u_t` locally maximises
`u ↦ r(x_t, u) + βV(g(u))`, `x_{t+1} = g(u_t)`, `r` is differentiable at `(x_t, u_t)`, `g` at
`u_t`, and `V` at `x_{t+1}` with the Benveniste–Scheinkman derivative `V′(x_{t+1}) = r₁(x_{t+1},
u_{t+1})` (3.1.9), then `r₂(x_t, u_t) + βr₁(x_{t+1}, u_{t+1}) g′(u_t) = 0`. -/
theorem euler_3_1_3 {r : E × U → ℝ} {g : U → E} {V : E → ℝ} {β : ℝ} {xt xt1 : E} {ut : U}
    {Dr Dr1 : E × U →L[ℝ] ℝ} {Dg : U →L[ℝ] E} {DV : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r Dr (xt, ut)) (hg : HasFDerivAt g Dg ut) (hx : xt1 = g ut)
    (hdV : HasFDerivAt V DV xt1) (hbs : DV = Dr1.comp (ContinuousLinearMap.inl ℝ E U))
    (hmax : IsLocalMax (fun u' => r (xt, u') + β * V (g u')) ut) :
    Dr.comp (ContinuousLinearMap.inr ℝ E U) +
      β • (Dr1.comp (ContinuousLinearMap.inl ℝ E U)).comp Dg = 0 := by
  have hp := hasFDerivAt_prodMk_right (𝕜 := ℝ) xt ut
  have h1 : HasFDerivAt (fun u' => r (xt, u')) (Dr.comp (ContinuousLinearMap.inr ℝ E U)) ut :=
    hr.comp ut hp
  rw [hx] at hdV
  have h2 : HasFDerivAt (fun u' => V (g u')) (DV.comp Dg) ut := hdV.comp ut hg
  rw [← hbs]
  exact hmax.hasFDerivAt_eq_zero (h1.add (h2.const_smul β))

/-- LS, (3.1.16), p. 111: **the Benveniste–Scheinkman formula in the Ramsey problem.** If `k̃` is
optimal at `k`, `v(k) = u(f(k) − k̃) + βv(k̃)`, and feasible at nearby capital stocks,
`u(f(k′) − k̃) + βv(k̃) ≤ v(k′)`, and `v`, `u`, `f` are differentiable, then
`v′(k) = u′(f(k) − k̃) f′(k)`. -/
theorem eq_3_1_16 {u f v : ℝ → ℝ} {β k kt v' u' f' : ℝ} (hdv : HasDerivAt v v' k)
    (hu : HasDerivAt u u' (f k - kt)) (hf : HasDerivAt f f' k)
    (hle : ∀ᶠ k' in 𝓝 k, u (f k' - kt) + β * v kt ≤ v k')
    (heq : v k = u (f k - kt) + β * v kt) : v' = u' * f' := by
  have hmin : IsLocalMin (fun k' => v k' - (u (f k' - kt) + β * v kt)) k := by
    filter_upwards [hle] with y hy
    simp only [heq, sub_self]
    linarith
  have hc : HasDerivAt (fun k' => u (f k' - kt)) (u' * f') k := by
    have := hu.comp k (hf.sub_const kt)
    simpa [Function.comp_def] using this
  have := hmin.hasDerivAt_eq_zero (hdv.sub (hc.add_const (β * v kt)))
  linarith

/-- LS, §3.1.4, p. 111: **the first-order condition of (3.1.15).** If `k̃` locally maximises
`k′ ↦ u(f(k) − k′) + βv(k′)` and `u`, `v` are differentiable there, then
`−u′(f(k) − k̃) + βv′(k̃) = 0`. -/
theorem eq_3_1_15_foc {u f v : ℝ → ℝ} {β k kt u' vt : ℝ} (hu : HasDerivAt u u' (f k - kt))
    (hdv : HasDerivAt v vt kt) (hmax : IsLocalMax (fun k' => u (f k - k') + β * v k') kt) :
    -u' + β * vt = 0 := by
  have hc : HasDerivAt (fun k' => u (f k - k')) (u' * (-1)) kt := by
    have := hu.comp kt ((hasDerivAt_id kt).const_sub (f k))
    simpa [Function.comp_def] using this
  have := hmax.hasDerivAt_eq_zero (hc.add (hdv.const_mul β))
  linarith

/-- LS, (3.1.17), p. 111: **the Euler equation of the Ramsey problem.** If `k̃` is an interior
local maximiser of the right side of (3.1.15) at `k`, and at `k̃` the policy `k̂` is optimal and
feasible at nearby stocks (so (3.1.16) holds at `k̃`), then
`u′(f(k) − k̃) = βu′(f(k̃) − k̂) f′(k̃)`. -/
theorem eq_3_1_17 {u f v u' f' : ℝ → ℝ} {β k kt kh vt : ℝ}
    (hu1 : HasDerivAt u (u' (f k - kt)) (f k - kt))
    (hu2 : HasDerivAt u (u' (f kt - kh)) (f kt - kh)) (hf : HasDerivAt f (f' kt) kt)
    (hdv : HasDerivAt v vt kt)
    (hmax : IsLocalMax (fun k' => u (f k - k') + β * v k') kt)
    (hle : ∀ᶠ k' in 𝓝 kt, u (f k' - kh) + β * v kh ≤ v k')
    (heq : v kt = u (f kt - kh) + β * v kh) :
    u' (f k - kt) = β * u' (f kt - kh) * f' kt := by
  have h1 := eq_3_1_15_foc hu1 hdv hmax
  have h2 := eq_3_1_16 hdv hu2 hf hle heq
  rw [h2] at h1
  linarith

/-- LS, p. 112: **(3.1.17) as `1 = βu′(c_{t+1})/u′(c_t) f′(k_{t+1})`**, with `c_t = f(k_t) −
k_{t+1}`, `c_{t+1} = f(k_{t+1}) − k_{t+2}`, when `u′(c_t) ≠ 0`. -/
theorem eq_3_1_17_ratio {u f v u' f' : ℝ → ℝ} {β k kt kh vt : ℝ}
    (hu1 : HasDerivAt u (u' (f k - kt)) (f k - kt))
    (hu2 : HasDerivAt u (u' (f kt - kh)) (f kt - kh)) (hf : HasDerivAt f (f' kt) kt)
    (hdv : HasDerivAt v vt kt)
    (hmax : IsLocalMax (fun k' => u (f k - k') + β * v k') kt)
    (hle : ∀ᶠ k' in 𝓝 kt, u (f k' - kh) + β * v kh ≤ v k')
    (heq : v kt = u (f kt - kh) + β * v kh) (hne : u' (f k - kt) ≠ 0) :
    1 = β * (u' (f kt - kh) / u' (f k - kt)) * f' kt := by
  have h := eq_3_1_17 hu1 hu2 hf hdv hmax hle heq
  field_simp
  linarith

end LS.DynamicProgramming

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Cobb–Douglas transition, logarithmic preferences

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §3.1.2 (pp. 109–110): the
Brock–Mirman problem `max ∑ βᵗ ln c_t` subject to `k_{t+1} + c_t = Ak_t^α`, `0 < α, β < 1`,
`A > 0`, solved by hand with value-function iteration and with guess and verify.

* **The key maximisation** (`bm_log_max`, `bm_log_max_eq`): for `c ≥ 0`, `y > 0`,
  `max_{0<k′<y} ln(y − k′) + c ln k′ = (1 + c) ln y + g(c)`, attained at `k′ = cy/(1 + c)`.
* **Value-function iteration from `v₀ = 0`** (`bmv`): `v_n(k) = a_n + b_n ln(Ak^α)` with
  `b_{n+1} = 1 + αβb_n` and `a_{n+1} = g(αβb_n) + β(a_n + b_n ln A)`; each step is a Bellman step
  (`bm_vfi_zero`, `bm_vfi_step`), the book's `v₁` and `v₂` (`bm_v1`, `bm_v2`), the coefficient of
  `ln k` is `αb_n = α∑_{j<n}(αβ)ʲ` (`bm_b_closed`), and the policies and values converge to
  `c = (1 − βα)Ak^α`, `k̃ = βαAk^α` and `v(k) = E + F ln k` (`bm_policy_limit`,
  `bm_value_limit`).
* **Guess and verify**: the first-order condition for the guess (3.1.12) gives (3.1.13)
  (`eq_3_1_13`); `E + F ln k` solves the Bellman equation iff `F = α/(1 − αβ)` and `E` is as printed
  (`eq_3_1_12`), with policy (3.1.14) (`eq_3_1_14`, `eq_3_1_12_bellman`); `F` is the geometric sum
  `α(1 + αβ + (αβ)² + …)` (`bmF_hasSum`).
* **Capital dynamics** (p. 110): `ln k_{t+1} = ln Aβα + α ln k_t`, `k_t → k_∞`,
  `k_∞ = Aβαk_∞^α`, `k_∞^{α−1} = (Aβα)⁻¹` (`bm_capital`).
* **The guessed function is the value of the sequence problem** (beyond the text, a verification
  theorem for unbounded log returns): the partial sums of every feasible plan, with or without
  shocks `y_{t+1} = Ak_{t+1}^α e^{ε_t}`, are bounded by the finite-horizon value
  (`bm_pathwise_bound`); hence every feasible plan's partial sums are eventually below
  `v(k₀) + ε`, and the policy (3.1.14) attains `v(k₀)` (`bm_optimal`). The book's argument relies
  on uniqueness of the solution of the Bellman equation, which fails for unbounded returns in
  general; the verification theorem replaces it.
-/

namespace LS.DynamicProgramming

open Filter Topology

/-- The constant `g(c) = ln(1/(1 + c)) + c ln(c/(1 + c))` of one Bellman step with log utility
(LS, p. 110). -/
noncomputable def bmg (c : ℝ) : ℝ := Real.log (1 / (1 + c)) + c * Real.log (c / (1 + c))

/-- The coefficient `b_n` of `ln(Ak^α)` in the `n`-th value-function iterate (LS, p. 110):
`b₀ = 0`, `b_{n+1} = 1 + αβb_n`. -/
noncomputable def bmb (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + α * β * bmb α β n

/-- The constant `a_n` of the `n`-th value-function iterate (LS, p. 110): `a₀ = 0`,
`a_{n+1} = g(αβb_n) + β(a_n + b_n ln A)`. -/
noncomputable def bma (A α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => bmg (α * β * bmb α β n) + β * (bma A α β n + bmb α β n * Real.log A)

/-- The value-function iterates `v_n(k) = a_n + b_n ln(Ak^α)` from `v₀ = 0` (LS, p. 110). -/
noncomputable def bmv (A α β : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  bma A α β n + bmb α β n * Real.log (A * k ^ α)

/-- `F = α/(1 − αβ)` (LS, p. 110). -/
noncomputable def bmF (α β : ℝ) : ℝ := α / (1 - α * β)

/-- `E = (1 − β)⁻¹[ln A(1 − αβ) + βα/(1 − αβ) ln Aβα]` (LS, p. 110). -/
noncomputable def bmE (A α β : ℝ) : ℝ :=
  (1 - β)⁻¹ * (Real.log (A * (1 - α * β)) + β * α / (1 - α * β) * Real.log (A * β * α))

/-! ### The key maximisation -/

/-- LS, p. 110: the value of `ln(y − k′) + c ln k′` at `k′ = cy/(1 + c)` is
`(1 + c) ln y + g(c)`. -/
theorem bm_log_max_eq {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    Real.log (y - c * y / (1 + c)) + c * Real.log (c * y / (1 + c)) =
      (1 + c) * Real.log y + bmg c := by
  have h1c : 0 < 1 + c := by linarith
  have e1 : y - c * y / (1 + c) = y * (1 / (1 + c)) := by field_simp; ring
  have e2 : c * y / (1 + c) = y * (c / (1 + c)) := by ring
  rw [e1, e2, Real.log_mul hy.ne' (by positivity), Real.log_mul hy.ne' (by positivity), bmg]
  ring

/-- LS, p. 110: **the key maximisation.** For `c ≥ 0`, `y > 0` and `0 < k′ < y`,
`ln(y − k′) + c ln k′ ≤ (1 + c) ln y + g(c)`. -/
theorem bm_log_max {c y k' : ℝ} (hc : 0 ≤ c) (hy : 0 < y) (hk : 0 < k') (hky : k' < y) :
    Real.log (y - k') + c * Real.log k' ≤ (1 + c) * Real.log y + bmg c := by
  rcases hc.eq_or_lt with h0 | hc
  · subst h0
    simp only [zero_mul, add_zero, bmg, add_zero, one_mul, div_one, Real.log_one]
    exact Real.log_le_log (by linarith) (by linarith)
  have h1c : 0 < 1 + c := by linarith
  have hs1 : 0 < y / (1 + c) := by positivity
  have hs2 : 0 < c * y / (1 + c) := by positivity
  have h1 : Real.log (y - k') - Real.log (y / (1 + c)) ≤ (y - k') / (y / (1 + c)) - 1 := by
    rw [← Real.log_div (by linarith) hs1.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hs1)
  have h2 : Real.log k' - Real.log (c * y / (1 + c)) ≤ k' / (c * y / (1 + c)) - 1 := by
    rw [← Real.log_div hk.ne' hs2.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hk hs2)
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have hz : (y - k') / (y / (1 + c)) - 1 + c * (k' / (c * y / (1 + c)) - 1) = 0 := by
    field_simp; ring
  have heq := bm_log_max_eq hc hy
  have e1 : y - c * y / (1 + c) = y / (1 + c) := by field_simp; ring
  rw [e1] at heq
  rw [← heq]
  nlinarith

/-! ### Value-function iteration (p. 110) -/

theorem bmb_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ bmb α β n := by
  induction n with
  | zero => simp [bmb]
  | succ n ih => simp only [bmb]; positivity

theorem bmb_succ_pos {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) : 0 < bmb α β (n + 1) := by
  simp only [bmb]; have := bmb_nonneg hα hβ n; positivity

/-- LS, p. 110: `ln(Ak^α) = ln A + α ln k`. -/
theorem bm_log_Ak {A α k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    Real.log (A * k ^ α) = Real.log A + α * Real.log k := by
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hk α).ne', Real.log_rpow hk]

/-- LS, p. 110: `b_n = ∑_{j<n} (αβ)ʲ`, so the coefficient of `ln k` in `v_n` is
`αb_n = α∑_{j<n}(αβ)ʲ`. -/
theorem bm_b_closed (α β : ℝ) (n : ℕ) : bmb α β n = ∑ j ∈ Finset.range n, (α * β) ^ j := by
  induction n with
  | zero => simp [bmb]
  | succ n ih =>
    rw [bmb, ih, Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ => by ring)

/-- LS, p. 110: **the first step of value-function iteration.** From `v₀ = 0`, the one-period
problem `max_{0 ≤ k̃ < Ak^α} ln(Ak^α − k̃)` is solved by `k̃ = 0`, `c = Ak^α`, with value
`v₁(k)`. -/
theorem bm_vfi_zero {A α β k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    (∀ k' ∈ Set.Ico 0 (A * k ^ α),
      Real.log (A * k ^ α - k') + β * bmv A α β 0 k' ≤ bmv A α β 1 k) ∧
      Real.log (A * k ^ α - 0) + β * bmv A α β 0 0 = bmv A α β 1 k := by
  have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
  have h1 : bmv A α β 1 k = Real.log (A * k ^ α) := by
    simp [bmv, bma, bmb, bmg]
  have h0 : ∀ x, bmv A α β 0 x = 0 := fun x => by simp [bmv, bma, bmb]
  refine ⟨fun k' hk' => ?_, ?_⟩
  · rw [h0, h1, mul_zero, add_zero]
    exact Real.log_le_log (by linarith [hk'.2]) (by linarith [hk'.1])
  · rw [h0, h1, mul_zero, add_zero, sub_zero]

/-- LS, (3.1.10), p. 110: **one step of value-function iteration.** For every `n`, `k > 0` and
`0 < k̃ < Ak^α`, `ln(Ak^α − k̃) + βv_n(k̃) ≤ v_{n+1}(k)`, and for `n ≥ 1` the bound is attained at
`k̃ = αβb_n/(1 + αβb_n) Ak^α`. -/
theorem bm_vfi_step {A α β k : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (n : ℕ) :
    (∀ k' ∈ Set.Ioo 0 (A * k ^ α),
      Real.log (A * k ^ α - k') + β * bmv A α β n k' ≤ bmv A α β (n + 1) k) ∧
    (0 < n → Real.log (A * k ^ α - α * β * bmb α β n / (1 + α * β * bmb α β n) * (A * k ^ α)) +
        β * bmv A α β n (α * β * bmb α β n / (1 + α * β * bmb α β n) * (A * k ^ α)) =
      bmv A α β (n + 1) k) := by
  have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
  set c := α * β * bmb α β n with hcdef
  have hc0 : 0 ≤ c := by have := bmb_nonneg hα.le hβ.le n; positivity
  have hnext : bmv A α β (n + 1) k = (1 + c) * Real.log (A * k ^ α) + bmg c +
      β * (bma A α β n + bmb α β n * Real.log A) := by
    simp only [bmv, bma, bmb, ← hcdef]; ring
  have hval : ∀ k', 0 < k' → Real.log (A * k ^ α - k') + β * bmv A α β n k' =
      Real.log (A * k ^ α - k') + c * Real.log k' +
        β * (bma A α β n + bmb α β n * Real.log A) := fun k' hk' => by
    simp only [bmv, bm_log_Ak hA hk', hcdef]; ring
  refine ⟨fun k' hk' => ?_, fun hn => ?_⟩
  · rw [hval k' hk'.1, hnext]
    have := bm_log_max hc0 hy hk'.1 hk'.2
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hcp : 0 < c := mul_pos (mul_pos hα hβ) (bmb_succ_pos hα.le hβ.le m)
    have hpos : 0 < c / (1 + c) * (A * k ^ α) := by positivity
    rw [hval _ hpos, hnext]
    have e : c / (1 + c) * (A * k ^ α) = c * (A * k ^ α) / (1 + c) := by ring
    rw [e, bm_log_max_eq hcp hy]

/-- LS, p. 110: **`v₁`.** `v₁(k) = ln A + α ln k`. -/
theorem bm_v1 {A α β k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    bmv A α β 1 k = Real.log A + α * Real.log k := by
  simp [bmv, bma, bmb, bmg, bm_log_Ak hA hk]

/-- LS, p. 110: **the second step.** At the second step `k̃ = βα/(1 + βα) Ak^α`,
`c = Ak^α/(1 + βα)`, and
`v₂(k) = ln(A/(1 + αβ)) + β ln A + αβ ln(αβA/(1 + αβ)) + α(1 + αβ) ln k`. -/
theorem bm_v2 {A α β k : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) :
    A * k ^ α - β * α / (1 + β * α) * (A * k ^ α) = A * k ^ α / (1 + β * α) ∧
    Real.log (A * k ^ α - β * α / (1 + β * α) * (A * k ^ α)) +
        β * bmv A α β 1 (β * α / (1 + β * α) * (A * k ^ α)) = bmv A α β 2 k ∧
    bmv A α β 2 k = Real.log (A / (1 + α * β)) + β * Real.log A +
      α * β * Real.log (α * β * A / (1 + α * β)) + α * (1 + α * β) * Real.log k := by
  have hq : 0 < α * β := mul_pos hα hβ
  have h1q : 0 < 1 + α * β := by linarith
  have hb1 : bmb α β 1 = 1 := by simp [bmb]
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · have h := (bm_vfi_step hA hα hβ hk 1).2 one_pos
    rw [hb1, mul_one] at h
    rw [show β * α = α * β by ring]
    exact h
  · have ha2 : bma A α β 2 = bmg (α * β) + β * Real.log A := by
      simp [bma, bmb, bmg]
    have hb2 : bmb α β 2 = 1 + α * β := by simp [bmb]
    have l1 : Real.log (A / (1 + α * β)) = Real.log A - Real.log (1 + α * β) :=
      Real.log_div hA.ne' h1q.ne'
    have l2 : Real.log (α * β * A / (1 + α * β)) =
        Real.log (α * β) + Real.log A - Real.log (1 + α * β) := by
      rw [Real.log_div (by positivity) h1q.ne', Real.log_mul hq.ne' hA.ne']
    have l3 : Real.log (α * β / (1 + α * β)) = Real.log (α * β) - Real.log (1 + α * β) :=
      Real.log_div hq.ne' h1q.ne'
    have l4 : Real.log (1 / (1 + α * β)) = -Real.log (1 + α * β) := by
      rw [one_div, Real.log_inv]
    rw [bmv, ha2, hb2, bm_log_Ak hA hk, bmg, l1, l2, l3, l4]
    ring

/-- `b_n → 1/(1 − αβ)`. -/
theorem bmb_tendsto {α β : ℝ} (hq0 : 0 ≤ α * β) (hq1 : α * β < 1) :
    Tendsto (bmb α β) atTop (𝓝 (1 - α * β)⁻¹) := by
  have e : bmb α β = fun n => ∑ j ∈ Finset.range n, (α * β) ^ j := funext (bm_b_closed α β)
  rw [e]
  exact (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat

/-- LS, p. 110: **the limiting policy functions.** The saving rate `αβb_n/(1 + αβb_n)` converges
to `βα` and the consumption rate `1/(1 + αβb_n)` to `1 − βα`, i.e. `k̃ = βαAk^α`,
`c = (1 − βα)Ak^α`. -/
theorem bm_policy_limit {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n => α * β * bmb α β n / (1 + α * β * bmb α β n)) atTop (𝓝 (β * α)) ∧
      Tendsto (fun n => 1 / (1 + α * β * bmb α β n)) atTop (𝓝 (1 - β * α)) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have hb : Tendsto (bmb α β) atTop (𝓝 (1 - α * β)⁻¹) := bmb_tendsto hq.le hq1
  have hd : Tendsto (fun n => 1 + α * β * bmb α β n) atTop (𝓝 (1 + α * β * (1 - α * β)⁻¹)) :=
    (hb.const_mul _).const_add 1
  have hne : 1 + α * β * (1 - α * β)⁻¹ ≠ 0 := by
    have : 0 < (1 - α * β)⁻¹ := inv_pos.2 (by linarith)
    positivity
  have h1q : 1 - α * β ≠ 0 := by linarith
  have hu : (1 - α * β)⁻¹ * (1 - α * β) = 1 := inv_mul_cancel₀ h1q
  have hu0 : (1 - α * β)⁻¹ ≠ 0 := inv_ne_zero h1q
  generalize (1 - α * β)⁻¹ = u at hb hd hne hu hu0
  have e : 1 + α * β * u = u := by linear_combination -hu
  refine ⟨?_, ?_⟩
  · have := (hb.const_mul (α * β)).div hd hne
    have hl : α * β * u / u = β * α := by field_simp
    rw [e, hl] at this
    exact this
  · have := (tendsto_const_nhds (x := (1 : ℝ))).div hd hne
    have e2 : 1 / u = 1 - β * α := by
      rw [div_eq_iff hu0]; linear_combination -hu
    rw [e, e2] at this
    exact this

/-- `g` is continuous at every `c > 0`. -/
theorem bmg_continuousAt {c : ℝ} (hc : 0 < c) : ContinuousAt bmg c := by
  have h1 : 0 < 1 + c := by linarith
  have hd : ContinuousAt (fun y : ℝ => 1 + y) c := by fun_prop
  unfold bmg
  refine ContinuousAt.add ?_ ?_
  · exact (continuousAt_const.div hd h1.ne').log (one_div_pos.2 h1).ne'
  · exact continuousAt_id.mul ((continuousAt_id.div hd h1.ne').log (div_pos hc h1).ne')

/-- The limit of the forcing term `g(αβb_n) + βb_n ln A` of the recursion for `a_n`. -/
theorem bm_forcing_tendsto {A α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    Tendsto (fun n => bmg (α * β * bmb α β n) + β * (bmb α β n * Real.log A)) atTop
      (𝓝 (bmg (α * β / (1 - α * β)) + β * ((1 - α * β)⁻¹ * Real.log A))) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have hb : Tendsto (bmb α β) atTop (𝓝 (1 - α * β)⁻¹) := bmb_tendsto hq.le hq1
  have hc : Tendsto (fun n => α * β * bmb α β n) atTop (𝓝 (α * β / (1 - α * β))) := by
    have := hb.const_mul (α * β)
    simpa [div_eq_mul_inv] using this
  have hpos : 0 < α * β / (1 - α * β) := div_pos hq (by linarith)
  exact ((bmg_continuousAt hpos).tendsto.comp hc).add ((hb.mul_const _).const_mul β)

/-- The value of `g` at the limit: `g(αβ/(1 − αβ)) = ln(1 − αβ) + αβ/(1 − αβ) ln αβ`. -/
theorem bmg_limit {α β : ℝ} (hq1 : α * β < 1) :
    bmg (α * β / (1 - α * β)) =
      Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β) := by
  have h1q : 0 < 1 - α * β := by linarith
  have e1 : 1 + α * β / (1 - α * β) = 1 / (1 - α * β) := by field_simp; ring
  have e2 : α * β / (1 - α * β) / (1 / (1 - α * β)) = α * β := by field_simp
  rw [bmg, e1, e2, one_div_one_div]

/-- The constants `a_n` converge to `(g(αβ/(1 − αβ)) + βln A/(1 − αβ))/(1 − β)`. -/
theorem bma_tendsto {A α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (bma A α β) atTop
      (𝓝 ((bmg (α * β / (1 - α * β)) + β * ((1 - α * β)⁻¹ * Real.log A)) / (1 - β))) :=
  HM.BasicModels.lx_linear_rec_tendsto hβ0.le hβ1 (x := bma A α β)
    (fun n => by simp only [bma]; ring) (bm_forcing_tendsto (A := A) hα0 hα1 hβ0 hβ1)

/-- LS, p. 110: **the limiting value function.** For every `k > 0`, `v_n(k) → v(k) = E + F ln k`
with `E = (1 − β)⁻¹[ln A(1 − βα) + βα/(1 − βα) ln Aβα]` and `F = α/(1 − βα)`. -/
theorem bm_value_limit {A α β k : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hk : 0 < k) :
    Tendsto (fun n => bmv A α β n k) atTop (𝓝 (bmE A α β + bmF α β * Real.log k)) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  have hb : Tendsto (bmb α β) atTop (𝓝 (1 - α * β)⁻¹) := bmb_tendsto hq.le hq1
  have ha := bma_tendsto (A := A) hα0 hα1 hβ0 hβ1
  have h := ha.add (hb.mul_const (Real.log (A * k ^ α)))
  have l1 : Real.log (A * (1 - α * β)) = Real.log A + Real.log (1 - α * β) :=
    Real.log_mul hA.ne' h1q.ne'
  have l2 : Real.log (A * β * α) = Real.log A + Real.log β + Real.log α := by
    rw [Real.log_mul (mul_pos hA hβ0).ne' hα0.ne', Real.log_mul hA.ne' hβ0.ne']
  have l3 : Real.log (α * β) = Real.log α + Real.log β := Real.log_mul hα0.ne' hβ0.ne'
  have hval : (bmg (α * β / (1 - α * β)) + β * ((1 - α * β)⁻¹ * Real.log A)) / (1 - β) +
      (1 - α * β)⁻¹ * Real.log (A * k ^ α) = bmE A α β + bmF α β * Real.log k := by
    rw [bmg_limit hq1, bm_log_Ak hA hk, bmE, bmF, l1, l2, l3]
    have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
    ring
  rw [← hval]
  exact h

/-! ### Guess and verify (pp. 110) -/

/-- LS, (3.1.13), p. 110: **the first-order condition for the guess (3.1.12).** For `v = E + F ln k`
with `F > 0` and `0 < k̃ < Ak^α`, the derivative of `ln(Ak^α − k̃) + βv(k̃)` is
`−1/(Ak^α − k̃) + βF/k̃`; it vanishes iff `k̃ = βF/(1 + βF) Ak^α` (which maximises the right
side, `eq_3_1_13_max`). -/
theorem eq_3_1_13 {A α β E F k kt : ℝ} (hA : 0 < A) (hβ : 0 < β) (hF : 0 < F) (hk : 0 < k)
    (hkt : kt ∈ Set.Ioo 0 (A * k ^ α)) :
    HasDerivAt (fun k' => Real.log (A * k ^ α - k') + β * (E + F * Real.log k'))
        (-1 / (A * k ^ α - kt) + β * F / kt) kt ∧
      (-1 / (A * k ^ α - kt) + β * F / kt = 0 ↔ kt = β * F / (1 + β * F) * (A * k ^ α)) := by
  have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
  obtain ⟨h0, h1⟩ := hkt
  have hs : 0 < A * k ^ α - kt := by linarith
  have hc : 0 < β * F := mul_pos hβ hF
  refine ⟨?_, ?_⟩
  · have d1 : HasDerivAt (fun k' => Real.log (A * k ^ α - k')) (-1 / (A * k ^ α - kt)) kt := by
      have := ((hasDerivAt_id kt).const_sub (A * k ^ α)).log hs.ne'
      simpa [neg_div] using this
    have d2 : HasDerivAt (fun k' => β * (E + F * Real.log k')) (β * F / kt) kt := by
      have := (((Real.hasDerivAt_log h0.ne').const_mul F).const_add E).const_mul β
      convert this using 1
      field_simp
    exact d1.add d2
  · constructor
    · intro h
      field_simp at h
      field_simp
      nlinarith
    · intro h
      rw [h]
      field_simp
      ring

/-- LS, (3.1.13), p. 110: for `v = E + F ln k` with `F > 0`, the policy (3.1.13)
`k̃ = βF/(1 + βF) Ak^α` maximises `ln(Ak^α − k̃) + βv(k̃)` over `0 < k̃ < Ak^α`. -/
theorem eq_3_1_13_max {A α β E F k : ℝ} (hA : 0 < A) (hβ : 0 < β) (hF : 0 < F) (hk : 0 < k) :
    ∀ k' ∈ Set.Ioo 0 (A * k ^ α), Real.log (A * k ^ α - k') + β * (E + F * Real.log k') ≤
      Real.log (A * k ^ α - β * F / (1 + β * F) * (A * k ^ α)) +
        β * (E + F * Real.log (β * F / (1 + β * F) * (A * k ^ α))) := by
  intro k' hk'
  have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
  have hc : 0 < β * F := mul_pos hβ hF
  have key := bm_log_max hc.le hy hk'.1 hk'.2
  have heq := bm_log_max_eq hc hy
  have e : β * F / (1 + β * F) * (A * k ^ α) = β * F * (A * k ^ α) / (1 + β * F) := by ring
  rw [e]
  nlinarith

/-- LS, (3.1.12), p. 110: **guess and verify.** With `F > 0` and the policy (3.1.13), the guess
`v(k) = E + F ln k` reproduces itself under the Bellman equation for all `k > 0` iff
`F = α/(1 − αβ)` and `E = (1 − β)⁻¹[ln A(1 − αβ) + βα/(1 − αβ) ln Aβα]`. -/
theorem eq_3_1_12 {A α β E F : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hF : 0 < F) :
    (∀ k > 0, Real.log (A * k ^ α - β * F / (1 + β * F) * (A * k ^ α)) +
        β * (E + F * Real.log (β * F / (1 + β * F) * (A * k ^ α))) = E + F * Real.log k) ↔
      F = bmF α β ∧ E = bmE A α β := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  have hc : 0 < β * F := mul_pos hβ0 hF
  -- the right side at the policy
  have hrhs : ∀ k > 0, Real.log (A * k ^ α - β * F / (1 + β * F) * (A * k ^ α)) +
      β * (E + F * Real.log (β * F / (1 + β * F) * (A * k ^ α))) =
      (1 + β * F) * (Real.log A + α * Real.log k) + bmg (β * F) + β * E := by
    intro k hk
    have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
    have e : β * F / (1 + β * F) * (A * k ^ α) = β * F * (A * k ^ α) / (1 + β * F) := by ring
    have := bm_log_max_eq hc hy
    rw [e, ← bm_log_Ak hA hk]
    linarith
  -- solving for `F` and `E`
  have hsolve : F = α * (1 + β * F) → E = (1 + β * F) * Real.log A + bmg (β * F) + β * E →
      F = bmF α β ∧ E = bmE A α β := by
    intro hF' hE'
    have hFv : F = bmF α β := by
      rw [bmF, eq_div_iff h1q.ne']; linarith
    refine ⟨hFv, ?_⟩
    have e1 : β * F = α * β / (1 - α * β) := by rw [hFv, bmF]; ring
    have e2 : 1 + β * F = 1 / (1 - α * β) := by rw [e1]; field_simp; ring
    rw [e1, bmg_limit hq1] at hE'
    have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    rw [bmE, Real.log_mul hA.ne' h1q.ne', Real.log_mul (mul_pos hA hβ0).ne' hα0.ne',
      Real.log_mul hA.ne' hβ0.ne']
    rw [Real.log_mul hα0.ne' hβ0.ne'] at hE'
    have h1q' : 1 - β * α ≠ 0 := by linarith
    field_simp
    field_simp at hE'
    rw [show (1 : ℝ) - β * α = 1 - α * β by ring]
    linear_combination hE'
  constructor
  · intro h
    have k1 := h 1 one_pos
    have ke := h (Real.exp 1) (Real.exp_pos 1)
    rw [hrhs 1 one_pos, Real.log_one] at k1
    rw [hrhs _ (Real.exp_pos 1), Real.log_exp] at ke
    exact hsolve (by linarith) (by linarith)
  · rintro ⟨hFv, hEv⟩ k hk
    rw [hrhs k hk]
    have e1 : β * F = α * β / (1 - α * β) := by rw [hFv, bmF]; ring
    have e2 : 1 + β * F = 1 / (1 - α * β) := by rw [e1]; field_simp; ring
    rw [e1, bmg_limit hq1, ← e1, e2, hEv, hFv, bmE, bmF,
      Real.log_mul hA.ne' h1q.ne', Real.log_mul (mul_pos hA hβ0).ne' hα0.ne',
      Real.log_mul hA.ne' hβ0.ne', Real.log_mul hα0.ne' hβ0.ne']
    have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
    ring

/-- LS, (3.1.14), p. 110: with `F = α/(1 − αβ)`, the policy (3.1.13) is `k̃ = βαAk^α`. -/
theorem eq_3_1_14 {α β : ℝ} (hq1 : α * β < 1) (A k : ℝ) :
    β * bmF α β / (1 + β * bmF α β) * (A * k ^ α) = β * α * A * k ^ α := by
  have h1q : 1 - α * β ≠ 0 := by linarith
  have h1q' : 1 - β * α ≠ 0 := by linarith
  rw [bmF]
  field_simp
  ring

/-- LS, p. 110: **`F` is a geometric sum**, `F = α[1 + αβ + (αβ)² + …]`. -/
theorem bmF_hasSum {α β : ℝ} (hq0 : 0 ≤ α * β) (hq1 : α * β < 1) :
    HasSum (fun j : ℕ => α * (α * β) ^ j) (bmF α β) := by
  have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left α
  simpa [bmF, div_eq_mul_inv] using this

/-- LS, (3.1.12)–(3.1.14), p. 110: **`v = E + F ln k` solves the Bellman equation** with the policy
`k̃ = βαAk^α`: for every `k > 0` and `0 < k̃ < Ak^α`,
`ln(Ak^α − k̃) + βv(k̃) ≤ v(k)`, with equality at `k̃ = βαAk^α`. -/
theorem eq_3_1_12_bellman {A α β k : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hk : 0 < k) :
    (∀ k' ∈ Set.Ioo 0 (A * k ^ α), Real.log (A * k ^ α - k') +
        β * (bmE A α β + bmF α β * Real.log k') ≤ bmE A α β + bmF α β * Real.log k) ∧
      Real.log (A * k ^ α - β * α * A * k ^ α) +
        β * (bmE A α β + bmF α β * Real.log (β * α * A * k ^ α)) =
      bmE A α β + bmF α β * Real.log k := by
  have hq1 : α * β < 1 := by nlinarith
  have hF : 0 < bmF α β := div_pos hα0 (by linarith)
  have hfix := (eq_3_1_12 (E := bmE A α β) hA hα0 hα1 hβ0 hβ1 hF).2 ⟨rfl, rfl⟩ k hk
  have hpol := eq_3_1_14 hq1 A k
  rw [hpol] at hfix
  refine ⟨fun k' hk' => ?_, ?_⟩
  · have := eq_3_1_13_max (E := bmE A α β) hA hβ0 hF hk k' hk'
    rw [hpol] at this
    linarith
  · have e : A * k ^ α - β * α * A * k ^ α = A * k ^ α - β * α * A * k ^ α := rfl
    rw [e]
    linarith

/-! ### Capital dynamics (p. 110) -/

/-- LS, p. 110: **convergence of capital.** Under `k_{t+1} = Aβαk_t^α` with `k₀ > 0`:
`ln k_{t+1} = ln Aβα + α ln k_t`; `k_t → k_∞ = (Aβα)^{1/(1−α)}`; `k_∞ = Aβαk_∞^α`; and
`k_∞^{α−1} = (Aβα)⁻¹`. -/
theorem bm_capital {A α β : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    {k : ℕ → ℝ} (hk0 : 0 < k 0) (hk : ∀ t, k (t + 1) = A * β * α * k t ^ α) :
    (∀ t, Real.log (k (t + 1)) = Real.log (A * β * α) + α * Real.log (k t)) ∧
      Tendsto k atTop (𝓝 ((A * β * α) ^ (1 / (1 - α)))) ∧
      A * β * α * ((A * β * α) ^ (1 / (1 - α))) ^ α = (A * β * α) ^ (1 / (1 - α)) ∧
      ((A * β * α) ^ (1 / (1 - α))) ^ (α - 1) = (A * β * α)⁻¹ := by
  have hq : 0 < A * β * α := by positivity
  have hpos : ∀ t, 0 < k t := fun t => by
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hk]; exact mul_pos hq (Real.rpow_pos_of_pos ih α)
  have hK : ∀ t, k (t + 1) = α * (A * β) * k t ^ α := fun t => by rw [hk]; ring
  obtain ⟨hfix, hlim⟩ := HM.BasicModels.fig_1_4_converges hα0 hα1 (mul_pos hA hβ0) hk0 hK
  have e : α * (A * β) = A * β * α := by ring
  rw [e] at hfix hlim
  refine ⟨fun t => ?_, hlim, hfix, ?_⟩
  · rw [hk, Real.log_mul hq.ne' (Real.rpow_pos_of_pos (hpos t) α).ne', Real.log_rpow (hpos t)]
  · rw [← Real.rpow_mul hq.le]
    have h1α : (1 : ℝ) - α ≠ 0 := by linarith
    have : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    rw [this, Real.rpow_neg_one]

/-! ### The guessed function is the value of the sequence problem -/

/-- **A pathwise finite-horizon bound** (beyond the text; used for (3.1.3) in §3.1.2 and for
Exercise 3.1). Let `y_{t+1} = Ak_t^α e^{ε_t}` with `0 < k_t < y_t` (`k_t` is next period's capital,
`y_t − k_t` consumption). Then for every horizon `T`,
`∑_{t<T} βᵗ ln(y_t − k_t) ≤ a_T + b_T ln y₀ + ∑_{s<T} β^{s+1} b_{T−1−s} ε_s`. -/
theorem bm_pathwise_bound {A α β : ℝ} (hA : 0 < A) (hα : 0 ≤ α) (hβ : 0 ≤ β) (T : ℕ) :
    ∀ (y kk e : ℕ → ℝ), 0 < y 0 → (∀ t, 0 < kk t) → (∀ t, kk t < y t) →
      (∀ t, y (t + 1) = A * kk t ^ α * Real.exp (e t)) →
      ∑ t ∈ Finset.range T, β ^ t * Real.log (y t - kk t) ≤
        bma A α β T + bmb α β T * Real.log (y 0) +
          ∑ s ∈ Finset.range T, β ^ (s + 1) * bmb α β (T - 1 - s) * e s := by
  induction T with
  | zero => intro y kk e _ _ _ _; simp [bma, bmb]
  | succ T ih =>
    intro y kk e hy0 hk hky hy
    have hy1 : 0 < y 1 := by
      rw [hy 0]; exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos (hk 0) α)) (Real.exp_pos _)
    have hIH := ih (fun t => y (t + 1)) (fun t => kk (t + 1)) (fun t => e (t + 1)) hy1
      (fun t => hk (t + 1)) (fun t => hky (t + 1)) (fun t => hy (t + 1))
    have hlog1 : Real.log (y 1) = Real.log A + α * Real.log (kk 0) + e 0 := by
      rw [hy 0, Real.log_mul (mul_pos hA (Real.rpow_pos_of_pos (hk 0) α)).ne'
        (Real.exp_pos _).ne', bm_log_Ak hA (hk 0), Real.log_exp]
    have hb0 := bmb_nonneg hα hβ T
    have hc : 0 ≤ α * β * bmb α β T := by positivity
    have hmax := bm_log_max hc hy0 (hk 0) (hky 0)
    -- split the sums at `t = 0`
    rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ' (fun s => β ^ (s + 1) * bmb α β (T + 1 - 1 - s) * e s)]
    have hsum1 : ∑ t ∈ Finset.range T, β ^ (t + 1) * Real.log (y (t + 1) - kk (t + 1)) =
        β * ∑ t ∈ Finset.range T, β ^ t * Real.log (y (t + 1) - kk (t + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    have hsum2 : ∑ s ∈ Finset.range T, β ^ (s + 1 + 1) * bmb α β (T + 1 - 1 - (s + 1)) *
        e (s + 1) = β * ∑ s ∈ Finset.range T, β ^ (s + 1) * bmb α β (T - 1 - s) * e (s + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : T + 1 - 1 - (s + 1) = T - 1 - s := by omega
      rw [this]; ring
    rw [hsum1, hsum2]
    have hstep := mul_le_mul_of_nonneg_left hIH hβ
    rw [hlog1] at hstep
    have ha : bma A α β (T + 1) = bmg (α * β * bmb α β T) +
        β * (bma A α β T + bmb α β T * Real.log A) := rfl
    have hbb : bmb α β (T + 1) = 1 + α * β * bmb α β T := rfl
    have hT : T + 1 - 1 - 0 = T := by omega
    rw [ha, hbb, hT]
    simp only [pow_zero, one_mul, zero_add, pow_one]
    nlinarith [hstep, hmax]

/-- A linear recursion `n_{t+1} = L + αn_t` has
`∑ βᵗn_t = n₀/(1 − αβ) + βL/((1 − β)(1 − αβ))` (used for the values of the policies
`k̃ = hAk^α`). -/
theorem bm_hasSum_linrec {α β L : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n : ℕ → ℝ} (hn : ∀ t, n (t + 1) = L + α * n t) :
    HasSum (fun t => β ^ t * n t)
      (n 0 / (1 - α * β) + β * L / ((1 - β) * (1 - α * β))) := by
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  have hq1 : α * β < 1 := by nlinarith
  have hclosed : ∀ t, n t = α ^ t * (n 0 - L / (1 - α)) + L / (1 - α) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hn, ih, pow_succ]; field_simp; ring
  have h1 := (hasSum_geometric_of_lt_one (mul_nonneg hα0 hβ0) hq1).mul_right
    (n 0 - L / (1 - α))
  have h2 := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (L / (1 - α))
  have h := h1.add h2
  convert h using 1
  · funext t; rw [hclosed t, mul_pow]; ring
  · have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    have h1q : 1 - α * β ≠ 0 := by linarith
    field_simp
    ring

/-- LS, (3.1.3) and (3.1.14), p. 110 (beyond the text: a verification theorem for unbounded log
returns). For every feasible plan, `k_t > 0`, `c_t > 0`, `k_{t+1} + c_t = Ak_t^α`, the partial
sums `∑_{t<T} βᵗ ln c_t` are bounded by the finite-horizon values `v_T(k₀)`, which converge to
`v(k₀) = E + F ln k₀`; so every plan's partial sums are eventually below `v(k₀) + ε`, a plan whose
sum converges has sum at most `v(k₀)`, and the policy (3.1.14) attains `v(k₀)`. -/
theorem bm_optimal {A α β : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) {k c : ℕ → ℝ} (hk : ∀ t, 0 < k t) (hc : ∀ t, 0 < c t)
    (hkc : ∀ t, k (t + 1) + c t = A * k t ^ α) :
    (∀ T, ∑ t ∈ Finset.range T, β ^ t * Real.log (c t) ≤ bmv A α β T (k 0)) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∑ t ∈ Finset.range T, β ^ t * Real.log (c t) ≤
        bmE A α β + bmF α β * Real.log (k 0) + ε) ∧
      (∀ L, HasSum (fun t => β ^ t * Real.log (c t)) L →
        L ≤ bmE A α β + bmF α β * Real.log (k 0)) ∧
      HasSum (fun t => β ^ t * Real.log ((1 - β * α) * A *
          ((fun s => (fun x => β * α * A * x ^ α)^[s] (k 0)) t) ^ α))
        (bmE A α β + bmF α β * Real.log (k 0)) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have hbound : ∀ T, ∑ t ∈ Finset.range T, β ^ t * Real.log (c t) ≤ bmv A α β T (k 0) := by
    intro T
    have hy0 : 0 < A * k 0 ^ α := mul_pos hA (Real.rpow_pos_of_pos (hk 0) α)
    have h := bm_pathwise_bound hA hα0.le hβ0.le T (fun t => A * k t ^ α) (fun t => k (t + 1))
      (fun _ => 0) hy0 (fun t => hk (t + 1)) (fun t => by linarith [hkc t, hc t])
      (fun t => by simp)
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
    have e : ∀ t, A * k t ^ α - k (t + 1) = c t := fun t => by linarith [hkc t]
    simp only [e] at h
    exact h
  have hlim := bm_value_limit hA hα0 hα1 hβ0 hβ1 (hk 0)
  refine ⟨hbound, fun ε hε => ?_, fun L hL => ?_, ?_⟩
  · filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with T hT
    exact (hbound T).trans hT.le
  · exact le_of_tendsto_of_tendsto' hL.tendsto_sum_nat hlim hbound
  · -- the policy plan
    set kp : ℕ → ℝ := fun s => (fun x => β * α * A * x ^ α)^[s] (k 0) with hkp
    have hkp_succ : ∀ t, kp (t + 1) = β * α * A * kp t ^ α := fun t => by
      simp only [hkp]; rw [Function.iterate_succ_apply']
    have hkp_pos : ∀ t, 0 < kp t := fun t => by
      induction t with
      | zero => simpa [hkp] using hk 0
      | succ t ih => rw [hkp_succ]; have := Real.rpow_pos_of_pos ih α; positivity
    have hn : ∀ t, Real.log (kp (t + 1)) = Real.log (β * α * A) + α * Real.log (kp t) :=
      fun t => by
        rw [hkp_succ, Real.log_mul (by positivity) (Real.rpow_pos_of_pos (hkp_pos t) α).ne',
          Real.log_rpow (hkp_pos t)]
    have hs := bm_hasSum_linrec (n := fun t => Real.log (kp t)) hα0.le hα1 hβ0.le hβ1 hn
    have hs1 := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_right
      (Real.log ((1 - β * α) * A))
    have h := hs1.add (hs.mul_left α)
    have h1q : 0 < 1 - α * β := by linarith
    have h1q' : 0 < 1 - β * α := by linarith
    convert h using 1
    · funext t
      have hp := Real.rpow_pos_of_pos (hkp_pos t) α
      rw [Real.log_mul (by positivity) hp.ne', Real.log_rpow (hkp_pos t)]
      ring
    · have hk0 : kp 0 = k 0 := rfl
      rw [hk0, bmE, bmF, Real.log_mul (by positivity) hA.ne', Real.log_mul hA.ne' h1q.ne',
        Real.log_mul (mul_pos hA hβ0).ne' hα0.ne', Real.log_mul hA.ne' hβ0.ne',
        Real.log_mul (mul_pos hβ0 hα0).ne' hA.ne', Real.log_mul hβ0.ne' hα0.ne',
        show (1 : ℝ) - β * α = 1 - α * β by ring]
      have h1β : (1 : ℝ) - β ≠ 0 := by linarith
      field_simp
      ring

/-- LS, (3.1.17), p. 111, in the Brock–Mirman example (§3.1.2): **an instance of the Euler
equation.** With `u = ln`, `f(k) = Ak^α`, `v = E + F ln k` and the policy `k̃ = βαAk^α`, the
hypotheses of `eq_3_1_17` hold at every `k > 0`, so
`1/(Ak^α − k̃) = β · 1/(Ak̃^α − k̂) · αAk̃^{α−1}` with `k̂ = βαAk̃^α`. -/
theorem eq_3_1_17_brock_mirman {A α β k : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) :
    (A * k ^ α - β * α * A * k ^ α)⁻¹ =
      β * (A * (β * α * A * k ^ α) ^ α - β * α * A * (β * α * A * k ^ α) ^ α)⁻¹ *
        (A * (α * (β * α * A * k ^ α) ^ (α - 1))) := by
  set kt := β * α * A * k ^ α with hkt
  set kh := β * α * A * kt ^ α with hkh
  set v : ℝ → ℝ := fun x => bmE A α β + bmF α β * Real.log x with hvdef
  have hq1 : β * α < 1 := by nlinarith
  have hkp : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hktp : 0 < kt := by positivity
  have hktp' : 0 < kt ^ α := Real.rpow_pos_of_pos hktp α
  have hkhp : 0 < kh := by positivity
  have hkt_lt : kt < A * k ^ α := by
    rw [hkt]; nlinarith [mul_pos hA hkp]
  have hkh_lt : kh < A * kt ^ α := by
    rw [hkh]; nlinarith [mul_pos hA hktp']
  have hfd : HasDerivAt (fun x : ℝ => A * x ^ α) (A * (α * kt ^ (α - 1))) kt :=
    (Real.hasDerivAt_rpow_const (Or.inl hktp.ne')).const_mul A
  have hdv : HasDerivAt v (bmF α β * kt⁻¹) kt :=
    ((Real.hasDerivAt_log hktp.ne').const_mul (bmF α β)).const_add (bmE A α β)
  have hu1 : HasDerivAt Real.log (A * k ^ α - kt)⁻¹ (A * k ^ α - kt) :=
    Real.hasDerivAt_log (by linarith)
  have hu2 : HasDerivAt Real.log (A * kt ^ α - kh)⁻¹ (A * kt ^ α - kh) :=
    Real.hasDerivAt_log (by linarith)
  obtain ⟨hb1, hb2⟩ := eq_3_1_12_bellman hA hα0 hα1 hβ0 hβ1 hk
  obtain ⟨-, hc2⟩ := eq_3_1_12_bellman hA hα0 hα1 hβ0 hβ1 hktp
  have hmax : IsLocalMax (fun k' => Real.log ((fun x : ℝ => A * x ^ α) k - k') + β * v k') kt := by
    filter_upwards [Ioo_mem_nhds hktp hkt_lt] with k' hk'
    have h1 := hb1 k' hk'
    simp only [hvdef]
    rw [← hkt] at hb2
    linarith
  have hle : ∀ᶠ k' in 𝓝 kt, Real.log ((fun x : ℝ => A * x ^ α) k' - kh) + β * v kh ≤ v k' := by
    have hcont : ContinuousAt (fun x : ℝ => A * x ^ α) kt := hfd.continuousAt
    filter_upwards [Ioi_mem_nhds hktp, hcont.eventually (lt_mem_nhds hkh_lt)] with k' hk' hk''
    exact (eq_3_1_12_bellman hA hα0 hα1 hβ0 hβ1 hk').1 kh ⟨hkhp, hk''⟩
  have heq : v kt = Real.log ((fun x : ℝ => A * x ^ α) kt - kh) + β * v kh := by
    simp only [hvdef]; rw [← hkh] at hc2; linarith
  exact eq_3_1_17 (u' := fun c => c⁻¹) (f := fun x => A * x ^ α)
    (f' := fun x => A * (α * x ^ (α - 1))) hu1 hu2 hfd hdv
    hmax hle heq

end LS.DynamicProgramming

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stochastic control problems

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §3.2 (pp. 112–113): the
problem `max E₀ ∑ βᵗ r(x_t, u_t)` subject to `x_{t+1} = g(x_t, u_t, ε_{t+1})`.

* **The Bellman equation (3.2.3) and its iteration (3.2.4)** (SLP Theorem 9.6): under bounded
  continuous returns and a continuous compact-valued constraint the stochastic Bellman operator
  has a unique bounded continuous fixed point, iterations converge from any bounded continuous
  `V₀`, and the policy correspondence is nonempty, compact-valued and u.h.c. (`eq_3_2_4`).
* **The first-order condition**, obtained by passing the derivative under the expectation
  (dominated convergence), `r₂(x, u) + βE[V′(g(x, u, ε))g₂(x, u, ε)] = 0` (`sto_foc`).
* **The envelope condition with a differentiable policy** (`sto_envelope`), and, when `x` does
  not enter the transition, the Benveniste–Scheinkman formula `V′(x) = r₁(x, h(x))` without a
  differentiable policy (`sto_bs`).
* **The stochastic Euler equation** `r₂(x, u) + βE[r₁(x̃, ũ)g₂(u, ε)] = 0` (`sto_euler`), with the
  stochastic Brock–Mirman instance (`sto_euler_log`).

The book's i.i.d. shocks with distribution `F` are a probability measure `μ` on a shock space
`Ω`; only integrability and domination hypotheses are used. State and control are real numbers
in the calculus results (the book's vectors are handled in the deterministic case,
`LS.DynamicProgramming.eq_3_1_7`).
-/

namespace LS.DynamicProgramming

open MeasureTheory Filter Topology

open StokeyLucasPrescott.StochasticDP ProbabilityTheory BoundedContinuousFunction in
/-- LS, (3.2.3)–(3.2.4), p. 113 (SLP Theorem 9.6): with a Markov shock kernel `Q` (i.i.d. shocks
are the case of a constant kernel), a nonempty, compact-valued, continuous constraint `Γ`, a
bounded continuous return and `0 < β < 1`, the Bellman operator of (3.2.3) has a unique bounded
continuous fixed point `v`; the iterations (3.2.4) converge to it from any bounded continuous
`V₀` at rate `βⁿ`; and the maximisers form a nonempty, compact-valued, u.h.c. correspondence. -/
theorem eq_3_2_4 {X Z : Type*} [MetricSpace X] [MetricSpace Z] [MeasurableSpace X]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (Q : Kernel Z Z) [IsMarkovKernel Q]
    (Γ : X × Z → Set X)
    (F : X × X × Z → ℝ) (β : ℝ) (hΓne : ∀ s, (Γ s).Nonempty) (hΓc : ∀ s, IsCompact (Γ s))
    (hΓl : ∀ s, IsLHC Γ s) (hΓu : ∀ s, IsUHC Γ s)
    (hF : ContinuousOn F (graphA (Model.first Q Γ F β)))
    (hFb : ∃ B, ∀ p ∈ graphA (Model.first Q Γ F β), |F p| ≤ B) (hβ : 0 < β) (hβ1 : β < 1)
    (hQ : PreservesBC X Q) :
    ∃ h : BoundedDP (Model.first Q Γ F β), ∃ v : X × Z →ᵇ ℝ,
      bellman (Model.first Q Γ F β) h v = v ∧
      (∀ w, bellman (Model.first Q Γ F β) h w = w → w = v) ∧
      (∀ v₀ (n : ℕ), dist ((bellman (Model.first Q Γ F β) h)^[n] v₀) v ≤ β ^ n * dist v₀ v) ∧
      ∀ s, (policy (Model.first Q Γ F β) v s).Nonempty ∧
        IsCompact (policy (Model.first Q Γ F β) v s) ∧
        IsUHC (policy (Model.first Q Γ F β) v) s :=
  theorem_9_6 Q Γ F β hΓne hΓc hΓl hΓu hF hFb hβ hβ1 hQ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- LS, p. 113: **the stochastic first-order condition.** Let
`Q(w) = r(x, w) + β∫V(g(x, w, ε)) dμ(ε)` have a local maximum at `u`. If `r(x, ·)` has derivative
`r₂` at `u`, and on a ball around `u` the integrand is differentiable with derivative
`V′(g)g₂` dominated by an integrable function (so the derivative passes under `E`), then
`r₂ + β∫V′(g(x, u, ε))g₂(x, u, ε) dμ = 0`. -/
theorem sto_foc {r : ℝ → ℝ → ℝ} {V V' : ℝ → ℝ} {g g2 : ℝ → ℝ → Ω → ℝ} {bound : Ω → ℝ}
    {β x u r2 δ : ℝ} (hδ : 0 < δ) (hr : HasDerivAt (r x) r2 u)
    (hmeas : ∀ᶠ w in 𝓝 u, AEStronglyMeasurable (fun e => V (g x w e)) μ)
    (hint : Integrable (fun e => V (g x u e)) μ)
    (hmeas' : AEStronglyMeasurable (fun e => V' (g x u e) * g2 x u e) μ)
    (hbound : ∀ᵐ e ∂μ, ∀ w ∈ Metric.ball u δ, ‖V' (g x w e) * g2 x w e‖ ≤ bound e)
    (hbint : Integrable bound μ)
    (hdV : ∀ᵐ e ∂μ, ∀ w ∈ Metric.ball u δ, HasDerivAt V (V' (g x w e)) (g x w e))
    (hdg : ∀ᵐ e ∂μ, ∀ w ∈ Metric.ball u δ, HasDerivAt (fun w' => g x w' e) (g2 x w e) w)
    (hmax : IsLocalMax (fun w => r x w + β * ∫ e, V (g x w e) ∂μ) u) :
    r2 + β * ∫ e, V' (g x u e) * g2 x u e ∂μ = 0 := by
  have hdiff : ∀ᵐ e ∂μ, ∀ w ∈ Metric.ball u δ,
      HasDerivAt (fun w' => V (g x w' e)) (V' (g x w e) * g2 x w e) w := by
    filter_upwards [hdV, hdg] with e h1 h2 w hw
    exact (h1 w hw).comp w (h2 w hw)
  obtain ⟨-, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u hδ) hmeas hint hmeas' hbound hbint hdiff
  exact hmax.hasDerivAt_eq_zero (hr.add (hI.const_mul β))

/-- LS, p. 113: **the stochastic envelope condition with a differentiable policy.** If
`V(y) = r(y, h(y)) + β∫V(g(y, h(y), ε)) dμ` for all `y`, `h` is differentiable near `x`, `r` is
differentiable at `(x, h(x))` with partials `r₁, r₂`, `g(·, ·, ε)` is differentiable at
`(y, h(y))` with partials `g₁, g₂`, and the derivative of the integrand is dominated, then
`V′(x) = r₁ + r₂h′(x) + β∫V′(g)(g₁ + g₂h′(x)) dμ`. -/
theorem sto_envelope {r : ℝ → ℝ → ℝ} {V V' h h' : ℝ → ℝ} {g : ℝ → ℝ → Ω → ℝ}
    {g1 g2 : ℝ → Ω → ℝ} {bound : Ω → ℝ} {β x r1 r2 Vx δ : ℝ} (hδ : 0 < δ)
    (hbell : ∀ y, V y = r y (h y) + β * ∫ e, V (g y (h y) e) ∂μ)
    (hh : ∀ y ∈ Metric.ball x δ, HasDerivAt h (h' y) y)
    (hr : HasFDerivAt (fun p : ℝ × ℝ => r p.1 p.2)
      (r1 • ContinuousLinearMap.fst ℝ ℝ ℝ + r2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, h x))
    (hg : ∀ᵐ e ∂μ, ∀ y ∈ Metric.ball x δ, HasFDerivAt (fun p : ℝ × ℝ => g p.1 p.2 e)
      (g1 y e • ContinuousLinearMap.fst ℝ ℝ ℝ + g2 y e • ContinuousLinearMap.snd ℝ ℝ ℝ) (y, h y))
    (hdV : ∀ᵐ e ∂μ, ∀ y ∈ Metric.ball x δ, HasDerivAt V (V' (g y (h y) e)) (g y (h y) e))
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun e => V (g y (h y) e)) μ)
    (hint : Integrable (fun e => V (g x (h x) e)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun e => V' (g x (h x) e) * (g1 x e + g2 x e * h' x)) μ)
    (hbound : ∀ᵐ e ∂μ, ∀ y ∈ Metric.ball x δ,
      ‖V' (g y (h y) e) * (g1 y e + g2 y e * h' y)‖ ≤ bound e)
    (hbint : Integrable bound μ) (hVx : HasDerivAt V Vx x) :
    Vx = r1 + r2 * h' x + β * ∫ e, V' (g x (h x) e) * (g1 x e + g2 x e * h' x) ∂μ := by
  have hpath : ∀ y ∈ Metric.ball x δ, HasDerivAt (fun y => (y, h y)) ((1 : ℝ), h' y) y :=
    fun y hy => (hasDerivAt_id y).prodMk (hh y hy)
  have hdiff : ∀ᵐ e ∂μ, ∀ y ∈ Metric.ball x δ, HasDerivAt (fun y' => V (g y' (h y') e))
      (V' (g y (h y) e) * (g1 y e + g2 y e * h' y)) y := by
    filter_upwards [hdV, hg] with e h1 h2 y hy
    have hc := (h2 y hy).comp_hasDerivAt y (hpath y hy)
    have e1 : (g1 y e • ContinuousLinearMap.fst ℝ ℝ ℝ + g2 y e • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), h' y) = g1 y e + g2 y e * h' y := by simp
    have hc' : HasDerivAt (fun y' => g y' (h y') e) (g1 y e + g2 y e * h' y) y := by
      rw [← e1]; exact hc
    exact (h1 y hy).comp y hc'
  obtain ⟨-, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x hδ) hmeas hint hmeas' hbound hbint hdiff
  have hrd : HasDerivAt (fun y => r y (h y)) (r1 + r2 * h' x) x := by
    have hc := hr.comp_hasDerivAt x (hpath x (Metric.mem_ball_self hδ))
    have e1 : (r1 • ContinuousLinearMap.fst ℝ ℝ ℝ + r2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), h' x) = r1 + r2 * h' x := by simp
    rw [← e1]; exact hc
  have hsum : HasDerivAt (fun y => r y (h y) + β * ∫ e, V (g y (h y) e) ∂μ)
      (r1 + r2 * h' x + β * ∫ e, V' (g x (h x) e) * (g1 x e + g2 x e * h' x) ∂μ) x :=
    hrd.add (hI.const_mul β)
  have hfun : V = fun y => r y (h y) + β * ∫ e, V (g y (h y) e) ∂μ := funext hbell
  rw [← hfun] at hsum
  exact hVx.unique hsum

/-- LS, p. 113: **the stochastic Benveniste–Scheinkman formula.** When `x` does not appear in the
transition, `x̃ = g(u, ε)`: if `u₀` is optimal at `x`, `V(x) = r(x, u₀) + β∫V(g(u₀, ε)) dμ`, and
feasible near `x`, `r(y, u₀) + β∫V(g(u₀, ε)) dμ ≤ V(y)`, and `V` and `r(·, u₀)` are
differentiable at `x`, then `V′(x) = r₁(x, u₀)`. No differentiability of the policy is used. -/
theorem sto_bs {r : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {g : ℝ → Ω → ℝ} {β x u₀ Vx r1 : ℝ}
    (hVx : HasDerivAt V Vx x) (hr : HasDerivAt (fun y => r y u₀) r1 x)
    (hle : ∀ᶠ y in 𝓝 x, r y u₀ + β * ∫ e, V (g u₀ e) ∂μ ≤ V y)
    (heq : V x = r x u₀ + β * ∫ e, V (g u₀ e) ∂μ) : Vx = r1 := by
  have hmin : IsLocalMin (fun y => V y - (r y u₀ + β * ∫ e, V (g u₀ e) ∂μ)) x := by
    filter_upwards [hle] with y hy
    simp only [heq, sub_self]
    linarith
  have := hmin.hasDerivAt_eq_zero (hVx.sub (hr.add_const _))
  linarith

/-- LS, p. 113: **the stochastic Euler equation.** With `x̃ = g(u, ε)`: if the stochastic
first-order condition `r₂(x, u) + β∫V′(g(u, ε))g₂(u, ε) dμ = 0` holds and the
Benveniste–Scheinkman formula `V′(x̃) = r₁(x̃, h(x̃))` holds at almost every next-period state,
then `r₂(x, u) + β∫r₁(x̃, ũ)g₂(u, ε) dμ = 0` with `x̃ = g(u, ε)`, `ũ = h(x̃)`. -/
theorem sto_euler {r1 : ℝ → ℝ → ℝ} {h Vd : ℝ → ℝ} {g g2 : ℝ → Ω → ℝ} {β u r2 : ℝ}
    (hfoc : r2 + β * ∫ e, Vd (g u e) * g2 u e ∂μ = 0)
    (hbs : ∀ᵐ e ∂μ, Vd (g u e) = r1 (g u e) (h (g u e))) :
    r2 + β * ∫ e, r1 (g u e) (h (g u e)) * g2 u e ∂μ = 0 := by
  have : ∫ e, Vd (g u e) * g2 u e ∂μ = ∫ e, r1 (g u e) (h (g u e)) * g2 u e ∂μ :=
    integral_congr_ae (hbs.mono fun e he => by simp only [he])
  rw [← this]
  exact hfoc

/-- LS, p. 113, in the stochastic Brock–Mirman model (Exercise 3.1): **the stochastic Euler
equation holds for the policy `k′ = αβy`.** With wealth `y = Ak^αθ` as the state, `r(y, k′) =
ln(y − k′)`, `x̃ = g(k′, ε) = Ak′^α e^ε` and `h(ỹ) = αβỹ`, for any probability measure `μ` on
the shocks, `−1/(y − k′) + β∫ 1/(x̃ − h(x̃)) · αAk′^{α−1}e^ε dμ = 0` at `k′ = αβy`. -/
theorem sto_euler_log [IsProbabilityMeasure μ] {A α β y : ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) (e : Ω → ℝ) :
    -1 / (y - α * β * y) + β * ∫ w, 1 / (A * (α * β * y) ^ α * Real.exp (e w) -
        α * β * (A * (α * β * y) ^ α * Real.exp (e w))) *
        (α * A * (α * β * y) ^ (α - 1) * Real.exp (e w)) ∂μ = 0 := by
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  have hu : 0 < α * β * y := by positivity
  have hup : 0 < (α * β * y) ^ α := Real.rpow_pos_of_pos hu α
  have hpow : (α * β * y) ^ (α - 1) = (α * β * y) ^ α / (α * β * y) := by
    rw [Real.rpow_sub hu, Real.rpow_one]
  have hconst : ∀ w, 1 / (A * (α * β * y) ^ α * Real.exp (e w) -
      α * β * (A * (α * β * y) ^ α * Real.exp (e w))) *
      (α * A * (α * β * y) ^ (α - 1) * Real.exp (e w)) = α / ((1 - α * β) * (α * β * y)) := by
    intro w
    have he := Real.exp_pos (e w)
    rw [hpow]
    field_simp
  simp only [hconst, integral_const, probReal_univ, one_smul]
  field_simp
  ring

end LS.DynamicProgramming

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 3.1: Howard's policy iteration in the stochastic Brock–Mirman model

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, Exercise 3.1 (p. 114):
`max E₀ ∑ βᵗ ln c_t` subject to `c_t + k_{t+1} ≤ Ak_t^αθ_t`, with i.i.d. shocks, starting from the
policy `k_{t+1} = h₀Ak_t^αθ_t`, `h₀ ∈ (0, 1)`. Show that policy iteration converges to the optimal
policy in one step.

The state is wealth `y = Ak^αθ`; under `k′ = hy` log wealth follows
`ln y_{t+1} = ln A + α(ln h + ln y_t) + ε_t` with `ε_t = ln θ_{t+1}` (`exLogY`). The shocks are
random variables on a probability space with `E ε_t = 0` and `ε_t` integrable: lognormality and
independence are not needed (the result is stronger than the exercise's).

* (`exercise_3_1_a`) The value of `h`: `J_h(y) = ∑ βᵗ E ln c_t = ln(1 − h)/(1 − β) +
  β(ln A + α ln h)/((1 − β)(1 − αβ)) + ln y/(1 − αβ)`; in the exercise's variables,
  `J₀(k, θ) = C + α/(1 − αβ) ln k + 1/(1 − αβ) ln θ` (`exercise_3_1_a_kθ`).
* (`exercise_3_1_b`) `E J₀(k′, θ′) = C₀ + ln A/(1 − αβ) + α/(1 − αβ) ln k′`.
* (`exercise_3_1_c`) The improvement step: whatever `h₀`, the problem
  `max_{0<k′<y} ln(y − k′) + βE J₀(k′, θ′)` has the unique critical point `k′ = αβy`, which is the
  maximum: `h₁ = αβ`.
* (`exercise_3_1_d`) The algorithm has converged: `J_{αβ}` solves the stochastic Bellman
  equation (3.2.3) with maximiser `αβy`, so `h₂ = h₁`.
* (`exercise_3_1_e`) `h₁ = αβ` is optimal among all plans: for every feasible random plan with
  integrable log consumption, `E ∑_{t<T} βᵗ ln c_t ≤ a_T + b_T ln y₀ → J_{αβ}(y₀)`, while the
  policy `αβ` attains `J_{αβ}(y₀)` in the limit. Plans need not be adapted to the shocks.
* (`exercise_3_1_f`) Within the policy class searched, `J_h ≤ J_{αβ}` for every `h ∈ (0, 1)`.

Departure: the exercise's `E₀ ∑ βᵗ ln c_t` is read as `∑ βᵗ E₀ ln c_t`, i.e. the limit of the
expected partial sums, which is what the optimality statement compares.
-/

namespace LS.DynamicProgramming

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Log wealth under the policy `k′ = hy` (LS, Exercise 3.1, p. 114):
`ln y₀` given, `ln y_{t+1} = ln A + α(ln h + ln y_t) + ε_t`, `ε_t = ln θ_{t+1}`. -/
noncomputable def exLogY (A α h y₀ : ℝ) (ε : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => Real.log y₀
  | t + 1 => fun ω => Real.log A + α * (Real.log h + exLogY A α h y₀ ε t ω) + ε t ω

/-- The value of the policy `k′ = hy` from wealth `y₀` (LS, Exercise 3.1):
`ln(1 − h)/(1 − β) + β(ln A + α ln h)/((1 − β)(1 − αβ)) + ln y₀/(1 − αβ)`. -/
noncomputable def exJ (A α β h y₀ : ℝ) : ℝ :=
  Real.log (1 - h) / (1 - β) + β * (Real.log A + α * Real.log h) / ((1 - β) * (1 - α * β)) +
    Real.log y₀ / (1 - α * β)

omit [MeasurableSpace Ω] in
/-- Log wealth unfolds one step. -/
theorem exLogY_succ (A α h y₀ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    exLogY A α h y₀ ε (t + 1) ω = Real.log A + α * (Real.log h + exLogY A α h y₀ ε t ω) + ε t ω :=
  rfl

/-- Log wealth is integrable, and its mean follows `m_{t+1} = ln A + α ln h + αm_t`. -/
theorem exLogY_integral {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hint : ∀ t, Integrable (ε t) P) (hmean : ∀ t, ∫ ω, ε t ω ∂P = 0) (A α h y₀ : ℝ) (t : ℕ) :
    Integrable (exLogY A α h y₀ ε t) P ∧
      ∫ ω, exLogY A α h y₀ ε (t + 1) ω ∂P =
        (Real.log A + α * Real.log h) + α * ∫ ω, exLogY A α h y₀ ε t ω ∂P := by
  have hI : ∀ t, Integrable (exLogY A α h y₀ ε t) P := by
    intro t
    induction t with
    | zero => exact integrable_const _
    | succ t ih =>
      have : exLogY A α h y₀ ε (t + 1) =
          fun ω => (Real.log A + α * Real.log h) + α * exLogY A α h y₀ ε t ω + ε t ω := by
        funext ω; rw [exLogY_succ]; ring
      rw [this]
      exact ((integrable_const _).add (ih.const_mul α)).add (hint t)
  refine ⟨hI t, ?_⟩
  have : (fun ω => exLogY A α h y₀ ε (t + 1) ω) =
      fun ω => (Real.log A + α * Real.log h) + α * exLogY A α h y₀ ε t ω + ε t ω := by
    funext ω; rw [exLogY_succ]; ring
  have i2 : Integrable (fun ω => α * exLogY A α h y₀ ε t ω) P := (hI t).const_mul α
  have i1 : Integrable (fun ω => (Real.log A + α * Real.log h) + α * exLogY A α h y₀ ε t ω) P :=
    (integrable_const _).add i2
  rw [this, integral_add i1 (hint t), integral_add (integrable_const _) i2, integral_const_mul,
    hmean t, integral_const, probReal_univ, one_smul, add_zero]

/-- LS, Exercise 3.1, p. 114: **the value of the policy `h`.** For `0 < α, β < 1`, `0 < h < 1`,
`A, y₀ > 0`, the discounted expected log consumptions `βᵗE ln c_t`, `c_t = (1 − h)y_t`, sum to
`J_h(y₀) = ln(1 − h)/(1 − β) + β(ln A + α ln h)/((1 − β)(1 − αβ)) + ln y₀/(1 − αβ)`. -/
theorem exercise_3_1_a {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hint : ∀ t, Integrable (ε t) P) (hmean : ∀ t, ∫ ω, ε t ω ∂P = 0) {A α β h y₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasSum (fun t => β ^ t * ∫ ω, (Real.log (1 - h) + exLogY A α h y₀ ε t ω) ∂P)
      (exJ A α β h y₀) := by
  set m : ℕ → ℝ := fun t => ∫ ω, exLogY A α h y₀ ε t ω ∂P with hm
  have hrec : ∀ t, m (t + 1) = (Real.log A + α * Real.log h) + α * m t := fun t =>
    (exLogY_integral hint hmean A α h y₀ t).2
  have hs := bm_hasSum_linrec hα0.le hα1 hβ0.le hβ1 hrec
  have hc := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_right (Real.log (1 - h))
  have hsum := hc.add hs
  have hE : ∀ t, ∫ ω, (Real.log (1 - h) + exLogY A α h y₀ ε t ω) ∂P =
      Real.log (1 - h) + m t := fun t => by
    rw [integral_add (integrable_const _) (exLogY_integral hint hmean A α h y₀ t).1,
      integral_const, probReal_univ, one_smul]
  have hm0 : m 0 = Real.log y₀ := by simp [hm, exLogY]
  convert hsum using 1
  · funext t; rw [hE]; ring
  · have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    have h1q : 1 - α * β ≠ 0 := by nlinarith
    rw [hm0, exJ]
    field_simp
    ring

/-- LS, Exercise 3.1, p. 114: **`J₀` in the exercise's variables.** With `y = Ak^αθ`,
`J_h(Ak^αθ) = C_h + α/(1 − αβ) ln k + 1/(1 − αβ) ln θ` where
`C_h = ln(1 − h)/(1 − β) + β(ln A + α ln h)/((1 − β)(1 − αβ)) + ln A/(1 − αβ)`. -/
theorem exercise_3_1_a_kθ {A α β h k θ : ℝ} (hA : 0 < A) (hk : 0 < k) (hθ : 0 < θ) :
    exJ A α β h (A * k ^ α * θ) =
      (Real.log (1 - h) / (1 - β) + β * (Real.log A + α * Real.log h) /
        ((1 - β) * (1 - α * β)) + Real.log A / (1 - α * β)) +
        α / (1 - α * β) * Real.log k + 1 / (1 - α * β) * Real.log θ := by
  rw [exJ, Real.log_mul (mul_pos hA (Real.rpow_pos_of_pos hk α)).ne' hθ.ne', bm_log_Ak hA hk]
  ring

/-- LS, Exercise 3.1, p. 114: **`E J₀(k′, θ′)`.** With `θ′ = e^{ε}`, `E ε = 0`,
`E J_h(Ak′^αθ′) = C_h + α/(1 − αβ) ln k′`, `C_h` as in `exercise_3_1_a_kθ`. -/
theorem exercise_3_1_b {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    (hint : Integrable e P) (hmean : ∫ ω, e ω ∂P = 0) {A α β h k' : ℝ} (hA : 0 < A)
    (hk : 0 < k') :
    ∫ ω, exJ A α β h (A * k' ^ α * Real.exp (e ω)) ∂P =
      (Real.log (1 - h) / (1 - β) + β * (Real.log A + α * Real.log h) /
        ((1 - β) * (1 - α * β)) + Real.log A / (1 - α * β)) + α / (1 - α * β) * Real.log k' := by
  have hpt : ∀ ω, exJ A α β h (A * k' ^ α * Real.exp (e ω)) =
      (Real.log (1 - h) / (1 - β) + β * (Real.log A + α * Real.log h) /
        ((1 - β) * (1 - α * β)) + Real.log A / (1 - α * β)) +
        α / (1 - α * β) * Real.log k' + 1 / (1 - α * β) * e ω := fun ω => by
    rw [exercise_3_1_a_kθ hA hk (Real.exp_pos _), Real.log_exp]
  simp only [hpt]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, hmean,
    integral_const, probReal_univ, one_smul, mul_zero, add_zero]

/-- LS, Exercise 3.1, p. 114: **the improvement step gives `h₁ = αβ` whatever `h₀`.** The
objective `ln(y − k′) + βE J₀(k′, θ′) = ln(y − k′) + β(C₀ + F ln k′)`, `F = α/(1 − αβ)`
(`exercise_3_1_b`), is maximised over `0 < k′ < y` at `k′ = αβy`, and `k′ = αβy` is its only
critical point there. -/
theorem exercise_3_1_c {α β C y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hy : 0 < y) :
    (∀ k' ∈ Set.Ioo 0 y, Real.log (y - k') + β * (C + α / (1 - α * β) * Real.log k') ≤
      Real.log (y - α * β * y) + β * (C + α / (1 - α * β) * Real.log (α * β * y))) ∧
    ∀ k' ∈ Set.Ioo 0 y,
      HasDerivAt (fun x => Real.log (y - x) + β * (C + α / (1 - α * β) * Real.log x))
        (-1 / (y - k') + β * (α / (1 - α * β)) / k') k' ∧
      (-1 / (y - k') + β * (α / (1 - α * β)) / k' = 0 ↔ k' = α * β * y) := by
  have hq1 : α * β < 1 := by nlinarith
  have hF : 0 < α / (1 - α * β) := div_pos hα0 (by linarith)
  have hpol : β * (α / (1 - α * β)) / (1 + β * (α / (1 - α * β))) * (y * 1 ^ α) = α * β * y := by
    have h := eq_3_1_14 hq1 y 1
    rw [bmF] at h
    rw [h, Real.one_rpow]; ring
  have e1 : y * (1 : ℝ) ^ α = y := by rw [Real.one_rpow, mul_one]
  refine ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩
  · have := eq_3_1_13_max (A := y) (E := C) (k := 1) hy hβ0 hF one_pos k' (by rw [e1]; exact hk')
    rw [hpol, e1] at this
    exact this
  · have := eq_3_1_13 (A := y) (E := C) (k := 1) hy hβ0 hF one_pos (by rw [e1]; exact hk')
    rw [hpol, e1] at this
    exact this

/-- LS, Exercise 3.1, p. 114: **the algorithm has converged after one step.** `J_{αβ}` solves
the stochastic Bellman equation (3.2.3): for all `y > 0` and `0 < k′ < y`,
`ln(y − k′) + βE J_{αβ}(Ak′^αθ′) ≤ J_{αβ}(y)`, with equality at `k′ = αβy`. Hence the improvement
step applied to `h₁ = αβ` returns `h₂ = αβ` (`exercise_3_1_c`). -/
theorem exercise_3_1_d {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    (hint : Integrable e P) (hmean : ∫ ω, e ω ∂P = 0) {A α β y : ℝ} (hA : 0 < A)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) :
    (∀ k' ∈ Set.Ioo 0 y, Real.log (y - k') +
        β * ∫ ω, exJ A α β (α * β) (A * k' ^ α * Real.exp (e ω)) ∂P ≤ exJ A α β (α * β) y) ∧
      Real.log (y - α * β * y) +
        β * ∫ ω, exJ A α β (α * β) (A * (α * β * y) ^ α * Real.exp (e ω)) ∂P =
      exJ A α β (α * β) y := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  set C := Real.log (1 - α * β) / (1 - β) + β * (Real.log A + α * Real.log (α * β)) /
    ((1 - β) * (1 - α * β)) + Real.log A / (1 - α * β) with hC
  have hfix : Real.log (y - α * β * y) + β * (C + α / (1 - α * β) * Real.log (α * β * y)) =
      exJ A α β (α * β) y := by
    have e1 : y - α * β * y = (1 - α * β) * y := by ring
    rw [e1, Real.log_mul h1q.ne' hy.ne', Real.log_mul hq.ne' hy.ne', hC, exJ]
    have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨hmax, -⟩ := exercise_3_1_c (C := C) hα0 hα1 hβ0 hβ1 hy
  refine ⟨fun k' hk' => ?_, ?_⟩
  · rw [exercise_3_1_b hint hmean hA hk'.1, ← hC, ← hfix]
    exact hmax k' hk'
  · rw [exercise_3_1_b hint hmean hA (by positivity), ← hC, hfix]

/-- LS, Exercise 3.1, p. 114: **`h₁ = αβ` is optimal among all plans.** Let `ε_t` be integrable
with mean zero and let a random plan choose savings `0 < k_t < y_t` with
`y_{t+1} = Ak_t^α e^{ε_t}`, `y₀` given, and integrable log consumption `ln(y_t − k_t)`. Then the
expected partial sums satisfy `E ∑_{t<T} βᵗ ln(y_t − k_t) ≤ a_T + b_T ln y₀`, these bounds
converge to `J_{αβ}(y₀)`, and under the policy `αβ` the expected partial sums converge to
`J_{αβ}(y₀)`. So every plan's expected partial sums are eventually below `J_{αβ}(y₀) + δ`. -/
theorem exercise_3_1_e {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hint : ∀ t, Integrable (ε t) P) (hmean : ∀ t, ∫ ω, ε t ω ∂P = 0) {A α β y₀ : ℝ}
    (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy₀ : 0 < y₀)
    {y kk : ℕ → Ω → ℝ} (hy0 : ∀ ω, y 0 ω = y₀) (hk : ∀ t ω, 0 < kk t ω)
    (hky : ∀ t ω, kk t ω < y t ω) (hy : ∀ t ω, y (t + 1) ω = A * kk t ω ^ α * Real.exp (ε t ω))
    (hlog : ∀ t, Integrable (fun ω => Real.log (y t ω - kk t ω)) P) :
    (∀ T, ∫ ω, ∑ t ∈ Finset.range T, β ^ t * Real.log (y t ω - kk t ω) ∂P ≤
        bma A α β T + bmb α β T * Real.log y₀) ∧
      Tendsto (fun T => bma A α β T + bmb α β T * Real.log y₀) atTop
        (𝓝 (exJ A α β (α * β) y₀)) ∧
      Tendsto (fun T => ∫ ω, ∑ t ∈ Finset.range T, β ^ t *
          (Real.log (1 - α * β) + exLogY A α (α * β) y₀ ε t ω) ∂P) atTop
        (𝓝 (exJ A α β (α * β) y₀)) ∧
      ∀ δ > 0, ∀ᶠ T in atTop, ∫ ω, ∑ t ∈ Finset.range T, β ^ t *
        Real.log (y t ω - kk t ω) ∂P ≤ exJ A α β (α * β) y₀ + δ := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  -- the bound in expectation
  have hbound : ∀ T, ∫ ω, ∑ t ∈ Finset.range T, β ^ t * Real.log (y t ω - kk t ω) ∂P ≤
      bma A α β T + bmb α β T * Real.log y₀ := by
    intro T
    have hpath : ∀ ω, ∑ t ∈ Finset.range T, β ^ t * Real.log (y t ω - kk t ω) ≤
        bma A α β T + bmb α β T * Real.log y₀ +
          ∑ s ∈ Finset.range T, β ^ (s + 1) * bmb α β (T - 1 - s) * ε s ω := fun ω => by
      have h := bm_pathwise_bound hA hα0.le hβ0.le T (fun t => y t ω) (fun t => kk t ω)
        (fun t => ε t ω) (by rw [hy0]; exact hy₀) (fun t => hk t ω) (fun t => hky t ω)
        (fun t => hy t ω)
      simpa only [hy0] using h
    have hL : Integrable (fun ω => ∑ t ∈ Finset.range T, β ^ t * Real.log (y t ω - kk t ω)) P :=
      integrable_finsetSum _ fun t _ => (hlog t).const_mul _
    have hR : Integrable (fun ω => bma A α β T + bmb α β T * Real.log y₀ +
        ∑ s ∈ Finset.range T, β ^ (s + 1) * bmb α β (T - 1 - s) * ε s ω) P :=
      (integrable_const _).add (integrable_finsetSum _ fun s _ => (hint s).const_mul _)
    refine (integral_mono hL hR hpath).trans_eq ?_
    rw [integral_add (integrable_const _)
      (integrable_finsetSum _ fun s _ => (hint s).const_mul _), integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun s _ => (hint s).const_mul _]
    simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, add_zero]
  -- the limit of the bounds
  have hlim : Tendsto (fun T => bma A α β T + bmb α β T * Real.log y₀) atTop
      (𝓝 (exJ A α β (α * β) y₀)) := by
    have h := (bma_tendsto (A := A) hα0 hα1 hβ0 hβ1).add
      ((bmb_tendsto hq.le hq1).mul_const (Real.log y₀))
    have hval : (bmg (α * β / (1 - α * β)) + β * ((1 - α * β)⁻¹ * Real.log A)) / (1 - β) +
        (1 - α * β)⁻¹ * Real.log y₀ = exJ A α β (α * β) y₀ := by
      rw [bmg_limit hq1, exJ, Real.log_mul hα0.ne' hβ0.ne']
      have h1β : (1 : ℝ) - β ≠ 0 := by linarith
      field_simp
      ring
    rw [← hval]
    exact h
  -- the policy `αβ`
  have hpol : Tendsto (fun T => ∫ ω, ∑ t ∈ Finset.range T, β ^ t *
      (Real.log (1 - α * β) + exLogY A α (α * β) y₀ ε t ω) ∂P) atTop
      (𝓝 (exJ A α β (α * β) y₀)) := by
    have hs := (exercise_3_1_a hint hmean (A := A) (h := α * β) (y₀ := y₀) hα0 hα1 hβ0
      hβ1).tendsto_sum_nat
    have hI' : ∀ t, Integrable (fun ω => β ^ t *
        (Real.log (1 - α * β) + exLogY A α (α * β) y₀ ε t ω)) P := fun t =>
      ((integrable_const _).add (exLogY_integral hint hmean A α (α * β) y₀ t).1).const_mul _
    refine hs.congr fun T => ?_
    rw [integral_finsetSum (Finset.range T) fun t _ => hI' t]
    exact Finset.sum_congr rfl fun t _ => (integral_const_mul _ _).symm
  refine ⟨hbound, hlim, hpol, fun δ hδ => ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with T hT
  exact (hbound T).trans hT.le

/-- LS, Exercise 3.1, p. 114: **within the class of policies `k′ = hy` the algorithm searches,
`αβ` is best**: `J_h(y) ≤ J_{αβ}(y)` for every `h ∈ (0, 1)`. -/
theorem exercise_3_1_f {A α β h y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hh0 : 0 < h) (hh1 : h < 1) :
    exJ A α β h y ≤ exJ A α β (α * β) y := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  have h1β : 0 < 1 - β := by linarith
  -- `ln(1 − h) + c ln h ≤ (1 + c) ln 1 + g(c)` with `c = αβ/(1 − αβ)`, maximised at `h = αβ`
  have hc : 0 ≤ α * β / (1 - α * β) := (div_pos hq h1q).le
  have key := bm_log_max hc one_pos hh0 hh1
  have heq := bm_log_max_eq (div_pos hq h1q) one_pos
  have e1 : α * β / (1 - α * β) * 1 / (1 + α * β / (1 - α * β)) = α * β := by
    field_simp; ring
  rw [e1] at heq
  rw [Real.log_one, mul_zero, zero_add] at key heq
  -- compare the two values
  have hdiff : exJ A α β (α * β) y - exJ A α β h y =
      ((Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) -
        (Real.log (1 - h) + α * β / (1 - α * β) * Real.log h)) / (1 - β) := by
    rw [exJ, exJ]
    field_simp
    ring
  have hnn : 0 ≤ ((Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) -
      (Real.log (1 - h) + α * β / (1 - α * β) * Real.log h)) / (1 - β) :=
    div_nonneg (by linarith) h1β.le
  linarith

end LS.DynamicProgramming

set_option linter.style.longLine false
#print axioms LS.DynamicProgramming.findings_1_2_3
#print axioms LS.DynamicProgramming.eq_3_1_2_optimal
#print axioms LS.DynamicProgramming.finding_4
#print axioms LS.DynamicProgramming.finding_1_counterexample
#print axioms LS.DynamicProgramming.graph_not_compact
#print axioms LS.DynamicProgramming.eq_3_1_7
#print axioms LS.DynamicProgramming.eq_3_1_8
#print axioms LS.DynamicProgramming.eq_3_1_9
#print axioms LS.DynamicProgramming.eq_3_1_9_fermat
#print axioms LS.DynamicProgramming.eq_3_1_9_concave
#print axioms LS.DynamicProgramming.howard_algorithm
#print axioms LS.DynamicProgramming.fn_6_newton
#print axioms LS.DynamicProgramming.fn_6_rates
#print axioms LS.DynamicProgramming.euler_3_1_3
#print axioms LS.DynamicProgramming.eq_3_1_16
#print axioms LS.DynamicProgramming.eq_3_1_15_foc
#print axioms LS.DynamicProgramming.eq_3_1_17
#print axioms LS.DynamicProgramming.eq_3_1_17_ratio
#print axioms LS.DynamicProgramming.bmg
#print axioms LS.DynamicProgramming.bmb
#print axioms LS.DynamicProgramming.bma
#print axioms LS.DynamicProgramming.bmv
#print axioms LS.DynamicProgramming.bmF
#print axioms LS.DynamicProgramming.bmE
#print axioms LS.DynamicProgramming.bm_log_max_eq
#print axioms LS.DynamicProgramming.bm_log_max
#print axioms LS.DynamicProgramming.bmb_nonneg
#print axioms LS.DynamicProgramming.bmb_succ_pos
#print axioms LS.DynamicProgramming.bm_log_Ak
#print axioms LS.DynamicProgramming.bm_b_closed
#print axioms LS.DynamicProgramming.bm_vfi_zero
#print axioms LS.DynamicProgramming.bm_vfi_step
#print axioms LS.DynamicProgramming.bm_v1
#print axioms LS.DynamicProgramming.bm_v2
#print axioms LS.DynamicProgramming.bmb_tendsto
#print axioms LS.DynamicProgramming.bm_policy_limit
#print axioms LS.DynamicProgramming.bmg_continuousAt
#print axioms LS.DynamicProgramming.bm_forcing_tendsto
#print axioms LS.DynamicProgramming.bmg_limit
#print axioms LS.DynamicProgramming.bma_tendsto
#print axioms LS.DynamicProgramming.bm_value_limit
#print axioms LS.DynamicProgramming.eq_3_1_13
#print axioms LS.DynamicProgramming.eq_3_1_13_max
#print axioms LS.DynamicProgramming.eq_3_1_12
#print axioms LS.DynamicProgramming.eq_3_1_14
#print axioms LS.DynamicProgramming.bmF_hasSum
#print axioms LS.DynamicProgramming.eq_3_1_12_bellman
#print axioms LS.DynamicProgramming.bm_capital
#print axioms LS.DynamicProgramming.bm_pathwise_bound
#print axioms LS.DynamicProgramming.bm_hasSum_linrec
#print axioms LS.DynamicProgramming.bm_optimal
#print axioms LS.DynamicProgramming.eq_3_1_17_brock_mirman
#print axioms LS.DynamicProgramming.eq_3_2_4
#print axioms LS.DynamicProgramming.sto_foc
#print axioms LS.DynamicProgramming.sto_envelope
#print axioms LS.DynamicProgramming.sto_bs
#print axioms LS.DynamicProgramming.sto_euler
#print axioms LS.DynamicProgramming.sto_euler_log
#print axioms LS.DynamicProgramming.exLogY
#print axioms LS.DynamicProgramming.exJ
#print axioms LS.DynamicProgramming.exLogY_succ
#print axioms LS.DynamicProgramming.exLogY_integral
#print axioms LS.DynamicProgramming.exercise_3_1_a
#print axioms LS.DynamicProgramming.exercise_3_1_a_kθ
#print axioms LS.DynamicProgramming.exercise_3_1_b
#print axioms LS.DynamicProgramming.exercise_3_1_c
#print axioms LS.DynamicProgramming.exercise_3_1_d
#print axioms LS.DynamicProgramming.exercise_3_1_e
#print axioms LS.DynamicProgramming.exercise_3_1_f
