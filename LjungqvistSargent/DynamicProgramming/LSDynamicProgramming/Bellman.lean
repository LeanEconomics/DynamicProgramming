/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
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
