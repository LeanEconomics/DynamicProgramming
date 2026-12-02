import BFYFiniteStateMFG.Examples
import BFYNashApproximation.Rate
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.IdentDistrib
import BFYNashApproximation.EpsNash
import Mathlib.Probability.Independence.Integration
import BFYFiniteStateMFG.Backward
import BFYFiniteStateMFG.Model
import BFYLinearQuadratic.MFG
import BFYFiniteStateMFG.Forward
import BFYLinearQuadratic.ClosedLoop
import Monetarism.TidyR12SDEExist
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Multiclass agents: the multiclass mean field game (BFY §8.2, pp. 67–69)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.2, pp. 67–69, at level (a) in the
finite-state continuous-time setting of the tool project `BFYFiniteStateMFG`. There are `K`
classes; class `k` has its own data `(f_k, g_k, h_k, σ_k)` (finite-state: its own controlled jump
rates, running and terminal cost, `fsm_Model`) and its own initial law `m_{k0}`. The classes are
coupled only through the mixture `m = Σ_k π_k m_k` of their laws (8.5).

* **(8.5)** the mixture (`pop_mixture`), a probability vector when the weights and the class laws
  are (`pop_mixture_mem_simplex`), continuous in time (`pop_mixture_continuousOn`);
* **(8.2)–(8.5)** the multiclass mean field game equilibrium (`pop_IsMulticlassMFG`): each class
  law `m_k` is the law of its feedback `v̂_k` against the mixture and `v̂_k` is optimal for class
  `k`
  against the mixture; as a fixed point of the class best responses
  (`pop_isMulticlassMFG_iff_mem_mfgMap`); with one class it is the single-class equilibrium of
  Chapter 2 (`pop_isMulticlassMFG_unit_iff`);
* **(8.2)–(8.5) as an HJB–FP system**: class HJB equations against the mixture and class
  Fokker–Planck equations give an equilibrium (`eq_8_5`);
* **(8.11), corrected**: the class value is `J_k(v̂_k) = ∫ u_k(x, 0) m_{k0}(x) dx`, against the
  class initial law (`eq_8_11`); the printed `∫ u_k(x, 0) m(x, 0) dx`, against the mixture, is false
  (`pop_eq_8_11_printed`: a two-class instance with value `1` where the printed formula gives `½`);
* **Lasry–Lions uniqueness for the mixture** (beyond the text): with rates independent of `m`
  and a common strictly monotone coupling `f₀(x, m)` (and a common monotone terminal coupling),
  two multiclass equilibria have the same mixture (`pop_lasryLions`). The class laws themselves
  need not be unique (ties in the class optimisation);
* **existence** (beyond the text) for rates independent of `m` and of the action
  (`pop_exists_uncontrolled`), and a two-class instance where an equilibrium exists and its mixture
  is unique (`pop_twoClass`, `pop_twoClass_exists`, `pop_twoClass_unique`).

Departures (see `docs/corrections.md`): the finite-state setting replaces the diffusions on `ℝⁿ`;
existence is proved only for uncontrolled jump rates (with controlled rates the fixed point is over
flows, which needs Schauder's theorem on a space of paths, deferred as in `BFYFiniteStateMFG`).
-/

namespace BFY.Populations

open Set Filter Topology Matrix MeasureTheory
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {K X V : Type*} [Fintype K] [Fintype X]

/-- BFY, (8.5), p. 68 [level (a)]: the mixture `m(t) = Σ_k π_k m_k(t)` of the class flows, with
class weights `wt = π`. -/
def pop_mixture (wt : K → ℝ) (m : K → ℝ → X → ℝ) : ℝ → X → ℝ :=
  fun t x => ∑ k, wt k * m k t x

/-- BFY, (8.5), p. 68 [level (a)]: the mixture of probability vectors with probability weights
is a probability vector. -/
theorem pop_mixture_mem_simplex {wt : K → ℝ} (hwt : IsDistribution wt) {m : K → ℝ → X → ℝ}
    {t : ℝ} (hm : ∀ k, m k t ∈ fsm_simplex) : pop_mixture wt m t ∈ fsm_simplex := by
  refine ⟨fun x => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hwt.nonneg k) (IsDistribution.nonneg (hm k) x), ?_⟩
  simp only [pop_mixture]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (IsDistribution.sum_eq_one (hm _)), mul_one, hwt.sum_eq_one]

omit [Fintype X] in
/-- The mixture of flows continuous on `s` is continuous on `s`. -/
theorem pop_mixture_continuousOn {wt : K → ℝ} {m : K → ℝ → X → ℝ} {s : Set ℝ}
    (hm : ∀ k, ContinuousOn (m k) s) : ContinuousOn (pop_mixture wt m) s := by
  refine continuousOn_pi.2 fun x => ?_
  exact continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul ((continuous_apply x).comp_continuousOn (hm k))

/-- BFY, (8.2)–(8.5), p. 68 [level (a)]: finite-state form: `(v̂, m)` is a **multiclass mean field
game equilibrium**: for every class `k`, `m_k` is the law (from `m_{k0}`) of the state under `v̂_k`
against the mixture `Σ_l π_l m_l`, and `v̂_k` is optimal for class `k` against the mixture among
feedbacks with a law and an integrable running cost. -/
def pop_IsMulticlassMFG (M : K → fsm_Model X V) (wt : K → ℝ) (T : ℝ) (m₀ : K → X → ℝ)
    (vhat : K → ℝ → X → V) (m : K → ℝ → X → ℝ) : Prop :=
  ∀ k, fsm_IsLaw (M k) T (m₀ k) (pop_mixture wt m) (vhat k) (m k) ∧
    IntervalIntegrable (fsm_runCost (M k) (pop_mixture wt m) (vhat k) (m k)) volume 0 T ∧
    ∀ v p, fsm_IsLaw (M k) T (m₀ k) (pop_mixture wt m) v p →
      IntervalIntegrable (fsm_runCost (M k) (pop_mixture wt m) v p) volume 0 T →
        fsm_cost (M k) T (pop_mixture wt m) (vhat k) (m k) ≤
          fsm_cost (M k) T (pop_mixture wt m) v p

/-- BFY, (8.2)–(8.5), p. 68 [level (a)]: **the multiclass equilibrium as a fixed point**: the
class flows `(m_k)` are an equilibrium iff each `m_k` is a best-response law of class `k` against
the mixture, `m_k ∈ Φ_k(Σ_l π_l m_l)` (with `Φ_k = fsm_mfgMap` of class `k`). -/
theorem pop_isMulticlassMFG_iff_mem_mfgMap (M : K → fsm_Model X V) (wt : K → ℝ) (T : ℝ)
    (m₀ : K → X → ℝ) (m : K → ℝ → X → ℝ) :
    (∃ vhat, pop_IsMulticlassMFG M wt T m₀ vhat m) ↔
      ∀ k, m k ∈ fsm_mfgMap (M k) T (m₀ k) (pop_mixture wt m) :=
  ⟨fun ⟨vhat, h⟩ k => ⟨vhat k, h k⟩,
    fun h => ⟨fun k => (h k).choose, fun k => (h k).choose_spec⟩⟩

/-- BFY, §8.2, p. 67 [level (a)]: "in the model discussed previously, we considered a single
class": with one class of weight one, a multiclass equilibrium is a mean field game equilibrium
(2.7)–(2.8). -/
theorem pop_isMulticlassMFG_unit_iff (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ)
    (vhat : ℝ → X → V) (mbar : ℝ → X → ℝ) :
    pop_IsMulticlassMFG (fun _ : Unit => M) (fun _ => 1) T (fun _ => m₀) (fun _ => vhat)
      (fun _ => mbar) ↔ fsm_IsMFG M T m₀ vhat mbar := by
  have hmix : pop_mixture (fun _ : Unit => (1 : ℝ)) (fun _ => mbar) = mbar := by
    funext t x
    simp [pop_mixture]
  simp only [pop_IsMulticlassMFG, hmix, fsm_IsMFG]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- BFY, (8.2)–(8.5), p. 68 [level (a)]: finite-state form: **the multiclass HJB–FP system gives
an equilibrium.** If for every class `k` the value `u_k` solves the class HJB equation (8.2)
against the mixture with minimising feedback `v̂_k`, and `m_k` is the law (8.3)–(8.4) of `v̂_k`
against the mixture from `m_{k0}`, then `(v̂, m)` is a multiclass equilibrium (8.5), and the class
costs are `⟨m_{k0}, u_k(0)⟩`. -/
theorem eq_8_5 (M : K → fsm_Model X V) (wt : K → ℝ) {T : ℝ} (hT : 0 ≤ T) {m₀ : K → X → ℝ}
    {m u : K → ℝ → X → ℝ} {vhat : K → ℝ → X → V}
    (hu : ∀ k, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u k)
      (fun x => -fsm_lag (M k) x (pop_mixture wt m t) (vhat k t x) (u k t)) (Icc 0 T) t)
    (hmin : ∀ k, ∀ t ∈ Icc 0 T, ∀ x v,
      fsm_lag (M k) x (pop_mixture wt m t) (vhat k t x) (u k t) ≤
        fsm_lag (M k) x (pop_mixture wt m t) v (u k t))
    (huT : ∀ k x, u k T x = (M k).h x (pop_mixture wt m T))
    (hm : ∀ k, fsm_IsLaw (M k) T (m₀ k) (pop_mixture wt m) (vhat k) (m k))
    (hint : ∀ k,
      IntervalIntegrable (fsm_runCost (M k) (pop_mixture wt m) (vhat k) (m k)) volume 0 T) :
    pop_IsMulticlassMFG M wt T m₀ vhat m ∧
      ∀ k, fsm_cost (M k) T (pop_mixture wt m) (vhat k) (m k) = m₀ k ⬝ᵥ u k 0 := by
  have h := fun k => eq_3_10 (M k) hT (hu k) (hmin k) (huT k) (hm k) (hint k)
  exact ⟨fun k => ⟨hm k, hint k, (h k).2⟩, fun k => (h k).1⟩

/-- BFY, (8.10)–(8.11), p. 69 [level (a)], corrected: finite-state form: **the class value
integrates against the class initial law**: if `u_k` solves the class HJB equation against the
flow `m̄` with minimising feedback `v̂_k` whose law from `m_{k0}` is `p_k`, then
`J_k(v̂_k) = ⟨m_{k0}, u_k(0)⟩ = Σ_x u_k(x, 0) m_{k0}(x)`, and `v̂_k` is optimal. -/
theorem eq_8_11 (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {mk0 : X → ℝ} {mbar uk pk : ℝ → X → ℝ}
    {vk : ℝ → X → V}
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt uk (fun x => -fsm_lag M x (mbar t) (vk t x) (uk t)) (Icc 0 T) t)
    (hmin : ∀ t ∈ Icc 0 T, ∀ x v, fsm_lag M x (mbar t) (vk t x) (uk t) ≤
      fsm_lag M x (mbar t) v (uk t))
    (huT : ∀ x, uk T x = M.h x (mbar T)) (hp : fsm_IsLaw M T mk0 mbar vk pk)
    (hint : IntervalIntegrable (fsm_runCost M mbar vk pk) volume 0 T) :
    fsm_cost M T mbar vk pk = ∑ x, uk 0 x * mk0 x ∧
      ∀ v p, fsm_IsLaw M T mk0 mbar v p → IntervalIntegrable (fsm_runCost M mbar v p) volume 0 T →
        fsm_cost M T mbar vk pk ≤ fsm_cost M T mbar v p := by
  obtain ⟨h1, h2⟩ := eq_3_10 M hT hu hmin huT hp hint
  refine ⟨?_, h2⟩
  rw [h1, dotProduct]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The counterexample model for (8.11): two states, no jumps, one action, running cost `1` in
state `0` and `0` in state `1`, no terminal cost. -/
def pop_ceModel : fsm_Model (Fin 2) Unit where
  Q _ _ _ _ := 0
  f x _ _ := if x = 0 then 1 else 0
  h _ _ := 0
  rate_nonneg _ _ _ _ _ := le_rfl
  rate_sum _ _ _ := by simp

/-- The value of the counterexample: `u(t, x) = (1 − t) f(x)`. -/
def pop_ceValue (t : ℝ) (x : Fin 2) : ℝ := (1 - t) * (if x = 0 then 1 else 0)

/-- BFY, (8.11), p. 69 [level (a)]: **the printed (8.11) is false.** Two classes of weight `½`
with the model `pop_ceModel`, class `k` starting in state `k`, horizon `T = 1`: the constant class
laws, the value `u = (1 − t) f` and the only feedback form a multiclass equilibrium; the cost of
class `0` is `1 = ⟨m_{00}, u(0)⟩`, while the printed formula `∫ u_0(x, 0) m(x, 0) dx`, against the
mixture, gives `½`. -/
theorem pop_eq_8_11_printed :
    pop_IsMulticlassMFG (fun _ : Fin 2 => pop_ceModel) (fun _ => 1 / 2) 1
        (fun k => Pi.single k 1) (fun _ _ _ => ()) (fun k _ => Pi.single k 1) ∧
      fsm_cost pop_ceModel 1 (pop_mixture (fun _ : Fin 2 => (1 / 2 : ℝ)) fun k _ => Pi.single k 1)
        (fun _ _ => ()) (fun _ => Pi.single 0 1) = 1 ∧
      (pop_mixture (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k _ => Pi.single k 1) 0) ⬝ᵥ
        pop_ceValue 0 = 1 / 2 := by
  set mix := pop_mixture (fun _ : Fin 2 => (1 / 2 : ℝ)) fun k (_ : ℝ) => (Pi.single k 1 : Fin 2 → ℝ)
  have hlag : ∀ (x : Fin 2) (m q : Fin 2 → ℝ) (v : Unit),
      fsm_lag pop_ceModel x m v q = if x = 0 then 1 else 0 := fun x m q v => by
    simp [fsm_lag, pop_ceModel]
  have hu : ∀ k : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => pop_ceValue s)
      (fun x => -fsm_lag ((fun _ : Fin 2 => pop_ceModel) k) x (mix t) (() : Unit)
        (pop_ceValue t)) (Icc 0 1) t := by
    intro k t _
    refine (hasDerivAt_pi.2 fun x => ?_).hasDerivWithinAt
    have h := ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (if x = 0 then (1 : ℝ) else 0)
    simp only [hlag]
    exact h.congr_deriv (by ring)
  have hlaw : ∀ k : Fin 2, fsm_IsLaw ((fun _ : Fin 2 => pop_ceModel) k) 1 (Pi.single k 1) mix
      (fun _ _ => ()) (fun _ => Pi.single k 1) := by
    intro k
    refine ⟨rfl, fun t _ => ?_, fun t _ x => ?_⟩
    · have h0 : fsm_fpField (fsm_genPath pop_ceModel mix fun _ _ => ()) t
          ((fun _ : ℝ => (Pi.single k 1 : Fin 2 → ℝ)) t) = 0 := by
        funext y
        simp [fsm_fpField, fsm_genPath, fsm_gen, pop_ceModel, vecMul, dotProduct]
      rw [h0]
      exact hasDerivWithinAt_const _ _ _
    · simp only [Pi.single_apply]
      split_ifs <;> norm_num
  have hint : ∀ k : Fin 2, IntervalIntegrable
      (fsm_runCost ((fun _ : Fin 2 => pop_ceModel) k) mix (fun _ _ => ())
        (fun _ => Pi.single k 1)) volume 0 1 :=
    fun k => by
      change IntervalIntegrable (fun _ => ∑ x, (Pi.single k 1 : Fin 2 → ℝ) x *
        (if x = 0 then (1 : ℝ) else 0)) volume 0 1
      exact intervalIntegrable_const
  obtain ⟨hE, hcost⟩ := eq_8_5 (fun _ : Fin 2 => pop_ceModel) (fun _ => (1 / 2 : ℝ))
    zero_le_one (m₀ := fun k => Pi.single k 1) (m := fun k _ => Pi.single k 1)
    (u := fun _ s => pop_ceValue s) (vhat := fun _ _ _ => ()) hu
    (fun k t _ x v => by simp only [hlag, le_refl]) (fun k x => by simp [pop_ceValue, pop_ceModel])
    hlaw hint
  refine ⟨hE, ?_, ?_⟩
  · rw [hcost 0]
    simp [pop_ceValue, dotProduct]
  · simp [mix, pop_mixture, pop_ceValue, dotProduct, Pi.single_apply]

/-- **Lasry–Lions uniqueness for the mixture** (beyond the text; proposal decision 6)
[level (a)]. If the jump rates of every class do not depend on `m`, the class running costs are
`f_k(x, m, v) = f₁_k(x, v) + f₀(x, m)` and the terminal costs `h_k(x, m) = h₁_k(x) + h₀(x, m)`
with a **common** coupling `f₀` continuous and strictly monotone on the simplex and `h₀`
monotone, and the class weights are a probability vector, then two multiclass equilibria (from
probability vectors `m_{k0}`) have the same mixture `Σ_k π_k m_k` on `[0, T]`. -/
theorem pop_lasryLions (M : K → fsm_Model X V)
    (hQ : ∀ k x m m' v y, (M k).Q x m v y = (M k).Q x m' v y)
    {f₁ : K → X → V → ℝ} {f₀ : X → (X → ℝ) → ℝ} (hf : ∀ k x m v, (M k).f x m v = f₁ k x v + f₀ x m)
    {h₁ : K → X → ℝ} {h₀ : X → (X → ℝ) → ℝ} (hh : ∀ k x m, (M k).h x m = h₁ k x + h₀ x m)
    (hf₀c : ∀ x, ContinuousOn (f₀ x) fsm_simplex)
    (hf₀ : ∀ m ∈ fsm_simplex, ∀ m' ∈ fsm_simplex, m ≠ m' →
      0 < ∑ x, (m x - m' x) * (f₀ x m - f₀ x m'))
    (hh₀ : ∀ m ∈ fsm_simplex, ∀ m' ∈ fsm_simplex, 0 ≤ ∑ x, (m x - m' x) * (h₀ x m - h₀ x m'))
    {wt : K → ℝ} (hwt : IsDistribution wt) {T : ℝ} {m₀ : K → X → ℝ}
    (hm₀ : ∀ k, IsDistribution (m₀ k)) {v₁ v₂ : K → ℝ → X → V} {m₁ m₂ : K → ℝ → X → ℝ}
    (H₁ : pop_IsMulticlassMFG M wt T m₀ v₁ m₁) (H₂ : pop_IsMulticlassMFG M wt T m₀ v₂ m₂) :
    EqOn (pop_mixture wt m₁) (pop_mixture wt m₂) (Icc 0 T) := by
  set μ₁ := pop_mixture wt m₁ with hμ₁
  set μ₂ := pop_mixture wt m₂ with hμ₂
  have hs₁ : ∀ k, ∀ t ∈ Icc 0 T, m₁ k t ∈ fsm_simplex := fun k =>
    fsm_IsLaw.isDistribution (M k) (hm₀ k) (H₁ k).1
  have hs₂ : ∀ k, ∀ t ∈ Icc 0 T, m₂ k t ∈ fsm_simplex := fun k =>
    fsm_IsLaw.isDistribution (M k) (hm₀ k) (H₂ k).1
  have hμs₁ : ∀ t ∈ Icc 0 T, μ₁ t ∈ fsm_simplex := fun t ht =>
    pop_mixture_mem_simplex hwt fun k => hs₁ k t ht
  have hμs₂ : ∀ t ∈ Icc 0 T, μ₂ t ∈ fsm_simplex := fun t ht =>
    pop_mixture_mem_simplex hwt fun k => hs₂ k t ht
  have hc₁ : ∀ k, ContinuousOn (m₁ k) (Icc 0 T) := fun k => (H₁ k).1.2.1.continuousOn
  have hc₂ : ∀ k, ContinuousOn (m₂ k) (Icc 0 T) := fun k => (H₂ k).1.2.1.continuousOn
  have hμc₁ : ContinuousOn μ₁ (Icc 0 T) := pop_mixture_continuousOn hc₁
  have hμc₂ : ContinuousOn μ₂ (Icc 0 T) := pop_mixture_continuousOn hc₂
  rcases le_or_gt T 0 with hT0 | hT0
  · intro t ht
    have ht0 : t = 0 := le_antisymm (ht.2.trans hT0) ht.1
    subst ht0
    funext x
    simp only [hμ₁, hμ₂, pop_mixture]
    exact Finset.sum_congr rfl fun k _ => by rw [(H₁ k).1.1, (H₂ k).1.1]
  -- the coupling difference `D(t, x) = f₀(x, μ₁(t)) − f₀(x, μ₂(t))` and its pairings
  set D : ℝ → X → ℝ := fun t x => f₀ x (μ₁ t) - f₀ x (μ₂ t) with hD
  have hDc : ∀ x, ContinuousOn (fun t => D t x) (Icc 0 T) := fun x =>
    ((hf₀c x).comp hμc₁ hμs₁).sub ((hf₀c x).comp hμc₂ hμs₂)
  have hpair : ∀ p : ℝ → X → ℝ, ContinuousOn p (Icc 0 T) →
      IntervalIntegrable (fun t => ∑ x, p t x * D t x) volume 0 T := fun p hp =>
    (continuousOn_finsetSum _ fun x _ =>
      ((continuous_apply x).comp_continuousOn hp).mul (hDc x)).intervalIntegrable_of_Icc hT0.le
  set E : X → ℝ := fun x => h₀ x (μ₁ T) - h₀ x (μ₂ T) with hE
  -- the per-class inequality
  have hclass : ∀ k, 0 ≤ (∫ t in (0)..T, ∑ x, (m₂ k t x - m₁ k t x) * D t x) +
      ∑ x, (m₂ k T x - m₁ k T x) * E x := by
    intro k
    have hL₂ : fsm_IsLaw (M k) T (m₀ k) μ₁ (v₂ k) (m₂ k) :=
      fsm_IsLaw.of_rates_indep (M k) (hQ k) (H₂ k).1
    have hL₁ : fsm_IsLaw (M k) T (m₀ k) μ₂ (v₁ k) (m₁ k) :=
      fsm_IsLaw.of_rates_indep (M k) (hQ k) (H₁ k).1
    have hr₂ : fsm_runCost (M k) μ₁ (v₂ k) (m₂ k) =
        fun t => fsm_runCost (M k) μ₂ (v₂ k) (m₂ k) t + ∑ x, m₂ k t x * D t x :=
      funext fun t => fsm_runCost_sep (M k) (hf k) μ₂ μ₁ (v₂ k) (m₂ k) t
    have hr₁ : fsm_runCost (M k) μ₂ (v₁ k) (m₁ k) =
        fun t => fsm_runCost (M k) μ₁ (v₁ k) (m₁ k) t + ∑ x, m₁ k t x * (-D t x) := by
      funext t
      rw [fsm_runCost_sep (M k) (hf k) μ₁ μ₂ (v₁ k) (m₁ k) t]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hD]
      ring
    have hi₂ := hpair (m₂ k) (hc₂ k)
    have hi₁ : IntervalIntegrable (fun t => ∑ x, m₁ k t x * (-D t x)) volume 0 T := by
      have := (hpair (m₁ k) (hc₁ k)).neg
      refine this.congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    have hle₁ := (H₁ k).2.2 (v₂ k) (m₂ k) hL₂ (by rw [hr₂]; exact (H₂ k).2.1.add hi₂)
    have hle₂ := (H₂ k).2.2 (v₁ k) (m₁ k) hL₁ (by rw [hr₁]; exact (H₁ k).2.1.add hi₁)
    simp only [fsm_cost] at hle₁ hle₂
    rw [hr₂, intervalIntegral.integral_add (H₂ k).2.1 hi₂] at hle₁
    rw [hr₁, intervalIntegral.integral_add (H₁ k).2.1 hi₁] at hle₂
    have ht₂ : ∑ x, m₂ k T x * (M k).h x (μ₁ T) =
        ∑ x, m₂ k T x * (M k).h x (μ₂ T) + ∑ x, m₂ k T x * E x := by
      simp only [hh, hE, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have ht₁ : ∑ x, m₁ k T x * (M k).h x (μ₂ T) =
        ∑ x, m₁ k T x * (M k).h x (μ₁ T) - ∑ x, m₁ k T x * E x := by
      simp only [hh, hE, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hsplit : ∫ t in (0)..T, ∑ x, (m₂ k t x - m₁ k t x) * D t x =
        (∫ t in (0)..T, ∑ x, m₂ k t x * D t x) +
          ∫ t in (0)..T, ∑ x, m₁ k t x * (-D t x) := by
      rw [← intervalIntegral.integral_add hi₂ hi₁]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hEsplit : ∑ x, (m₂ k T x - m₁ k T x) * E x =
        ∑ x, m₂ k T x * E x - ∑ x, m₁ k T x * E x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, hEsplit]
    linarith
  -- weight the class inequalities and sum
  have hsum : 0 ≤ ∑ k, wt k * ((∫ t in (0)..T, ∑ x, (m₂ k t x - m₁ k t x) * D t x) +
      ∑ x, (m₂ k T x - m₁ k T x) * E x) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hwt.nonneg k) (hclass k)
  set G : ℝ → ℝ := fun t => ∑ x, (μ₁ t x - μ₂ t x) * D t x with hG
  have hmixsum : ∀ (a b : X → ℝ) (c : K → X → ℝ), (∀ x, a x = ∑ k, wt k * c k x) →
      ∑ k, wt k * ∑ x, c k x * b x = ∑ x, a x * b x := fun a b c hc => by
    simp only [Finset.mul_sum, hc, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
  have hGeq : ∀ t, ∑ k, wt k * ∑ x, (m₂ k t x - m₁ k t x) * D t x = -G t := fun t => by
    rw [hmixsum (fun x => μ₂ t x - μ₁ t x) (D t) (fun k x => m₂ k t x - m₁ k t x) fun x => by
      simp only [hμ₁, hμ₂, pop_mixture, ← Finset.sum_sub_distrib, mul_sub]]
    simp only [hG, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hTm : ∑ k, wt k * ∑ x, (m₂ k T x - m₁ k T x) * E x =
      -∑ x, (μ₁ T x - μ₂ T x) * E x := by
    rw [hmixsum (fun x => μ₂ T x - μ₁ T x) E (fun k x => m₂ k T x - m₁ k T x) fun x => by
      simp only [hμ₁, hμ₂, pop_mixture, ← Finset.sum_sub_distrib, mul_sub]]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hint_k : ∀ k, IntervalIntegrable (fun t => ∑ x, (m₂ k t x - m₁ k t x) * D t x)
      volume 0 T := fun k => hpair _ ((hc₂ k).sub (hc₁ k))
  have hIeq : ∑ k, wt k * ∫ t in (0)..T, ∑ x, (m₂ k t x - m₁ k t x) * D t x =
      ∫ t in (0)..T, -G t := by
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun k _ => (hint_k k).const_mul (wt k)]
    exact intervalIntegral.integral_congr fun t _ => hGeq t
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [hIeq, hTm] at hsum
  have hTpos : 0 ≤ ∑ x, (μ₁ T x - μ₂ T x) * E x :=
    hh₀ _ (hμs₁ T ⟨hT0.le, le_rfl⟩) _ (hμs₂ T ⟨hT0.le, le_rfl⟩)
  have hGc : ContinuousOn G (Icc 0 T) := continuousOn_finsetSum _ fun x _ =>
    (((continuous_apply x).comp_continuousOn hμc₁).sub
      ((continuous_apply x).comp_continuousOn hμc₂)).mul (hDc x)
  intro t ht
  by_contra hne
  have hpos : 0 < ∫ s in (0)..T, G s := by
    refine intervalIntegral.integral_pos hT0 hGc (fun s hs => ?_) ⟨t, ht, ?_⟩
    · have hsI : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
      by_cases hms : μ₁ s = μ₂ s
      · simp [hG, hms]
      · exact (hf₀ _ (hμs₁ s hsI) _ (hμs₂ s hsI) hms).le
    · exact hf₀ _ (hμs₁ t ht) _ (hμs₂ t ht) hne
  rw [intervalIntegral.integral_neg] at hsum
  linarith

/-- **Existence of a multiclass equilibrium with uncontrolled dynamics** (beyond the text)
[level (a)]: if the jump rates of every class depend neither on `m` nor on the action, the action
set is finite, each class running cost is continuous in `m` on the simplex, and the weights and
initial laws are probability vectors, then a multiclass equilibrium (8.2)–(8.5) exists for every
horizon. The class laws are the forward flows `m_{k0} e^{tQ_k}`, the HJB equations are solved
against their mixture, and the pointwise minimisers of `f_k(x, m(t), ·)` are optimal (`eq_8_5`). -/
theorem pop_exists_uncontrolled [Finite V] [Nonempty V] (M : K → fsm_Model X V)
    (hQ : ∀ k x m m' v v' y, (M k).Q x m v y = (M k).Q x m' v' y)
    (hfc : ∀ k x v, ContinuousOn (fun m => (M k).f x m v) fsm_simplex)
    {wt : K → ℝ} (hwt : IsDistribution wt) {T : ℝ} (hT : 0 ≤ T) {m₀ : K → X → ℝ}
    (hm₀ : ∀ k, IsDistribution (m₀ k)) : ∃ vhat m, pop_IsMulticlassMFG M wt T m₀ vhat m := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hconst : ∀ k (mb : ℝ → X → ℝ) (v : ℝ → X → V) x y,
      ContinuousOn (fun t => (M k).Q x (mb t) (v t x) y) (Icc 0 T) := fun k mb v x y =>
    continuousOn_const.congr fun t _ => hQ k x (mb t) 0 (v t x) v₀ y
  choose p hp hpd using fun k => fsm_law_exists (M k) hT (hm₀ k) (mbar := fun _ => m₀ k)
    (v := fun _ _ => v₀) (hconst k _ _)
  set μ := pop_mixture wt p with hμ
  have hμc : ContinuousOn μ (Icc 0 T) :=
    pop_mixture_continuousOn fun k => (hp k).2.1.continuousOn
  have hμs : ∀ t ∈ Icc 0 T, μ t ∈ fsm_simplex := fun t ht =>
    pop_mixture_mem_simplex hwt fun k => hpd k t ht
  have hfp : ∀ k x v, ContinuousOn (fun t => (M k).f x (μ t) v) (Icc 0 T) := fun k x v =>
    (hfc k x v).comp hμc hμs
  set vhat : K → ℝ → X → V := fun k t x =>
    Classical.choose (Finite.exists_min fun v => (M k).f x (μ t) v) with hvhat
  have hvmin : ∀ k t x v, (M k).f x (μ t) (vhat k t x) ≤ (M k).f x (μ t) v := fun k t x =>
    Classical.choose_spec (Finite.exists_min fun v => (M k).f x (μ t) v)
  refine ⟨vhat, p, fun k => ?_⟩
  obtain ⟨u, huT, hu⟩ := fsm_hjb_exists (M k) hT
    (fun x v y => continuousOn_const.congr fun t _ => hQ k x (μ t) 0 v v y) (hfp k)
  have hlagmin : ∀ t x v,
      fsm_lag (M k) x (μ t) (vhat k t x) (u t) ≤ fsm_lag (M k) x (μ t) v (u t) := by
    intro t x v
    simp only [fsm_lag]
    have : ∑ y, (M k).Q x (μ t) (vhat k t x) y * u t y = ∑ y, (M k).Q x (μ t) v y * u t y :=
      Finset.sum_congr rfl fun y _ => by rw [hQ k x (μ t) (μ t) (vhat k t x) v y]
    rw [this]
    linarith [hvmin k t x v]
  have hufb : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag (M k) x (μ t) (vhat k t x) (u t)) (Icc 0 T) t := by
    intro t ht
    have h := hu t ht
    have heq : fsm_hjbField (M k) μ t (u t) =
        fun x => -fsm_lag (M k) x (μ t) (vhat k t x) (u t) :=
      funext fun x => by rw [fsm_hjbField, fsm_ham_eq_lag (M k) (hlagmin t x)]
    rw [heq] at h
    exact h
  have hlaw : fsm_IsLaw (M k) T (m₀ k) μ (vhat k) (p k) :=
    fsm_IsLaw.of_uncontrolled (M k) (hQ k) (hp k)
  have hrun : fsm_runCost (M k) μ (vhat k) (p k) = fun t => ∑ x, p k t x *
      Finset.univ.inf' Finset.univ_nonempty (fun v => (M k).f x (μ t) v) := by
    funext t
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact le_antisymm (Finset.le_inf' _ _ fun v _ => hvmin k t x v)
      (Finset.inf'_le _ (Finset.mem_univ _))
  have hint : IntervalIntegrable (fsm_runCost (M k) μ (vhat k) (p k)) volume 0 T := by
    rw [hrun]
    refine ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_finsetSum _ fun x _ => ?_)
    exact ((continuous_apply x).comp_continuousOn (hp k).2.1.continuousOn).mul
      (ContinuousOn.finset_inf'_apply _ fun v _ => hfp k x v)
  exact ⟨hlaw, hint, (eq_3_10 (M k) hT hufb (fun t _ => hlagmin t) huT hlaw hint).2⟩

/-- **A two-class model**: two states, two actions, switching at rate one whatever the action and
the class; class `k` pays the effort cost `k + 1` for the action `false` and the congestion cost
`m_x` of the mixture; no terminal cost. -/
def pop_twoClass (k : Fin 2) : fsm_Model (Fin 2) Bool where
  Q x _ _ y := if x = y then -1 else 1
  f x m v := (if v then 0 else ((k : ℕ) : ℝ) + 1) + m x
  h _ _ := 0
  rate_nonneg x _ _ y hxy := by simp [hxy]
  rate_sum x _ _ := by fin_cases x <;> simp [Fin.sum_univ_two]

/-- **A multiclass equilibrium exists in the two-class model**, for all class weights, horizons and
initial laws. -/
theorem pop_twoClass_exists {wt : Fin 2 → ℝ} (hwt : IsDistribution wt) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : Fin 2 → Fin 2 → ℝ} (hm₀ : ∀ k, IsDistribution (m₀ k)) :
    ∃ vhat m, pop_IsMulticlassMFG pop_twoClass wt T m₀ vhat m :=
  pop_exists_uncontrolled pop_twoClass (fun _ _ _ _ _ _ _ => rfl)
    (fun _ x _ => (continuous_const.add (continuous_apply x)).continuousOn) hwt hT hm₀

/-- **Lasry–Lions in the two-class model**: all multiclass equilibria have the same mixture. -/
theorem pop_twoClass_unique {wt : Fin 2 → ℝ} (hwt : IsDistribution wt) {T : ℝ}
    {m₀ : Fin 2 → Fin 2 → ℝ} (hm₀ : ∀ k, IsDistribution (m₀ k)) {v₁ v₂ : Fin 2 → ℝ → Fin 2 → Bool}
    {m₁ m₂ : Fin 2 → ℝ → Fin 2 → ℝ} (H₁ : pop_IsMulticlassMFG pop_twoClass wt T m₀ v₁ m₁)
    (H₂ : pop_IsMulticlassMFG pop_twoClass wt T m₀ v₂ m₂) :
    EqOn (pop_mixture wt m₁) (pop_mixture wt m₂) (Icc 0 T) :=
  pop_lasryLions pop_twoClass (fun _ _ _ _ _ _ => rfl)
    (f₁ := fun k _ v => if v then 0 else ((k : ℕ) : ℝ) + 1) (f₀ := fun x m => m x)
    (fun _ _ _ _ => rfl) (h₁ := fun _ _ => 0) (h₀ := fun _ _ => 0) (fun _ _ _ => by
      simp [pop_twoClass])
    (fun x => (continuous_apply x).continuousOn) fsm_twoState_strictMono
    (fun _ _ _ _ => by simp) hwt hm₀ H₁ H₂

end BFY.Populations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Class frequencies and the law of large numbers for multiclass agents (BFY §8.2, pp. 67–72)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.2, the assumption (8.1) and the law of
large numbers step of pp. 70–71 behind (8.14) and (8.18), at level (a).

Agent `j` has the known characteristic `αʲ ∈ K`. For a bounded test function `φ` let
`c_k = ∫ φ m_k` be its integral against the class law `m_k(t)`. The book splits the empirical
average of the others, `(N − 1)⁻¹ Σ_{j ≠ i} φ(x̂ʲ)`, into a fluctuation
`(N − 1)⁻¹ Σ_{j ≠ i} (φ(x̂ʲ) − Eφ(x̂ʲ))` and the deterministic term
`(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ}` (`pop_others`).

* **(8.1)**: class counts and frequencies (`pop_count`, `pop_freq`, `pop_Freq81`); the counts add
  up to `N` (`pop_count_sum`); classes drawn independently from `π` satisfy (8.1) almost surely
  (`pop_freq81_ae`).
* **p. 71, the deterministic term**: `Σ_{j<N} c_{αʲ} = Σ_k c_k #{j < N : αʲ = k}` (`pop_sum_class`,
  `pop_others_eq`), and under (8.1) it converges to `Σ_k π_k c_k = ∫ φ m` (`pop_others_tendsto`).
* **The rate**: if the class frequencies converge at rate `C/√N` (an assumption the book does not
  state), the deterministic term is within `2B(|K| C + 2)/√N` of its limit (`pop_others_rate`).
  **The rate is needed**: a class sequence satisfying (8.1) with `π = (0, 1)` (class `0` holds
  `⌊N^{3/4}⌋` of the first `N` agents, `pop_ceAlpha`, `pop_ceAlpha_count`, `pop_ceAlpha_freq81`)
  makes the deterministic term `≥ N^{1/4}/2` times `1/√N` along `N = n⁴`, so no `O(1/√N)` bound
  holds (`pop_ceAlpha_not_rate`).
* **p. 71, the fluctuation**: the summands `φ(x̂ʲ) − Eφ(x̂ʲ)` are **not** identically distributed
  when the classes differ (`pop_not_identDistrib`), contrary to the text; independence suffices:
  `E|(N − 1)⁻¹ Σ_{j ≠ i} (Yⱼ − EYⱼ)| ≤ B/√(N − 1)` for pairwise independent `|Yⱼ| ≤ B` with any
  class means (`pop_fluct_le`, from `BFY.NashApproximation.na_integral_abs_sum_sub_le`).
* **The driving term of (8.14)** (`pop_driving_le`, `pop_driving_rate`): the empirical average of
  the others is within `B/√(N − 1) + |deterministic error|` of `∫ φ m` in mean, hence
  `O(1/√N)` under the rate assumption.

The book asserts almost sure convergence of the fluctuation by "the law of large numbers" for
identically distributed variables; the proof here gives convergence in mean with the rate, which
is what the cost comparison (5.36) uses (see `docs/corrections.md`).
-/

namespace BFY.Populations

open Filter Topology MeasureTheory ProbabilityTheory

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- BFY, (8.1), p. 67 [level (a)]: the number of agents `j < N` with characteristic `k`,
`Σ_{j<N} 1{αʲ = k}` (as a real number). -/
def pop_count (α : ℕ → K) (N : ℕ) (k : K) : ℝ :=
  ∑ j ∈ Finset.range N, if α j = k then 1 else 0

/-- BFY, (8.1), p. 67 [level (a)]: the class frequency `N⁻¹ Σ_{j<N} 1{αʲ = k}`. -/
noncomputable def pop_freq (α : ℕ → K) (N : ℕ) (k : K) : ℝ := pop_count α N k / N

/-- BFY, (8.1), p. 67 [level (a)]: the assumption (8.1): the class frequencies converge to the
class probabilities `π_k`. -/
def pop_Freq81 (α : ℕ → K) (wt : K → ℝ) : Prop :=
  ∀ k, Tendsto (fun N => pop_freq α N k) atTop (𝓝 (wt k))

/-- BFY, p. 71 [level (a)]: the deterministic term `(N − 1)⁻¹ Σ_{j ≠ i, j < N} c_{αʲ}`, where
`c_k = ∫ φ(x) m_k(x, t) dx` (so that `c_{αʲ} = Eφ(x̂ʲ(t))`). -/
noncomputable def pop_others (α : ℕ → K) (c : K → ℝ) (N i : ℕ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, c (α j)

/-- BFY, (8.1), p. 67 [level (a)]: the class counts add up to `N`. -/
theorem pop_count_sum (α : ℕ → K) (N : ℕ) : ∑ k, pop_count α N k = N := by
  simp only [pop_count]
  rw [Finset.sum_comm]
  simp

/-- BFY, p. 71 [level (a)]: grouping by class,
`Σ_{j<N} c_{αʲ} = Σ_k c_k #{j < N : αʲ = k}`. -/
theorem pop_sum_class (α : ℕ → K) (c : K → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, c (α j) = ∑ k, c k * pop_count α N k := by
  simp only [pop_count, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- BFY, p. 71 [level (a)]: the deterministic term in class form,
`(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} = (N − 1)⁻¹ (Σ_k c_k #{j < N : αʲ = k} − c_{αⁱ})`. -/
theorem pop_others_eq (α : ℕ → K) (c : K → ℝ) {N i : ℕ} (hi : i < N) :
    pop_others α c N i = ((N : ℝ) - 1)⁻¹ * (∑ k, c k * pop_count α N k - c (α i)) := by
  rw [pop_others, Finset.sum_erase_eq_sub (Finset.mem_range.2 hi), pop_sum_class]

/-- BFY, p. 71 [level (a)]: **"from the assumption (8.1) we obtain"**: under (8.1), for each
fixed `i`, `(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} → Σ_k π_k c_k` (`= ∫ φ m` when `c_k = ∫ φ m_k`). -/
theorem pop_others_tendsto {α : ℕ → K} {wt : K → ℝ} (h81 : pop_Freq81 α wt) (c : K → ℝ)
    (i : ℕ) : Tendsto (fun N => pop_others α c N i) atTop (𝓝 (∑ k, wt k * c k)) := by
  set e : ℕ → ℝ := fun N => ((N : ℝ) - 1)⁻¹ with he
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1)
      tendsto_natCast_atTop_atTop)
  have hS : Tendsto (fun N => ∑ k, c k * pop_freq α N k) atTop (𝓝 (∑ k, wt k * c k)) := by
    have := tendsto_finsetSum (s := Finset.univ) fun k _ => (h81 k).const_mul (c k)
    simpa only [mul_comm (c _)] using this
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add he0).mul hS |>.sub
    (he0.mul_const (c (α i)))
  simp only [add_zero, one_mul, zero_mul, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max (i + 1) 2)] with N hN
  have hi : i < N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [pop_others_eq α c hi]
  simp only [he, pop_freq]
  have hsum : ∑ k, c k * pop_count α N k = N * ∑ k, c k * (pop_count α N k / N) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [hsum]
  field_simp
  ring

/-- BFY, (8.14), p. 70 [level (a)], with the rate assumption the book omits: **the deterministic
term at rate `1/√N`.** If `|c_k| ≤ B`, the weights are a probability vector and the class
frequencies satisfy `|N⁻¹ #{j < N : αʲ = k} − π_k| ≤ C/√N`, then for `N ≥ 2` and `i < N`,
`|(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} − Σ_k π_k c_k| ≤ 2B(|K| C + 2)/√N`. -/
theorem pop_others_rate (α : ℕ → K) {wt : K → ℝ} (hwt0 : ∀ k, 0 ≤ wt k) (hwt : ∑ k, wt k = 1)
    {c : K → ℝ} {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hcB : ∀ k, |c k| ≤ B) {N i : ℕ}
    (hN : 2 ≤ N) (hi : i < N) (hrate : ∀ k, |pop_freq α N k - wt k| ≤ C / √(N : ℝ)) :
    |pop_others α c N i - ∑ k, wt k * c k| ≤ 2 * B * (Fintype.card K * C + 2) / √(N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set n : ℝ := (N : ℝ) with hn
  set s : ℝ := √n with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s * s = n := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ s := by nlinarith
  have hn1 : 0 < n - 1 := by linarith
  -- the error in class form
  have hkey : pop_others α c N i - ∑ k, wt k * c k = (n - 1)⁻¹ *
      (∑ k, c k * (pop_count α N k - n * wt k) + (∑ k, wt k * c k - c (α i))) := by
    have h1 : ∑ k, c k * (pop_count α N k - n * wt k) =
        ∑ k, c k * pop_count α N k - n * ∑ k, wt k * c k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [pop_others_eq α c hi, ← hn, h1]
    have hn1' : n - 1 ≠ 0 := hn1.ne'
    field_simp
    ring
  have hcount : ∀ k, |pop_count α N k - n * wt k| ≤ C * s := fun k => by
    have h := hrate k
    rw [pop_freq] at h
    have heq : pop_count α N k - n * wt k = n * (pop_count α N k / n - wt k) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
    calc n * |pop_count α N k / n - wt k| ≤ n * (C / s) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = C * s := by rw [← hss]; field_simp
  have hA : |∑ k, c k * (pop_count α N k - n * wt k)| ≤ B * (Fintype.card K * C * s) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |c k * (pop_count α N k - n * wt k)| ≤ ∑ _k : K, B * (C * s) :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (hcB k) (hcount k) (abs_nonneg _) hB0
      _ = B * (Fintype.card K * C * s) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hW : |∑ k, wt k * c k| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |wt k * c k| ≤ ∑ k, wt k * B := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (hwt0 k)]
          exact mul_le_mul_of_nonneg_left (hcB k) (hwt0 k)
      _ = B := by rw [← Finset.sum_mul, hwt, one_mul]
  have hD : |∑ k, wt k * c k - c (α i)| ≤ 2 * B := by
    refine (abs_sub _ _).trans ?_
    linarith [hcB (α i)]
  rw [hkey, abs_mul, abs_of_pos (inv_pos.2 hn1)]
  have hsum := (abs_add_le _ _).trans (add_le_add hA hD)
  calc (n - 1)⁻¹ * |∑ k, c k * (pop_count α N k - n * wt k) + (∑ k, wt k * c k - c (α i))|
      ≤ (n - 1)⁻¹ * (B * (Fintype.card K * C * s) + 2 * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn1.le)
    _ ≤ 2 * B * (Fintype.card K * C + 2) / s := by
        rw [inv_mul_le_iff₀ hn1, ← hss, mul_div_assoc', le_div_iff₀ hs0]
        have hK : (0 : ℝ) ≤ Fintype.card K * C := by positivity
        have hs2 : 0 ≤ s * s - 2 := by linarith
        have hs3 : 0 ≤ s * s - s := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg hB0 hK) hs2, mul_nonneg hB0 hs3, mul_nonneg hB0 hs2]

/-- The class sizes of the counterexample: `⌊N^{3/4}⌋`. -/
noncomputable def pop_ceCount (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((3 : ℝ) / 4)⌋₊

/-- The counterexample sizes grow by `0` or `1` at each step. -/
theorem pop_ceCount_step (N : ℕ) :
    pop_ceCount (N + 1) = pop_ceCount N ∨ pop_ceCount (N + 1) = pop_ceCount N + 1 := by
  have hp0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hmono : pop_ceCount N ≤ pop_ceCount (N + 1) := by
    refine Nat.floor_le_floor (Real.rpow_le_rpow hN0 ?_ hp0)
    push_cast
    linarith
  have hup : pop_ceCount (N + 1) ≤ pop_ceCount N + 1 := by
    have h1 : ((N + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) + 1 := by
      have := Real.rpow_add_le_add_rpow hN0 zero_le_one hp0 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rw [Real.one_rpow] at this
      push_cast
      exact this
    calc pop_ceCount (N + 1) ≤ ⌊(N : ℝ) ^ ((3 : ℝ) / 4) + 1⌋₊ := Nat.floor_le_floor h1
      _ = pop_ceCount N + 1 := Nat.floor_add_one (Real.rpow_nonneg hN0 _)
  omega

/-- The class sequence of the counterexample: agent `j` is in class `0` iff `⌊N^{3/4}⌋` steps up
at `N = j + 1`, so that class `0` holds exactly `⌊N^{3/4}⌋` of the first `N` agents. -/
noncomputable def pop_ceAlpha (j : ℕ) : Fin 2 :=
  if pop_ceCount (j + 1) = pop_ceCount j + 1 then 0 else 1

/-- The counterexample: class `0` holds exactly `⌊N^{3/4}⌋` of the first `N` agents. -/
theorem pop_ceAlpha_count (N : ℕ) : pop_count pop_ceAlpha N 0 = pop_ceCount N := by
  induction N with
  | zero =>
    simp [pop_count, pop_ceCount, Real.zero_rpow (by norm_num : (3 : ℝ) / 4 ≠ 0)]
  | succ N ih =>
    rw [pop_count, Finset.sum_range_succ, ← pop_count, ih]
    rcases pop_ceCount_step N with h | h
    · have : pop_ceAlpha N = 1 := by simp [pop_ceAlpha, h]
      rw [this, h]
      simp
    · have : pop_ceAlpha N = 0 := by simp [pop_ceAlpha, h]
      rw [this, h]
      simp

/-- The class weights of the counterexample: `π = (0, 1)`. -/
def pop_ceWt (k : Fin 2) : ℝ := if k = 0 then 0 else 1

/-- BFY, (8.1), p. 67 [level (a)]: **the counterexample satisfies (8.1)** with `π = (0, 1)`:
`⌊N^{3/4}⌋/N → 0`. -/
theorem pop_ceAlpha_freq81 : pop_Freq81 pop_ceAlpha pop_ceWt := by
  have h0 : Tendsto (fun N => pop_freq pop_ceAlpha N 0) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-((1 : ℝ) / 4))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun N => ?_) ?_
    · rw [pop_freq]
      exact div_nonneg (by rw [pop_ceAlpha_count]; positivity) N.cast_nonneg
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [pop_freq, pop_ceAlpha_count, pop_ceCount]
      calc (⌊(N : ℝ) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) / N ≤ (N : ℝ) ^ ((3 : ℝ) / 4) / N :=
            div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hN0.le _)) hN0.le
        _ = (N : ℝ) ^ (-((1 : ℝ) / 4)) := by
            rw [← Real.rpow_sub_one hN0.ne']
            norm_num
  intro k
  fin_cases k
  · simpa [pop_ceWt] using h0
  · have h1 : ∀ N : ℕ, 1 ≤ N → pop_freq pop_ceAlpha N 1 = 1 - pop_freq pop_ceAlpha N 0 := by
      intro N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have hs := pop_count_sum pop_ceAlpha N
      rw [Fin.sum_univ_two] at hs
      simp only [pop_freq]
      field_simp
      linarith
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simp only [sub_zero] at this
    refine (this.congr' ?_).trans (by simp [pop_ceWt])
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (h1 N hN).symm

/-- BFY, (8.14), p. 70 [level (a)]: **without a rate in (8.1) there is no `O(1/√N)` bound.** For
the counterexample sequence, which satisfies (8.1) (`pop_ceAlpha_freq81`), and the bounded class
integrals `c = (1, 0)` (`|c_k| ≤ 1`), no constant `C` gives
`|(N − 1)⁻¹ Σ_{j ≠ 0} c_{αʲ} − Σ_k π_k c_k| ≤ C/√N` for all `N ≥ 2`. -/
theorem pop_ceAlpha_not_rate :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |pop_others pop_ceAlpha (fun k => if k = 0 then 1 else 0) N 0 -
        ∑ k, pop_ceWt k * (if k = 0 then 1 else 0)| ≤ C / √(N : ℝ) := by
  rintro ⟨C, hC⟩
  set n : ℕ := ⌈C⌉₊ * 2 + 2 with hn
  have hn2 : 2 ≤ n := by omega
  have hnC : 2 * C < n := by
    have := Nat.le_ceil C
    have : ((⌈C⌉₊ * 2 + 2 : ℕ) : ℝ) = (⌈C⌉₊ : ℝ) * 2 + 2 := by push_cast; ring
    rw [hn, this]
    linarith
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hN : 2 ≤ n ^ 4 := le_trans hn2 (Nat.le_self_pow (by norm_num) n)
  have h := hC (n ^ 4) hN
  have hα0 : pop_ceAlpha 0 = 0 := by
    have h0 : pop_ceCount 0 = 0 := by
      simp [pop_ceCount, Real.zero_rpow (by norm_num : (3 : ℝ) / 4 ≠ 0)]
    have h1 : pop_ceCount 1 = 1 := by simp [pop_ceCount]
    simp [pop_ceAlpha, h0, h1]
  have hcount : pop_ceCount (n ^ 4) = n ^ 3 := by
    rw [pop_ceCount]
    have : ((n ^ 4 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = ((n ^ 3 : ℕ) : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
      norm_num
    rw [this, Nat.floor_natCast]
  have hsq : √((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    push_cast
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hsumc : ∑ k, pop_ceWt k * (if k = 0 then (1 : ℝ) else 0) = 0 := by
    simp [pop_ceWt]
  have hcl : ∑ k : Fin 2, (if k = 0 then (1 : ℝ) else 0) * pop_count pop_ceAlpha (n ^ 4) k =
      pop_count pop_ceAlpha (n ^ 4) 0 := by
    simp
  rw [pop_others_eq _ _ (by omega : 0 < n ^ 4), hcl, pop_ceAlpha_count, hcount, hα0, hsumc,
    hsq] at h
  simp only [↓reduceIte, sub_zero] at h
  push_cast at h
  have h16 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hnr 4
  have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hnr 3
  norm_num at h16 h8
  have hn4 : (1 : ℝ) < (n : ℝ) ^ 4 := by linarith
  have hpos : 0 < ((n : ℝ) ^ 4 - 1)⁻¹ * ((n : ℝ) ^ 3 - 1) := by
    apply mul_pos (inv_pos.2 (by linarith))
    linarith
  rw [abs_of_pos hpos, inv_mul_le_iff₀ (by linarith), mul_div_assoc', le_div_iff₀ (by positivity)]
    at h
  -- `n²(n³ − 1) ≥ (n/2)(n⁴ − 1)`, so `n/2 ≤ C`
  have hn5 : (n : ℝ) / 2 * ((n : ℝ) ^ 4 - 1) ≤ ((n : ℝ) ^ 3 - 1) * (n : ℝ) ^ 2 := by
    nlinarith
  have : (n : ℝ) / 2 * ((n : ℝ) ^ 4 - 1) ≤ C * ((n : ℝ) ^ 4 - 1) :=
    hn5.trans (h.trans (le_of_eq (mul_comm _ _)))
  have := le_of_mul_le_mul_right this (by linarith)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype K] in
/-- BFY, (8.1), p. 67 [level (a)]: **classes drawn at random satisfy (8.1).** If the classes
`κʲ` are independent with the common law `π`, then almost surely the class frequencies converge
to `π` (the strong law of large numbers, `BFY.NashApproximation.na_empVec_tendsto_ae`). -/
theorem pop_freq81_ae [Finite K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [IsProbabilityMeasure P]
    (κ : ℕ → Ω → K) (hκ : ∀ j, Measurable (κ j)) (hind : iIndepFun κ P) (wt : K → ℝ)
    (hlaw : ∀ j k, P.real (κ j ⁻¹' {k}) = wt k) :
    ∀ᵐ ω ∂P, pop_Freq81 (fun j => κ j ω) wt := by
  have := Fintype.ofFinite K
  filter_upwards [BFY.NashApproximation.na_empVec_tendsto_ae κ hκ hind wt hlaw] with ω hω
  intro k
  have hk := ((continuous_apply k).tendsto wt).comp hω
  refine hk.congr fun N => ?_
  simp only [Function.comp_apply, BFY.NashApproximation.na_empVec, pop_freq, pop_count]
  rw [div_eq_inv_mul, Finset.sum_range (fun j => if κ j ω = k then (1 : ℝ) else 0)]

omit [Fintype K] [DecidableEq K] in
/-- BFY, p. 71 [level (a)]: **the summands are not identically distributed**: if two agents' class
integrals differ, `c_{αʲ} ≠ c_{αˡ}`, then `φ(x̂ʲ)` and `φ(x̂ˡ)` (with means `c_{αʲ}`, `c_{αˡ}`) are
not identically distributed (the text says "independent and identically distributed"). -/
theorem pop_not_identDistrib (Y : ℕ → Ω → ℝ) (α : ℕ → K) (c : K → ℝ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = c (α j)) {j l : ℕ} (hjl : c (α j) ≠ c (α l)) :
    ¬ IdentDistrib (Y j) (Y l) P P := fun h => hjl (by
  rw [← hmean j, ← hmean l]
  exact h.integral_eq)

omit [Fintype K] [DecidableEq K] in
/-- BFY, p. 71 [level (a)], corrected: **the fluctuation for independent, not identically
distributed summands.** If the `Yⱼ` (`= φ(x̂ʲ(t))`) are measurable, pairwise independent,
bounded by `B` and have the class means `EYⱼ = c_{αʲ}`, then for `N ≥ 2` and `i < N`,
`E|(N − 1)⁻¹ Σ_{j ≠ i} Yⱼ − (N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ}| ≤ B/√(N − 1)`. -/
theorem pop_fluct_le [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j ω, |Y j ω| ≤ B)
    (hind : Pairwise fun j l => IndepFun (Y j) (Y l) P) (α : ℕ → K) (c : K → ℝ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = c (α j)) {N i : ℕ} (hN : 2 ≤ N) (hi : i < N) :
    ∫ ω, |((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, Y j ω - pop_others α c N i| ∂P ≤
      B / √((N : ℝ) - 1) := by
  set s := (Finset.range N).erase i with hsdef
  have hcard : (s.card : ℝ) = (N : ℝ) - 1 := by
    rw [hsdef, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]
    rw [Nat.cast_sub (by omega)]
    simp
  have hfl := BFY.NashApproximation.na_integral_abs_sum_sub_le (P := P) Y s
    (fun j _ => hY j) B hB0 (fun j _ ω => hB j ω) (fun j _ l _ hjl => hind hjl)
  rw [hcard] at hfl
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpt : ∀ ω, |((N : ℝ) - 1)⁻¹ * ∑ j ∈ s, Y j ω - pop_others α c N i| =
      ((N : ℝ) - 1)⁻¹ * |∑ j ∈ s, (Y j ω - ∫ ω', Y j ω' ∂P)| := fun ω => by
    rw [pop_others, ← hsdef, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN1),
      Finset.sum_sub_distrib]
    simp only [hmean]
  simp only [hpt]
  rw [integral_const_mul]
  calc ((N : ℝ) - 1)⁻¹ * ∫ ω, |∑ j ∈ s, (Y j ω - ∫ ω', Y j ω' ∂P)| ∂P
      ≤ ((N : ℝ) - 1)⁻¹ * (B * √((N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hfl (inv_nonneg.2 hN1.le)
    _ = B / √((N : ℝ) - 1) := by
        set r := √((N : ℝ) - 1) with hr
        have hsq : r * r = (N : ℝ) - 1 := Real.mul_self_sqrt hN1.le
        have hpos : 0 < r := Real.sqrt_pos.2 hN1
        rw [← hsq]
        field_simp

omit [DecidableEq K] in
/-- BFY, (8.14), pp. 70–71 [level (a)]: **the driving term of (8.14).** Under the hypotheses of
`pop_fluct_le`, the empirical average of the others is within the fluctuation bound plus the
deterministic error of `Σ_k π_k c_k = ∫ φ m`:
`E|(N − 1)⁻¹ Σ_{j ≠ i} Yⱼ − Σ_k π_k c_k|
≤ B/√(N − 1) + |(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} − Σ_k π_k c_k|`. -/
theorem pop_driving_le [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j ω, |Y j ω| ≤ B)
    (hind : Pairwise fun j l => IndepFun (Y j) (Y l) P) (α : ℕ → K) (c : K → ℝ) (wt : K → ℝ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = c (α j)) {N i : ℕ} (hN : 2 ≤ N) (hi : i < N) :
    ∫ ω, |((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, Y j ω - ∑ k, wt k * c k| ∂P ≤
      B / √((N : ℝ) - 1) + |pop_others α c N i - ∑ k, wt k * c k| := by
  set d := pop_others α c N i
  set L := ∑ k, wt k * c k
  set S : Ω → ℝ := fun ω => ((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, Y j ω
  have hSm : Measurable S :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ => hY j)
  have hbdd : ∀ ω, |S ω| ≤ ((N : ℝ) - 1)⁻¹ * (((Finset.range N).erase i).card * B) := by
    intro ω
    have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      exact inv_nonneg.2 (by linarith)
    simp only [S, abs_mul, abs_of_nonneg hN1]
    refine mul_le_mul_of_nonneg_left ?_ hN1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ (Finset.range N).erase i, |Y j ω| ≤ ∑ _j ∈ (Finset.range N).erase i, B :=
          Finset.sum_le_sum fun j _ => hB j ω
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSi : Integrable S P := Integrable.of_bound hSm.aestronglyMeasurable _
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbdd ω)
  have h1 : Integrable (fun ω => |S ω - d|) P := (hSi.sub (integrable_const d)).abs
  have hle : ∀ ω, |S ω - L| ≤ |S ω - d| + |d - L| := fun ω => abs_sub_le _ _ _
  calc ∫ ω, |S ω - L| ∂P ≤ ∫ ω, (|S ω - d| + |d - L|) ∂P :=
        integral_mono ((hSi.sub (integrable_const L)).abs) (h1.add (integrable_const _)) hle
    _ = ∫ ω, |S ω - d| ∂P + |d - L| := by
        rw [integral_add h1 (integrable_const _), integral_const]
        simp
    _ ≤ B / √((N : ℝ) - 1) + |d - L| := by
        gcongr
        exact pop_fluct_le Y hY hB0 hB hind α c hmean hN hi

/-- BFY, (8.14), pp. 70–71 [level (a)], with the rate assumption: **the driving term is
`O(1/√N)`** when the class frequencies converge at rate `C/√N`:
`E|(N − 1)⁻¹ Σ_{j ≠ i} Yⱼ − Σ_k π_k c_k| ≤ B/√(N − 1) + 2B(|K| C + 2)/√N`. -/
theorem pop_driving_rate [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j))
    {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ j ω, |Y j ω| ≤ B)
    (hind : Pairwise fun j l => IndepFun (Y j) (Y l) P) (α : ℕ → K) {c : K → ℝ}
    (hcB : ∀ k, |c k| ≤ B) {wt : K → ℝ} (hwt0 : ∀ k, 0 ≤ wt k) (hwt : ∑ k, wt k = 1)
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = c (α j)) {N i : ℕ} (hN : 2 ≤ N) (hi : i < N)
    (hrate : ∀ k, |pop_freq α N k - wt k| ≤ C / √(N : ℝ)) :
    ∫ ω, |((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, Y j ω - ∑ k, wt k * c k| ∂P ≤
      B / √((N : ℝ) - 1) + 2 * B * (Fintype.card K * C + 2) / √(N : ℝ) :=
  (pop_driving_le Y hY hB0 hB hind α c wt hmean hN hi).trans
    (add_le_add le_rfl (pop_others_rate α hwt0 hwt hB0 hC0 hcB hN hi hrate))

end BFY.Populations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The approximate Nash equilibrium for multiclass agents (BFY §8.2, pp. 68–72)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.2, (8.6)–(8.18), pp. 68–72, at level (a)
in the discrete-time setting of `BFY.NashApproximation` (departure: the diffusions (8.6), (8.9),
(8.12), (8.15)–(8.17) on `ℝⁿ` are replaced by recursions on a normed space `E`, as in Chapter 5).

**The multiclass model** (`pop_mcModel`): each class `k` has its own initial state, transition and
running cost (a `na_DTModel` per class); the terminal cost and the interaction kernel `K` (the
aggregate `(N − 1)⁻¹ Σ_{j ≠ i} K(xʲ)` through which the empirical measure of the others enters,
p. 39) are common. A player's block is `(class, own randomness)` and a policy is a class-indexed
family of class policies (each player knows his class and uses the local feedback of his class,
(8.8)). The single-agent trajectories and costs of the combined model are those of the player's
class (`pop_mc_traj`, `pop_mc_Jsingle`), and the Chapter 5 hypotheses for the classes give those
of the combined model (`pop_mcHyp`, instance `pop_exHyp_mc`).

**The ε-Nash theorem with classes drawn from `π`** (`pop_epsNash_randomClass`,
`pop_epsNash_classwise`): if each player's class is drawn with law `π`, independently across
players and of his own randomness, then (8.1) holds almost surely by the strong law of large
numbers (`BFY.Populations.pop_freq81_ae`), all players are exchangeable, and Chapter 5's
theorem applies: if every class policy `ĉ_k` is optimal for its class against a consistent
aggregate path `ā`, which is the mixture
`ā_t = Σ_k π_k E K(x̂_k(t))` of the class means, (8.5), then all using `ĉ` is a
`6BΓ/√(N − 1)`-Nash equilibrium, uniformly over the deviations, the multiclass (8.14)–(8.18). The
decomposition by class uses independence of the class and the noise (`pop_integral_class`).

For **deterministic** classes (the book's setting) the aggregate of the others has a
deterministic error `(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} − Σ_k π_k c_k`, which is `O(1/√N)` only under a rate
in (8.1) (`BFY.Populations.pop_others_rate`, `pop_ceAlpha_not_rate` in `MulticlassLLN`).
-/

namespace BFY.Populations

open MeasureTheory ProbabilityTheory
open BFY.NashApproximation

/-- BFY, (8.6)–(8.7), pp. 68–69 [level (a)]: the discrete-time multiclass model. A block is
`(k, w)` (class `k`, own randomness `w`); a policy `c` is a class-indexed family of class policies;
class `k` moves and pays as in its own model `M k`; the terminal cost `term` and the interaction
kernel `Kf` are common. -/
def pop_mcModel {K W E Pol : Type*} (M : K → na_DTModel W E Pol) (term : E → ℝ → ℝ)
    (Kf : E → ℝ) : na_DTModel (K × W) E (K → Pol) where
  x0 p := (M p.1).x0 p.2
  step c t p x a := (M p.1).step (c p.1) t p.2 x a
  cost c t p x a := (M p.1).cost (c p.1) t p.2 x a
  term := term
  K := Kf

/-- BFY, (8.9), p. 69 [level (a)]: the single-agent trajectory in the multiclass model is the
trajectory of the agent's class under his class policy. -/
theorem pop_mc_traj {K W E Pol : Type*} (M : K → na_DTModel W E Pol) (term : E → ℝ → ℝ)
    (Kf : E → ℝ) (c : K → Pol) (abar : ℕ → ℝ) (p : K × W) (t : ℕ) :
    na_traj (pop_mcModel M term Kf) c abar p t = na_traj (M p.1) (c p.1) abar p.2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (M p.1).step (c p.1) t p.2 (na_traj (pop_mcModel M term Kf) c abar p t) (abar t) = _
    rw [ih]
    rfl

/-- BFY, (8.10), p. 69 [level (a)]: the single-agent cost in the multiclass model is the cost of
the agent's class under his class policy. -/
theorem pop_mc_Jsingle {K W E Pol : Type*} (M : K → na_DTModel W E Pol) (term : E → ℝ → ℝ)
    (Kf : E → ℝ) (hterm : ∀ k, (M k).term = term) (c : K → Pol) (abar : ℕ → ℝ) (T : ℕ)
    (p : K × W) :
    na_Jsingle (pop_mcModel M term Kf) c abar T p = na_Jsingle (M p.1) (c p.1) abar T p.2 := by
  simp only [na_Jsingle, pop_mc_traj, hterm]
  rfl

variable {K W E Pol : Type*} [Finite K] [MeasurableSpace K] [DiscreteMeasurableSpace K]
  [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]

/-- BFY, §8.2, p. 69 [level (a)]: **the standing hypotheses pass to the multiclass model.** If
every class model satisfies the Chapter 5 hypotheses `na_DTHyp` with common constants for its
admissible policies, and the terminal costs and kernels are the common `term`, `Kf`, then the
multiclass model satisfies them for the class-indexed families of admissible policies. -/
theorem pop_mcHyp [Nonempty K] (M : K → na_DTModel W E Pol) (adm : K → Set Pol)
    (term : E → ℝ → ℝ) (Kf : E → ℝ) {Lx La Lf Lh LK B Mc : ℝ}
    (H : ∀ k, na_DTHyp (M k) (adm k) Lx La Lf Lh LK B Mc) (hterm : ∀ k, (M k).term = term)
    (hK : ∀ k, (M k).K = Kf) :
    na_DTHyp (pop_mcModel M term Kf) (Set.univ.pi adm) Lx La Lf Lh LK B Mc := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have H0 := H k₀
  have hmap : Measurable fun p : (K × W) × E × ℝ => (p.1.1, (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine ⟨H0.Lx_nonneg, H0.La_nonneg, H0.Lf_nonneg, H0.Lh_nonneg, H0.LK_nonneg, H0.B_nonneg,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc t p x x' a a'
    exact (H p.1).step_lip (c p.1) (hc p.1 (Set.mem_univ _)) t p.2 x x' a a'
  · intro c hc t p x x' a a'
    exact (H p.1).cost_lip (c p.1) (hc p.1 (Set.mem_univ _)) t p.2 x x' a a'
  · intro x x' a a'
    have h := H0.term_lip x x' a a'
    rw [hterm k₀] at h
    exact h
  · intro x x'
    have h := H0.K_lip x x'
    rw [hK k₀] at h
    exact h
  · intro x
    have h := H0.K_bdd x
    rw [hK k₀] at h
    exact h
  · intro c hc t p x a
    exact (H p.1).cost_bdd (c p.1) (hc p.1 (Set.mem_univ _)) t p.2 x a
  · intro x a
    have h := H0.term_bdd x a
    rw [hterm k₀] at h
    exact h
  · exact measurable_from_prod_countable_right fun k => (H k).x0_meas
  · intro c hc t
    have hF : Measurable fun q : K × (W × E × ℝ) =>
        (M q.1).step (c q.1) t q.2.1 q.2.2.1 q.2.2.2 :=
      measurable_from_prod_countable_right fun k =>
        (H k).step_meas (c k) (hc k (Set.mem_univ _)) t
    exact hF.comp hmap
  · intro c hc t
    have hF : Measurable fun q : K × (W × E × ℝ) =>
        (M q.1).cost (c q.1) t q.2.1 q.2.2.1 q.2.2.2 :=
      measurable_from_prod_countable_right fun k =>
        (H k).cost_meas (c k) (hc k (Set.mem_univ _)) t
    exact hF.comp hmap
  · have h := H0.term_meas
    rw [hterm k₀] at h
    exact h
  · have h := H0.K_meas
    rw [hK k₀] at h
    exact h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable [BorelSpace E] [SecondCountableTopology E]

/-- BFY, (8.14), (8.18), pp. 70–72 [level (a)]: **the multiclass approximate Nash equilibrium,
classes drawn from `π`** (combined form). If the players' blocks `(classʲ, ωʲ)` are independent,
the aggregate path `ā` is consistent for the class policies `ĉ` and `ĉ` is optimal for the single
agent (in the combined form, with his class random), then all players using `ĉ` is a
`6BΓ/√(N − 1)`-Nash equilibrium of the `N`-player multiclass game among the class-indexed families
of admissible policies, with `Γ` independent of `N` and of the deviation. -/
theorem pop_epsNash_randomClass [IsProbabilityMeasure P] [Nonempty K] (M : K → na_DTModel W E Pol)
    (adm : K → Set Pol) (term : E → ℝ → ℝ) (Kf : E → ℝ) {Lx La Lf Lh LK B Mc : ℝ}
    (H : ∀ k, na_DTHyp (M k) (adm k) Lx La Lf Lh LK B Mc) (hterm : ∀ k, (M k).term = term)
    (hK : ∀ k, (M k).K = Kf) {N : ℕ} (hN : 2 ≤ N) (chat : K → Pol) (hchat : ∀ k, chat k ∈ adm k)
    (abar : ℕ → ℝ) (Wf : Fin N → Ω → K × W) (hW : ∀ j, Measurable (Wf j))
    (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, Kf (na_traj (M (Wf j ω).1) (chat (Wf j ω).1) abar (Wf j ω).2 t) ∂P =
      abar t) (T : ℕ)
    (hopt : ∀ i, ∀ c ∈ Set.univ.pi adm,
      ∫ ω, na_Jsingle (M (Wf i ω).1) (chat (Wf i ω).1) abar T (Wf i ω).2 ∂P ≤
        ∫ ω, na_Jsingle (M (Wf i ω).1) (c (Wf i ω).1) abar T (Wf i ω).2 ∂P) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN (pop_mcModel M term Kf) prof T i (fun j => Wf j ω) ∂P)
      (Set.univ.pi adm) (6 * B * na_Gamma Lx La Lf Lh LK 1 T / √((N : ℝ) - 1)) (fun _ => chat) := by
  refine na_epsNash_rate (pop_mcModel M term Kf) (Set.univ.pi adm)
    (pop_mcHyp M adm term Kf H hterm hK) hN chat (fun k _ => hchat k) abar Wf hW hind
    (fun j t => ?_) T (fun i c hc => ?_)
  · simp only [pop_mc_traj]
    exact hcons j t
  · simp only [pop_mc_Jsingle M term Kf hterm]
    exact hopt i c hc

/-- **Decomposition by class**: if the class `κ` (finite, discrete) and the own randomness `ξ` are
independent, then for `f` bounded and measurable in the second variable,
`E f(κ, ξ) = Σ_k P(κ = k) E f(k, ξ)`. -/
theorem pop_integral_class [IsProbabilityMeasure P] {κ : Ω → K} {ξ : Ω → W}
    (hκ : Measurable κ) (hξ : Measurable ξ) (hind : IndepFun κ ξ P) (f : K × W → ℝ)
    (hf : ∀ k, Measurable fun w => f (k, w)) {C : ℝ} (hC : ∀ k w, |f (k, w)| ≤ C) :
    ∫ ω, f (κ ω, ξ ω) ∂P = ∑ᶠ k, P.real (κ ⁻¹' {k}) * ∫ ω, f (k, ξ ω) ∂P := by
  classical
  have := Fintype.ofFinite K
  rw [finsum_eq_sum_of_fintype]
  have hpt : (fun ω => f (κ ω, ξ ω)) =
      fun ω => ∑ k, (if κ ω = k then (1 : ℝ) else 0) * f (k, ξ ω) := by
    funext ω
    simp
  have hφ : ∀ k, Measurable fun a : K => if a = k then (1 : ℝ) else 0 := fun k =>
    Measurable.of_discrete
  have hterm : ∀ k, Integrable (fun ω => (if κ ω = k then (1 : ℝ) else 0) * f (k, ξ ω)) P := by
    intro k
    refine Integrable.of_bound (((hφ k).comp hκ).mul ((hf k).comp hξ)).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h : κ ω = k
    · simp only [h, ↓reduceIte, abs_one, one_mul]
      exact hC k _
    · simp only [h, ↓reduceIte, abs_zero, zero_mul]
      exact (abs_nonneg _).trans (hC k (ξ ω))
  rw [hpt, integral_finsetSum _ fun k _ => hterm k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hI : IndepFun (fun ω => if κ ω = k then (1 : ℝ) else 0) (fun ω => f (k, ξ ω)) P :=
    hind.comp (hφ k) (hf k)
  rw [hI.integral_fun_mul_eq_mul_integral ((hφ k).comp hκ).aestronglyMeasurable
    ((hf k).comp hξ).aestronglyMeasurable]
  congr 1
  have hs : MeasurableSet (κ ⁻¹' {k}) := hκ (measurableSet_singleton k)
  rw [← integral_indicator_one hs]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : κ ω = k <;> simp [h, Set.indicator]

/-- BFY, (8.5), (8.14), (8.18), pp. 68–72 [level (a)]: **the multiclass approximate Nash
equilibrium, class by class.** Each player's block is `(κʲ, ξʲ)`: his class `κʲ`, with law `π`
and independent of his own randomness `ξʲ`; the blocks are independent across players. If the
aggregate path is the mixture of the class means, `ā_t = Σ_k π_k E K(x̂_k(t))` (the equilibrium
condition (8.5) for the aggregate), and each class policy `ĉ_k` is optimal for class `k` against
`ā` (the class value (8.10)–(8.11)), then all using `ĉ` is a `6BΓ/√(N − 1)`-Nash equilibrium. -/
theorem pop_epsNash_classwise [Fintype K] [IsProbabilityMeasure P] [Nonempty K]
    (M : K → na_DTModel W E Pol) (adm : K → Set Pol) (term : E → ℝ → ℝ) (Kf : E → ℝ)
    {Lx La Lf Lh LK B Mc : ℝ} (H : ∀ k, na_DTHyp (M k) (adm k) Lx La Lf Lh LK B Mc)
    (hterm : ∀ k, (M k).term = term) (hK : ∀ k, (M k).K = Kf) {N : ℕ} (hN : 2 ≤ N)
    (chat : K → Pol) (hchat : ∀ k, chat k ∈ adm k) (abar : ℕ → ℝ) (wt : K → ℝ)
    (kbar : K → ℕ → ℝ)
    (κ : Fin N → Ω → K) (ξ : Fin N → Ω → W) (hκ : ∀ j, Measurable (κ j))
    (hξ : ∀ j, Measurable (ξ j)) (hind : iIndepFun (fun j ω => (κ j ω, ξ j ω)) P)
    (hκξ : ∀ j, IndepFun (κ j) (ξ j) P) (hlaw : ∀ j k, P.real (κ j ⁻¹' {k}) = wt k)
    (hmean : ∀ k j t, ∫ ω, Kf (na_traj (M k) (chat k) abar (ξ j ω) t) ∂P = kbar k t)
    (hmix : ∀ t, abar t = ∑ k, wt k * kbar k t) (T : ℕ)
    (hopt : ∀ k i, ∀ c ∈ adm k, ∫ ω, na_Jsingle (M k) (chat k) abar T (ξ i ω) ∂P ≤
      ∫ ω, na_Jsingle (M k) c abar T (ξ i ω) ∂P) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN (pop_mcModel M term Kf) prof T i
        (fun j => (κ j ω, ξ j ω)) ∂P)
      (Set.univ.pi adm) (6 * B * na_Gamma Lx La Lf Lh LK 1 T / √((N : ℝ) - 1)) (fun _ => chat) := by
  -- the single-agent cost is bounded and measurable in the own randomness
  have hJm : ∀ k (c : Pol), c ∈ adm k → Measurable fun w => na_Jsingle (M k) c abar T w := by
    intro k c hc
    have hz := fun t => na_traj_measurable (M k) (adm k) (H k) hc abar t
    exact (Finset.measurable_sum _ fun t _ => ((H k).cost_meas c hc t).comp
      (measurable_id.prodMk ((hz t).prodMk measurable_const))).add
      ((H k).term_meas.comp ((hz T).prodMk measurable_const))
  have hJb : ∀ k (c : Pol), c ∈ adm k → ∀ w, |na_Jsingle (M k) c abar T w| ≤ T * Mc + Mc := by
    intro k c hc w
    rw [na_Jsingle]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((H k).term_bdd _ _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Finset.range T, |(M k).cost c t w _ _|
        ≤ ∑ _t ∈ Finset.range T, Mc := Finset.sum_le_sum fun t _ => (H k).cost_bdd c hc _ _ _ _
      _ = T * Mc := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine pop_epsNash_randomClass M adm term Kf H hterm hK hN chat hchat abar
    (fun j ω => (κ j ω, ξ j ω)) (fun j => (hκ j).prodMk (hξ j)) hind (fun j t => ?_) T
    (fun i c hc => ?_)
  · -- consistency: the mixture of the class means
    have h := pop_integral_class (hκ j) (hξ j) (hκξ j)
      (fun p => Kf (na_traj (M p.1) (chat p.1) abar p.2 t))
      (fun k => (show Measurable Kf by rw [← hK k]; exact (H k).K_meas).comp
        (na_traj_measurable (M k) (adm k) (H k) (hchat k) abar t))
      (C := B) (fun k w => by rw [← hK k]; exact (H k).K_bdd _)
    simp only at h
    rw [h, finsum_eq_sum_of_fintype, hmix t]
    exact Finset.sum_congr rfl fun k _ => by rw [hlaw j k, hmean k j t]
  · -- optimality: class by class
    have hc' : ∀ k, c k ∈ adm k := fun k => hc k (Set.mem_univ _)
    have h1 := pop_integral_class (hκ i) (hξ i) (hκξ i)
      (fun p => na_Jsingle (M p.1) (chat p.1) abar T p.2) (fun k => hJm k _ (hchat k))
      (fun k w => hJb k _ (hchat k) w)
    have h2 := pop_integral_class (hκ i) (hξ i) (hκξ i)
      (fun p => na_Jsingle (M p.1) (c p.1) abar T p.2) (fun k => hJm k _ (hc' k))
      (fun k w => hJb k _ (hc' k) w)
    simp only at h1 h2
    rw [h1, h2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hopt k i (c k) (hc' k)) measureReal_nonneg

/-- The example classes: Chapter 5's example model `na_exModel` started at `x₀ = k`. -/
noncomputable def pop_exClass (k : Fin 2) : na_DTModel Unit ℝ Bool :=
  { na_exModel with x0 := fun _ => (k : ℝ) }

/-- The example classes satisfy the Chapter 5 hypotheses with the constants of
`na_dtHyp_example`. -/
theorem pop_exHyp (k : Fin 2) :
    na_DTHyp (pop_exClass k) Set.univ (1 / 2) (1 / 2) 0 0 1 1 1 :=
  ⟨na_dtHyp_example.Lx_nonneg, na_dtHyp_example.La_nonneg, na_dtHyp_example.Lf_nonneg,
    na_dtHyp_example.Lh_nonneg, na_dtHyp_example.LK_nonneg, na_dtHyp_example.B_nonneg,
    na_dtHyp_example.step_lip, na_dtHyp_example.cost_lip, na_dtHyp_example.term_lip,
    na_dtHyp_example.K_lip, na_dtHyp_example.K_bdd, na_dtHyp_example.cost_bdd,
    na_dtHyp_example.term_bdd, measurable_const, na_dtHyp_example.step_meas,
    na_dtHyp_example.cost_meas, na_dtHyp_example.term_meas, na_dtHyp_example.K_meas⟩

/-- BFY, §8.2 [level (a)]: **non-vacuity**: the two-class model built from `pop_exClass`
satisfies the standing hypotheses of the multiclass ε-Nash theorem. -/
theorem pop_exHyp_mc :
    na_DTHyp (pop_mcModel pop_exClass na_exModel.term na_exModel.K)
      (Set.univ.pi fun _ => Set.univ) (1 / 2) (1 / 2) 0 0 1 1 1 :=
  pop_mcHyp pop_exClass (fun _ => Set.univ) _ _ pop_exHyp (fun _ => rfl) (fun _ => rfl)

end BFY.Populations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The major player, general theory: the finite-state skeleton (BFY §8.3.1, pp. 72–82)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.3.1, pp. 72–82. The section is formal
("our treatment is formal", p. 73): the representative agent faces the major player's state
`x₀(t)` and the mean field `m(t)`, both adapted to the common noise `w₀`, and solves a stochastic
HJB equation (a backward stochastic PDE, (8.31), (8.39)); the major player controls `x₀` and,
through the agent's reaction, `m`. The backward SPDEs and the random Fokker–Planck equation are
level (c) (no theory of backward SPDEs in Mathlib). This module formalises the finite-state
skeleton without common noise (`σ₀ = 0`, `ξ₀` deterministic, so `x₀(·)` and `m(·)` are
deterministic paths, `u = χ` and `K = 0`):

* the representative agent's model with the major player's state as an argument
  (`pop_RepModel`, (8.22), (8.25)), the generator of a feedback along `(x₀(·), m(·))`
  (`pop_repGen`, an intensity matrix: `pop_repGen_isIntensity`) and the cost (8.27)
  (`pop_repCost`);
* **(8.26)–(8.29), (8.32)**: the cost against the law `p` of (8.26) equals `∫ ϖ χ(x, 0)` with `χ`
  the solution of the backward equation (8.28) (`eq_8_29`, from
  `BFY.FiniteStateMFG.fsm_cost_eq_initial`); `χ` exists (`pop_chi_exists`).

The linear quadratic case is in `MajorLQ` and `MajorAdjoint`.
-/

namespace BFY.Populations

open Set Matrix MeasureTheory
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

/-- BFY, (8.22), (8.25), pp. 73–74 [level (a)]: finite-state form of the representative agent's
data with a major player: jump rates `Q(x, x₀, m, v)(y)`, running cost `f(x, x₀, m, v)` and
terminal cost `h(x, x₀, m)`, where `x₀ ∈ X0` is the major player's state. -/
structure pop_RepModel (X X0 V : Type*) [Fintype X] where
  /-- The controlled jump rates. -/
  Q : X → X0 → (X → ℝ) → V → X → ℝ
  /-- The running cost. -/
  f : X → X0 → (X → ℝ) → V → ℝ
  /-- The terminal cost. -/
  h : X → X0 → (X → ℝ) → ℝ
  /-- Jump rates are nonnegative. -/
  rate_nonneg : ∀ x x0 m v y, x ≠ y → 0 ≤ Q x x0 m v y
  /-- Rows sum to zero. -/
  rate_sum : ∀ x x0 m v, ∑ y, Q x x0 m v y = 0

variable {X X0 V : Type*} [Fintype X]

/-- BFY, (8.26), p. 74 [level (a)]: the generator of the feedback `v(t, x)` along the paths
`x₀(·)`, `m(·)`. -/
def pop_repGen (M : pop_RepModel X X0 V) (x0 : ℝ → X0) (m : ℝ → X → ℝ) (v : ℝ → X → V) :
    ℝ → Matrix X X ℝ :=
  fun t => Matrix.of fun x y => M.Q x (x0 t) (m t) (v t x) y

/-- The generator of a feedback is an intensity matrix. -/
theorem pop_repGen_isIntensity (M : pop_RepModel X X0 V) (x0 : ℝ → X0) (m : ℝ → X → ℝ)
    (v : ℝ → X → V) (t : ℝ) : IsIntensity (pop_repGen M x0 m v t) :=
  ⟨fun x y hxy => M.rate_nonneg x (x0 t) (m t) (v t x) y hxy,
    fun x => M.rate_sum x (x0 t) (m t) (v t x)⟩

/-- BFY, (8.27), p. 74 [level (a)]: the cost of the feedback `v` with state law `p` against the
paths `x₀(·)`, `m(·)`: `∫₀ᵀ Σₓ p f(x, x₀, m, v) dt + Σₓ p(T) h(x, x₀(T), m(T))`. -/
noncomputable def pop_repCost (M : pop_RepModel X X0 V) (T : ℝ) (x0 : ℝ → X0) (m : ℝ → X → ℝ)
    (v : ℝ → X → V) (p : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, p t ⬝ᵥ fun x => M.f x (x0 t) (m t) (v t x)) +
    p T ⬝ᵥ fun x => M.h x (x0 T) (m T)

/-- BFY, (8.26)–(8.29) and (8.32), pp. 74–75 [level (a)]: finite-state form without common noise:
**the representation of the cost.** If `p` is the law (8.26) of the state under `v` from `ϖ`
along `(x₀(·), m(·))` and `χ` solves the backward equation (8.28),
`−χ̇ = A_v(t)χ + f(·, x₀, m, v)`, `χ(T) = h(·, x₀(T), m(T))`, then
`J(v, x₀, m) = Σₓ ϖ(x) χ(x, 0)` (with `σ₀ = 0`, `u = E^{F⁰ₜ}χ = χ` and (8.29) = (8.32)). -/
theorem eq_8_29 (M : pop_RepModel X X0 V) {T : ℝ} (hT : 0 ≤ T) {x0 : ℝ → X0} {m : ℝ → X → ℝ}
    {v : ℝ → X → V} {varpi : X → ℝ} {p chi : ℝ → X → ℝ} (hp0 : p 0 = varpi)
    (hp : fsm_IsSol (fsm_fpField (pop_repGen M x0 m v)) T p)
    (hchi : fsm_IsSol (fsm_bwField (pop_repGen M x0 m v)
      (fun t x => M.f x (x0 t) (m t) (v t x))) T chi)
    (hchiT : chi T = fun x => M.h x (x0 T) (m T))
    (hint : IntervalIntegrable (fun t => p t ⬝ᵥ fun x => M.f x (x0 t) (m t) (v t x)) volume 0 T) :
    pop_repCost M T x0 m v p = varpi ⬝ᵥ chi 0 := by
  rw [pop_repCost, ← hp0]
  exact fsm_cost_eq_initial hT hp hchi hchiT hint

/-- BFY, (8.28), p. 74 [level (a)]: the backward equation (8.28) for `χ` has a solution on
`[0, T]` when the generator and the running cost are continuous in time. -/
theorem pop_chi_exists (M : pop_RepModel X X0 V) {T : ℝ} (hT : 0 ≤ T) {x0 : ℝ → X0}
    {m : ℝ → X → ℝ} {v : ℝ → X → V}
    (hQ : ∀ x y, ContinuousOn (fun t => pop_repGen M x0 m v t x y) (Icc 0 T))
    (hf : ∀ x, ContinuousOn (fun t => M.f x (x0 t) (m t) (v t x)) (Icc 0 T)) :
    ∃ chi : ℝ → X → ℝ, chi T = (fun x => M.h x (x0 T) (m T)) ∧
      fsm_IsSol (fsm_bwField (pop_repGen M x0 m v) (fun t x => M.f x (x0 t) (m t) (v t x)))
        T chi := by
  exact fsm_bw_exists hT hQ hf _

end BFY.Populations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The major player, linear quadratic case: Hamiltonians, the Riccati reduction and the mean
(BFY §8.3.2, (8.60)–(8.74), (8.80), pp. 82–86)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.3.2, pp. 82–86, at level (a) as
coefficient algebra. The population law `m` enters only through its mean `z = ∫ ξ m(ξ) dξ`, so
the data are functions of `z`; derivatives in `m` are derivatives along `z + θw`, `w = ∫ ξ m̃`.

* **The data** (8.60)–(8.63) (`pop_LQData`, `pop_f0`, `pop_g0`, `pop_f`, `pop_g`), with the tracking
  errors `x₀ − H₀z − γ₀` and `x − Hx₀ − H̄z − γ` (`pop_e0`, `pop_e`); `N₀ = B₀R₀⁻¹B₀ᵀ`,
  `N = BR⁻¹Bᵀ` (`pop_N0`, `pop_N`).
* **The Hamiltonians** (8.64)–(8.69): for `R₀, R ≻ 0`, `v̂₀ = −R₀⁻¹B₀ᵀp` and `v̂ = −R⁻¹Bᵀq`
  minimise the Lagrangians, with minima `H₀`, `H` and drifts `G₀`, `G` (`eq_8_65`, `eq_8_68`).
* **The derivatives of p. 84–85** as directional derivatives: `H₀,ₓ₀`, `∂H₀/∂m`, `G_{x₀} = Γ`,
  `∂G/∂m(ξ) = Fξ`, `G_q = −BR⁻¹Bᵀ`, `H_{x₀}`, `∂H/∂m` (`eq_8_84_H0x0`, `eq_8_84_H0m`, `eq_8_85_Gx0`,
  `eq_8_85_Gm`, `eq_8_85_Gq`, `eq_8_85_Hx0`, `eq_8_85_Hm`); the functional form `∂/∂m(ξ) = ξᵀ(…)`
  against a perturbation `m̃` supported on finitely many points (`pop_dm_points`).
* **(8.45), corrected**: the linearisation of `G(x, x₀, m, Du)` in `Du` is `G_q Dũ`
  (`eq_8_85_Gq`); the printed `G·Dũ` differs (`pop_eq_8_45_printed`).
* **The ansatz (8.70) and (8.71)–(8.73)**: the drift part of the HJB residual of
  `u = ½xᵀPx + xᵀr + s` is a quadratic polynomial in `x` with the coefficients of (8.71), (8.72),
  (8.73) (`eq_8_70_residual`), and vanishes identically iff they vanish (`eq_8_70_iff`); the
  Riccati equation (8.71) has a unique symmetric `P ⪰ 0` (`eq_8_71`, from
  `BFY.RiccatiODE.ric_eq_8_71`), and (8.72)–(8.73) have solutions for continuous `x₀(·)`, `z(·)`
  (`eq_8_72_exists`, `eq_8_73_exists`).
* **(8.74)**: the mean of the closed-loop drift (`eq_8_74`).
* **(8.80)**: the optimal controls (`eq_8_80`).

With a common noise (`σ₀ ≠ 0`) `x₀`, `z`, `r`, `s` are random and (8.72)–(8.73) are backward SDEs
whose `dw₀` coefficients `K_l`, `k_l` are matched by definition; the identities here are those of
the `dt` coefficients, and existence is proved for the deterministic case `σ₀ = 0`.
-/

namespace BFY.Populations

open Set Matrix MeasureTheory

/-- BFY, (8.60)–(8.63), pp. 82–83 [level (a)]: the data of the linear quadratic major-player
model: the major player's `A₀, B₀, F₀, Q₀, H₀, γ₀, R₀` and the representative agent's
`A, Γ (Gam), B, F, Q, H (Hm), H̄ (Hb), γ, R`. -/
structure pop_LQData (ι0 δ0 ι δ : Type*) where
  /-- major player: state matrix -/
  A0 : Matrix ι0 ι0 ℝ
  /-- major player: control matrix -/
  B0 : Matrix ι0 δ0 ℝ
  /-- major player: mean field coefficient -/
  F0 : Matrix ι0 ι ℝ
  /-- major player: state cost -/
  Q0 : Matrix ι0 ι0 ℝ
  /-- major player: tracking of the mean -/
  H0 : Matrix ι0 ι ℝ
  /-- major player: tracking offset -/
  γ0 : ι0 → ℝ
  /-- major player: control cost -/
  R0 : Matrix δ0 δ0 ℝ
  /-- representative agent: state matrix -/
  A : Matrix ι ι ℝ
  /-- representative agent: coefficient of the major player's state `Γ` -/
  Gam : Matrix ι ι0 ℝ
  /-- representative agent: control matrix -/
  B : Matrix ι δ ℝ
  /-- representative agent: mean field coefficient -/
  F : Matrix ι ι ℝ
  /-- representative agent: state cost -/
  Q : Matrix ι ι ℝ
  /-- representative agent: tracking of the major player `H` -/
  Hm : Matrix ι ι0 ℝ
  /-- representative agent: tracking of the mean `H̄` -/
  Hb : Matrix ι ι ℝ
  /-- representative agent: tracking offset -/
  γ : ι → ℝ
  /-- representative agent: control cost -/
  R : Matrix δ δ ℝ

variable {ι0 δ0 ι δ : Type*} [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ]

variable [DecidableEq δ0] [DecidableEq δ]

/-- `N₀ = B₀R₀⁻¹B₀ᵀ`. -/
noncomputable def pop_N0 (D : pop_LQData ι0 δ0 ι δ) : Matrix ι0 ι0 ℝ := D.B0 * D.R0⁻¹ * D.B0ᵀ

/-- `N = BR⁻¹Bᵀ`. -/
noncomputable def pop_N (D : pop_LQData ι0 δ0 ι δ) : Matrix ι ι ℝ := D.B * D.R⁻¹ * D.Bᵀ

/-- The major player's tracking error `x₀ − H₀z − γ₀`. -/
def pop_e0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) : ι0 → ℝ :=
  x0 - D.H0 *ᵥ z - D.γ0

/-- The representative agent's tracking error `x − Hx₀ − H̄z − γ`. -/
def pop_e (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ) : ι → ℝ :=
  x - D.Hm *ᵥ x0 - D.Hb *ᵥ z - D.γ

/-- BFY, (8.61), p. 82 [level (a)]: the major player's running cost
`f₀ = ½[(x₀ − H₀z − γ₀)ᵀQ₀(x₀ − H₀z − γ₀) + v₀ᵀR₀v₀]`, `z = ∫ ξ m(ξ) dξ`. -/
noncomputable def pop_f0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) (v0 : δ0 → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (pop_e0 D x0 z ⬝ᵥ (D.Q0 *ᵥ pop_e0 D x0 z) + v0 ⬝ᵥ (D.R0 *ᵥ v0))

/-- BFY, (8.60), p. 82 [level (a)]: the major player's drift `g₀ = A₀x₀ + B₀v₀ + F₀z`. -/
def pop_g0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) (v0 : δ0 → ℝ) : ι0 → ℝ :=
  D.A0 *ᵥ x0 + D.B0 *ᵥ v0 + D.F0 *ᵥ z

/-- BFY, (8.63), p. 83 [level (a)]: the representative agent's running cost
`f = ½[(x − Hx₀ − H̄z − γ)ᵀQ(x − Hx₀ − H̄z − γ) + vᵀRv]`. -/
noncomputable def pop_f (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (v : δ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (pop_e D x x0 z ⬝ᵥ (D.Q *ᵥ pop_e D x x0 z) + v ⬝ᵥ (D.R *ᵥ v))

/-- BFY, (8.62), p. 82 [level (a)]: the representative agent's drift `g = Ax + Γx₀ + Bv + Fz`. -/
def pop_g (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ) (v : δ → ℝ) :
    ι → ℝ :=
  D.A *ᵥ x + D.Gam *ᵥ x0 + D.B *ᵥ v + D.F *ᵥ z

/-- BFY, (8.65), p. 83 [level (a)]: the major player's Hamiltonian
`H₀ = ½(x₀ − H₀z − γ₀)ᵀQ₀(x₀ − H₀z − γ₀) + p·(A₀x₀ + F₀z) − ½pᵀB₀R₀⁻¹B₀ᵀp`. -/
noncomputable def pop_H0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) (p : ι0 → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (pop_e0 D x0 z ⬝ᵥ (D.Q0 *ᵥ pop_e0 D x0 z)) + p ⬝ᵥ (D.A0 *ᵥ x0 + D.F0 *ᵥ z)
    - (1 / 2 : ℝ) * (p ⬝ᵥ (pop_N0 D *ᵥ p))

/-- BFY, (8.66), p. 83 [level (a)]: `G₀ = A₀x₀ + F₀z − B₀R₀⁻¹B₀ᵀp`. -/
noncomputable def pop_G0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) (p : ι0 → ℝ) :
    ι0 → ℝ :=
  D.A0 *ᵥ x0 + D.F0 *ᵥ z - pop_N0 D *ᵥ p

/-- BFY, (8.68), p. 83 [level (a)]: the representative agent's Hamiltonian
`H = ½(x − Hx₀ − H̄z − γ)ᵀQ(x − Hx₀ − H̄z − γ) + q·(Ax + Γx₀ + Fz) − ½qᵀBR⁻¹Bᵀq`. -/
noncomputable def pop_H (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q : ι → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (pop_e D x x0 z ⬝ᵥ (D.Q *ᵥ pop_e D x x0 z))
    + q ⬝ᵥ (D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z) - (1 / 2 : ℝ) * (q ⬝ᵥ (pop_N D *ᵥ q))

/-- BFY, (8.69), p. 83 [level (a)]: `G = Ax + Γx₀ + Fz − BR⁻¹Bᵀq`. -/
noncomputable def pop_G (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q : ι → ℝ) :
    ι → ℝ :=
  D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z - pop_N D *ᵥ q

omit [Fintype ι0] [Fintype ι] in
/-- Completing the square in a control: for `R ≻ 0`, `½vᵀRv + q·Bv` is
`½(v − v̂)ᵀR(v − v̂) − ½qᵀBR⁻¹Bᵀq` with `v̂ = −R⁻¹Bᵀq`. -/
theorem pop_square {κ ε : Type*} [Fintype κ] [Fintype ε] [DecidableEq ε] (B : Matrix κ ε ℝ)
    {R : Matrix ε ε ℝ} (hR : R.PosDef) (q : κ → ℝ) (v : ε → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) + q ⬝ᵥ (B *ᵥ v) =
      (1 / 2 : ℝ) * ((v + R⁻¹ *ᵥ (Bᵀ *ᵥ q)) ⬝ᵥ (R *ᵥ (v + R⁻¹ *ᵥ (Bᵀ *ᵥ q))))
        - (1 / 2 : ℝ) * (q ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ q)) := by
  have hRs := BFY.RiccatiODE.ric_transpose_of_isHermitian hR.isHermitian
  have hRu := BFY.RiccatiODE.ric_isUnit_det hR
  have hN : q ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ q) = (Bᵀ *ᵥ q) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, BFY.RiccatiODE.ric_dot_mulVec_rect]
  rw [hN]
  exact BFY.LinearQuadratic.lq_square B hRs hRu q v

omit [Fintype ι0] [Fintype ι] in
/-- The minimum of `½(v − v̂)ᵀR(v − v̂)` is at `v = v̂`. -/
theorem pop_square_nonneg {ε : Type*} [Fintype ε] {R : Matrix ε ε ℝ}
    (hR : R.PosDef) (w : ε → ℝ) : 0 ≤ (1 / 2 : ℝ) * (w ⬝ᵥ (R *ᵥ w)) := by
  have := hR.posSemidef.dotProduct_mulVec_nonneg w
  simp only [star_trivial] at this
  positivity

omit [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.64)–(8.66), p. 83 [level (a)]: **the major player's Hamiltonian.** For `R₀ ≻ 0`,
`v̂₀ = −R₀⁻¹B₀ᵀp` minimises `f₀(x₀, m, v₀) + p·g₀(x₀, m, v₀)`, the minimum is `H₀(x₀, m, p)` and
`g₀(x₀, m, v̂₀) = G₀(x₀, m, p)`. -/
theorem eq_8_65 (D : pop_LQData ι0 δ0 ι δ) (hR0 : D.R0.PosDef) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) :
    (∀ v0, pop_f0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))) + p ⬝ᵥ pop_g0 D x0 z (-(D.R0⁻¹ *ᵥ
        (D.B0ᵀ *ᵥ p))) ≤ pop_f0 D x0 z v0 + p ⬝ᵥ pop_g0 D x0 z v0) ∧
      pop_f0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))) + p ⬝ᵥ pop_g0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p)))
        = pop_H0 D x0 z p ∧
      pop_g0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))) = pop_G0 D x0 z p := by
  have key : ∀ v0, pop_f0 D x0 z v0 + p ⬝ᵥ pop_g0 D x0 z v0 =
      (1 / 2 : ℝ) * ((v0 + D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p)) ⬝ᵥ (D.R0 *ᵥ (v0 + D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))))
        + pop_H0 D x0 z p := fun v0 => by
    have hs := pop_square D.B0 hR0 p v0
    simp only [pop_f0, pop_g0, pop_H0, pop_N0, dotProduct_add]
    linarith
  have hzero : -(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p)) + D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p) = 0 := neg_add_cancel _
  refine ⟨fun v0 => ?_, ?_, ?_⟩
  · rw [key, key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
    linarith [pop_square_nonneg hR0 (v0 + D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))]
  · rw [key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
  · simp only [pop_g0, pop_G0, pop_N0, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
    abel

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.67)–(8.69), p. 83 [level (a)]: **the representative agent's Hamiltonian.** For
`R ≻ 0`, `v̂ = −R⁻¹Bᵀq` minimises `f(x, x₀, m, v) + q·g(x, x₀, m, v)`, the minimum is
`H(x, x₀, m, q)` and `g(x, x₀, m, v̂) = G(x, x₀, m, q)`. -/
theorem eq_8_68 (D : pop_LQData ι0 δ0 ι δ) (hR : D.R.PosDef) (x : ι → ℝ) (x0 : ι0 → ℝ)
    (z q : ι → ℝ) :
    (∀ v, pop_f D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))) + q ⬝ᵥ pop_g D x x0 z (-(D.R⁻¹ *ᵥ
        (D.Bᵀ *ᵥ q))) ≤ pop_f D x x0 z v + q ⬝ᵥ pop_g D x x0 z v) ∧
      pop_f D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))) + q ⬝ᵥ pop_g D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q)))
        = pop_H D x x0 z q ∧
      pop_g D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))) = pop_G D x x0 z q := by
  have key : ∀ v, pop_f D x x0 z v + q ⬝ᵥ pop_g D x x0 z v =
      (1 / 2 : ℝ) * ((v + D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q)) ⬝ᵥ (D.R *ᵥ (v + D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))))
        + pop_H D x x0 z q := fun v => by
    have hs := pop_square D.B hR q v
    simp only [pop_f, pop_g, pop_H, pop_N, dotProduct_add]
    linarith
  have hzero : -(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q)) + D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q) = 0 := neg_add_cancel _
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [key, key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
    linarith [pop_square_nonneg hR (v + D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))]
  · rw [key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
  · simp only [pop_g, pop_G, pop_N, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
    abel

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- The derivative at `0` of `θ ↦ ½(u + θe)ᵀS(u + θe) + L(θ)` is `(Su)·e + L'(0)` (`S`
symmetric). -/
theorem pop_quad_line {κ : Type*} [Fintype κ] {S : Matrix κ κ ℝ} (hS : Sᵀ = S) (u e : κ → ℝ)
    {L : ℝ → ℝ} {L' : ℝ} (hL : HasDerivAt L L' 0) :
    HasDerivAt (fun θ : ℝ => (1 / 2 : ℝ) * ((u + θ • e) ⬝ᵥ (S *ᵥ (u + θ • e))) + L θ)
      ((S *ᵥ u) ⬝ᵥ e + L') 0 := by
  have h := ((BFY.LinearQuadratic.lq_quad_deriv hS u e).const_mul (1 / 2 : ℝ)).add hL
  refine h.congr_deriv ?_
  ring

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- The derivative at `0` of the affine function `θ ↦ a + θb`. -/
theorem pop_affine_line (a b : ℝ) : HasDerivAt (fun θ : ℝ => a + θ * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

omit [Fintype δ] [DecidableEq δ] in
/-- BFY, p. 84 [level (a)]: **`H₀,ₓ₀ = Q₀(x₀ − H₀∫ξm − γ₀) + A₀ᵀp`** (for `Q₀` symmetric), as the
derivative along every direction `y`. -/
theorem eq_8_84_H0x0 (D : pop_LQData ι0 δ0 ι δ) (hQ0 : D.Q0ᵀ = D.Q0) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p y : ι0 → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_H0 D (x0 + θ • y) z p)
      ((D.Q0 *ᵥ pop_e0 D x0 z + D.A0ᵀ *ᵥ p) ⬝ᵥ y) 0 := by
  have hf : (fun θ : ℝ => pop_H0 D (x0 + θ • y) z p) = fun θ =>
      (1 / 2 : ℝ) * ((pop_e0 D x0 z + θ • y) ⬝ᵥ (D.Q0 *ᵥ (pop_e0 D x0 z + θ • y)))
        + ((p ⬝ᵥ (D.A0 *ᵥ x0 + D.F0 *ᵥ z) - (1 / 2 : ℝ) * (p ⬝ᵥ (pop_N0 D *ᵥ p)))
          + θ * (p ⬝ᵥ (D.A0 *ᵥ y))) := by
    funext θ
    have he : pop_e0 D (x0 + θ • y) z = pop_e0 D x0 z + θ • y := by
      simp only [pop_e0]
      abel
    simp only [pop_H0, he, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hf]
  refine (pop_quad_line hQ0 _ _ (pop_affine_line _ _)).congr_deriv ?_
  rw [add_dotProduct, BFY.RiccatiODE.ric_dot_mulVec_rect D.A0 p y]

omit [Fintype δ] [DecidableEq δ] in
/-- BFY, p. 84 [level (a)]: **`∂H₀/∂m(ξ) = ξᵀ[−H₀ᵀQ₀(x₀ − H₀∫ηm − γ₀) + F₀ᵀp]`**: moving the
mean of `m` along `w` (as `m + θm̃` with `∫ξm̃ = w` does), `H₀` has derivative
`(−H₀ᵀQ₀(x₀ − H₀z − γ₀) + F₀ᵀp)·w` (for `Q₀` symmetric). -/
theorem eq_8_84_H0m (D : pop_LQData ι0 δ0 ι δ) (hQ0 : D.Q0ᵀ = D.Q0) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) (w : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_H0 D x0 (z + θ • w) p)
      ((-(D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D x0 z)) + D.F0ᵀ *ᵥ p) ⬝ᵥ w) 0 := by
  have hf : (fun θ : ℝ => pop_H0 D x0 (z + θ • w) p) = fun θ =>
      (1 / 2 : ℝ) * ((pop_e0 D x0 z + θ • (-(D.H0 *ᵥ w))) ⬝ᵥ
          (D.Q0 *ᵥ (pop_e0 D x0 z + θ • (-(D.H0 *ᵥ w)))))
        + ((p ⬝ᵥ (D.A0 *ᵥ x0 + D.F0 *ᵥ z) - (1 / 2 : ℝ) * (p ⬝ᵥ (pop_N0 D *ᵥ p)))
          + θ * (p ⬝ᵥ (D.F0 *ᵥ w))) := by
    funext θ
    have he : pop_e0 D x0 (z + θ • w) = pop_e0 D x0 z + θ • (-(D.H0 *ᵥ w)) := by
      simp only [pop_e0, mulVec_add, mulVec_smul, smul_neg]
      abel
    simp only [pop_H0, he, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hf]
  refine (pop_quad_line hQ0 _ _ (pop_affine_line _ _)).congr_deriv ?_
  rw [add_dotProduct, neg_dotProduct, dotProduct_neg, BFY.RiccatiODE.ric_dot_mulVec_rect D.H0,
    BFY.RiccatiODE.ric_dot_mulVec_rect D.F0]

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)]: **`G_{x₀} = Γ`**. -/
theorem eq_8_85_Gx0 (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q : ι → ℝ)
    (y : ι0 → ℝ) : HasDerivAt (fun θ : ℝ => pop_G D x (x0 + θ • y) z q) (D.Gam *ᵥ y) 0 := by
  have hf : (fun θ : ℝ => pop_G D x (x0 + θ • y) z q) =
      fun θ => pop_G D x x0 z q + θ • (D.Gam *ᵥ y) := by
    funext θ
    simp only [pop_G, mulVec_add, mulVec_smul]
    abel
  rw [hf]
  exact BFY.LinearQuadratic.lq_hasDerivAt_line _ _ 0

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)]: **`∂G/∂m(ξ) = Fξ`**: moving the mean along `w`, `G` moves at
rate `Fw`. -/
theorem eq_8_85_Gm (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q w : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_G D x x0 (z + θ • w) q) (D.F *ᵥ w) 0 := by
  have hf : (fun θ : ℝ => pop_G D x x0 (z + θ • w) q) =
      fun θ => pop_G D x x0 z q + θ • (D.F *ᵥ w) := by
    funext θ
    simp only [pop_G, mulVec_add, mulVec_smul]
    abel
  rw [hf]
  exact BFY.LinearQuadratic.lq_hasDerivAt_line _ _ 0

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)], and (8.45), (8.49), (8.53): **`G_q = −BR⁻¹Bᵀ`**: the linearisation of
`G(x, x₀, m, Du)` in `Du` along `Dũ` is `G_q Dũ = −BR⁻¹BᵀDũ`. -/
theorem eq_8_85_Gq (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q y : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_G D x x0 z (q + θ • y)) (-(pop_N D *ᵥ y)) 0 := by
  have hf : (fun θ : ℝ => pop_G D x x0 z (q + θ • y)) =
      fun θ => pop_G D x x0 z q + θ • (-(pop_N D *ᵥ y)) := by
    funext θ
    simp only [pop_G, mulVec_add, mulVec_smul, smul_neg]
    abel
  rw [hf]
  exact BFY.LinearQuadratic.lq_hasDerivAt_line _ _ 0

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)]: **`H_{x₀} = −HᵀQ(x − Hx₀ − H̄∫ξm − γ) + Γᵀq`** (for `Q` symmetric). -/
theorem eq_8_85_Hx0 (D : pop_LQData ι0 δ0 ι δ) (hQ : D.Qᵀ = D.Q) (x : ι → ℝ) (x0 : ι0 → ℝ)
    (z q : ι → ℝ) (y : ι0 → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_H D x (x0 + θ • y) z q)
      ((-(D.Hmᵀ *ᵥ (D.Q *ᵥ pop_e D x x0 z)) + D.Gamᵀ *ᵥ q) ⬝ᵥ y) 0 := by
  have hf : (fun θ : ℝ => pop_H D x (x0 + θ • y) z q) = fun θ =>
      (1 / 2 : ℝ) * ((pop_e D x x0 z + θ • (-(D.Hm *ᵥ y))) ⬝ᵥ
          (D.Q *ᵥ (pop_e D x x0 z + θ • (-(D.Hm *ᵥ y)))))
        + ((q ⬝ᵥ (D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z) - (1 / 2 : ℝ) * (q ⬝ᵥ (pop_N D *ᵥ q)))
          + θ * (q ⬝ᵥ (D.Gam *ᵥ y))) := by
    funext θ
    have he : pop_e D x (x0 + θ • y) z = pop_e D x x0 z + θ • (-(D.Hm *ᵥ y)) := by
      simp only [pop_e, mulVec_add, mulVec_smul, smul_neg]
      abel
    simp only [pop_H, he, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hf]
  refine (pop_quad_line hQ _ _ (pop_affine_line _ _)).congr_deriv ?_
  rw [add_dotProduct, neg_dotProduct, dotProduct_neg, BFY.RiccatiODE.ric_dot_mulVec_rect D.Hm,
    BFY.RiccatiODE.ric_dot_mulVec_rect D.Gam]

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)]: **`∂H/∂m(ξ) = ξᵀ[−H̄ᵀQ(x − Hx₀ − H̄∫um − γ) + Fᵀq]`**: moving the mean
along `w`, `H` has derivative `(−H̄ᵀQ(x − Hx₀ − H̄z − γ) + Fᵀq)·w` (for `Q` symmetric). -/
theorem eq_8_85_Hm (D : pop_LQData ι0 δ0 ι δ) (hQ : D.Qᵀ = D.Q) (x : ι → ℝ) (x0 : ι0 → ℝ)
    (z q w : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_H D x x0 (z + θ • w) q)
      ((-(D.Hbᵀ *ᵥ (D.Q *ᵥ pop_e D x x0 z)) + D.Fᵀ *ᵥ q) ⬝ᵥ w) 0 := by
  have hf : (fun θ : ℝ => pop_H D x x0 (z + θ • w) q) = fun θ =>
      (1 / 2 : ℝ) * ((pop_e D x x0 z + θ • (-(D.Hb *ᵥ w))) ⬝ᵥ
          (D.Q *ᵥ (pop_e D x x0 z + θ • (-(D.Hb *ᵥ w)))))
        + ((q ⬝ᵥ (D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z) - (1 / 2 : ℝ) * (q ⬝ᵥ (pop_N D *ᵥ q)))
          + θ * (q ⬝ᵥ (D.F *ᵥ w))) := by
    funext θ
    have he : pop_e D x x0 (z + θ • w) = pop_e D x x0 z + θ • (-(D.Hb *ᵥ w)) := by
      simp only [pop_e, mulVec_add, mulVec_smul, smul_neg]
      abel
    simp only [pop_H, he, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hf]
  refine (pop_quad_line hQ _ _ (pop_affine_line _ _)).congr_deriv ?_
  rw [add_dotProduct, neg_dotProduct, dotProduct_neg, BFY.RiccatiODE.ric_dot_mulVec_rect D.Hb,
    BFY.RiccatiODE.ric_dot_mulVec_rect D.F]

omit [Fintype ι0] [Fintype δ0] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- BFY, pp. 84–85 [level (a)]: **the functional form `∂Φ/∂m(ξ) = ξᵀg`.** If `Φ` depends on `m`
through its mean and has derivative `g·w` along every `w`, then for a perturbation `m̃` with
masses `m̃ₛ` at finitely many points `ξₛ` (mean `w = Σₛ m̃ₛξₛ`) the derivative is
`Σₛ m̃ₛ ξₛᵀg = ∫ ξᵀg m̃(dξ)`. -/
theorem pop_dm_points {S : Type*} [Fintype S] {Φ : (ι → ℝ) → ℝ} {z g : ι → ℝ}
    (hΦ : ∀ w, HasDerivAt (fun θ : ℝ => Φ (z + θ • w)) (g ⬝ᵥ w) 0) (mt : S → ℝ)
    (ξ : S → ι → ℝ) :
    HasDerivAt (fun θ : ℝ => Φ (z + θ • ∑ s, mt s • ξ s)) (∑ s, mt s * (ξ s ⬝ᵥ g)) 0 := by
  refine (hΦ _).congr_deriv ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]

/-- BFY, (8.45), p. 78 [level (a)]: **the printed last term of (8.45) is wrong.** The
linearisation of `G(x, x₀, m, Du)` in `Du` along `Dũ` is `G_q Dũ` (`eq_8_85_Gq`), not the printed
`G·Dũ` (a scalar where a vector is needed; for `n = 1` the two differ): in the scalar model with
`A = R = 1` and all other data `0`, at `x = 1` and `Dũ = 1`, `G_q Dũ = 0` and `G·Dũ = 1`. -/
theorem pop_eq_8_45_printed :
    ∃ (D : pop_LQData Unit Unit Unit Unit) (x z q y : Unit → ℝ) (x0 : Unit → ℝ),
      HasDerivAt (fun θ : ℝ => pop_G D x x0 z (q + θ • y)) (-(pop_N D *ᵥ y)) 0 ∧
        -(pop_N D *ᵥ y) ≠ fun _ => pop_G D x x0 z q ⬝ᵥ y := by
  let D : pop_LQData Unit Unit Unit Unit :=
    { A0 := 0, B0 := 0, F0 := 0, Q0 := 0, H0 := 0, γ0 := 0, R0 := 1, A := 1, Gam := 0, B := 0,
      F := 0, Q := 0, Hm := 0, Hb := 0, γ := 0, R := 1 }
  refine ⟨D, fun _ => 1, 0, 0, fun _ => 1, 0, eq_8_85_Gq D _ _ _ _ _, fun h => ?_⟩
  have := congrFun h ()
  simp [D, pop_N, pop_G, dotProduct] at this

/-- BFY, (8.70)–(8.73), pp. 83–84 [level (a)]: the drift part of the residual of the stochastic HJB
equation (8.39) at `x` for a function with time drift `u_t`, gradient `Du = Px + r` and Hessian
`P`: `−u_t − tr aD²u − H(x, x₀, m, Du)`. -/
noncomputable def pop_hjbRes (D : pop_LQData ι0 δ0 ι δ) (a P : Matrix ι ι ℝ) (r : ι → ℝ)
    (x0 : ι0 → ℝ) (z x : ι → ℝ) (ut : ℝ) : ℝ :=
  -ut - trace (a * P) - pop_H D x x0 z (P *ᵥ x + r)

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.70)–(8.73), pp. 83–84 [level (a)]: **the HJB residual of the ansatz
`u = ½xᵀPx + xᵀr + s` is a quadratic polynomial in `x`.** For `P`, `N = BR⁻¹Bᵀ`, `Q` symmetric and
drifts `Ṗ`, `ṙ`, `ṡ` (the `dt` coefficients of `dP`, `dr`, `ds`), the residual is
`−½xᵀE₁x − xᵀE₂ − E₃` with `E₁ = Ṗ + PA + AᵀP − PNP + Q` (8.71),
`E₂ = ṙ + (Aᵀ − PN)r + (PF − QH̄)z + (PΓ − QH)x₀ − Qγ` (8.72) and
`E₃ = ṡ + tr aP + r·(Fz + Γx₀) − ½rᵀNr + ½(Hx₀ + H̄z + γ)ᵀQ(Hx₀ + H̄z + γ)` (8.73). -/
theorem eq_8_70_residual (D : pop_LQData ι0 δ0 ι δ) {a P : Matrix ι ι ℝ} (hP : Pᵀ = P)
    (hN : (pop_N D)ᵀ = pop_N D) (hQ : D.Qᵀ = D.Q) (Pd : Matrix ι ι ℝ) (r rd : ι → ℝ)
    (x0 : ι0 → ℝ) (z : ι → ℝ) (sd : ℝ) (x : ι → ℝ) :
    pop_hjbRes D a P r x0 z x ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ rd + sd) =
      -((1 / 2 : ℝ) * (x ⬝ᵥ ((Pd + P * D.A + D.Aᵀ * P - P * pop_N D * P + D.Q) *ᵥ x)))
        - x ⬝ᵥ (rd + (D.Aᵀ - P * pop_N D) *ᵥ r + (P * D.F - D.Q * D.Hb) *ᵥ z
          + (P * D.Gam - D.Q * D.Hm) *ᵥ x0 - D.Q *ᵥ D.γ)
        - (sd + trace (a * P) + r ⬝ᵥ (D.F *ᵥ z + D.Gam *ᵥ x0)
          - (1 / 2 : ℝ) * (r ⬝ᵥ (pop_N D *ᵥ r))
          + (1 / 2 : ℝ) * ((D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ) ⬝ᵥ
            (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ)))) := by
  set N := pop_N D
  set c := D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ with hc
  set d := D.Gam *ᵥ x0 + D.F *ᵥ z with hd
  have he : pop_e D x x0 z = x - c := by
    simp only [pop_e, hc]
    abel
  have F1 : (P *ᵥ x + r) ⬝ᵥ (N *ᵥ (P *ᵥ x + r)) = x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x)))
      + 2 * (x ⬝ᵥ (P *ᵥ (N *ᵥ r))) + r ⬝ᵥ (N *ᵥ r) := by
    have a1 : (P *ᵥ x) ⬝ᵥ (N *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x))) :=
      BFY.LinearQuadratic.lq_dot_symm hP _ _
    have a2 : (P *ᵥ x) ⬝ᵥ (N *ᵥ r) = x ⬝ᵥ (P *ᵥ (N *ᵥ r)) := BFY.LinearQuadratic.lq_dot_symm hP _ _
    have a3 : r ⬝ᵥ (N *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (N *ᵥ r)) := by
      rw [BFY.RiccatiODE.ric_dot_mulVec_symm hN, BFY.RiccatiODE.ric_dot_mulVec_symm hP,
        dotProduct_comm]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, a1, a2, a3]
    ring
  have F2 : (P *ᵥ x + r) ⬝ᵥ (D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z) = x ⬝ᵥ (P *ᵥ (D.A *ᵥ x))
      + x ⬝ᵥ (P *ᵥ d) + x ⬝ᵥ (D.Aᵀ *ᵥ r) + r ⬝ᵥ d := by
    have hrw : D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z = D.A *ᵥ x + d := by rw [hd]; abel
    rw [hrw]
    simp only [dotProduct_add, add_dotProduct]
    rw [BFY.LinearQuadratic.lq_dot_symm hP, BFY.LinearQuadratic.lq_dot_symm hP,
      BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm r (D.A *ᵥ x)]
    ring
  have F3 : (x - c) ⬝ᵥ (D.Q *ᵥ (x - c)) = x ⬝ᵥ (D.Q *ᵥ x)
      - 2 * (x ⬝ᵥ (D.Q *ᵥ c)) + c ⬝ᵥ (D.Q *ᵥ c) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [dotProduct_comm c (D.Q *ᵥ x), BFY.LinearQuadratic.lq_dot_symm hQ]
    ring
  have F4 : x ⬝ᵥ ((Pd + P * D.A + D.Aᵀ * P - P * N * P + D.Q) *ᵥ x) = x ⬝ᵥ (Pd *ᵥ x)
      + 2 * (x ⬝ᵥ (P *ᵥ (D.A *ᵥ x))) - x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x))) + x ⬝ᵥ (D.Q *ᵥ x) := by
    simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_sub]
    rw [BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm (D.A *ᵥ x),
      BFY.LinearQuadratic.lq_dot_symm hP]
    ring
  have F5 : x ⬝ᵥ (rd + (D.Aᵀ - P * N) *ᵥ r + (P * D.F - D.Q * D.Hb) *ᵥ z
      + (P * D.Gam - D.Q * D.Hm) *ᵥ x0 - D.Q *ᵥ D.γ) = x ⬝ᵥ rd + x ⬝ᵥ (D.Aᵀ *ᵥ r)
      - x ⬝ᵥ (P *ᵥ (N *ᵥ r)) + x ⬝ᵥ (P *ᵥ d) - x ⬝ᵥ (D.Q *ᵥ c) := by
    simp only [hc, hd, sub_mulVec, ← mulVec_mulVec, mulVec_add, dotProduct_add, dotProduct_sub]
    ring
  have F6 : r ⬝ᵥ (D.F *ᵥ z + D.Gam *ᵥ x0) = r ⬝ᵥ d := by rw [hd, add_comm]
  simp only [pop_hjbRes, pop_H, he]
  rw [F1, F2, F3, F4, F5, F6]
  ring

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.70)–(8.73), pp. 83–84 [level (a)]: **the ansatz solves the drift part of (8.39) for
all `x` iff (8.71), (8.72) and (8.73) hold** (for `P`, `Ṗ`, `N`, `Q` symmetric). -/
theorem eq_8_70_iff (D : pop_LQData ι0 δ0 ι δ) {a P Pd : Matrix ι ι ℝ} (hP : Pᵀ = P)
    (hPd : Pdᵀ = Pd) (hN : (pop_N D)ᵀ = pop_N D) (hQ : D.Qᵀ = D.Q) (r rd : ι → ℝ)
    (x0 : ι0 → ℝ) (z : ι → ℝ) (sd : ℝ) :
    (∀ x, pop_hjbRes D a P r x0 z x ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ rd + sd) = 0) ↔
      (Pd + P * D.A + D.Aᵀ * P - P * pop_N D * P + D.Q = 0 ∧
        rd + (D.Aᵀ - P * pop_N D) *ᵥ r + (P * D.F - D.Q * D.Hb) *ᵥ z
          + (P * D.Gam - D.Q * D.Hm) *ᵥ x0 - D.Q *ᵥ D.γ = 0 ∧
        sd + trace (a * P) + r ⬝ᵥ (D.F *ᵥ z + D.Gam *ᵥ x0)
          - (1 / 2 : ℝ) * (r ⬝ᵥ (pop_N D *ᵥ r))
          + (1 / 2 : ℝ) * ((D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ) ⬝ᵥ
            (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ))) = 0) := by
  have hE : (Pd + P * D.A + D.Aᵀ * P - P * pop_N D * P + D.Q)ᵀ =
      Pd + P * D.A + D.Aᵀ * P - P * pop_N D * P + D.Q := by
    simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose, hP, hPd, hN,
      hQ, Matrix.mul_assoc]
    abel
  constructor
  · intro h
    refine BFY.LinearQuadratic.lq_poly_zero hE fun x => ?_
    have := h x
    rw [eq_8_70_residual D hP hN hQ] at this
    linarith
  · rintro ⟨h1, h2, h3⟩ x
    rw [eq_8_70_residual D hP hN hQ, h1, h2, h3]
    simp

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [DecidableEq δ0] in
/-- `N = BR⁻¹Bᵀ` is symmetric when `R` is. -/
theorem pop_N_symm (D : pop_LQData ι0 δ0 ι δ) (hR : D.Rᵀ = D.R) : (pop_N D)ᵀ = pop_N D := by
  simp only [pop_N, transpose_mul, transpose_transpose, transpose_nonsing_inv, hR,
    Matrix.mul_assoc]

omit [Fintype ι0] [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.71), p. 84 [level (a)]: **the Riccati equation** `Ṗ + PA + AᵀP − PBR⁻¹BᵀP + Q = 0`,
`P(T) = 0`, has, for `Q ⪰ 0` and `R ≻ 0`, a unique solution on `[0, T]`, symmetric and positive
semidefinite (from `BFY.RiccatiODE.ric_eq_8_71`); along it the quadratic coefficient `E₁` of the
HJB residual vanishes. -/
theorem eq_8_71 (D : pop_LQData ι0 δ0 ι δ) (hQ : D.Q.PosSemidef) (hR : D.R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = 0 ∧
      BFY.RiccatiODE.ric_IsSol D.A D.A (pop_N D) D.Q 0 T P ∧
      (∀ t ∈ Icc 0 T, (P t)ᵀ = P t ∧ (P t).PosSemidef) ∧
      (∀ t, BFY.RiccatiODE.ric_field D.A D.A (pop_N D) D.Q (P t) + P t * D.A + D.Aᵀ * P t
        - P t * pop_N D * P t + D.Q = 0) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' T = 0 → BFY.RiccatiODE.ric_IsSol D.A D.A (pop_N D) D.Q 0 T P' →
        ∀ t ∈ Icc 0 T, P' t = P t := by
  obtain ⟨P, hPT, hP, hb, hu⟩ := BFY.RiccatiODE.ric_eq_8_71 (A := D.A) (B := D.B) hQ hR hT
  refine ⟨P, hPT, hP, hb, fun t => ?_, hu⟩
  simp only [BFY.RiccatiODE.ric_field]
  abel

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.72), p. 84 [level (a)], deterministic case (`σ₀ = 0`): **the equation for `r`**
`−ṙ = (Aᵀ − PBR⁻¹Bᵀ)r + (PF − QH̄)z + (PΓ − QH)x₀ − Qγ`, `r(T) = 0`, has a solution for every
symmetric Riccati solution `P` and continuous paths `x₀(·)`, `z(·)` (from
`BFY.RiccatiODE.ric_companion_r_exists`). -/
theorem eq_8_72_exists (D : pop_LQData ι0 δ0 ι δ) (hR : D.Rᵀ = D.R) {T : ℝ} (hT : 0 ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : BFY.RiccatiODE.ric_IsSol D.A D.A (pop_N D) D.Q 0 T P)
    (hPs : ∀ t ∈ Icc 0 T, (P t)ᵀ = P t) {x0 : ℝ → ι0 → ℝ} {z : ℝ → ι → ℝ}
    (hx0 : ContinuousOn x0 (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T)) :
    ∃ r : ℝ → ι → ℝ, r T = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt r
      (-((D.Aᵀ - P t * pop_N D) *ᵥ r t + (P t * D.F - D.Q * D.Hb) *ᵥ z t
        + (P t * D.Gam - D.Q * D.Hm) *ᵥ x0 t - D.Q *ᵥ D.γ)) (Icc 0 T) t := by
  have hc : ContinuousOn (fun t => D.F *ᵥ z t + D.Gam *ᵥ x0 t) (Icc 0 T) :=
    ((Matrix.mulVecLin D.F).continuous_of_finiteDimensional.comp_continuousOn hz).add
      ((Matrix.mulVecLin D.Gam).continuous_of_finiteDimensional.comp_continuousOn hx0)
  have hq : ContinuousOn (fun t => -(D.Q *ᵥ (D.Hm *ᵥ x0 t + D.Hb *ᵥ z t + D.γ))) (Icc 0 T) :=
    ((Matrix.mulVecLin D.Q).continuous_of_finiteDimensional.comp_continuousOn
      ((((Matrix.mulVecLin D.Hm).continuous_of_finiteDimensional.comp_continuousOn hx0).add
        ((Matrix.mulVecLin D.Hb).continuous_of_finiteDimensional.comp_continuousOn hz)).add
          continuousOn_const)).neg
  obtain ⟨r, hrT, hr⟩ := BFY.RiccatiODE.ric_companion_r_exists (B := D.B) (R := D.R) hT hP hc hq 0
  refine ⟨r, hrT, fun t ht => (hr t ht).congr_deriv ?_⟩
  have hNs := pop_N_symm D hR
  have htr : (D.A - D.B * D.R⁻¹ * D.Bᵀ * P t)ᵀ = D.Aᵀ - P t * pop_N D := by
    rw [transpose_sub, transpose_mul, hPs t ht]
    rw [show (D.B * D.R⁻¹ * D.Bᵀ)ᵀ = pop_N D from hNs]
  rw [htr]
  simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add]
  abel

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- BFY, (8.73), p. 84 [level (a)], deterministic case: **the equation for `s`**, `−ṡ = g(t)` with
`g = tr aP + r·(Fz + Γx₀) − ½rᵀBR⁻¹Bᵀr + ½(Hx₀ + H̄z + γ)ᵀQ(Hx₀ + H̄z + γ)`, `s(T) = 0`, has a
solution for every continuous right side (from `BFY.RiccatiODE.ric_companion_s_exists`). -/
theorem eq_8_73_exists {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) :
    ∃ s : ℝ → ℝ, s T = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt s (-g t) (Icc 0 T) t :=
  BFY.RiccatiODE.ric_companion_s_exists hT hg 0

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.74), p. 84 [level (a)]: **the mean of the closed-loop drift.** For a probability
measure `m` on `ℝⁿ` with integrable first moment `z = ∫ ξ m(dξ)`, the closed-loop drift
`G(x, x₀, m, Px + r)` (the optimal feedback (8.80) in (8.69)) has mean
`∫ G dm = (A − BR⁻¹BᵀP + F)z + Γx₀ − BR⁻¹Bᵀr`, the right side of (8.74) (the term `tr aD²x` of
the Fokker–Planck equation vanishes on the linear test function). -/
theorem eq_8_74 (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (r : ι → ℝ) (x0 : ι0 → ℝ)
    (m : Measure (ι → ℝ)) [IsProbabilityMeasure m] (hint : Integrable (fun x : ι → ℝ => x) m) :
    ∫ x, pop_G D x x0 (∫ y, y ∂m) (P *ᵥ x + r) ∂m =
      (D.A - pop_N D * P + D.F) *ᵥ (∫ x, x ∂m) + D.Gam *ᵥ x0 - pop_N D *ᵥ r := by
  set z := ∫ y, y ∂m
  have hG : (fun x => pop_G D x x0 z (P *ᵥ x + r)) =
      fun x => (D.A - pop_N D * P) *ᵥ x + (D.Gam *ᵥ x0 + D.F *ᵥ z - pop_N D *ᵥ r) := by
    funext x
    simp only [pop_G, mulVec_add, sub_mulVec, mulVec_mulVec]
    abel
  have h2 : Integrable (fun x : ι → ℝ => (D.A - pop_N D * P) *ᵥ x) m :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (D.A - pop_N D * P))).integrable_comp hint
  rw [hG, integral_add h2 (integrable_const _), BFY.LinearQuadratic.lq_integral_mulVec hint,
    integral_const]
  simp only [probReal_univ, one_smul, add_mulVec, sub_mulVec]
  abel

/-- BFY, (8.80), p. 86 [level (a)]: **the optimal controls.** For `P` symmetric the gradient of
the ansatz `u = ½xᵀPx + xᵀr + s` is `Px + r` (`BFY.LinearQuadratic.eq_6_6_grad`), and at
`q = Du = Px + r` the feedback `v̂ = −R⁻¹Bᵀ(Px + r)` minimises the representative agent's
Lagrangian; `v̂₀ = −R₀⁻¹B₀ᵀp` minimises the major player's. -/
theorem eq_8_80 (D : pop_LQData ι0 δ0 ι δ) (hR0 : D.R0.PosDef) (hR : D.R.PosDef)
    {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (r : ι → ℝ) (s : ℝ) (x : ι → ℝ) (x0 p : ι0 → ℝ)
    (z : ι → ℝ) :
    (∀ e, HasDerivAt (fun θ : ℝ => BFY.LinearQuadratic.lq_u P r s (x + θ • e))
      ((P *ᵥ x + r) ⬝ᵥ e) 0) ∧
    (∀ v, pop_f D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ (P *ᵥ x + r))))
        + (P *ᵥ x + r) ⬝ᵥ pop_g D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ (P *ᵥ x + r))))
      ≤ pop_f D x x0 z v + (P *ᵥ x + r) ⬝ᵥ pop_g D x x0 z v) ∧
    ∀ v0, pop_f0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))) + p ⬝ᵥ pop_g0 D x0 z (-(D.R0⁻¹ *ᵥ
        (D.B0ᵀ *ᵥ p))) ≤ pop_f0 D x0 z v0 + p ⬝ᵥ pop_g0 D x0 z v0 :=
  ⟨fun e => BFY.LinearQuadratic.eq_6_6_grad hP r s x e, (eq_8_68 D hR x x0 z _).1,
    (eq_8_65 D hR0 x0 z p).1⟩

end BFY.Populations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The major player, linear quadratic case: the adjoint system and its reductions
(BFY §8.3.2, (8.75)–(8.90), and (8.59), pp. 82–87)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.3.2, pp. 85–87, at level (a) as
coefficient algebra in its deterministic part, with the population law and the adjoint field `ζ`
supported on finitely many points (the "finite-state skeleton": `m = Σₛ mₛ δ_{ξₛ}`,
`ζ = Σₛ ζₛ δ_{ξₛ}`, so every integral of the book is a finite sum).

* **The drifts** of (8.72), (8.74), (8.76)–(8.79), (8.81) (`pop_dp`, `pop_dchi`, `pop_dlam`,
  `pop_dz`, `pop_dr`, `pop_dtheta`; the drift of `x₀` is `G₀`).
* **(8.75) ⇒ (8.77)–(8.79), (8.81)**: with `η = xᵀλ + θ` (so `Dη = λ`, `D²η = 0`), `χ = ∫ x ζ`,
  `∫ m = 1` and `∫ ζ = 0`, the right sides of (8.51), (8.53) (first moment) and (8.52) reduce to
  the drifts of (8.77), (8.78) and (8.79) + (8.81) (`eq_8_77`, `eq_8_78`, `eq_8_79_81`); (8.52)
  holds for all `x` iff (8.79) and (8.81) hold, and the terminal condition `η(T) = 0`
  (`h₀ = h = 0`) iff `λ(T) = 0`, `θ(T) = 0` (`eq_8_79_iff`, `pop_affine_zero`).
* **`∫ ζ = 0`** (used throughout): the total mass of a solution of a forward equation with an
  intensity generator, a forcing of total mass zero (a divergence) and `ζ(0) = 0` stays zero
  (`pop_zeta_mass`).
* **The system** (8.72), (8.74), (8.76)–(8.79) (`pop_IsFullSys`; the book's pointer "(6.41)–(6.44)
  and (6.37) and (6.39)" after (8.79) is a cross-reference slip), the Nourian–Caines system
  (8.82)–(8.85) (`pop_IsNCSys`) and Huang's (8.86)–(8.90) (`pop_IsHuangSys`): their drifts are the
  full ones with `λ = χ = 0`, resp. `χ = 0` (`eq_8_83`, `eq_8_87_88`), a full solution with
  `λ = χ = 0` is an NC solution and one with `χ = 0` a Huang solution (`pop_full_to_nc`,
  `pop_full_to_huang`), and all three have solutions for centred data (`pop_sys_zero`).
* **(8.59) in the LQ Nourian–Caines case** (`eq_8_59`): with `m` external (`z(·)` given), the
  major player's value is `u₀ = ½x₀ᵀΠx₀ + x₀ᵀρ + σ` with `Π` the Riccati solution for
  `(A₀, B₀R₀⁻¹B₀ᵀ, Q₀)`, and along the optimal state `p = Du₀(x₀(t), t) = Πx₀ + ρ` solves (8.83).

The `dw₀` parts (`q_l`, `μ_l`, `ν_l`, `K_l`, `k_l`) make (8.72)–(8.90) backward SDEs when
`σ₀ ≠ 0`; their existence theory (BSDEs, backward SPDEs) is level (c). The deterministic
systems here are the case `σ₀ = 0` with `ξ₀` deterministic.
-/

namespace BFY.Populations

open Set Matrix

variable {ι0 δ0 ι δ : Type*} [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ]
  [DecidableEq δ0] [DecidableEq δ]

/-- BFY, (8.77), p. 85 [level (a)]: the drift of `−dp`:
`A₀ᵀp + Γᵀλ + Q₀(x₀ − H₀z − γ₀) + (ΓᵀP − HᵀQ)χ`. -/
def pop_dp (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) (lam chi : ι → ℝ) : ι0 → ℝ :=
  D.A0ᵀ *ᵥ p + D.Gamᵀ *ᵥ lam + D.Q0 *ᵥ pop_e0 D x0 z + (D.Gamᵀ * P - D.Hmᵀ * D.Q) *ᵥ chi

/-- BFY, (8.78), p. 85 [level (a)]: the drift of `χ`: `(A − BR⁻¹BᵀP)χ − BR⁻¹Bᵀλ`. -/
noncomputable def pop_dchi (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (lam chi : ι → ℝ) :
    ι → ℝ :=
  (D.A - pop_N D * P) *ᵥ chi - pop_N D *ᵥ lam

/-- BFY, (8.79), p. 86 [level (a)]: the drift of `−dλ`:
`(Aᵀ − PBR⁻¹Bᵀ + Fᵀ)λ − H₀ᵀQ₀(x₀ − H₀z − γ₀) + F₀ᵀp + (FᵀP − H̄ᵀQ)χ`. -/
noncomputable def pop_dlam (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ)
    (z : ι → ℝ) (p : ι0 → ℝ) (lam chi : ι → ℝ) : ι → ℝ :=
  (D.Aᵀ - P * pop_N D + D.Fᵀ) *ᵥ lam - D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D x0 z) + D.F0ᵀ *ᵥ p
    + (D.Fᵀ * P - D.Hbᵀ * D.Q) *ᵥ chi

/-- BFY, (8.74), p. 84 [level (a)]: the drift of `z`: `(A − BR⁻¹BᵀP + F)z + Γx₀ − BR⁻¹Bᵀr`. -/
noncomputable def pop_dz (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ)
    (z r : ι → ℝ) : ι → ℝ :=
  (D.A - pop_N D * P + D.F) *ᵥ z + D.Gam *ᵥ x0 - pop_N D *ᵥ r

/-- BFY, (8.72), p. 84 [level (a)]: the drift of `−dr`:
`(Aᵀ − PBR⁻¹Bᵀ)r + (PF − QH̄)z + (PΓ − QH)x₀ − Qγ`. -/
noncomputable def pop_dr (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ)
    (z r : ι → ℝ) : ι → ℝ :=
  (D.Aᵀ - P * pop_N D) *ᵥ r + (P * D.F - D.Q * D.Hb) *ᵥ z + (P * D.Gam - D.Q * D.Hm) *ᵥ x0
    - D.Q *ᵥ D.γ

/-- BFY, (8.81), p. 86 [level (a)]: the drift of `−dθ`: `λ·(Fz + Γx₀ − BR⁻¹Bᵀr)`. -/
noncomputable def pop_dtheta (D : pop_LQData ι0 δ0 ι δ) (lam : ι → ℝ) (x0 : ι0 → ℝ)
    (z r : ι → ℝ) : ℝ :=
  lam ⬝ᵥ (D.F *ᵥ z + D.Gam *ᵥ x0 - pop_N D *ᵥ r)

omit [Fintype ι0] [Fintype δ0] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- Integrating an affine field against finitely many masses:
`Σₛ ζₛ (Mξₛ + k) = M(Σₛ ζₛξₛ) + (Σₛ ζₛ)k`. -/
theorem pop_sum_affine {S κ : Type*} [Fintype S] (M : Matrix κ ι ℝ) (k : κ → ℝ)
    (ζ : S → ℝ) (ξ : S → ι → ℝ) :
    ∑ s, ζ s • (M *ᵥ ξ s + k) = M *ᵥ (∑ s, ζ s • ξ s) + (∑ s, ζ s) • k := by
  simp only [smul_add, Finset.sum_add_distrib, mulVec_sum, mulVec_smul, Finset.sum_smul]

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- An affine function of `x` vanishes identically iff its coefficients vanish:
`(∀x, x·a + b = 0) ↔ a = 0 ∧ b = 0`. -/
theorem pop_affine_zero {κ : Type*} [Fintype κ] (a : κ → ℝ) (b : ℝ) :
    (∀ x : κ → ℝ, x ⬝ᵥ a + b = 0) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : b = 0 := by simpa using h 0
    refine ⟨?_, hb⟩
    have := h a
    rw [hb, add_zero] at this
    exact dotProduct_self_eq_zero.1 this
  · rintro ⟨rfl, rfl⟩ x
    simp

omit [Fintype δ0] [DecidableEq δ0] [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.51), (8.75), (8.77), p. 85 [level (a)]: **the drift of `p`.** With `η = xᵀλ + θ`
(`Dη = λ`), the law `m = Σₛ mₛδ_{ξₛ}` of mass one and `ζ = Σₛ ζₛδ_{ξₛ}` of mass zero with first
moment `χ = Σₛ ζₛξₛ`, the drift of (8.51),
`H₀,ₓ₀ + ∫ G_{x₀}ᵀDη m + ∫ ζ H_{x₀}(x, x₀, m, Px + r) dx`, equals the drift of (8.77). -/
theorem eq_8_77 {S : Type*} [Fintype S] (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ)
    (x0 : ι0 → ℝ) (z r : ι → ℝ) (p : ι0 → ℝ) (lam : ι → ℝ) (ξ : S → ι → ℝ) (m ζ : S → ℝ)
    (hm : ∑ s, m s = 1) (hζ : ∑ s, ζ s = 0) :
    (D.Q0 *ᵥ pop_e0 D x0 z + D.A0ᵀ *ᵥ p) + ∑ s, m s • (D.Gamᵀ *ᵥ lam)
      + ∑ s, ζ s • (-(D.Hmᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z)) + D.Gamᵀ *ᵥ (P *ᵥ ξ s + r)) =
      pop_dp D P x0 z p lam (∑ s, ζ s • ξ s) := by
  have haff : ∀ s, -(D.Hmᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z)) + D.Gamᵀ *ᵥ (P *ᵥ ξ s + r) =
      (D.Gamᵀ * P - D.Hmᵀ * D.Q) *ᵥ ξ s +
        (D.Hmᵀ *ᵥ (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ)) + D.Gamᵀ *ᵥ r) := fun s => by
    simp only [pop_e, sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]
    abel
  simp only [haff]
  rw [pop_sum_affine, ← Finset.sum_smul, hm, hζ, one_smul, zero_smul, add_zero, pop_dp]
  abel

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.53), (8.75), (8.78), p. 85 [level (a)]: **the moment equation of `ζ`.** With the
first moment `χ = ∫ x ζ`, `∫ ζ = 0` and `∫ m = 1`, the first moment of the right side of (8.53)
(after integration by parts; the term `A*ζ` integrates to zero against `x`),
`∫ G(x, x₀, m, Px + r)ζ dx + ∫ G_qᵀ Dη m dx`, is the drift of (8.78), `(A − BR⁻¹BᵀP)χ − BR⁻¹Bᵀλ`
(for `R` symmetric, so `G_qᵀ = −BR⁻¹Bᵀ`). -/
theorem eq_8_78 {S : Type*} [Fintype S] (D : pop_LQData ι0 δ0 ι δ) (hR : D.Rᵀ = D.R)
    (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ) (z r : ι → ℝ) (lam : ι → ℝ) (ξ : S → ι → ℝ)
    (m ζ : S → ℝ) (hm : ∑ s, m s = 1) (hζ : ∑ s, ζ s = 0) :
    ∑ s, ζ s • pop_G D (ξ s) x0 z (P *ᵥ ξ s + r) + ∑ s, m s • ((-pop_N D)ᵀ *ᵥ lam) =
      pop_dchi D P lam (∑ s, ζ s • ξ s) := by
  have haff : ∀ s, pop_G D (ξ s) x0 z (P *ᵥ ξ s + r) =
      (D.A - pop_N D * P) *ᵥ ξ s + (D.Gam *ᵥ x0 + D.F *ᵥ z - pop_N D *ᵥ r) := fun s => by
    simp only [pop_G, sub_mulVec, ← mulVec_mulVec, mulVec_add]
    abel
  simp only [haff]
  rw [pop_sum_affine, ← Finset.sum_smul, hm, hζ, one_smul, zero_smul, add_zero, pop_dchi,
    transpose_neg, pop_N_symm D hR, neg_mulVec, ← sub_eq_add_neg]

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.52), (8.75), (8.79), (8.81), pp. 80–86 [level (a)]: **the right side of (8.52) at
`η = xᵀλ + θ`.** With `Dη = λ`, `∫ m = 1`, `∫ ζ = 0`, `χ = ∫ xζ`, the right side of (8.52),
`∂H₀/∂m(x) + Dη·G(x, x₀, m, Px + r) + ∫ Dη·∂G/∂m(ξ)(x) m(ξ)dξ + ∫ ζ(ξ) ∂H/∂m(ξ, …)(x) dξ`, with
`∂H₀/∂m(x) = xᵀ(−H₀ᵀQ₀(x₀ − H₀z − γ₀) + F₀ᵀp)`, `∂G/∂m(ξ)(x) = Fx` and
`∂H/∂m(ξ, x₀, m, Pξ + r)(x) = xᵀ(−H̄ᵀQ(ξ − Hx₀ − H̄z − γ) + Fᵀ(Pξ + r))` (pp. 84–85), equals
`xᵀ[drift of (8.79)] + [drift of (8.81)]` (for `P`, `R` symmetric). -/
theorem eq_8_79_81 {S : Type*} [Fintype S] (D : pop_LQData ι0 δ0 ι δ) (hR : D.Rᵀ = D.R)
    {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (x0 : ι0 → ℝ) (z r : ι → ℝ) (p : ι0 → ℝ) (lam : ι → ℝ)
    (ξ : S → ι → ℝ) (m ζ : S → ℝ) (hm : ∑ s, m s = 1) (hζ : ∑ s, ζ s = 0) (x : ι → ℝ) :
    x ⬝ᵥ (-(D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D x0 z)) + D.F0ᵀ *ᵥ p) + lam ⬝ᵥ pop_G D x x0 z (P *ᵥ x + r)
      + ∑ s, m s * (lam ⬝ᵥ (D.F *ᵥ x))
      + ∑ s, ζ s * (x ⬝ᵥ (-(D.Hbᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z)) + D.Fᵀ *ᵥ (P *ᵥ ξ s + r))) =
      x ⬝ᵥ pop_dlam D P x0 z p lam (∑ s, ζ s • ξ s) + pop_dtheta D lam x0 z r := by
  have hNs := pop_N_symm D hR
  have haff : ∀ s, -(D.Hbᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z)) + D.Fᵀ *ᵥ (P *ᵥ ξ s + r) =
      (D.Fᵀ * P - D.Hbᵀ * D.Q) *ᵥ ξ s +
        (D.Hbᵀ *ᵥ (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ)) + D.Fᵀ *ᵥ r) := fun s => by
    simp only [pop_e, sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]
    abel
  have hζsum : ∑ s, ζ s * (x ⬝ᵥ (-(D.Hbᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z))
      + D.Fᵀ *ᵥ (P *ᵥ ξ s + r))) = x ⬝ᵥ ((D.Fᵀ * P - D.Hbᵀ * D.Q) *ᵥ ∑ s, ζ s • ξ s) := by
    have h := pop_sum_affine (D.Fᵀ * P - D.Hbᵀ * D.Q)
      (D.Hbᵀ *ᵥ (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ)) + D.Fᵀ *ᵥ r) ζ ξ
    rw [hζ, zero_smul, add_zero] at h
    rw [← h, dotProduct_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [haff, dotProduct_smul, smul_eq_mul]
  have hm' : ∑ s, m s * (lam ⬝ᵥ (D.F *ᵥ x)) = x ⬝ᵥ (D.Fᵀ *ᵥ lam) := by
    rw [← Finset.sum_mul, hm, one_mul, BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm]
  have hG : lam ⬝ᵥ pop_G D x x0 z (P *ᵥ x + r) =
      x ⬝ᵥ ((D.Aᵀ - P * pop_N D) *ᵥ lam) + pop_dtheta D lam x0 z r := by
    have h1 : pop_G D x x0 z (P *ᵥ x + r) =
        (D.A - pop_N D * P) *ᵥ x + (D.F *ᵥ z + D.Gam *ᵥ x0 - pop_N D *ᵥ r) := by
      simp only [pop_G, sub_mulVec, ← mulVec_mulVec, mulVec_add]
      abel
    have h2 : (D.A - pop_N D * P)ᵀ = D.Aᵀ - P * pop_N D := by
      rw [transpose_sub, transpose_mul, hP, hNs]
    rw [h1, dotProduct_add, pop_dtheta, ← h2, BFY.RiccatiODE.ric_dot_transpose,
      dotProduct_comm]
  rw [hζsum, hm', hG, pop_dlam]
  simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg]
  ring

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- BFY, (8.52), (8.75), (8.79), (8.81), pp. 80–86 [level (a)]: **(8.52) for `η = xᵀλ + θ` holds
for every `x` iff (8.79) and (8.81) hold**: `−∂ₜη + Aη = −(xᵀλ̇ + θ̇)` (as `D²η = 0`) equals
`xᵀa + b` for all `x` iff `−λ̇ = a` and `−θ̇ = b`. -/
theorem eq_8_79_iff {κ : Type*} [Fintype κ] (lamd a : κ → ℝ) (thetad b : ℝ) :
    (∀ x : κ → ℝ, -(x ⬝ᵥ lamd + thetad) = x ⬝ᵥ a + b) ↔ -lamd = a ∧ -thetad = b := by
  have h : ∀ x : κ → ℝ, (-(x ⬝ᵥ lamd + thetad) = x ⬝ᵥ a + b ↔
      x ⬝ᵥ (-lamd - a) + (-thetad - b) = 0) := fun x => by
    rw [dotProduct_sub, dotProduct_neg]
    constructor <;> intro h <;> linarith
  simp only [h]
  rw [pop_affine_zero, sub_eq_zero, sub_eq_zero]

omit [Fintype ι0] [Fintype δ0] [DecidableEq δ0] [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.49), (8.53), p. 79 [level (a)]: **`∫ ζ = 0`.** Finite-state form: if
`ζ̇ = ζA(t) + ρ(t)` with `A(t)` an intensity matrix (the generator `A* + div(G·)`), a forcing of
total mass zero (`div(G_q*Dη m)` integrates to zero) and `ζ(0) = 0`, then `Σₓ ζ(t, x) = 0` on
`[0, T]`. -/
theorem pop_zeta_mass {A : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hA : ∀ t ∈ Icc 0 T, SargentStachurski.ContinuousTime.IsIntensity (A t))
    {ζ ρ : ℝ → ι → ℝ} (hρ : ∀ t ∈ Icc 0 T, ∑ x, ρ t x = 0)
    (hζ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ζ (ζ t ᵥ* A t + ρ t) (Icc 0 T) t) (h0 : ζ 0 = 0) :
    ∀ t ∈ Icc 0 T, ∑ x, ζ t x = 0 := by
  have hc := BFY.FiniteStateMFG.fsm_const_of_deriv_zero (g := fun t => ∑ x, ζ t x) (T := T)
    fun t ht => by
      have h := BFY.FiniteStateMFG.fsm_hasDerivWithinAt_sum (hζ t ht)
      simp only [Pi.add_apply, Finset.sum_add_distrib,
        BFY.FiniteStateMFG.fsm_sum_vecMul_eq_zero (hA t ht), hρ t ht, add_zero] at h
      exact h
  intro t ht
  rw [hc t ht, h0]
  simp

/-- BFY, (8.72), (8.74), (8.76)–(8.79), pp. 84–86 [level (a)], deterministic case (`σ₀ = 0`,
`ξ₀` deterministic): `(x₀, p, z, r, χ, λ)` solves the major player's system on `[0, T]` along the
Riccati solution `P`. (The text's pointer to "(6.41)–(6.44) and (6.37) and (6.39)" is a
cross-reference slip for these equations.) -/
def pop_IsFullSys (D : pop_LQData ι0 δ0 ι δ) (P : ℝ → Matrix ι ι ℝ) (T : ℝ) (ξ0 : ι0 → ℝ)
    (wbar : ι → ℝ) (x0 p : ℝ → ι0 → ℝ) (z r chi lam : ℝ → ι → ℝ) : Prop :=
  x0 0 = ξ0 ∧ p T = 0 ∧ z 0 = wbar ∧ r T = 0 ∧ chi 0 = 0 ∧ lam T = 0 ∧ ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x0 (pop_G0 D (x0 t) (z t) (p t)) (Icc 0 T) t ∧
    HasDerivWithinAt p (-pop_dp D (P t) (x0 t) (z t) (p t) (lam t) (chi t)) (Icc 0 T) t ∧
    HasDerivWithinAt z (pop_dz D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t ∧
    HasDerivWithinAt r (-pop_dr D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t ∧
    HasDerivWithinAt chi (pop_dchi D (P t) (lam t) (chi t)) (Icc 0 T) t ∧
    HasDerivWithinAt lam (-pop_dlam D (P t) (x0 t) (z t) (p t) (lam t) (chi t)) (Icc 0 T) t

/-- BFY, (8.82)–(8.85), p. 86 [level (a)], deterministic case: the Nourian–Caines system (`m`
external for the major player: `η = ζ = 0`, so `λ`, `χ` are discarded). -/
def pop_IsNCSys (D : pop_LQData ι0 δ0 ι δ) (P : ℝ → Matrix ι ι ℝ) (T : ℝ) (ξ0 : ι0 → ℝ)
    (wbar : ι → ℝ) (x0 p : ℝ → ι0 → ℝ) (z r : ℝ → ι → ℝ) : Prop :=
  x0 0 = ξ0 ∧ p T = 0 ∧ z 0 = wbar ∧ r T = 0 ∧ ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x0 (pop_G0 D (x0 t) (z t) (p t)) (Icc 0 T) t ∧
    HasDerivWithinAt p (-(D.A0ᵀ *ᵥ p t + D.Q0 *ᵥ pop_e0 D (x0 t) (z t))) (Icc 0 T) t ∧
    HasDerivWithinAt z (pop_dz D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t ∧
    HasDerivWithinAt r (-pop_dr D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t

/-- BFY, (8.86)–(8.90), p. 87 [level (a)], deterministic case: Huang's system (`ζ` neglected, so
`χ = 0`, but `λ` kept). -/
def pop_IsHuangSys (D : pop_LQData ι0 δ0 ι δ) (P : ℝ → Matrix ι ι ℝ) (T : ℝ) (ξ0 : ι0 → ℝ)
    (wbar : ι → ℝ) (x0 p : ℝ → ι0 → ℝ) (z r lam : ℝ → ι → ℝ) : Prop :=
  x0 0 = ξ0 ∧ p T = 0 ∧ z 0 = wbar ∧ r T = 0 ∧ lam T = 0 ∧ ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x0 (pop_G0 D (x0 t) (z t) (p t)) (Icc 0 T) t ∧
    HasDerivWithinAt p (-(D.A0ᵀ *ᵥ p t + D.Gamᵀ *ᵥ lam t + D.Q0 *ᵥ pop_e0 D (x0 t) (z t)))
      (Icc 0 T) t ∧
    HasDerivWithinAt lam (-((D.Aᵀ - P t * pop_N D + D.Fᵀ) *ᵥ lam t
      - D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D (x0 t) (z t)) + D.F0ᵀ *ᵥ p t)) (Icc 0 T) t ∧
    HasDerivWithinAt z (pop_dz D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t ∧
    HasDerivWithinAt r (-pop_dr D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t

omit [Fintype δ0] [DecidableEq δ0] [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.83), p. 86 [level (a)]: the Nourian–Caines drift of `−dp` is the drift of (8.77) with
`λ = χ = 0`: `A₀ᵀp + Q₀(x₀ − H₀z − γ₀)`. -/
theorem eq_8_83 (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) : pop_dp D P x0 z p 0 0 = D.A0ᵀ *ᵥ p + D.Q0 *ᵥ pop_e0 D x0 z := by
  simp [pop_dp]

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.87)–(8.88), p. 87 [level (a)]: Huang's drifts of `−dp` and `−dλ` are those of (8.77)
and (8.79) with `χ = 0`. -/
theorem eq_8_87_88 (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) (lam : ι → ℝ) :
    pop_dp D P x0 z p lam 0 = D.A0ᵀ *ᵥ p + D.Gamᵀ *ᵥ lam + D.Q0 *ᵥ pop_e0 D x0 z ∧
      pop_dlam D P x0 z p lam 0 = (D.Aᵀ - P * pop_N D + D.Fᵀ) *ᵥ lam
        - D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D x0 z) + D.F0ᵀ *ᵥ p := by
  simp [pop_dp, pop_dlam]

/-- BFY, (8.82)–(8.85), p. 86 [level (a)]: a solution of the full system (8.76)–(8.79) with
`λ ≡ 0`, `χ ≡ 0` is a solution of the Nourian–Caines system. -/
theorem pop_full_to_nc (D : pop_LQData ι0 δ0 ι δ) {P : ℝ → Matrix ι ι ℝ} {T : ℝ}
    {ξ0 : ι0 → ℝ} {wbar : ι → ℝ} {x0 p : ℝ → ι0 → ℝ} {z r : ℝ → ι → ℝ}
    (h : pop_IsFullSys D P T ξ0 wbar x0 p z r (fun _ => 0) (fun _ => 0)) :
    pop_IsNCSys D P T ξ0 wbar x0 p z r := by
  obtain ⟨h1, h2, h3, h4, -, -, h⟩ := h
  refine ⟨h1, h2, h3, h4, fun t ht => ?_⟩
  obtain ⟨a, b, c, d, -, -⟩ := h t ht
  rw [eq_8_83] at b
  exact ⟨a, b, c, d⟩

/-- BFY, (8.86)–(8.90), p. 87 [level (a)]: a solution of the full system with `χ ≡ 0` is a
solution of Huang's system. -/
theorem pop_full_to_huang (D : pop_LQData ι0 δ0 ι δ) {P : ℝ → Matrix ι ι ℝ} {T : ℝ}
    {ξ0 : ι0 → ℝ} {wbar : ι → ℝ} {x0 p : ℝ → ι0 → ℝ} {z r lam : ℝ → ι → ℝ}
    (h : pop_IsFullSys D P T ξ0 wbar x0 p z r (fun _ => 0) lam) :
    pop_IsHuangSys D P T ξ0 wbar x0 p z r lam := by
  obtain ⟨h1, h2, h3, h4, -, h6, h⟩ := h
  refine ⟨h1, h2, h3, h4, h6, fun t ht => ?_⟩
  obtain ⟨a, b, c, d, -, f⟩ := h t ht
  rw [(eq_8_87_88 D (P t) (x0 t) (z t) (p t) (lam t)).1] at b
  rw [(eq_8_87_88 D (P t) (x0 t) (z t) (p t) (lam t)).2] at f
  exact ⟨a, b, f, c, d⟩

/-- BFY, (8.76)–(8.90) [level (a)]: **non-vacuity**: for centred data (`γ₀ = 0`, `γ = 0`,
`ξ₀ = 0`, `ϖ̄ = 0`) the zero paths solve the full, the Nourian–Caines and Huang's systems, for
every `P`. -/
theorem pop_sys_zero (D : pop_LQData ι0 δ0 ι δ) (hγ0 : D.γ0 = 0) (hγ : D.γ = 0)
    (P : ℝ → Matrix ι ι ℝ) (T : ℝ) :
    pop_IsFullSys D P T 0 0 0 0 0 0 0 0 ∧ pop_IsNCSys D P T 0 0 0 0 0 0 ∧
      pop_IsHuangSys D P T 0 0 0 0 0 0 0 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun t _ => ?_⟩, ⟨rfl, rfl, rfl, rfl, fun t _ => ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, fun t _ => ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (hasDerivWithinAt_const t _ 0).congr_deriv (by
        simp [pop_G0, pop_dp, pop_dz, pop_dr, pop_dchi, pop_dlam, pop_e0, hγ0, hγ])
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact (hasDerivWithinAt_const t _ 0).congr_deriv (by
        simp [pop_G0, pop_dz, pop_dr, pop_e0, hγ0, hγ])
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (hasDerivWithinAt_const t _ 0).congr_deriv (by
        simp [pop_G0, pop_dz, pop_dr, pop_e0, hγ0, hγ])

omit [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.57)–(8.59), pp. 81–82 [level (a)], in the linear quadratic Nourian–Caines case,
deterministic (`σ₀ = 0`, `z(·)` given): **"naturally we have the relation `p = Du₀(x₀(t), t)`".**
Let `Π` solve the Riccati equation `Π̇ + ΠA₀ + A₀ᵀΠ − ΠN₀Π + Q₀ = 0` (`N₀ = B₀R₀⁻¹B₀ᵀ`) and
`ρ` the linear equation `−ρ̇ = (A₀ᵀ − ΠN₀)ρ + ΠF₀z − Q₀(H₀z + γ₀)`, so that
`u₀ = ½x₀ᵀΠx₀ + x₀ᵀρ + σ` has gradient `Πx₀ + ρ`. Along the optimal state
`ẋ₀ = G₀(x₀, m, Πx₀ + ρ)` (8.82), `p = Πx₀ + ρ` solves the adjoint equation (8.83),
`−ṗ = A₀ᵀp + Q₀(x₀ − H₀z − γ₀)`. -/
theorem eq_8_59 (D : pop_LQData ι0 δ0 ι δ) {T : ℝ}
    {Pi0 : ℝ → Matrix ι0 ι0 ℝ} (hPi : BFY.RiccatiODE.ric_IsSol D.A0 D.A0 (pop_N0 D) D.Q0 0 T Pi0)
    {rho x0 : ℝ → ι0 → ℝ} {z : ℝ → ι → ℝ}
    (hrho : ∀ t ∈ Icc 0 T, HasDerivWithinAt rho (-((D.A0ᵀ - Pi0 t * pop_N0 D) *ᵥ rho t
      + Pi0 t *ᵥ (D.F0 *ᵥ z t) - D.Q0 *ᵥ (D.H0 *ᵥ z t + D.γ0))) (Icc 0 T) t)
    (hx0 : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x0 (pop_G0 D (x0 t) (z t) (Pi0 t *ᵥ x0 t + rho t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ => Pi0 τ *ᵥ x0 τ + rho τ)
      (-(D.A0ᵀ *ᵥ (Pi0 t *ᵥ x0 t + rho t) + D.Q0 *ᵥ pop_e0 D (x0 t) (z t))) (Icc 0 T) t := by
  intro t ht
  have h := (BFY.RiccatiODE.ric_hasDerivWithinAt_mulVec (hPi t ht) (hx0 t ht)).add (hrho t ht)
  refine h.congr_deriv ?_
  simp only [BFY.RiccatiODE.ric_field, pop_G0, pop_e0, neg_mulVec, add_mulVec, sub_mulVec,
    mulVec_add, mulVec_sub, ← mulVec_mulVec, Matrix.mul_assoc, neg_add_rev]
  abel

end BFY.Populations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The representative agent's optimal closed loop with a major player (BFY (8.22), (8.80))

Bensoussan, Frehse and Yam (2013), Chapter 8, (8.22), (8.62), (8.69) and (8.80), pp. 73–86, at
level (b) in dimension one and without common noise (`σ₀ = 0`, so the major player's state
`x₀(·)` and the mean `z(·)` are deterministic continuous paths).

* **The closed-loop drift** (`pop_cl_drift_eq`): with the optimal feedback (8.80)
  `v̂ = −R⁻¹B(P(t)x + r(t))`, the drift (8.62) is
  `G(x, x₀, m, Px + r) = ax + γ̃x₀(t) + fz(t) − n(P(t)x + r(t))` (`n = b²/R`), which is the drift
  `BFY.LinearQuadratic.lq_cl_drift` of Chapter 6 with the "mean" `γ̃x₀(t) + fz(t)`.
* **The closed loop (8.22) is well posed** (`eq_8_22_closedLoop`): for continuous `P`, `r`,
  `x₀`, `z` on `[0, T]` and a constant volatility `σ`, the scalar SDE
  `dx = (ax + γ̃x₀(t) + fz(t) − n(P(t)x + r(t)))dt + σ dw`, `x(0) = ξ`, has a mean-square
  continuous solution, unique a.s. at every time (`BFY.LinearQuadratic.eq_6_63`, from
  `Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`); on the constructed Brownian motion of
  `Monetarism` from a deterministic initial state (`pop_cl_bmPath`).

With a common noise (`σ₀ ≠ 0`) the coefficients `x₀(t)`, `z(t)`, `r(t)` are random and adapted to
`w₀`, and the representative agent's equation is driven by two independent Brownian motions;
that case is level (c) here (the backward equations for `r` have no existence theory).
-/

namespace BFY.Populations

open Set MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProducts
  Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR12SDEPicard Cochrane.Monetarism.TidyR12SDEExist
  Cochrane.Monetarism.TidyR12SDETools
open scoped NNReal

/-- BFY, (8.62), (8.69), (8.80), pp. 82–86 [level (a)], dimension one: **the closed-loop drift.**
`ax + γ̃x₀ + fz − n(Px + r)` is Chapter 6's closed-loop drift with `ā = 1` and the "mean"
`γ̃x₀(t) + fz(t)`. -/
theorem pop_cl_drift_eq (a gam f n : ℝ) (P r x0 z : ℝ → ℝ) (t x : ℝ) :
    BFY.LinearQuadratic.lq_cl_drift a 1 n P r (fun s => gam * x0 s + f * z s) t x =
      a * x + gam * x0 t + f * z t - n * (P t * x + r t) := by
  simp only [BFY.LinearQuadratic.lq_cl_drift]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (8.22), (8.80), pp. 73–86 [level (b)], dimension one, `σ₀ = 0`: **the representative
agent's optimal closed loop is well posed.** For continuous `P`, `r` (solutions of (8.71),
(8.72)) and continuous major-player and mean paths `x₀`, `z`, a Brownian motion `W` with an
admissible filtration and a square-integrable `𝓕₀`-measurable `ξ`, the SDE
`dx = (ax + γ̃x₀(t) + fz(t) − n(P(t)x + r(t)))dt + σ dw`, `x(0) = ξ`, has a mean-square continuous
solution on `[0, T]`, and every mean-square continuous solution agrees with it a.s. at every
`t ∈ [0, T]`. -/
theorem eq_8_22_closedLoop (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (a gam f n σ : ℝ) {P r x0 z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ContinuousOn P (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hx0 : ContinuousOn x0 (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T)) {ξ : Ω → ℝ}
    (hξ2 : MemLp ξ 2 μ) (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ X : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 X 0 T ∧ X 0 =ᵐ[μ] ξ ∧
      (∀ t ∈ Icc 0 T, X t =ᵐ[μ] fun ω => ξ ω
        + dtInt μ 𝓕 (fun u ω => a * X u ω + gam * x0 u + f * z u - n * (P u * X u ω + r u))
          0 t ω
        + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) ∧
      ∀ Y : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 Y 0 T →
        (∀ t ∈ Icc 0 T, Y t =ᵐ[μ] fun ω => ξ ω
          + dtInt μ 𝓕 (fun u ω => a * Y u ω + gam * x0 u + f * z u - n * (P u * Y u ω + r u))
            0 t ω
          + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) →
        ∀ t ∈ Icc 0 T, Y t =ᵐ[μ] X t := by
  have hm : ContinuousOn (fun s => gam * x0 s + f * z s) (Icc 0 T) :=
    (continuousOn_const.mul hx0).add (continuousOn_const.mul hz)
  have hdrift : ∀ Z : ℝ → Ω → ℝ,
      (fun u ω => a * Z u ω + gam * x0 u + f * z u - n * (P u * Z u ω + r u)) =
        fun u ω => BFY.LinearQuadratic.lq_cl_drift a 1 n P r (fun s => gam * x0 s + f * z s) u
          (Z u ω) := fun Z => by
    funext u ω
    rw [pop_cl_drift_eq]
  obtain ⟨X, h1, h2, h3, h4⟩ :=
    BFY.LinearQuadratic.eq_6_63 hB hW h𝓕 a 1 n σ hT hP hr hm hξ2 hξ
  refine ⟨X, h1, h2, fun t ht => ?_, fun Y hY hYeq t ht => h4 Y hY (fun s hs => ?_) t ht⟩
  · rw [hdrift X]
    exact h3 t ht
  · have := hYeq s hs
    rwa [hdrift Y] at this

/-- BFY, (8.22), (8.80) [level (b)] (non-vacuity of `eq_8_22_closedLoop` on a constructed
probability space): on the Brownian motion `bmPath` of `Monetarism` with its natural filtration,
the representative agent's closed loop from a deterministic initial state `x₀` has a mean-square
continuous solution on `[0, T]`. -/
theorem pop_cl_bmPath (a gam f n σ x₀ : ℝ) {P r x0 z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ContinuousOn P (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hx0 : ContinuousOn x0 (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T)) :
    ∃ X : ℝ → (ℕ → ℝ) → ℝ, MSIntegrand Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath) X 0 T ∧
      ∀ t ∈ Icc 0 T, X t =ᵐ[Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq] fun ω => x₀
        + dtInt Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
          (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
            Cochrane.Monetarism.TidyR7BrownianExist.bmPath
            Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
          (fun u ω => a * X u ω + gam * x0 u + f * z u - n * (P u * X u ω + r u)) 0 t ω
        + itoInt Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
          (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
            Cochrane.Monetarism.TidyR7BrownianExist.bmPath
            Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
          Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fun _ _ => σ) 0 t ω := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X, h1, -, h3, -⟩ := eq_8_22_closedLoop hB
    Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a gam f n σ hT hP hr hx0 hz (memLp_const x₀) stronglyMeasurable_const
  exact ⟨X, h1, h3⟩

end BFY.Populations

set_option linter.style.longLine false
#print axioms BFY.Populations.pop_mixture
#print axioms BFY.Populations.pop_mixture_mem_simplex
#print axioms BFY.Populations.pop_mixture_continuousOn
#print axioms BFY.Populations.pop_IsMulticlassMFG
#print axioms BFY.Populations.pop_isMulticlassMFG_iff_mem_mfgMap
#print axioms BFY.Populations.pop_isMulticlassMFG_unit_iff
#print axioms BFY.Populations.eq_8_5
#print axioms BFY.Populations.eq_8_11
#print axioms BFY.Populations.pop_ceModel
#print axioms BFY.Populations.pop_ceValue
#print axioms BFY.Populations.pop_eq_8_11_printed
#print axioms BFY.Populations.pop_lasryLions
#print axioms BFY.Populations.pop_exists_uncontrolled
#print axioms BFY.Populations.pop_twoClass
#print axioms BFY.Populations.pop_twoClass_exists
#print axioms BFY.Populations.pop_twoClass_unique
#print axioms BFY.Populations.pop_count
#print axioms BFY.Populations.pop_freq
#print axioms BFY.Populations.pop_Freq81
#print axioms BFY.Populations.pop_others
#print axioms BFY.Populations.pop_count_sum
#print axioms BFY.Populations.pop_sum_class
#print axioms BFY.Populations.pop_others_eq
#print axioms BFY.Populations.pop_others_tendsto
#print axioms BFY.Populations.pop_others_rate
#print axioms BFY.Populations.pop_ceCount
#print axioms BFY.Populations.pop_ceCount_step
#print axioms BFY.Populations.pop_ceAlpha
#print axioms BFY.Populations.pop_ceAlpha_count
#print axioms BFY.Populations.pop_ceWt
#print axioms BFY.Populations.pop_ceAlpha_freq81
#print axioms BFY.Populations.pop_ceAlpha_not_rate
#print axioms BFY.Populations.pop_freq81_ae
#print axioms BFY.Populations.pop_not_identDistrib
#print axioms BFY.Populations.pop_fluct_le
#print axioms BFY.Populations.pop_driving_le
#print axioms BFY.Populations.pop_driving_rate
#print axioms BFY.Populations.pop_mcModel
#print axioms BFY.Populations.pop_mc_traj
#print axioms BFY.Populations.pop_mc_Jsingle
#print axioms BFY.Populations.pop_mcHyp
#print axioms BFY.Populations.pop_epsNash_randomClass
#print axioms BFY.Populations.pop_integral_class
#print axioms BFY.Populations.pop_epsNash_classwise
#print axioms BFY.Populations.pop_exClass
#print axioms BFY.Populations.pop_exHyp
#print axioms BFY.Populations.pop_exHyp_mc
#print axioms BFY.Populations.pop_RepModel
#print axioms BFY.Populations.pop_RepModel.mk
#print axioms BFY.Populations.pop_RepModel.Q
#print axioms BFY.Populations.pop_RepModel.f
#print axioms BFY.Populations.pop_RepModel.h
#print axioms BFY.Populations.pop_RepModel.rate_nonneg
#print axioms BFY.Populations.pop_RepModel.rate_sum
#print axioms BFY.Populations.pop_repGen
#print axioms BFY.Populations.pop_repGen_isIntensity
#print axioms BFY.Populations.pop_repCost
#print axioms BFY.Populations.eq_8_29
#print axioms BFY.Populations.pop_chi_exists
#print axioms BFY.Populations.pop_LQData
#print axioms BFY.Populations.pop_LQData.mk
#print axioms BFY.Populations.pop_LQData.A0
#print axioms BFY.Populations.pop_LQData.B0
#print axioms BFY.Populations.pop_LQData.F0
#print axioms BFY.Populations.pop_LQData.Q0
#print axioms BFY.Populations.pop_LQData.H0
#print axioms BFY.Populations.pop_LQData.γ0
#print axioms BFY.Populations.pop_LQData.R0
#print axioms BFY.Populations.pop_LQData.A
#print axioms BFY.Populations.pop_LQData.Gam
#print axioms BFY.Populations.pop_LQData.B
#print axioms BFY.Populations.pop_LQData.F
#print axioms BFY.Populations.pop_LQData.Q
#print axioms BFY.Populations.pop_LQData.Hm
#print axioms BFY.Populations.pop_LQData.Hb
#print axioms BFY.Populations.pop_LQData.γ
#print axioms BFY.Populations.pop_LQData.R
#print axioms BFY.Populations.pop_N0
#print axioms BFY.Populations.pop_N
#print axioms BFY.Populations.pop_e0
#print axioms BFY.Populations.pop_e
#print axioms BFY.Populations.pop_f0
#print axioms BFY.Populations.pop_g0
#print axioms BFY.Populations.pop_f
#print axioms BFY.Populations.pop_g
#print axioms BFY.Populations.pop_H0
#print axioms BFY.Populations.pop_G0
#print axioms BFY.Populations.pop_H
#print axioms BFY.Populations.pop_G
#print axioms BFY.Populations.pop_square
#print axioms BFY.Populations.pop_square_nonneg
#print axioms BFY.Populations.eq_8_65
#print axioms BFY.Populations.eq_8_68
#print axioms BFY.Populations.pop_quad_line
#print axioms BFY.Populations.pop_affine_line
#print axioms BFY.Populations.eq_8_84_H0x0
#print axioms BFY.Populations.eq_8_84_H0m
#print axioms BFY.Populations.eq_8_85_Gx0
#print axioms BFY.Populations.eq_8_85_Gm
#print axioms BFY.Populations.eq_8_85_Gq
#print axioms BFY.Populations.eq_8_85_Hx0
#print axioms BFY.Populations.eq_8_85_Hm
#print axioms BFY.Populations.pop_dm_points
#print axioms BFY.Populations.pop_eq_8_45_printed
#print axioms BFY.Populations.pop_hjbRes
#print axioms BFY.Populations.eq_8_70_residual
#print axioms BFY.Populations.eq_8_70_iff
#print axioms BFY.Populations.pop_N_symm
#print axioms BFY.Populations.eq_8_71
#print axioms BFY.Populations.eq_8_72_exists
#print axioms BFY.Populations.eq_8_73_exists
#print axioms BFY.Populations.eq_8_74
#print axioms BFY.Populations.eq_8_80
#print axioms BFY.Populations.pop_dp
#print axioms BFY.Populations.pop_dchi
#print axioms BFY.Populations.pop_dlam
#print axioms BFY.Populations.pop_dz
#print axioms BFY.Populations.pop_dr
#print axioms BFY.Populations.pop_dtheta
#print axioms BFY.Populations.pop_sum_affine
#print axioms BFY.Populations.pop_affine_zero
#print axioms BFY.Populations.eq_8_77
#print axioms BFY.Populations.eq_8_78
#print axioms BFY.Populations.eq_8_79_81
#print axioms BFY.Populations.eq_8_79_iff
#print axioms BFY.Populations.pop_zeta_mass
#print axioms BFY.Populations.pop_IsFullSys
#print axioms BFY.Populations.pop_IsNCSys
#print axioms BFY.Populations.pop_IsHuangSys
#print axioms BFY.Populations.eq_8_83
#print axioms BFY.Populations.eq_8_87_88
#print axioms BFY.Populations.pop_full_to_nc
#print axioms BFY.Populations.pop_full_to_huang
#print axioms BFY.Populations.pop_sys_zero
#print axioms BFY.Populations.eq_8_59
#print axioms BFY.Populations.pop_cl_drift_eq
#print axioms BFY.Populations.eq_8_22_closedLoop
#print axioms BFY.Populations.pop_cl_bmPath
