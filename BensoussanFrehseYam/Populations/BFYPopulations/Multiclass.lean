/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Examples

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
