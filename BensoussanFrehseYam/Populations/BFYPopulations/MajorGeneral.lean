/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Backward
import BFYFiniteStateMFG.Model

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
