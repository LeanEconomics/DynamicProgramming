/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Markov perfect equilibrium of a duopoly

Ljungqvist and Sargent (LS), §7.6, pp. 238–239, equations (7.6.1)–(7.6.7).

Firm `i` has return `R_i(y_i, y_{−i}, y_i')`; for the duopoly (7.6.1)–(7.6.3),
`R_{it} = A₀y_{it} − A₁y_{it}² − A₁y_{it}y_{−i,t} − .5d(y_{i,t+1} − y_{it})²` (`duoR`, `eq_7_6_3`).
Given the other firm's rule `y_{−i,t+1} = f_{−i}(y_{−i,t}, y_{it})` (7.6.5), firm `i`'s Bellman
equation is (7.6.4).

* `MPEBellman`, `IsMPE`: the definition of p. 239 (a)–(b): each `v_i` satisfies (7.6.4) given
  `f_{−i}`, and `f_i` attains its right side.
* `mpe_euler`: with differentiable values, an MPE satisfies the Euler equation
  `−d(y_i' − y_i) + β∂₁v_i(y_i', y_{−i}') = 0` at `y_i' = f_i(y_i, y_{−i})`.
* `MPEStep`, `mpe_iff_fixed`: the iteration (7.6.6)–(7.6.7) and the fact that its fixed points
  are exactly the Markov perfect equilibria ("if it exists, an MPE can be computed by iterating
  to convergence", p. 239).
* `mpe_instance`: a proved instance (zero demand intercept and slope: firms keep output
  constant, `v_i = 0`).
-/

namespace LS.RecursiveEquilibriumI

/-- LS, (7.6.3), p. 238: the duopolist's return
`A₀y − A₁y² − A₁y·y_o − .5d(y' − y)²` at own output `y`, rival output `y_o`, next output `y'`. -/
noncomputable def duoR (d A0 A1 : ℝ) (y yo y' : ℝ) : ℝ :=
  A0 * y - A1 * y ^ 2 - A1 * y * yo - d / 2 * (y' - y) ^ 2

/-- LS, (7.6.1)–(7.6.3), p. 238: substituting the demand curve `p = A₀ − A₁(y₁ + y₂)` (7.6.2) into
`R_i = py_i − .5d(y_i' − y_i)²` (7.6.1) gives (7.6.3). -/
theorem eq_7_6_3 (d A0 A1 y yo y' : ℝ) :
    (A0 - A1 * (y + yo)) * y - d / 2 * (y' - y) ^ 2 = duoR d A0 A1 y yo y' := by
  unfold duoR; ring

/-- LS, (7.6.4)–(7.6.5), p. 238: given the rival's rule `fo`, `v` satisfies firm `i`'s Bellman
equation `v(y, y_o) = max_{y'} {R(y, y_o, y') + βv(y', fo(y_o, y))}` and `f` attains it. -/
def MPEBellman (R : ℝ → ℝ → ℝ → ℝ) (β : ℝ) (v : ℝ → ℝ → ℝ) (f fo : ℝ → ℝ → ℝ) : Prop :=
  ∀ y yo, IsGreatest (Set.range fun y' => R y yo y' + β * v y' (fo yo y)) (v y yo) ∧
    v y yo = R y yo (f y yo) + β * v (f y yo) (fo yo y)

/-- LS, p. 239: a Markov perfect equilibrium is a pair of value functions `v_i` and policies
`f_i` such that, for `i = 1, 2`, given `f_{−i}`, `v_i` satisfies (7.6.4) and `f_i` attains its
right side. -/
def IsMPE (R1 R2 : ℝ → ℝ → ℝ → ℝ) (β : ℝ) (v1 v2 f1 f2 : ℝ → ℝ → ℝ) : Prop :=
  MPEBellman R1 β v1 f1 f2 ∧ MPEBellman R2 β v2 f2 f1

/-- The Euler equation of an MPE (cf. (7.2.6)): if `(v, f)` solves firm `i`'s Bellman equation
for the duopoly return and `v(·, y_o')` has derivative `D` at `y' = f(y, y_o)`, where
`y_o' = fo(y_o, y)`, then `−d(y' − y) + βD = 0`. -/
theorem mpe_euler {d A0 A1 β : ℝ} {v f fo : ℝ → ℝ → ℝ}
    (hB : MPEBellman (duoR d A0 A1) β v f fo) (y yo D : ℝ)
    (hD : HasDerivAt (fun y' => v y' (fo yo y)) D (f y yo)) :
    -d * (f y yo - y) + β * D = 0 := by
  obtain ⟨hmax, heq⟩ := hB y yo
  have hloc : IsLocalMax (fun y' => duoR d A0 A1 y yo y' + β * v y' (fo yo y)) (f y yo) :=
    Filter.Eventually.of_forall fun y' => by
      change _ ≤ duoR d A0 A1 y yo (f y yo) + β * v (f y yo) (fo yo y)
      rw [← heq]; exact hmax.2 ⟨y', rfl⟩
  have h1 : HasDerivAt (fun y' : ℝ => (y' - y) ^ 2) (2 * (f y yo - y)) (f y yo) := by
    convert ((hasDerivAt_id' (f y yo)).sub_const y).fun_pow 2 using 1
    norm_num
  have h2 : HasDerivAt (fun y' => duoR d A0 A1 y yo y' + β * v y' (fo yo y))
      (-(d / 2 * (2 * (f y yo - y))) + β * D) (f y yo) := by
    have := ((HasDerivAt.const_mul (d / 2) h1).const_sub
      (A0 * y - A1 * y ^ 2 - A1 * y * yo)).add (HasDerivAt.const_mul β hD)
    convert this using 1
    funext y'; simp only [duoR, Pi.add_apply]
  have := hloc.hasDerivAt_eq_zero h2
  linarith

/-- LS, (7.6.6)–(7.6.7), p. 239: one step of the iteration: `v_{j+1}` is the maximised right side
of (7.6.4) with continuation `v_j` and the rival's rule `f_{−i}^j`, attained by `f_{j+1}`. -/
def MPEStep (R : ℝ → ℝ → ℝ → ℝ) (β : ℝ) (vj : ℝ → ℝ → ℝ) (foj : ℝ → ℝ → ℝ)
    (vnext fnext : ℝ → ℝ → ℝ) : Prop :=
  ∀ y yo, IsGreatest (Set.range fun y' => R y yo y' + β * vj y' (foj yo y)) (vnext y yo) ∧
    vnext y yo = R y yo (fnext y yo) + β * vj (fnext y yo) (foj yo y)

/-- LS, p. 239: a Markov perfect equilibrium is exactly a fixed point of the iteration
(7.6.6)–(7.6.7): `(v_i, f_i)` reproduces itself for both firms. -/
theorem mpe_iff_fixed (R1 R2 : ℝ → ℝ → ℝ → ℝ) (β : ℝ) (v1 v2 f1 f2 : ℝ → ℝ → ℝ) :
    IsMPE R1 R2 β v1 v2 f1 f2 ↔ MPEStep R1 β v1 f2 v1 f1 ∧ MPEStep R2 β v2 f1 v2 f2 :=
  Iff.rfl

/-- A proved instance of the definition: with `A₀ = A₁ = 0` (any `d ≥ 0`, any `β`), keeping
output constant with `v_i = 0` is a Markov perfect equilibrium. -/
theorem mpe_instance {d : ℝ} (hd : 0 ≤ d) (β : ℝ) :
    IsMPE (duoR d 0 0) (duoR d 0 0) β (fun _ _ => 0) (fun _ _ => 0) (fun y _ => y)
      (fun y _ => y) := by
  have h : MPEBellman (duoR d 0 0) β (fun _ _ => 0) (fun y _ => y) (fun y _ => y) := by
    intro y yo
    refine ⟨⟨⟨y, by simp [duoR]⟩, ?_⟩, by simp [duoR]⟩
    rintro _ ⟨y', rfl⟩
    simp only [duoR, mul_zero, zero_mul, sub_zero, zero_sub, add_zero]
    nlinarith [mul_nonneg hd (sq_nonneg (y' - y))]
  exact ⟨h, h⟩

end LS.RecursiveEquilibriumI
