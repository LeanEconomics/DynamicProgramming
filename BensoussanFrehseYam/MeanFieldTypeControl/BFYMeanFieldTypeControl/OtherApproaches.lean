/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.MeanFieldTypeControl
import Mathlib.Analysis.Convex.Deriv

/-!
# The derivative of the policy evaluation (4.16) and "(4.5) = (4.17)"

Bensoussan, Frehse and Yam (2013), Section 4.2, pp. 18–19, at level (a) in the finite-state
setting of the tool project `FiniteStateMFG` (scalar action `v ∈ ℝ`, first variations given as
functions `DmQ, DvQ, Dmf, Dvf, Dmh` as there).

The finite-state forms of (4.4), (4.5), (4.6), (4.7), (4.10), (4.14)–(4.15) and the
cost-difference identity of p. 20 are imported from `FiniteStateMFG`
(`BFY.FiniteStateMFG.fsm_IsLinFP`, `fsm_gateaux`, `fsm_adjCost`, `eq_4_5`, `eq_4_7`, `eq_4_10`,
`eq_4_15`, `fsm_cost_difference`). This module adds what the tool project deferred:

* **(4.16)** (`oa_tildeCost`, `oa_tildeTerminal`, `eq_4_16`): the derivative `ũ` of the policy
  evaluation `u_{v̂ + θṽ}` of (4.14) solves the linear backward equation
  `−ũ̇ = A ũ + c̃`, `ũ(T)_x = ∑_ξ ∂h(x, m(T))/∂m(ξ) m̃_ξ(T)`, with `A` the generator of `v̂` and
  `c̃_x = ∑_y (∑_ξ ∂Q(x)(y)/∂m(ξ) m̃_ξ + ∂Q(x)(y)/∂v ṽ_x) u_y + ∑_ξ ∂f(x)/∂m(ξ) m̃_ξ +
  ∂f(x)/∂v ṽ_x` (`u = u_{v̂}`): the finite-state form of the book's
  `−(∫∂g/∂m m̃ + ∂g/∂v v)·Du_{v̂}` and `∫∂f/∂m m̃ + ∂f/∂v v` terms. It exists (`eq_4_16`).
* **(4.17) = (4.5)** (`eq_4_17`), "left to the reader": the Gâteaux expression (4.5) equals
  `∑_x ũ_x(0) m₀(x)`. The proof pairs `m` with `ũ` and `m̃` with `u_{v̂}` (two duality identities
  `fsm_duality`) and regroups.

* **(4.8), (4.13) and "this requires convexity" (p. 19)** (`eq_4_8`, `oa_convexity_needed`):
  the first-order condition `∂L/∂v(v̂) = 0` (4.7) makes `v̂` a minimiser of `L(x, m, ·, Du)`, so
  `v̂ = v̂(x, m, Du)`, when `L` is convex in `v`; without convexity it does not (`L(v) = −v²`).

As in `FiniteStateMFG`, the differentiability of `θ ↦ u_{v̂+θṽ}` (the passage (4.14) → (4.16)) is
not proved: (4.16) is the equation the book writes for `ũ`, and (4.17) is the identity between
the two expressions, which is the content of "(4.5) and (4.17) coincide".
-/

namespace BFY.MeanFieldTypeControl

open Set MeasureTheory Matrix
open BFY.FiniteStateMFG

variable {X : Type*} [Fintype X]

/-- BFY, (4.16), p. 19 [level (a)]: finite-state form: the source term of the equation for `ũ`,
`c̃_x = ∑_y (∑_ξ ∂Q(x, m, v̂)(y)/∂m(ξ) m̃_ξ + ∂Q(x, m, v̂)(y)/∂v ṽ_x) u_y +
∑_ξ ∂f(x, m, v̂)/∂m(ξ) m̃_ξ + ∂f(x, m, v̂)/∂v ṽ_x`, with `u = u_{v̂}` the policy evaluation. -/
def oa_tildeCost (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ) (DvQ : X → (X → ℝ) → ℝ → X → ℝ)
    (Dmf : X → (X → ℝ) → ℝ → X → ℝ) (Dvf : X → (X → ℝ) → ℝ → ℝ) (m vh vt mt u : X → ℝ) :
    X → ℝ :=
  fun x => ∑ y, (∑ ξ, DmQ x m (vh x) y ξ * mt ξ + DvQ x m (vh x) y * vt x) * u y +
    ∑ ξ, Dmf x m (vh x) ξ * mt ξ + Dvf x m (vh x) * vt x

/-- BFY, (4.16), p. 19 [level (a)]: finite-state form: the terminal value
`ũ(x, T) = ∑_ξ ∂h(x, m(T))/∂m(ξ) m̃_ξ(T)`. -/
def oa_tildeTerminal (Dmh : X → (X → ℝ) → X → ℝ) (m mt : X → ℝ) : X → ℝ :=
  fun x => ∑ ξ, Dmh x m ξ * mt ξ

/-- BFY, (4.16), p. 19 [level (a)]: finite-state form: **existence of `ũ`**. For continuous
data the linear backward equation `−ũ̇ = A_{v̂}(m) ũ + c̃`, `ũ(T) = ∑_ξ ∂h/∂m(ξ) m̃_ξ(T)` has a
solution on `[0, T]`. -/
theorem eq_4_16 (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (Dmh : X → (X → ℝ) → X → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {m vh vt mt u : ℝ → X → ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => fsm_gen M (m t) (vh t) x y) (Icc 0 T))
    (hc : ∀ x, ContinuousOn
      (fun t => oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t) x) (Icc 0 T)) :
    ∃ ut : ℝ → X → ℝ, ut T = oa_tildeTerminal Dmh (m T) (mt T) ∧
      fsm_IsSol (fsm_bwField (fun t => fsm_gen M (m t) (vh t))
        (fun t => oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t))) T ut :=
  fsm_bw_exists hT hA hc _

/-- BFY, (4.17), p. 19 [level (a)]: finite-state form: **"(4.5) and (4.17) coincide"**. Let `m`
solve the forward equation of `v̂`, `u = u_{v̂}` the policy evaluation (4.14)
(`−u̇ = A u + f(·, m, v̂)`, `u(T) = h(·, m(T))`), `m̃` the linearised equation (4.4) and `ũ` the
equation (4.16). Then the Gâteaux expression (4.5) equals `∑_x ũ_x(0) m_x(0)`. -/
theorem eq_4_17 (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (Dmh : X → (X → ℝ) → X → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {m vh vt mt u ut : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField (fun t => fsm_gen M (m t) (vh t))) T m)
    (hu : fsm_IsSol (fsm_bwField (fun t => fsm_gen M (m t) (vh t))
      (fun t x => M.f x (m t) (vh t x))) T u)
    (huT : u T = fun x => M.h x (m T))
    (hmt : fsm_IsLinFP M DmQ DvQ T m vh vt mt)
    (hut : fsm_IsSol (fsm_bwField (fun t => fsm_gen M (m t) (vh t))
      (fun t => oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t))) T ut)
    (hutT : ut T = oa_tildeTerminal Dmh (m T) (mt T))
    (hi1 : IntervalIntegrable
      (fun t => m t ⬝ᵥ oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t)) volume 0 T)
    (hi2 : IntervalIntegrable (fun t => fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t))
      volume 0 T) :
    fsm_gateaux M Dmf Dvf Dmh T m vh vt mt = m 0 ⬝ᵥ ut 0 := by
  set A : ℝ → Matrix X X ℝ := fun t => fsm_gen M (m t) (vh t) with hAdef
  set ct : ℝ → X → ℝ := fun t => oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t)
    with hctdef
  set r : ℝ → X → ℝ := fun t => mt t ᵥ* fsm_mKernel DmQ (m t) (vh t) +
    fsm_vForcing DvQ (m t) (vh t) (vt t) with hrdef
  set f₀ : ℝ → X → ℝ := fun t x => M.f x (m t) (vh t x) with hf₀
  -- the pointwise identity: `gateauxRun = ⟨m, c̃⟩ − (⟨r, u⟩ − ⟨m̃, f⟩)`
  have hpt : ∀ t, fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t) =
      m t ⬝ᵥ ct t - (r t ⬝ᵥ u t - mt t ⬝ᵥ f₀ t) := by
    intro t
    simp only [hctdef, hrdef, hf₀, fsm_gateauxRun, oa_tildeCost, fsm_mKernel, fsm_vForcing,
      dotProduct, vecMul, Pi.add_apply, Matrix.of_apply, Finset.sum_add_distrib, add_mul,
      Finset.mul_sum, Finset.sum_mul, mul_add]
    have e1 : ∑ x, ∑ y, ∑ ξ, m t x * (DmQ x (m t) (vh t x) y ξ * mt t ξ * u t y) =
        ∑ y, ∑ ξ, ∑ x, mt t ξ * (m t x * DmQ x (m t) (vh t x) y ξ) * u t y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x, ∑ y, m t x * (DvQ x (m t) (vh t x) y * vt t x * u t y) =
        ∑ y, ∑ x, m t x * DvQ x (m t) (vh t x) y * vt t x * u t y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    have e3 : ∑ x, M.f x (m t) (vh t x) * mt t x = ∑ x, mt t x * M.f x (m t) (vh t x) :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have e4 : ∑ x, Dvf x (m t) (vh t x) * vt t x * m t x =
        ∑ x, m t x * (Dvf x (m t) (vh t x) * vt t x) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, e3, e4]
    ring
  -- duality for `m` and `ũ`
  have hm' : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (m t ᵥ* A t + (fun _ => (0 : X → ℝ)) t)
      (Icc 0 T) t := by
    intro t ht
    simpa [fsm_fpField] using hm t ht
  have hd1 := fsm_duality hT hm' hut (by
    simp only [zero_dotProduct, zero_sub]
    exact hi1.neg)
  simp only [zero_dotProduct, zero_sub] at hd1
  -- duality for `m̃` and `u`
  have hmt' : ∀ t ∈ Icc 0 T, HasDerivWithinAt mt (mt t ᵥ* A t + r t) (Icc 0 T) t := by
    intro t ht
    have h := hmt.2 t ht
    simp only [vecMul_add] at h
    convert h using 1
    simp only [hrdef, hAdef]
    abel
  have hi3 : IntervalIntegrable (fun t => r t ⬝ᵥ u t - mt t ⬝ᵥ f₀ t) volume 0 T := by
    have h := hi1.sub hi2
    refine h.congr ?_
    intro t _
    simp only [hpt]
    ring
  have hd2 := fsm_duality hT hmt' hu hi3
  rw [hmt.1, zero_dotProduct, sub_zero, huT] at hd2
  -- assemble
  have hint : (∫ t in (0)..T, fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t)) =
      (∫ t in (0)..T, m t ⬝ᵥ ct t) - ∫ t in (0)..T, (r t ⬝ᵥ u t - mt t ⬝ᵥ f₀ t) := by
    rw [← intervalIntegral.integral_sub hi1 hi3]
    exact intervalIntegral.integral_congr fun t _ => hpt t
  rw [intervalIntegral.integral_neg] at hd1
  have hterm : ∑ x, (M.h x (m T) * mt T x + m T x * ∑ ξ, Dmh x (m T) ξ * mt T ξ) =
      mt T ⬝ᵥ (fun x => M.h x (m T)) + m T ⬝ᵥ ut T := by
    rw [hutT]
    simp only [oa_tildeTerminal, dotProduct, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [fsm_gateaux, hint, hterm, hd2]
  linarith

/-- BFY, (4.8) and (4.13), pp. 17–18, and p. 19 [level (a)]: **with convexity the first-order
condition gives the minimum**: if `v ↦ L(x, m, v, q)` is convex and `∂L/∂v(x, m, v̂, q) = 0`
((4.7)), then `v̂` minimises `L(x, m, ·, q)`, i.e. `v̂ = v̂(x, m, q)` is a selection of minimisers
(scalar control). -/
theorem eq_4_8 {L : ℝ → ℝ} {vh : ℝ} (hc : ConvexOn ℝ univ L) (hd : HasDerivAt L 0 vh) :
    ∀ v, L vh ≤ L v := by
  intro v
  rcases lt_trichotomy vh v with h | h | h
  · have := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · rw [h]
  · have := hc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- BFY, p. 19 [level (a)]: **"This requires convexity"**: without convexity the first-order
condition does not give a minimum: `L(v) = −v²` has `L'(0) = 0` but `L(1) < L(0)`. -/
theorem oa_convexity_needed :
    HasDerivAt (fun v : ℝ => -v ^ 2) 0 0 ∧ (fun v : ℝ => -v ^ 2) 1 < (fun v : ℝ => -v ^ 2) 0 := by
  refine ⟨?_, by norm_num⟩
  exact ((hasDerivAt_pow 2 (0 : ℝ)).neg).congr_deriv (by norm_num)

end BFY.MeanFieldTypeControl
