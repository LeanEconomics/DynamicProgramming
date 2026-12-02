/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashMeanField.FiniteState
import BFYFiniteStateMFG.MeanFieldTypeControl

/-!
# The dual game: players controlling laws (9.7)–(9.16)

Bensoussan, Frehse and Yam (2013), Section 9.3, pp. 91–93, at level (a) in finite state, for
the model of Section 9.2 (`FiniteState.nmf_basic`). Player `i` chooses a feedback `vⁱ`; the
law `pⁱ` of his or her representative state solves (9.9) (`nmf_IsDualLaw`, generator
`nmf_dualGen`), and the cost (9.10) is
`Jⁱ(v) = ∫₀ᵀ (Σ_x pⁱ_x fⁱ(x, v) + Φⁱ(pⁱ(t))) dt + Ψⁱ(pⁱ(T))` (`nmf_dualCost`), where (9.7)–(9.8)
`f₀ⁱ = ∂Φⁱ/∂m`, `hⁱ = ∂Ψⁱ/∂m`.

* **The Gâteaux derivative** (9.11)–(9.14), scalar own control: with `m̃` the solution of the
  linearised equation (9.12) **with `m̃(0) = 0`** (`nmf_IsLinFP`) and `u` the solution of the
  adjoint equation (9.13), the expression (9.11) (`nmf_gateaux`) equals
  `∫₀ᵀ Σ_x pⁱ_x ∂Lⁱ/∂vⁱ(x, v, uⁱ) ṽⁱ_x dt` (`eq_9_14`), by the duality of the forward and
  backward equations. The linearised equation is solvable (`nmf_linFP_exists`).
* **The printed initial condition of (9.12) is wrong** (`nmf_eq_9_12_printed`): with
  `m̃(0) = m₀ⁱ` the expression (9.11) is `T ≠ 0` in a direction `ṽ = 0`, where the derivative
  is `0`.
* **First-order condition** (p. 92): if the Gâteaux expression vanishes in every continuous
  direction, then `pⁱ_x ∂Lⁱ/∂vⁱ(x, v̂, uⁱ) = 0`, i.e. (9.2) holds wherever the law charges the
  state (`nmf_dual_foc`, from `FiniteStateMFG.eq_4_7`).
* **"Hence v̂ is a Nash equilibrium" needs more than (9.2).** The book derives only the
  first-order condition. It does not suffice: in `FiniteState.nmf_ceModel` the stationary
  control is not a Nash equilibrium of the dual game (`nmf_foc_not_dualNash`). A sufficient
  condition (`nmf_dual_nash`): `v̂` comes from a solution of the system (9.5)–(9.6) whose
  controls are genuine Nash points, and `Φⁱ`, `Ψⁱ` are convex with `f₀ⁱ`, `hⁱ` as gradients
  (`nmf_IsSubgrad`, which follows from convexity and (9.7) by `nmf_isSubgrad_of_convex`). The
  proof compares with the game for fixed flows (`FiniteState.eq_9_19`).
* **Non-vacuity** (`nmf_exModel_dualNash`): in the two-state example, with the congestion
  potential `Φⁱ(m) = Σ_x m_x²/2` (`nmf_quadPot`, whose gradient is the congestion cost
  `f₀ⁱ(x, m) = m_x`), a Nash equilibrium of the dual game exists.

Departures: finite state; the Gâteaux derivative of (9.11) is taken as the expression (9.11),
as in `FiniteStateMFG` (differentiability of the law in the control is not proved); the
probabilistic interpretation (9.15)–(9.16) is not formalised (no path measures here).
-/

namespace BFY.NashMeanField

open Set Filter Topology Matrix MeasureTheory

variable {N : ℕ} {X V : Type*} [Fintype X]

/-- BFY, (9.9), p. 91 [level (a)]: the generator of player `i`'s state under the profile `v`. -/
def nmf_dualGen (Q : Fin N → X → (Fin N → V) → X → ℝ) (i : Fin N) (v : Fin N → ℝ → X → V)
    (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => Q i x (nmf_ctrl v t x) y

/-- BFY, (9.9), p. 91 [level (a)]: `p` is the law of player `i`'s state under `v` from `m₀`. -/
def nmf_IsDualLaw (Q : Fin N → X → (Fin N → V) → X → ℝ) (T : ℝ) (m₀ : X → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) : Prop :=
  p 0 = m₀ ∧ BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField (nmf_dualGen Q i v)) T p ∧
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x

/-- The running integrand `Σ_x p_x fⁱ(x, v) + Φⁱ(p)` of (9.10). -/
def nmf_dualRun (f : Fin N → X → (Fin N → V) → ℝ) (Φ : Fin N → (X → ℝ) → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, p t x * f i x (nmf_ctrl v t x) + Φ i (p t)

/-- BFY, (9.10), p. 91 [level (a)]: player `i`'s cost in the dual game,
`∫₀ᵀ (Σ_x p_x fⁱ(x, v) + Φⁱ(p)) dt + Ψⁱ(p(T))`. -/
noncomputable def nmf_dualCost (f : Fin N → X → (Fin N → V) → ℝ) (Φ Ψ : Fin N → (X → ℝ) → ℝ)
    (T : ℝ) (i : Fin N) (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, nmf_dualRun f Φ i v p t) + Ψ i (p T)

/-- The forcing `r_y = Σ_x p_x ∂Qⁱ(x, v)(y)/∂vⁱ ṽ_x` of the linearised equation (9.12). -/
def nmf_forcing (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ) (i : Fin N) (v : Fin N → ℝ → X → ℝ)
    (vt p : ℝ → X → ℝ) (t : ℝ) : X → ℝ :=
  fun y => ∑ x, p t x * DvQ i x (nmf_ctrl v t x) y * vt t x

/-- BFY, (9.12), p. 92 [level (a)], corrected: `m̃` solves the linearised Fokker–Planck equation
`m̃̇ = m̃ A(t) + r(t)` **with `m̃(0) = 0`** (the book prints `p(x, 0) = m₀(x)`). -/
def nmf_IsLinFP (Q : Fin N → X → (Fin N → ℝ) → X → ℝ) (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ)
    (T : ℝ) (i : Fin N) (v : Fin N → ℝ → X → ℝ) (vt p mt : ℝ → X → ℝ) : Prop :=
  mt 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt mt
    (mt t ᵥ* nmf_dualGen Q i v t + nmf_forcing DvQ i v vt p t) (Icc 0 T) t

/-- The running integrand of the Gâteaux expression (9.11):
`Σ_x (m̃_x fⁱ + p_x ∂fⁱ/∂vⁱ ṽ_x + f₀ⁱ(x, p) m̃_x)`. -/
def nmf_gateauxRun (f : Fin N → X → (Fin N → ℝ) → ℝ) (f₀ : Fin N → X → (X → ℝ) → ℝ)
    (Dvf : Fin N → X → (Fin N → ℝ) → ℝ) (i : Fin N) (v : Fin N → ℝ → X → ℝ)
    (vt p mt : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, (mt t x * f i x (nmf_ctrl v t x) + p t x * Dvf i x (nmf_ctrl v t x) * vt t x +
    f₀ i x (p t) * mt t x)

/-- BFY, (9.11), p. 92 [level (a)]: the Gâteaux expression
`∫₀ᵀ Σ_x (m̃ fⁱ + p ∂fⁱ/∂vⁱ ṽ + f₀ⁱ(x, p) m̃) dt + Σ_x hⁱ(x, p(T)) m̃_x(T)`. -/
noncomputable def nmf_gateaux (f : Fin N → X → (Fin N → ℝ) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (Dvf : Fin N → X → (Fin N → ℝ) → ℝ) (T : ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → ℝ) (vt p mt : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, nmf_gateauxRun f f₀ Dvf i v vt p mt t) + ∑ x, h i x (p T) * mt T x

/-- The adjoint cost `fⁱ(x, v) + f₀ⁱ(x, p)` of (9.13). -/
def nmf_adjCost (f : Fin N → X → (Fin N → ℝ) → ℝ) (f₀ : Fin N → X → (X → ℝ) → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → ℝ) (p : ℝ → X → ℝ) (t : ℝ) : X → ℝ :=
  fun x => f i x (nmf_ctrl v t x) + f₀ i x (p t)

/-- The integrand `Σ_x p_x (∂fⁱ/∂vⁱ + Σ_y ∂Qⁱ(y)/∂vⁱ u_y) ṽ_x = Σ_x p_x ∂Lⁱ/∂vⁱ ṽ_x` of (9.14). -/
def nmf_focRun (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ) (Dvf : Fin N → X → (Fin N → ℝ) → ℝ)
    (i : Fin N) (v : Fin N → ℝ → X → ℝ) (vt p u : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, p t x * (Dvf i x (nmf_ctrl v t x) + ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y) * vt t x

/-- BFY, (9.11)–(9.14), p. 92 [level (a)]: **the Gâteaux derivative through the adjoint.** If
`m̃` solves the linearised equation (9.12) (with `m̃(0) = 0`) and `u` the adjoint equation (9.13)
`−u̇ = A(t)u + fⁱ + f₀ⁱ(·, p)`, `u(T) = hⁱ(·, p(T))`, then the expression (9.11) equals
`∫₀ᵀ Σ_x p_x ∂Lⁱ/∂vⁱ(x, v, u) ṽ_x dt`. -/
theorem eq_9_14 (Q : Fin N → X → (Fin N → ℝ) → X → ℝ) (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ)
    (f : Fin N → X → (Fin N → ℝ) → ℝ) (f₀ h : Fin N → X → (X → ℝ) → ℝ)
    (Dvf : Fin N → X → (Fin N → ℝ) → ℝ) {T : ℝ} (hT : 0 ≤ T) (i : Fin N)
    {v : Fin N → ℝ → X → ℝ} {vt p mt u : ℝ → X → ℝ}
    (hmt : nmf_IsLinFP Q DvQ T i v vt p mt)
    (hu : BFY.FiniteStateMFG.fsm_IsSol
      (BFY.FiniteStateMFG.fsm_bwField (nmf_dualGen Q i v) (nmf_adjCost f f₀ i v p)) T u)
    (huT : u T = fun x => h i x (p T))
    (ha : IntervalIntegrable (nmf_gateauxRun f f₀ Dvf i v vt p mt) volume 0 T)
    (hc : IntervalIntegrable (nmf_focRun DvQ Dvf i v vt p u) volume 0 T) :
    nmf_gateaux f f₀ h Dvf T i v vt p mt = ∫ t in (0)..T, nmf_focRun DvQ Dvf i v vt p u t := by
  have hdiff : ∀ t, nmf_forcing DvQ i v vt p t ⬝ᵥ u t - mt t ⬝ᵥ nmf_adjCost f f₀ i v p t =
      nmf_focRun DvQ Dvf i v vt p u t - nmf_gateauxRun f f₀ Dvf i v vt p mt t := by
    intro t
    have h2 : nmf_forcing DvQ i v vt p t ⬝ᵥ u t =
        ∑ x, p t x * vt t x * ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y := by
      simp only [nmf_forcing, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h2]
    simp only [nmf_focRun, nmf_gateauxRun, nmf_adjCost, dotProduct, mul_add, add_mul,
      Finset.sum_add_distrib]
    have e1 : ∀ x, p t x * Dvf i x (nmf_ctrl v t x) * vt t x =
        p t x * Dvf i x (nmf_ctrl v t x) * vt t x := fun _ => rfl
    have e2 : ∑ x, p t x * (∑ y, DvQ i x (nmf_ctrl v t x) y * u t y) * vt t x =
        ∑ x, p t x * vt t x * ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y :=
      Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ x, mt t x * f i x (nmf_ctrl v t x) = ∑ x, mt t x * f i x (nmf_ctrl v t x) := rfl
    have e4 : ∑ x, f₀ i x (p t) * mt t x = ∑ x, mt t x * f₀ i x (p t) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    clear e1 e3
    rw [e2, e4]
    ring
  have hdual := BFY.FiniteStateMFG.fsm_duality hT hmt.2 hu (by
    simp only [hdiff]
    exact hc.sub ha)
  simp only [hdiff, hmt.1, zero_dotProduct, sub_zero] at hdual
  rw [intervalIntegral.integral_sub hc ha] at hdual
  have hterm : ∑ x, h i x (p T) * mt T x = mt T ⬝ᵥ u T := by
    rw [huT]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [nmf_gateaux, hterm]
  linarith

/-- BFY, (9.12), p. 92 [level (a)]: **the linearised equation is solvable** for a generator,
derivative data, law and direction continuous on `[0, T]`. -/
theorem nmf_linFP_exists (Q : Fin N → X → (Fin N → ℝ) → X → ℝ)
    (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ) {T : ℝ} (hT : 0 ≤ T) (i : Fin N)
    {v : Fin N → ℝ → X → ℝ} {vt p : ℝ → X → ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => nmf_dualGen Q i v t x y) (Icc 0 T))
    (hr : ∀ y, ContinuousOn (fun t => nmf_forcing DvQ i v vt p t y) (Icc 0 T)) :
    ∃ mt, nmf_IsLinFP Q DvQ T i v vt p mt := by
  obtain ⟨K, hK⟩ := BFY.FiniteStateMFG.fsm_fpField_lipschitz hA
  obtain ⟨mt, h0, hsol⟩ := BFY.FiniteStateMFG.fsm_ode_exists
    (F := fun t w => BFY.FiniteStateMFG.fsm_fpField (nmf_dualGen Q i v) t w +
      nmf_forcing DvQ i v vt p t) hT
    (fun w => (BFY.FiniteStateMFG.fsm_fpField_continuousOn hA w).add (continuousOn_pi.2 hr))
    (fun t ht => LipschitzWith.of_dist_le_mul fun w w' => by
      rw [dist_add_right]
      exact (hK t ht).dist_le_mul w w') 0
  exact ⟨mt, h0, fun t ht => hsol t ht⟩

/-- The zero rates (and zero derivative data) of one player in one state. -/
def nmf_zQ : Fin 1 → Unit → (Fin 1 → ℝ) → Unit → ℝ := fun _ _ _ _ => 0

/-- The zero profile of one player in one state. -/
def nmf_zv : Fin 1 → ℝ → Unit → ℝ := fun _ _ _ => 0

/-- The running cost `1` of one player in one state. -/
def nmf_oneF : Fin 1 → Unit → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 1

/-- BFY, (9.11)–(9.12), p. 92 [level (a)]: **the printed initial condition of (9.12) is wrong.**
One player, one state, no jumps, running cost `1`, no `f₀`, `h`, `Φ`, `Ψ`: the direction
`ṽ = 0` does not change the cost (its derivative is `0`), but the solution `m̃ = 1` of (9.12) with
the printed initial value `m̃(0) = m₀ = 1` makes (9.11) equal to `T`. -/
theorem nmf_eq_9_12_printed {T : ℝ} (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun (_ : ℝ) (_ : Unit) => (1 : ℝ))
      ((fun (_ : Unit) => (1 : ℝ)) ᵥ* nmf_dualGen nmf_zQ 0 nmf_zv t +
        nmf_forcing nmf_zQ 0 nmf_zv (fun _ _ => 0) (fun _ _ => 1) t) (Icc 0 T) t) ∧
    nmf_gateaux nmf_oneF (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) T 0 nmf_zv
      (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 1) = T ∧
    HasDerivAt (fun θ : ℝ => nmf_dualCost nmf_oneF (fun _ _ => 0) (fun _ _ => 0) T 0
      (Function.update nmf_zv 0 fun _ _ => 0 + θ * 0) (fun _ _ => 1)) 0 0 ∧
    T ≠ 0 := by
  refine ⟨fun t _ => ?_, ?_, ?_, hT.ne'⟩
  · have h0 : (fun (_ : Unit) => (1 : ℝ)) ᵥ* nmf_dualGen nmf_zQ 0 nmf_zv t +
        nmf_forcing nmf_zQ 0 nmf_zv (fun _ _ => 0) (fun _ _ => 1) t = 0 := by
      funext y
      simp [nmf_dualGen, nmf_forcing, nmf_zQ, vecMul, dotProduct]
    rw [h0]
    exact hasDerivWithinAt_const _ _ _
  · simp [nmf_gateaux, nmf_gateauxRun, nmf_oneF]
  · simp only [mul_zero, add_zero]
    exact hasDerivAt_const _ _

/-- BFY, p. 92 [level (a)]: **the first-order condition of the dual game.** Let the generator,
the derivative data and the running costs along `v̂` be continuous on `[0, T]`, `T > 0`, `p` the
law of player `i` under `v̂` and `u` the adjoint (9.13). If the Gâteaux expression (9.11)
vanishes for every continuous direction `ṽ` (and every solution `m̃` of (9.12)), then
`p_x(t) ∂Lⁱ/∂vⁱ(x, v̂, u(t)) = 0`: (9.2) holds wherever the law charges the state. -/
theorem nmf_dual_foc (Q : Fin N → X → (Fin N → ℝ) → X → ℝ)
    (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ) (f : Fin N → X → (Fin N → ℝ) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (Dvf : Fin N → X → (Fin N → ℝ) → ℝ) {T : ℝ} (hT : 0 < T)
    (i : Fin N) {v : Fin N → ℝ → X → ℝ} {p u : ℝ → X → ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => nmf_dualGen Q i v t x y) (Icc 0 T))
    (hDvQ : ∀ x y, ContinuousOn (fun t => DvQ i x (nmf_ctrl v t x) y) (Icc 0 T))
    (hDvf : ∀ x, ContinuousOn (fun t => Dvf i x (nmf_ctrl v t x)) (Icc 0 T))
    (hf : ∀ x, ContinuousOn (fun t => f i x (nmf_ctrl v t x)) (Icc 0 T))
    (hf₀ : ∀ x, Continuous (f₀ i x))
    (hp : BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField (nmf_dualGen Q i v)) T p)
    (hu : BFY.FiniteStateMFG.fsm_IsSol
      (BFY.FiniteStateMFG.fsm_bwField (nmf_dualGen Q i v) (nmf_adjCost f f₀ i v p)) T u)
    (huT : u T = fun x => h i x (p T))
    (hstat : ∀ vt : ℝ → X → ℝ, (∀ x, ContinuousOn (vt · x) (Icc 0 T)) →
      ∀ mt, nmf_IsLinFP Q DvQ T i v vt p mt → nmf_gateaux f f₀ h Dvf T i v vt p mt = 0) :
    ∀ t ∈ Icc 0 T, ∀ x,
      p t x * (Dvf i x (nmf_ctrl v t x) + ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y) = 0 := by
  have hpc : ∀ x, ContinuousOn (p · x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn hp.continuousOn
  have huc : ∀ x, ContinuousOn (u · x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn hu.continuousOn
  have hG : ∀ x, ContinuousOn (fun t => Dvf i x (nmf_ctrl v t x) +
      ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y) (Icc 0 T) := fun x =>
    (hDvf x).add (continuousOn_finsetSum _ fun y _ => (hDvQ x y).mul (huc y))
  refine BFY.FiniteStateMFG.eq_4_7 hT hpc hG fun vt hvt => ?_
  have hr : ∀ y, ContinuousOn (fun t => nmf_forcing DvQ i v vt p t y) (Icc 0 T) := fun y =>
    continuousOn_finsetSum _ fun x _ => ((hpc x).mul (hDvQ x y)).mul (hvt x)
  obtain ⟨mt, hmt⟩ := nmf_linFP_exists Q DvQ hT.le i hA hr
  have hmtc : ∀ x, ContinuousOn (mt · x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn fun t ht => (hmt.2 t ht).continuousWithinAt
  have hfc : ∀ x, ContinuousOn (fun t => f₀ i x (p t)) (Icc 0 T) := fun x =>
    (hf₀ x).comp_continuousOn hp.continuousOn
  have ha : IntervalIntegrable (nmf_gateauxRun f f₀ Dvf i v vt p mt) volume 0 T :=
    (continuousOn_finsetSum _ fun x _ => (((hmtc x).mul (hf x)).add
      (((hpc x).mul (hDvf x)).mul (hvt x))).add ((hfc x).mul (hmtc x))).intervalIntegrable_of_Icc
      hT.le
  have hc : IntervalIntegrable (nmf_focRun DvQ Dvf i v vt p u) volume 0 T :=
    (continuousOn_finsetSum _ fun x _ => ((hpc x).mul (hG x)).mul (hvt x)).intervalIntegrable_of_Icc
      hT.le
  have h := eq_9_14 Q DvQ f f₀ h Dvf hT.le i hmt hu huT ha hc
  rw [hstat vt hvt mt hmt] at h
  exact h.symm

/-- BFY, (9.7)–(9.8), p. 91 [level (a)]: `F` is a **gradient of the convex potential `Φ`** in
the sense of the supporting-hyperplane inequality `Φ(p) + Σ_x F(x, p)(p'_x − p_x) ≤ Φ(p')`. -/
def nmf_IsSubgrad (Φ : (X → ℝ) → ℝ) (F : X → (X → ℝ) → ℝ) : Prop :=
  ∀ p p' : X → ℝ, Φ p + ∑ x, F x p * (p' x - p x) ≤ Φ p'

/-- BFY, (9.7)–(9.8), p. 91 [level (a)]: **a convex potential lies above its tangent**: if `Φ`
is convex along every segment and its derivative along `p + θ(p' − p)` at `θ = 0⁺` is
`Σ_x F(x, p)(p'_x − p_x)` (that is, `F = ∂Φ/∂m`, (9.7)), then `F` is a gradient of `Φ`. -/
theorem nmf_isSubgrad_of_convex {Φ : (X → ℝ) → ℝ} {F : X → (X → ℝ) → ℝ}
    (hconv : ∀ p p' : X → ℝ, ConvexOn ℝ (Icc 0 1) fun θ : ℝ => Φ (p + θ • (p' - p)))
    (hder : ∀ p p' : X → ℝ, HasDerivWithinAt (fun θ : ℝ => Φ (p + θ • (p' - p)))
      (∑ x, F x p * (p' x - p x)) (Ici 0) 0) : nmf_IsSubgrad Φ F := by
  intro p p'
  have h := nmf_convex_line (hconv p p') (hder p p')
  simpa using h

/-- BFY, (9.7), p. 91 [level (a)]: the congestion potential `Φ(m) = Σ_x m_x²/2`. -/
noncomputable def nmf_quadPot (m : X → ℝ) : ℝ := ∑ x, m x ^ 2 / 2

/-- BFY, (9.7), p. 91 [level (a)]: the congestion cost `f₀(x, m) = m_x` is the gradient of the
convex potential `Σ_x m_x²/2`. -/
theorem nmf_quadPot_subgrad : nmf_IsSubgrad (nmf_quadPot (X := X)) fun x m => m x := by
  intro p p'
  simp only [nmf_quadPot, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (p' x - p x)]

/-- BFY, (9.9)–(9.10) and p. 92 [level (a)]: `v̂`, with laws `m`, is a **Nash equilibrium of the
dual game**: `mⁱ` is the law of player `i` under `v̂`, and no unilateral deviation `w` with a law
`p` and integrable running cost lowers the cost (9.10). -/
def nmf_IsDualNash (Q : Fin N → X → (Fin N → V) → X → ℝ) (f : Fin N → X → (Fin N → V) → ℝ)
    (Φ Ψ : Fin N → (X → ℝ) → ℝ) (T : ℝ) (m₀ : Fin N → X → ℝ) (vh : Fin N → ℝ → X → V)
    (m : Fin N → ℝ → X → ℝ) : Prop :=
  (∀ i, nmf_IsDualLaw Q T (m₀ i) i vh (m i)) ∧
    ∀ i (w : ℝ → X → V) (p : ℝ → X → ℝ), nmf_IsDualLaw Q T (m₀ i) i (Function.update vh i w) p →
      IntervalIntegrable (nmf_dualRun f Φ i (Function.update vh i w) p) volume 0 T →
      nmf_dualCost f Φ Ψ T i vh (m i) ≤ nmf_dualCost f Φ Ψ T i (Function.update vh i w) p

/-- BFY, p. 92 [level (a)]: **a sufficient condition for "v̂ is a Nash equilibrium for (9.9),
(9.10)".** Let `(u, m, v̂)` solve the system (9.5)–(9.6) of the model of Section 9.2 (its controls
are genuine Nash points of the Lagrangians), let `f₀ⁱ`, `hⁱ` be gradients of convex potentials
`Φⁱ`, `Ψⁱ` (9.7)–(9.8), with `Φⁱ` and `f₀ⁱ(x, ·)` continuous and the running costs along `v̂`
continuous in time. Then `v̂` is a Nash equilibrium of the dual game. -/
theorem nmf_dual_nash (Q : Fin N → X → (Fin N → V) → X → ℝ) (f : Fin N → X → (Fin N → V) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (hQ0 : ∀ i x v y, x ≠ y → 0 ≤ Q i x v y)
    (hQs : ∀ i x v, ∑ y, Q i x v y = 0) (Φ Ψ : Fin N → (X → ℝ) → ℝ)
    (hΦ : ∀ i, nmf_IsSubgrad (Φ i) (f₀ i)) (hΨ : ∀ i, nmf_IsSubgrad (Ψ i) (h i))
    (hΦc : ∀ i, Continuous (Φ i)) (hf₀c : ∀ i x, Continuous (f₀ i x)) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : Fin N → X → ℝ} {u : Fin N → ℝ → X → ℝ} {m : ℝ → Fin N → X → ℝ}
    {vh : Fin N → ℝ → X → V} (hs : nmf_IsSystem (nmf_basic Q f f₀ h hQ0 hQs) T m₀ u m vh)
    (hfvh : ∀ i x, ContinuousOn (fun t => f i x (nmf_ctrl vh t x)) (Icc 0 T)) :
    nmf_IsDualNash Q f Φ Ψ T m₀ vh fun i t => m t i := by
  have hNash := eq_9_19 _ hT m₀ hs.1
  refine ⟨fun i => hs.2 i, fun i w p hp hint => ?_⟩
  set M := nmf_basic Q f f₀ h hQ0 hQs with hM
  have hlaw : ∀ v q, nmf_IsDualLaw Q T (m₀ i) i v q → nmf_IsLaw M T (m₀ i) m i v q :=
    fun v q hq => hq
  have hmc : ContinuousOn (fun t => m t i) (Icc 0 T) := (hs.2 i).2.1.continuousOn
  have hpc : ContinuousOn p (Icc 0 T) := hp.2.1.continuousOn
  have hcomp : ∀ x, ContinuousOn (fun t => m t i x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn hmc
  have hpcx : ∀ x, ContinuousOn (fun t => p t x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn hpc
  have hf₀m : ∀ x, ContinuousOn (fun t => f₀ i x (m t i)) (Icc 0 T) := fun x =>
    (hf₀c i x).comp_continuousOn hmc
  have hΦp : IntervalIntegrable (fun t => Φ i (p t)) volume 0 T :=
    ((hΦc i).comp_continuousOn hpc).intervalIntegrable_of_Icc hT
  have hΦm : IntervalIntegrable (fun t => Φ i (m t i)) volume 0 T :=
    ((hΦc i).comp_continuousOn hmc).intervalIntegrable_of_Icc hT
  have hpf₀ : IntervalIntegrable (fun t => ∑ x, p t x * f₀ i x (m t i)) volume 0 T :=
    (continuousOn_finsetSum _ fun x _ => (hpcx x).mul (hf₀m x)).intervalIntegrable_of_Icc hT
  have hmf₀ : IntervalIntegrable (fun t => ∑ x, m t i x * f₀ i x (m t i)) volume 0 T :=
    (continuousOn_finsetSum _ fun x _ => (hcomp x).mul (hf₀m x)).intervalIntegrable_of_Icc hT
  have hvhrun : IntervalIntegrable (nmf_dualRun f Φ i vh fun t => m t i) volume 0 T :=
    ((continuousOn_finsetSum _ fun x _ => (hcomp x).mul (hfvh i x)).add
      ((hΦc i).comp_continuousOn hmc)).intervalIntegrable_of_Icc hT
  -- the runs of the game for fixed flows
  have hrunw : nmf_runCost M m i (Function.update vh i w) p = fun t =>
      nmf_dualRun f Φ i (Function.update vh i w) p t - Φ i (p t) +
        ∑ x, p t x * f₀ i x (m t i) := by
    funext t
    simp only [nmf_runCost, nmf_dualRun, hM, nmf_basic, mul_add, Finset.sum_add_distrib]
    ring
  have hrunvh : nmf_runCost M m i vh (fun t => m t i) = fun t =>
      nmf_dualRun f Φ i vh (fun t => m t i) t - Φ i (m t i) +
        ∑ x, m t i x * f₀ i x (m t i) := by
    funext t
    simp only [nmf_runCost, nmf_dualRun, hM, nmf_basic, mul_add, Finset.sum_add_distrib]
    ring
  have hiw : IntervalIntegrable (nmf_runCost M m i (Function.update vh i w) p) volume 0 T := by
    rw [hrunw]
    exact (hint.sub hΦp).add hpf₀
  have hivh : IntervalIntegrable (nmf_runCost M m i vh (fun t => m t i)) volume 0 T := by
    rw [hrunvh]
    exact (hvhrun.sub hΦm).add hmf₀
  have hle := hNash i w (fun t => m t i) p (hs.2 i) (hlaw _ _ hp) hivh hiw
  -- the potentials lie above their tangents at `m`
  have hpt : ∀ t, nmf_dualRun f Φ i vh (fun t => m t i) t - nmf_runCost M m i vh (fun t => m t i) t
      ≤ nmf_dualRun f Φ i (Function.update vh i w) p t -
        nmf_runCost M m i (Function.update vh i w) p t := by
    intro t
    rw [hrunw, hrunvh]
    have := hΦ i (m t i) (p t)
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    have e : ∑ x, f₀ i x (m t i) * p t x = ∑ x, p t x * f₀ i x (m t i) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e' : ∑ x, f₀ i x (m t i) * m t i x = ∑ x, m t i x * f₀ i x (m t i) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e, e'] at this
    linarith
  have hint_le := intervalIntegral.integral_mono_on hT (hvhrun.sub hivh) (hint.sub hiw)
    fun t _ => hpt t
  rw [intervalIntegral.integral_sub hvhrun hivh, intervalIntegral.integral_sub hint hiw] at hint_le
  have hterm := hΨ i (m T i) (p T)
  have hc1 : nmf_cost M T m i vh (fun t => m t i) =
      (∫ t in (0)..T, nmf_runCost M m i vh (fun t => m t i) t) + ∑ x, m T i x * h i x (m T i) :=
    rfl
  have hc2 : nmf_cost M T m i (Function.update vh i w) p =
      (∫ t in (0)..T, nmf_runCost M m i (Function.update vh i w) p t) +
        ∑ x, p T x * h i x (m T i) := rfl
  rw [hc1, hc2] at hle
  simp only [mul_sub, Finset.sum_sub_distrib] at hterm
  have e : ∑ x, h i x (m T i) * p T x = ∑ x, p T x * h i x (m T i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e' : ∑ x, h i x (m T i) * m T i x = ∑ x, m T i x * h i x (m T i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, e'] at hterm
  simp only [nmf_dualCost]
  linarith

/-- BFY, p. 92 [level (a)]: **the first-order conditions do not give a Nash equilibrium of the
dual game**: in `nmf_ceModel` (no potentials), `v̂ = 0` with law `1` is not a Nash equilibrium of
(9.9)–(9.10), although it satisfies (9.2), (9.5) and (9.6) (`nmf_foc_not_nash`). -/
theorem nmf_foc_not_dualNash {T : ℝ} (hT : 0 < T) :
    ¬ nmf_IsDualNash (fun (_ : Fin 1) (_ : Unit) _ _ => (0 : ℝ)) nmf_ceF (fun _ _ => 0)
      (fun _ _ => 0) T (fun _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 1) := by
  rintro ⟨-, h⟩
  have hlaw : nmf_IsDualLaw (fun (_ : Fin 1) (_ : Unit) _ _ => (0 : ℝ)) T 1 0
      (Function.update (fun _ _ _ => (0 : ℝ)) 0 fun _ _ => 1) (fun _ _ => 1) := by
    refine ⟨rfl, fun t _ => ?_, fun _ _ _ => zero_le_one⟩
    have h0 : BFY.FiniteStateMFG.fsm_fpField (nmf_dualGen (fun (_ : Fin 1) (_ : Unit) _ _ =>
        (0 : ℝ)) 0 (Function.update (fun _ _ _ => (0 : ℝ)) 0 fun _ _ => 1)) t
        (fun _ => 1) = 0 := by
      funext x
      simp [BFY.FiniteStateMFG.fsm_fpField, nmf_dualGen, vecMul, dotProduct]
    rw [h0]
    exact hasDerivWithinAt_const _ _ _
  have hrun : nmf_dualRun nmf_ceF (fun _ _ => 0) 0
      (Function.update (fun _ _ _ => (0 : ℝ)) 0 fun _ _ => 1) (fun _ _ => 1) = fun _ => -1 := by
    funext t
    simp [nmf_dualRun, nmf_ceF, nmf_ctrl]
  have hle := h 0 (fun _ _ => 1) (fun _ _ => 1) hlaw (by rw [hrun]; exact intervalIntegrable_const)
  simp only [nmf_dualCost, hrun] at hle
  simp [nmf_dualRun, nmf_ceF, nmf_ctrl] at hle
  linarith

/-- BFY, pp. 91–92 [level (a)]: **non-vacuity of `nmf_dual_nash`**: in the two-state example
`nmf_exModel` with the congestion potential `Φⁱ = nmf_quadPot` (gradient `f₀ⁱ(x, m) = m_x`) and
`Ψⁱ = 0`, a Nash equilibrium of the dual game exists. -/
theorem nmf_exModel_dualNash {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → Fin 2 → ℝ}
    (hm₀ : ∀ i, SargentStachurski.ContinuousTime.IsDistribution (m₀ i)) :
    ∃ vh m, nmf_IsDualNash nmf_exQ nmf_exF (fun _ => nmf_quadPot) (fun _ _ => 0) T m₀ vh m := by
  obtain ⟨u, m, vh, hs, hconst⟩ := nmf_exModel_system_exists hT hm₀
  refine ⟨vh, _, nmf_dual_nash nmf_exQ nmf_exF (fun _ x μ => μ x) (fun _ _ _ => 0) _ _
    (fun _ => nmf_quadPot) (fun _ _ => 0) (fun _ => nmf_quadPot_subgrad)
    (fun _ _ _ => by simp) (fun _ => by unfold nmf_quadPot; fun_prop)
    (fun _ x => continuous_apply x) hT hs (fun i x => ?_)⟩
  have h : (fun t => nmf_exF i x (nmf_ctrl vh t x)) = fun _ => nmf_exF i x (nmf_ctrl vh 0 x) := by
    funext t
    congr 1
    funext k
    exact hconst k t x
  rw [h]
  exact continuousOn_const

end BFY.NashMeanField
