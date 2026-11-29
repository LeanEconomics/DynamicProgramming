/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumI.Planner
import LSRecursiveEquilibriumI.MarkovPerfect
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exercises of Chapter 7

Ljungqvist and Sargent (LS), Exercises 7.1–7.7, pp. 244–248: the analytic parts.

* **7.1** (competitive firm): the Bellman equation (`exercise_7_1_a`), the regulator form with
  state `[y, Y, 1]` and control `y' − y` (`exercise_7_1_b`), the exact solution at the printed
  parameters, `h₀ = 3781/39`, `h₁ = 1`, `h₂ = −361/7800` (`exercise_7_1_c`), the actual law with
  `n` firms `Y' = nh₀ + (h₁ + nh₂)Y` (`exercise_7_1_d`), the Euler equation (`exercise_7_1_e`).
* **7.2** (rational expectations): `y_t = Y_t` for all `t` iff `H` is a fixed point of `M`
  (`exercise_7_2_def`); of the printed candidates, (i) and (ii) are not equilibria and (iii) agrees
  with the exact equilibrium to the printed digits (`exercise_7_2_a`); the iterative algorithm:
  a convergent iteration of a continuous `M` stops at an equilibrium (`exercise_7_2_b`), but need
  not converge (`ree_iteration_diverges`).
* **7.3** (welfare): the planner's Bellman equation (`exercise_7_3_a`), its regulator form
  (`exercise_7_3_b`) and the comparison with 7.2: the planner's law is the equilibrium law
  (`exercise_7_3_c`).
* **7.4** (monopoly): the monopolist is the planner with curvature `2A₁`; Bellman and Euler
  equations and optimality (`exercise_7_4_a`); its law adjusts faster and its steady state
  `A₀/(2A₁)` is half the competitive one (`exercise_7_4_c`).
* **7.5** (duopoly): the definition of MPE and the Bellman and Euler equations
  (`exercise_7_5_a`, `exercise_7_5_b`).
* **7.6** (self-control): the Markov perfect equilibrium of the personalities and the recursion
  for `V_j`, `W_j` (`SCIsMPE`, `exercise_7_6_b`); `W_j` is the value of
  `u(c_{T−j}) + βu(c_{T−j+1}) + … + βʲu(c_T)` (`exercise_7_6_b_sum`): the printed last weight
  `β^{T−j}` is wrong (`exercise_7_6_b_printed_false`); with `δ = 1` the recursion is ordinary
  dynamic programming (`exercise_7_6_delta_one`); the closed-form equilibrium with log utility and
  `f(k) = k` (`exercise_7_6_log`); the commitment problem and its Bellman equations
  (`exercise_7_6_c`).
* **7.7** (equilibrium search): the Bellman equations (`SearchBellman`), the reservation-wage
  form of the decision rule (`exercise_7_7_b`), the acceptance rate (`exercise_7_7_c`), the
  recursive competitive equilibrium (`SearchRCE`) with a proved instance (`exercise_7_7_d`),
  and the law of motion keeps `U` in `[0, 1]` (`exercise_7_7_law`).

Not formalised: the Matlab computations of 7.1(c), 7.3(b), 7.4(b), 7.5(c) (the exact values of
7.1(c) are given instead).
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology MeasureTheory Matrix

/-! ## Exercise 7.1 -/

/-- LS, Exercise 7.1(a), p. 245: the firm's Bellman equation, solved by the value and policy of
`FirmProblem`. -/
theorem exercise_7_1_a {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y Y : ℝ) :
    IsGreatest (Set.range fun y' => firmReturn d A0 A1 y Y y' +
        β * firmV β d A0 A1 H0 H1 y' (lawH H0 H1 Y)) (firmV β d A0 A1 H0 H1 y Y) :=
  (eq_7_2_5 hβ0 hβ1 hd hH y Y).1

/-- The state cost of Exercise 7.1(b): `x'Rx = −(A₀y − A₁yY)` for `x = [y, Y, 1]`. -/
noncomputable def ex71R (A0 A1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, A1 / 2, -A0 / 2; A1 / 2, 0, 0; -A0 / 2, 0, 0]

/-- The transition matrix of Exercise 7.1(b). -/
noncomputable def ex71A (H0 H1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, H1, H0; 0, 0, 1]

/-- The state `x = [y, Y, 1]` of Exercise 7.1(b). -/
def ex71x (y Y : ℝ) : Fin 3 → ℝ := ![y, Y, 1]

/-- LS, Exercise 7.1(b), p. 245: the firm's problem as a discounted optimal linear regulator with
state `x = [y, Y, 1]` and control `u = y' − y`: the return is `−(x'Rx + (d/2)u²)` and the
transition is `x' = Ax + Bu`, `B = [1, 0, 0]'`. -/
theorem exercise_7_1_b (d A0 A1 H0 H1 y Y u : ℝ) :
    -(ex71x y Y ⬝ᵥ (ex71R A0 A1 *ᵥ ex71x y Y) + d / 2 * u ^ 2) =
        firmReturn d A0 A1 y Y (y + u) ∧
      ex71A H0 H1 *ᵥ ex71x y Y + u • ex71x 1 0 - u • ex71x 0 0 = ex71x (y + u) (lawH H0 H1 Y) := by
  constructor
  · simp [ex71x, ex71R, firmReturn, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;> simp [ex71x, ex71A, lawH, Matrix.vecHead, Matrix.vecTail, add_comm, mul_comm]

/-- LS, Exercise 7.1(c), p. 245: at `A₀ = 100`, `A₁ = .05`, `β = .95`, `d = 10`, `H₀ = 95.5`,
`H₁ = .95` the solution `y_{t+1} = h₀ + h₁y_t + h₂Y_t` has, exactly, `h₀ = 3781/39`, `h₁ = 1`,
`h₂ = −361/7800`. -/
theorem exercise_7_1_c (y Y : ℝ) :
    firmH 0.95 10 100 0.05 95.5 0.95 y Y = 3781 / 39 + 1 * y + (-361 / 7800) * Y := by
  simp only [firmH, firmK0, firmK2]
  norm_num
  ring

/-- LS, Exercise 7.1(d), p. 245: if `n` identical firms follow `y' = h₀ + h₁y + h₂Y`, then with
`Y = ny` the market follows `Y' = nh₀ + (h₁ + nh₂)Y`. -/
theorem exercise_7_1_d {n : ℝ} (hn : n ≠ 0) (h0 h1 h2 Y : ℝ) :
    n * (h0 + h1 * (Y / n) + h2 * Y) = n * h0 + (h1 + n * h2) * Y := by
  field_simp
  ring

/-- LS, Exercise 7.1(e), p. 245: the firm's Euler equation along its optimal path. -/
theorem exercise_7_1_e {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) (t : ℕ) :
    -d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1) - firmPath β d A0 A1 H0 H1 y0 Y0 t) +
      β * (A0 - A1 * (lawH H0 H1)^[t + 1] Y0 + d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 2) -
        firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1))) = 0 :=
  eq_7_2_7 hβ0 hβ1 hd hH y0 Y0 t

/-! ## Exercise 7.2 -/

/-- LS, Exercise 7.2, p. 245: the definition of a rational expectations equilibrium. With
`n = 1`, the firm's optimal behaviour implies `y_t = Y_t` for all `t ≥ 0` (from every
`y₀ = Y₀`) iff `H` is a fixed point of `M`. -/
theorem exercise_7_2_def (β d A0 A1 H0 H1 : ℝ) :
    (∀ Y0 : ℝ, ∀ t, firmPath β d A0 A1 H0 H1 Y0 Y0 t = (lawH H0 H1)^[t] Y0) ↔
      mapM 1 β d A0 A1 (H0, H1) = (H0, H1) := by
  have hstep : ∀ Y, Y + firmK0 β d A0 A1 H0 H1 - firmK2 β d A1 H1 * Y =
      (mapM 1 β d A0 A1 (H0, H1)).1 + (mapM 1 β d A0 A1 (H0, H1)).2 * Y := by
    intro Y; simp only [mapM]; ring
  constructor
  · intro h
    have e : ∀ Y, (mapM 1 β d A0 A1 (H0, H1)).1 + (mapM 1 β d A0 A1 (H0, H1)).2 * Y =
        H0 + H1 * Y := by
      intro Y
      have := h Y 1
      rw [firmPath_succ] at this
      simp only [firmPath, qaPath, Function.iterate_zero, id_eq, Function.iterate_one] at this
      rw [← hstep]; exact this
    have e0 := e 0
    have e1 := e 1
    simp only [mul_zero, add_zero, mul_one] at e0 e1
    ext
    · exact e0
    · simp only; linarith
  · intro hfix Y0 t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [firmPath_succ, ih, hstep, hfix, Function.iterate_succ_apply']
      rfl

/-- LS, Exercise 7.2(a), p. 245: at `A₀ = 100`, `A₁ = .05`, `β = .95`, `d = 10`, the candidates
(i) `(94.0888, .9211)` and (ii) `(93.22, .9433)` are not rational expectations equilibria, while
the equilibrium `(H₀, H₁)` (unique with `|H₁| ≤ 1`) satisfies
`.95245906270392 < H₁ < .952459062703925` and `95.08187459215 < H₀ < 95.08187459216`, in
agreement with (iii) `(95.08187459215024, .95245906270392)` to the printed precision (the
printed `H₀` is off in its last three digits). -/
theorem exercise_7_2_a :
    mapM 1 0.95 10 100 0.05 (94.0888, 0.9211) ≠ (94.0888, 0.9211) ∧
      mapM 1 0.95 10 100 0.05 (93.22, 0.9433) ≠ (93.22, 0.9433) ∧
      ∀ H : ℝ × ℝ, |H.2| ≤ 1 → mapM 1 0.95 10 100 0.05 H = H →
        (0.95245906270392 < H.2 ∧ H.2 < 0.952459062703925) ∧
          (95.08187459215 < H.1 ∧ H.1 < 95.08187459216) := by
  have hb0 : (0 : ℝ) < 0.95 := by norm_num
  have hb1 : (0.95 : ℝ) < 1 := by norm_num
  have hd : (0 : ℝ) < 10 := by norm_num
  have hA : (0 : ℝ) < 0.05 := by norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun H hH hfix => ?_⟩
  · have := (ree_iff one_pos hb0 hb1 hd hA (by norm_num [abs_le])).1 h
    norm_num [reeQuad] at this
  · have := (ree_iff one_pos hb0 hb1 hd hA (by norm_num [abs_le])).1 h
    norm_num [reeQuad] at this
  · obtain ⟨H0, H1⟩ := H
    obtain ⟨hq, e⟩ := (ree_iff one_pos hb0 hb1 hd hA hH).1 hfix
    have hb := ree_root_bracket (a := 0.95245906270392) (b := 0.952459062703925) zero_le_one hb0
      hb1 hd hA.le (by norm_num) (by norm_num) (by norm_num) (by norm_num [reeQuad])
      (by norm_num [reeQuad]) (abs_le.1 hH) hq
    simp only at hb ⊢
    refine ⟨hb, ?_⟩
    simp only at e
    rw [e]
    constructor <;> norm_num <;> linarith [hb.1, hb.2]

/-- LS, Exercise 7.2(b), p. 245: the iterative algorithm (iterate `M` from a guess) can only
stop at an equilibrium: if the iterates converge to `L` and `M` is continuous at `L`, then
`M(L) = L`. (It need not converge: `ree_iteration_diverges`.) -/
theorem exercise_7_2_b (M : ℝ × ℝ → ℝ × ℝ) (H L : ℝ × ℝ) (hM : ContinuousAt M L)
    (hconv : Tendsto (fun k => M^[k] H) atTop (𝓝 L)) : M L = L := by
  have h1 : Tendsto (fun k => M^[k + 1] H) atTop (𝓝 (M L)) := by
    have := hM.tendsto.comp hconv
    refine this.congr fun k => ?_
    simp [Function.iterate_succ_apply']
  exact tendsto_nhds_unique h1 ((tendsto_add_atTop_iff_nat 1).2 hconv)

/-! ## Exercise 7.3 -/

/-- LS, Exercise 7.3(a), p. 246: the planner's Bellman equation, solved by the value of the
equilibrium law. -/
theorem exercise_7_3_a {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hH : |H1| ≤ 1) (hfix : mapM 1 β d A0 A1 (H0, H1) = (H0, H1)) (Y : ℝ) :
    IsGreatest (Set.range fun Y' => A0 * Y - A1 / 2 * Y ^ 2 - d / 2 * (Y' - Y) ^ 2 +
        β * plannerV β d A0 A1 H0 H1 Y') (plannerV β d A0 A1 H0 H1 Y) := by
  obtain ⟨hq, e⟩ := (ree_iff one_pos hβ0 hβ1 hd hA1 hH).1 hfix
  have e' : A1 * H0 = (1 - H1) * A0 := by rw [e]; field_simp
  exact (eq_7_2_13 hβ0 hβ1 hd hA1 hH hq e' Y).1

/-- The state cost of Exercise 7.3(b): `x'Rx = −(A₀Y − A₁Y²/2)` for `x = [Y, 1]`. -/
noncomputable def ex73R (A0 A1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![A1 / 2, -A0 / 2; -A0 / 2, 0]

/-- The state `x = [Y, 1]` of Exercise 7.3(b). -/
def ex73x (Y : ℝ) : Fin 2 → ℝ := ![Y, 1]

/-- LS, Exercise 7.3(b), p. 246: the planner's problem as a regulator with state `x = [Y, 1]`
and control `u = Y' − Y`: the surplus is `−(x'Rx + (d/2)u²)` and `x' = x + Bu`,
`B = [1, 0]'`. -/
theorem exercise_7_3_b (d A0 A1 Y u : ℝ) :
    -(ex73x Y ⬝ᵥ (ex73R A0 A1 *ᵥ ex73x Y) + d / 2 * u ^ 2) =
        A0 * Y - A1 / 2 * Y ^ 2 - d / 2 * ((Y + u) - Y) ^ 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ex73x Y + u • ex73x 1 - u • ex73x 0 = ex73x (Y + u) := by
  constructor
  · simp [ex73x, ex73R, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  · funext i
    fin_cases i <;> simp [ex73x]

/-- LS, Exercise 7.3(c), p. 246: the planner's optimal law `Y_{t+1} = s₀ + s₁Y_t` is the
rational expectations equilibrium of Exercise 7.2: a linear law with `|s₁| ≤ 1` is optimal for
the planner from every `Y₀` iff it is a fixed point of `M`. -/
theorem exercise_7_3_c {β d A0 A1 s0 s1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hs : |s1| ≤ 1) :
    (∀ Y0, qaOptimal (qaF (plannerF A0 A1) (fun _ : Unit => ()) ()) d β
      (qaPath (fun _ : Unit => ()) (plannerPol s0 s1) () Y0)) ↔
      mapM 1 β d A0 A1 (s0, s1) = (s0, s1) :=
  planner_iff_ree hβ0 hβ1 hd hA1 hs

/-! ## Exercise 7.4 -/

/-- The monopolist's period return `(A₀ − A₁Y)Y` is the planner's with curvature `a = 2A₁`. -/
theorem exercise_7_4_return (A0 A1 Y : ℝ) : (A0 - A1 * Y) * Y = plannerF A0 (2 * A1) () Y := by
  simp only [plannerF]; ring

/-- The monopoly law exists: a root `H₁ ∈ (0, 1)` of `dβx² − (d(1 + β) + 2A₁β)x + d` with
`H₀ = (1 − H₁)A₀/(2A₁)`. -/
theorem monopoly_law_exists {β d A0 A1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) : ∃ H1 : ℝ, 0 < H1 ∧ H1 < 1 ∧ reeQuad 1 β d (2 * A1) H1 = 0 ∧
      2 * A1 * ((1 - H1) * A0 / (2 * A1)) = (1 - H1) * A0 := by
  obtain ⟨⟨H0, H1⟩, ⟨hH, hfix, h0, h1⟩, -⟩ :=
    ree_exists_unique (A0 := A0) (n := 2) two_pos hβ0 hβ1 hd hA1
  obtain ⟨hq, -⟩ := (ree_iff two_pos hβ0 hβ1 hd hA1 hH).1 hfix
  refine ⟨H1, h0, h1, ?_, by field_simp⟩
  simp only [reeQuad] at hq ⊢
  linear_combination hq

/-- LS, Exercise 7.4(a), p. 246: the monopolist's Bellman equation
`V(Y) = max_{Y'} {(A₀ − A₁Y)Y − .5d(Y' − Y)² + βV(Y')}` holds for the value of the law
`Y' = H₀ + H₁Y` (`H₁` the root in `(0, 1)` of `dβx² − (d(1 + β) + 2A₁β)x + d`,
`H₀ = (1 − H₁)A₀/(2A₁)`), whose paths are optimal and satisfy the Euler equation
`−d(Y' − Y) + β(A₀ − 2A₁Y' + d(Y'' − Y')) = 0`. -/
theorem exercise_7_4_a {β d A0 A1 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hH1 : 0 < H1 ∧ H1 < 1) (hq : reeQuad 1 β d (2 * A1) H1 = 0) (Y : ℝ) :
    let H0 := (1 - H1) * A0 / (2 * A1)
    IsGreatest (Set.range fun Y' => (A0 - A1 * Y) * Y - d / 2 * (Y' - Y) ^ 2 +
        β * plannerV β d A0 (2 * A1) H0 H1 Y') (plannerV β d A0 (2 * A1) H0 H1 Y) ∧
      (∀ Y0, qaOptimal (qaF (plannerF A0 (2 * A1)) (fun _ : Unit => ()) ()) d β
        (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0)) ∧
      -d * (lawH H0 H1 Y - Y) + β * (A0 - 2 * A1 * lawH H0 H1 Y +
        d * (lawH H0 H1 (lawH H0 H1 Y) - lawH H0 H1 Y)) = 0 := by
  intro H0
  have ha : 0 < 2 * A1 := by positivity
  have hH : |H1| ≤ 1 := abs_le.2 ⟨by linarith, hH1.2.le⟩
  have e : 2 * A1 * H0 = (1 - H1) * A0 := by simp only [H0]; field_simp
  refine ⟨?_, fun Y0 => planner_optimal hβ0 hβ1 hd ha hH hq e Y0,
    planner_euler_alg hq e ha.ne' Y⟩
  have h := (eq_7_2_13 hβ0 hβ1 hd ha hH hq e Y).1
  have hr : ∀ Y', A0 * Y - 2 * A1 / 2 * Y ^ 2 - d / 2 * (Y' - Y) ^ 2 +
      β * plannerV β d A0 (2 * A1) H0 H1 Y' = (A0 - A1 * Y) * Y - d / 2 * (Y' - Y) ^ 2 +
      β * plannerV β d A0 (2 * A1) H0 H1 Y' := fun Y' => by ring
  simp only [hr] at h
  exact h

/-- LS, Exercise 7.4(c), p. 246 (comparison with 7.3): the monopolist's law adjusts faster than
the competitive one (`0 < H₁ᵐ < H₁ᶜ`), and its steady state `A₀/(2A₁)` is below the competitive
steady state `A₀/A₁` (for `A₀ > 0`): the monopolist restricts output. -/
theorem exercise_7_4_c {β d A0 A1 Hm Hc : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA0 : 0 < A0) (hA1 : 0 < A1) (hm : |Hm| ≤ 1) (hqm : reeQuad 1 β d (2 * A1) Hm = 0)
    (hc : 0 < Hc ∧ Hc < 1) (hqc : reeQuad 1 β d A1 Hc = 0) :
    0 < Hm ∧ Hm < Hc ∧ A0 / (2 * A1) < A0 / A1 := by
  have hq0 : 0 < reeQuad 1 β d (2 * A1) 0 := by simp [reeQuad, hd]
  have hqHc : reeQuad 1 β d (2 * A1) Hc < 0 := by
    have : reeQuad 1 β d (2 * A1) Hc = reeQuad 1 β d A1 Hc - A1 * β * Hc := by
      simp only [reeQuad]; ring
    rw [this, hqc]
    have := mul_pos (mul_pos hA1 hβ0) hc.1
    linarith
  have hb := ree_root_bracket zero_le_one hβ0 hβ1 hd (by positivity : (0 : ℝ) ≤ 2 * A1)
    (by norm_num) hc.1.le hc.2.le hq0 hqHc (abs_le.1 hm) hqm
  refine ⟨hb.1, hb.2, ?_⟩
  rw [div_lt_div_iff_of_pos_left hA0 (by positivity) hA1]
  linarith

/-! ## Exercise 7.5 -/

/-- LS, Exercise 7.5(a), p. 246: firm `i`'s return `p_ty_{it} − .5d(y_{i,t+1} − y_{it})²` with
`p_t = A₀ − A₁(y₁ₜ + y₂ₜ)` is `duoR`, and a Markov perfect equilibrium of the industry is
`IsMPE (duoR d A₀ A₁) (duoR d A₀ A₁) β v₁ v₂ f₁ f₂`; the definition is satisfiable
(`mpe_instance`). -/
theorem exercise_7_5_a (d A0 A1 y1 y2 y1' y2' : ℝ) :
    (A0 - A1 * (y1 + y2)) * y1 - d / 2 * (y1' - y1) ^ 2 = duoR d A0 A1 y1 y2 y1' ∧
      (A0 - A1 * (y1 + y2)) * y2 - d / 2 * (y2' - y2) ^ 2 = duoR d A0 A1 y2 y1 y2' := by
  constructor
  · exact eq_7_6_3 d A0 A1 y1 y2 y1'
  · rw [add_comm y1 y2]; exact eq_7_6_3 d A0 A1 y2 y1 y2'

/-- LS, Exercise 7.5(b), p. 247: in a Markov perfect equilibrium each firm's value satisfies its
Bellman equation `v_i(y_i, y_{−i}) = max_{y'} {R_i + βv_i(y', f_{−i}(y_{−i}, y_i))}`, attained at
`f_i`, and, where `v_i` is differentiable, its Euler equation. -/
theorem exercise_7_5_b {d A0 A1 β : ℝ} {v1 v2 f1 f2 : ℝ → ℝ → ℝ}
    (h : IsMPE (duoR d A0 A1) (duoR d A0 A1) β v1 v2 f1 f2) (y1 y2 D : ℝ)
    (hD : HasDerivAt (fun y' => v1 y' (f2 y2 y1)) D (f1 y1 y2)) :
    IsGreatest (Set.range fun y' => duoR d A0 A1 y1 y2 y' + β * v1 y' (f2 y2 y1)) (v1 y1 y2) ∧
      IsGreatest (Set.range fun y' => duoR d A0 A1 y2 y1 y' + β * v2 y' (f1 y1 y2))
        (v2 y2 y1) ∧
      -d * (f1 y1 y2 - y1) + β * D = 0 :=
  ⟨(h.1 y1 y2).1, (h.2 y2 y1).1, mpe_euler h.1 y1 y2 D hD⟩

/-! ## Exercise 7.6 -/

/-- LS, Exercise 7.6(b), p. 247: the continuation values `W_j` given the decision rules
`σ_h` (`σ h` is the rule of the personality with `h` periods to go, personality `T − h`):
`W₀(k) = u(f(k))`, `W_{j+1}(k) = u(c_{j+1}(k)) + βW_j(f(k) − c_{j+1}(k))`. -/
noncomputable def scW (u f : ℝ → ℝ) (β : ℝ) (σ : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun k => u (f k)
  | j + 1 => fun k => u (σ (j + 1) k) + β * scW u f β σ j (f k - σ (j + 1) k)

/-- `V_{j+1}(k) = u(c_{j+1}(k)) + βδW_j(f(k) − c_{j+1}(k))`. -/
noncomputable def scV (u f : ℝ → ℝ) (β δ : ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) : ℝ :=
  u (σ (j + 1) k) + β * δ * scW u f β σ j (f k - σ (j + 1) k)

/-- LS, Exercise 7.6(a), p. 247: a Markov perfect equilibrium of the `T + 1` personalities, on
the states `D` with choice sets `Γ(k)`: for every personality `t = T − (j + 1) < T` and state `k`,
its rule `σ_{j+1}` chooses a feasible `c` maximising `u(c) + βδW_j(f(k) − c)`, where `W_j` is the
continuation utility (weights `1, β, β², …`) under the later personalities' rules; personality
`T` consumes `f(k)`. -/
def SCIsMPE (u f : ℝ → ℝ) (β δ : ℝ) (T : ℕ) (D : ℝ → Prop) (Γ : ℝ → Set ℝ)
    (σ : ℕ → ℝ → ℝ) : Prop :=
  ∀ j < T, ∀ k, D k → σ (j + 1) k ∈ Γ k ∧
    ∀ c ∈ Γ k, u c + β * δ * scW u f β σ j (f k - c) ≤ scV u f β δ σ j k

/-- LS, Exercise 7.6(b), p. 247: the Markov perfect equilibrium is computed by the recursion
`V_{j+1}(k) = max_c {u(c) + βδW_j(k')}`, `W_{j+1}(k) = u(c_{j+1}(k)) + βW_j(f(k) − c_{j+1}(k))`:
`σ` is an MPE iff each `σ_{j+1}` is a maximiser defining `V_{j+1}`. -/
theorem exercise_7_6_b (u f : ℝ → ℝ) (β δ : ℝ) (T : ℕ) (D : ℝ → Prop) (Γ : ℝ → Set ℝ)
    (σ : ℕ → ℝ → ℝ) :
    SCIsMPE u f β δ T D Γ σ ↔ ∀ j < T, ∀ k, D k → σ (j + 1) k ∈ Γ k ∧
      IsGreatest ((fun c => u c + β * δ * scW u f β σ j (f k - c)) '' Γ k)
        (scV u f β δ σ j k) := by
  constructor
  · intro h j hj k hk
    obtain ⟨hmem, hmax⟩ := h j hj k hk
    exact ⟨hmem, ⟨σ (j + 1) k, hmem, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact hmax c hc⟩
  · intro h j hj k hk
    obtain ⟨hmem, -, hub⟩ := h j hj k hk
    exact ⟨hmem, fun c hc => hub ⟨c, hc, rfl⟩⟩

/-- The capital path from `k` when `j` periods remain: `k_{i+1} = f(k_i) − σ_{j−i}(k_i)`. -/
noncomputable def scPath (f : ℝ → ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) : ℕ → ℝ
  | 0 => k
  | i + 1 => f (scPath f σ j k i) - σ (j - i) (scPath f σ j k i)

/-- The consumption path: `c_i = σ_{j−i}(k_i)` for `i < j`, and the last personality consumes
`c_j = f(k_j)`. -/
noncomputable def scCons (f : ℝ → ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) (i : ℕ) : ℝ :=
  if i < j then σ (j - i) (scPath f σ j k i) else f (scPath f σ j k i)

theorem scPath_succ (f : ℝ → ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) (i : ℕ) :
    scPath f σ (j + 1) k (i + 1) = scPath f σ j (f k - σ (j + 1) k) i := by
  induction i with
  | zero => simp [scPath]
  | succ i ih =>
    change f (scPath f σ (j + 1) k (i + 1)) - σ (j + 1 - (i + 1)) (scPath f σ (j + 1) k (i + 1)) =
      f (scPath f σ j (f k - σ (j + 1) k) i) - σ (j - i) (scPath f σ j (f k - σ (j + 1) k) i)
    rw [ih, show j + 1 - (i + 1) = j - i by omega]

/-- LS, Exercise 7.6(b), p. 247, **corrected**: `W_j(k)` is the value of
`u(c_{T−j}) + βu(c_{T−j+1}) + … + βʲu(c_T)` along the path generated by the rules: the weights
are `βⁱ`, `i = 0, …, j`, so the last is `βʲ`, not the printed `β^{T−j}`. -/
theorem exercise_7_6_b_sum (u f : ℝ → ℝ) (β : ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) :
    scW u f β σ j k = ∑ i ∈ Finset.range (j + 1), β ^ i * u (scCons f σ j k i) := by
  induction j generalizing k with
  | zero => simp [scW, scCons, scPath]
  | succ j ih =>
    rw [Finset.sum_range_succ']
    change u (σ (j + 1) k) + β * scW u f β σ j (f k - σ (j + 1) k) = _
    rw [ih, Finset.mul_sum]
    simp only [pow_zero, one_mul]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hc : scCons f σ (j + 1) k (i + 1) = scCons f σ j (f k - σ (j + 1) k) i := by
        simp only [scCons, scPath_succ, show (i + 1 < j + 1) = (i < j) by simp,
          show j + 1 - (i + 1) = j - i by omega]
      rw [hc, pow_succ]; ring

/-- LS, Exercise 7.6(b), p. 247, **the printed weight is false**: with `u(c) = log(1 + c)`,
`f(k) = k`, `β = 1/2`, `T = 3`, the rule `σ₁ ≡ 0` and `k = e − 1`, `W₁(k) = u(0) + βu(k) = 1/2`,
while the printed `u(c_{T−1}) + β^{T−1}u(c_T)` is `1/4`. -/
theorem exercise_7_6_b_printed_false :
    scW (fun c => Real.log (1 + c)) id (1 / 2) (fun _ _ => 0) 1 (Real.exp 1 - 1) = 1 / 2 ∧
      Real.log (1 + 0) + (1 / 2 : ℝ) ^ (3 - 1) * Real.log (1 + (Real.exp 1 - 1)) = 1 / 4 := by
  exact ⟨by simp [scW], by simp; norm_num⟩

/-- LS, Exercise 7.6, p. 247: with `δ = 1` the recursion is ordinary dynamic programming:
`V_{j+1} = W_{j+1}` (preferences are time consistent). -/
theorem exercise_7_6_delta_one (u f : ℝ → ℝ) (β : ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) :
    scV u f β 1 σ j k = scW u f β σ (j + 1) k := by
  simp [scV, scW]

/-- `log c + K log(k − c) ≤ log c* + K log(k − c*)` for `c* = k/(1 + K)`, `0 < c < k`, `K > 0`. -/
theorem sc_log_max {K k c : ℝ} (hK : 0 < K) (hc0 : 0 < c) (hck : c < k) :
    Real.log c + K * Real.log (k - c) ≤
      Real.log (k / (1 + K)) + K * Real.log (k - k / (1 + K)) := by
  have hk : 0 < k := hc0.trans hck
  set cs := k / (1 + K)
  have hcs : 0 < cs := by positivity
  have hkcs : k - cs = K * cs := by simp only [cs]; field_simp; ring
  have hkcs0 : 0 < k - cs := by rw [hkcs]; positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hc0 hcs)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < k - c) hkcs0)
  rw [Real.log_div hc0.ne' hcs.ne'] at h1
  rw [Real.log_div (by linarith) hkcs0.ne'] at h2
  have e1 : c / cs - 1 = (c - cs) / cs := by field_simp
  have e2 : (k - c) / (k - cs) - 1 = (cs - c) / (K * cs) := by rw [← hkcs]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 : K * ((cs - c) / (K * cs)) = (cs - c) / cs := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 hK.le
  rw [h3] at h4
  have h5 : (c - cs) / cs + (cs - c) / cs = 0 := by field_simp; ring
  linarith

/-- `b_j = 1 + β + … + βʲ`. -/
noncomputable def scB (β : ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), β ^ i

/-- The log-utility rules: `σ_{j+1}(k) = k/(1 + βδb_j)`, and the last personality consumes all. -/
noncomputable def scLogRule (β δ : ℝ) (h : ℕ) (k : ℝ) : ℝ :=
  if h = 0 then k else k / (1 + β * δ * scB β (h - 1))

theorem scB_pos {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) : 0 < scB β j := by
  rw [scB, Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ Finset.range j, β ^ (i + 1) :=
    Finset.sum_nonneg fun i _ => pow_nonneg hβ _
  simp only [pow_zero]
  linarith

theorem scB_succ (β : ℝ) (j : ℕ) : scB β (j + 1) = 1 + β * scB β j := by
  rw [scB, Finset.sum_range_succ', scB, Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Under the log-utility rules, `W_j(k) = a_j + b_j log k` for `k > 0`. -/
theorem sc_log_W {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (j : ℕ) :
    ∃ a : ℝ, ∀ k > 0, scW Real.log id β (scLogRule β δ) j k = a + scB β j * Real.log k := by
  induction j with
  | zero => exact ⟨0, fun k _ => by simp [scW, scB]⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih
    set K := β * δ * scB β j
    have hK : 0 < K := by have := scB_pos hβ.le j; positivity
    refine ⟨-Real.log (1 + K) + β * (a + scB β j * (Real.log K - Real.log (1 + K))),
      fun k hk => ?_⟩
    have hr : scLogRule β δ (j + 1) k = k / (1 + K) := by simp [scLogRule, K]
    have hkc : k - k / (1 + K) = k * K / (1 + K) := by field_simp; ring
    have hpos : 0 < k * K / (1 + K) := by positivity
    simp only [scW, id, hr]
    rw [hkc, ha _ hpos, Real.log_div hk.ne' (by positivity), Real.log_div (by positivity)
      (by positivity), Real.log_mul hk.ne' hK.ne', scB_succ]
    ring

/-- LS, Exercise 7.6, p. 247: **a closed-form Markov perfect equilibrium.** With `u = log`,
`f(k) = k` (cake eating), states `k > 0` and choices `c ∈ (0, k)`, the rules
`σ_{j+1}(k) = k/(1 + βδ(1 + β + … + βʲ))` form a Markov perfect equilibrium for every `T`,
`β > 0`, `δ > 0`. -/
theorem exercise_7_6_log {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (T : ℕ) :
    SCIsMPE Real.log id β δ T (fun k => 0 < k) (fun k => Set.Ioo 0 k) (scLogRule β δ) := by
  intro j _ k hk
  obtain ⟨a, ha⟩ := sc_log_W hβ hδ j
  set K := β * δ * scB β j
  have hK : 0 < K := by have := scB_pos hβ.le j; positivity
  have hr : scLogRule β δ (j + 1) k = k / (1 + K) := by simp [scLogRule, K]
  have hlt : k / (1 + K) < k := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨by rw [hr]; exact ⟨by positivity, hlt⟩, fun c hc => ?_⟩
  simp only [scV, id, hr]
  rw [ha _ (by linarith [hc.2]), ha _ (by linarith)]
  have := sc_log_max hK hc.1 hc.2
  have e : ∀ x, Real.log x + β * δ * (a + scB β j * Real.log (k - x)) =
      Real.log x + K * Real.log (k - x) + β * δ * a := fun x => by simp only [K]; ring
  rw [e, e]
  linarith

/-- The value `∑_{i<n} βⁱu(c_i) + βⁿu(f(k_n))` of a plan `c` of length `n` from `k`
(`k_{i+1} = f(k_i) − c_i`, the last period consuming `f(k_n)`). -/
noncomputable def planVal (u f : ℝ → ℝ) (β : ℝ) : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, k => u (f k)
  | n + 1, c, k => u (c 0) + β * planVal u f β n (fun i => c (i + 1)) (f k - c 0)

/-- A plan of length `n` from `k` is feasible: `c_i ∈ Γ(k_i)` for `i < n`. -/
def PlanFeasible (f : ℝ → ℝ) (Γ : ℝ → Set ℝ) : ℕ → (ℕ → ℝ) → ℝ → Prop
  | 0, _, _ => True
  | n + 1, c, k => c 0 ∈ Γ k ∧ PlanFeasible f Γ n (fun i => c (i + 1)) (f k - c 0)

/-- LS, Exercise 7.6(c), p. 248: **the commitment problem.** The time-0 person chooses a whole
plan to maximise `u(c₀) + δ∑_{j=1}^T βʲu(c_j) = u(c₀) + δβ·planVal_{T−1}`. If `J` solves the
Bellman equations `J₀(k) = u(f(k))`, `J_{n+1}(k) = max_{c ∈ Γ(k)} {u(c) + βJ_n(f(k) − c)}` and
`J⁰(k) = max_{c ∈ Γ(k)} {u(c) + βδJ_{T−1}(f(k) − c)}`, then every feasible plan's continuation
value is at most `J_n` and its commitment value at most `J⁰`. -/
theorem exercise_7_6_c {u f : ℝ → ℝ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {Γ : ℝ → Set ℝ}
    {J : ℕ → ℝ → ℝ} {J0 : ℝ → ℝ} {T : ℕ} (hJ0 : ∀ k, J 0 k = u (f k))
    (hJ : ∀ n k, IsGreatest ((fun c => u c + β * J n (f k - c)) '' Γ k) (J (n + 1) k))
    (hJT : ∀ k, IsGreatest ((fun c => u c + β * δ * J T (f k - c)) '' Γ k) (J0 k)) :
    (∀ n c k, PlanFeasible f Γ n c k → planVal u f β n c k ≤ J n k) ∧
      ∀ c k, PlanFeasible f Γ (T + 1) c k →
        u (c 0) + β * δ * planVal u f β T (fun i => c (i + 1)) (f k - c 0) ≤ J0 k := by
  have hcont : ∀ n c k, PlanFeasible f Γ n c k → planVal u f β n c k ≤ J n k := by
    intro n
    induction n with
    | zero => intro c k _; simp [planVal, hJ0]
    | succ n ih =>
      intro c k hc
      have hc' : c 0 ∈ Γ k ∧ PlanFeasible f Γ n (fun i => c (i + 1)) (f k - c 0) := hc
      have h1 := ih _ _ hc'.2
      have h2 := (hJ n k).2 ⟨c 0, hc'.1, rfl⟩
      simp only [planVal]
      nlinarith
  refine ⟨hcont, fun c k hc => ?_⟩
  have hc' : c 0 ∈ Γ k ∧ PlanFeasible f Γ T (fun i => c (i + 1)) (f k - c 0) := hc
  have h1 := hcont _ _ _ hc'.2
  have h2 : u (c 0) + β * δ * J T (f k - c 0) ≤ J0 k :=
    (hJT k).2 (Set.mem_image_of_mem (fun c => u c + β * δ * J T (f k - c)) hc'.1)
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ hδ)
  linarith

/-- The greedy plan from the Bellman maximisers `g`: `c₀ = g_n(k)`, then the plan for `n − 1`
periods from `f(k) − c₀`. -/
noncomputable def greedyPlan (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, k, 0 => g n k
  | n + 1, k, i + 1 => greedyPlan f g n (f k - g n k) i

/-- LS, Exercise 7.6(c): the plan built from the maximisers `g_n` of the Bellman equations is
feasible and attains `J_n`. -/
theorem exercise_7_6_c_attain {u f : ℝ → ℝ} {β : ℝ} {Γ : ℝ → Set ℝ} {J : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ} (hJ0 : ∀ k, J 0 k = u (f k)) (hg : ∀ n k, g n k ∈ Γ k)
    (hJ : ∀ n k, J (n + 1) k = u (g n k) + β * J n (f k - g n k)) (n : ℕ) (k : ℝ) :
    PlanFeasible f Γ n (greedyPlan f g n k) k ∧
      planVal u f β n (greedyPlan f g n k) k = J n k := by
  induction n generalizing k with
  | zero => exact ⟨trivial, by simp [planVal, hJ0]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (f k - g n k)
    have e1 : greedyPlan f g (n + 1) k 0 = g n k := rfl
    have e2 : (fun i => greedyPlan f g (n + 1) k (i + 1)) = greedyPlan f g n (f k - g n k) := rfl
    refine ⟨⟨hg n k, ?_⟩, ?_⟩
    · rw [e1, e2]; exact h1
    · change u (greedyPlan f g (n + 1) k 0) + β * planVal u f β n
        (fun i => greedyPlan f g (n + 1) k (i + 1)) (f k - greedyPlan f g (n + 1) k 0) = _
      rw [e1, e2, h2, hJ]

/-! ## Exercise 7.7 -/

/-- LS, Exercise 7.7, p. 248: unemployment compensation `c(U) = c(1/(1 + e^{−6U}) − .5)`. -/
noncomputable def cU (c U : ℝ) : ℝ := c * (1 / (1 + Real.exp (-6 * U)) - 0.5)

/-- LS, Exercise 7.7, p. 248: the law `U* = λ(1 − U) + (1 − φ(U))U`. -/
def searchLaw (lam : ℝ) (φ : ℝ → ℝ) (U : ℝ) : ℝ := lam * (1 - U) + (1 - φ U) * U

/-- LS, Exercise 7.7(a), p. 248: the Bellman equations given a perceived law `U' = Ψ(U)` and an
offer distribution `μ`: an employed worker at wage `w` has
`e(w, U) = w + β[(1 − λ)e(w, U') + λQ(U')]`, and an unemployed worker drawing `w` has
`v(w, U) = max{e(w, U), c(U) + βQ(U')}` with `Q(U) = ∫ v(w, U) dF(w)`. -/
def SearchBellman (β lam c : ℝ) (μ : Measure ℝ) (Ψ : ℝ → ℝ) (e : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) :
    Prop :=
  (∀ w U, e w U = w + β * ((1 - lam) * e w (Ψ U) + lam * Q (Ψ U))) ∧
    ∀ U, Q U = ∫ w, max (e w U) (cU c U + β * Q (Ψ U)) ∂μ

/-- LS, Exercise 7.7(a)–(b): the employed worker's value is affine in the wage with slope
`1/(1 − β(1 − λ))`, the same at every `U`: `e(w, U) = e(0, U) + w/(1 − β(1 − λ))`, for any
solution of the employed Bellman equation bounded across `U`. -/
theorem exercise_7_7_a {β lam c : ℝ} {μ : Measure ℝ} {Ψ : ℝ → ℝ} {e : ℝ → ℝ → ℝ} {Q : ℝ → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hB : SearchBellman β lam c μ Ψ e Q) (hbd : ∀ w, ∃ B, ∀ U, |e w U - e 0 U| ≤ B)
    (w U : ℝ) : e w U = e 0 U + w / (1 - β * (1 - lam)) := by
  set q := β * (1 - lam)
  have hq0 : 0 ≤ q := mul_nonneg hβ0 (by linarith)
  have hq1 : q < 1 := by
    have : q ≤ β := by simp only [q]; nlinarith
    linarith
  set D : ℝ → ℝ := fun U => e w U - e 0 U - w / (1 - q)
  have hq' : 1 - β * (1 - lam) ≠ 0 := by simp only [q] at hq1; linarith
  have hD : ∀ U, D U = q * D (Ψ U) := by
    intro U
    simp only [D, q]
    rw [hB.1 w U, hB.1 0 U]
    field_simp
    ring
  have hDn : ∀ n U, D U = q ^ n * D (Ψ^[n] U) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro U
      rw [ih, hD, Function.iterate_succ_apply', pow_succ]
      ring
  obtain ⟨B, hBd⟩ := hbd w
  have hDb : ∀ V, |D V| ≤ B + |w / (1 - q)| := fun V => by
    simp only [D]
    calc |e w V - e 0 V - w / (1 - q)| ≤ |e w V - e 0 V| + |w / (1 - q)| := abs_sub _ _
      _ ≤ _ := by linarith [hBd V]
  have hlim : Tendsto (fun n => q ^ n * (B + |w / (1 - q)|)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (B + |w / (1 - q)|)
  have hle : ∀ n, |D U| ≤ q ^ n * (B + |w / (1 - q)|) := fun n => by
    rw [hDn n U, abs_mul, abs_of_nonneg (pow_nonneg hq0 n)]
    exact mul_le_mul_of_nonneg_left (hDb _) (pow_nonneg hq0 n)
  have h0 : |D U| ≤ 0 := ge_of_tendsto' hlim hle
  have : D U = 0 := abs_nonpos_iff.1 h0
  simp only [D] at this
  linarith

/-- LS, Exercise 7.7(b), p. 248: **the unemployed worker's rule is a reservation wage**: there is
`w̄(U)` with "accept `w`" (`e(w, U) ≥ c(U) + βQ(U')`) iff `w ≥ w̄(U)`. -/
theorem exercise_7_7_b {β lam c : ℝ} {μ : Measure ℝ} {Ψ : ℝ → ℝ} {e : ℝ → ℝ → ℝ} {Q : ℝ → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hB : SearchBellman β lam c μ Ψ e Q) (hbd : ∀ w, ∃ B, ∀ U, |e w U - e 0 U| ≤ B) :
    ∃ wbar : ℝ → ℝ, ∀ w U, cU c U + β * Q (Ψ U) ≤ e w U ↔ wbar U ≤ w := by
  have hq : 0 < 1 - β * (1 - lam) := by nlinarith
  refine ⟨fun U => (1 - β * (1 - lam)) * (cU c U + β * Q (Ψ U) - e 0 U), fun w U => ?_⟩
  rw [exercise_7_7_a hβ0 hβ1 hl0 hl1 hB hbd w U]
  constructor
  · intro h
    have : cU c U + β * Q (Ψ U) - e 0 U ≤ w / (1 - β * (1 - lam)) := by linarith
    rwa [le_div_iff₀ hq, mul_comm] at this
  · intro h
    have : cU c U + β * Q (Ψ U) - e 0 U ≤ w / (1 - β * (1 - lam)) := by
      rw [le_div_iff₀ hq, mul_comm]; exact h
    linarith

/-- LS, Exercise 7.7(c), p. 248: the fraction of unemployed workers accepting an offer is
`φ(U) = μ{w ≥ w̄(U)}`, which is `1 − F(w̄(U))` when the offer distribution has no atom at
`w̄(U)`. -/
theorem exercise_7_7_c (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (hx : μ {x} = 0) :
    (μ (Set.Ici x)).toReal = 1 - (μ (Set.Iic x)).toReal := by
  have h1 : μ (Set.Ici x) = μ (Set.Ioi x) := by
    have e : Set.Ioi x = Set.Ici x \ {x} := by
      ext y
      simp only [Set.mem_Ioi, Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h.le, h.ne'⟩, fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)⟩
    rw [e, measure_sdiff_null hx]
  rw [h1, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- LS, Exercise 7.7(d), p. 248: a recursive competitive equilibrium: value functions `e`, `Q`, a
reservation wage `w̄` and a perceived law `Ψ` such that (i) given `Ψ`, `e` and `Q` solve the
Bellman equations, (ii) `w̄` is the worker's decision rule, and (iii) the actual law
`U* = λ(1 − U) + (1 − φ(U))U` with `φ(U) = μ{w ≥ w̄(U)}` equals `Ψ`. -/
def SearchRCE (β lam c : ℝ) (μ : Measure ℝ) (Ψ : ℝ → ℝ) (e : ℝ → ℝ → ℝ) (Q : ℝ → ℝ)
    (wbar : ℝ → ℝ) : Prop :=
  SearchBellman β lam c μ Ψ e Q ∧ (∀ w U, cU c U + β * Q (Ψ U) ≤ e w U ↔ wbar U ≤ w) ∧
    ∀ U, Ψ U = searchLaw lam (fun U => (μ (Set.Ici (wbar U))).toReal) U

theorem cU_le {c : ℝ} (hc : 0 ≤ c) (U : ℝ) : cU c U ≤ c / 2 := by
  have h : 1 / (1 + Real.exp (-6 * U)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-6 * U)]
  simp only [cU]
  nlinarith

/-- LS, Exercise 7.7(d): **a proved instance.** If every offer is `w₀ ≥ c/2` (`c ≥ 0`), every
unemployed worker accepts, `φ ≡ 1`, `U' = λ(1 − U)`, and with `Q = w₀/(1 − β)`,
`e(w, U) = (w + βλw₀/(1 − β))/(1 − β(1 − λ))` this is a recursive competitive equilibrium. -/
theorem exercise_7_7_d {β lam c w0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam)
    (hc : 0 ≤ c) (hw : c / 2 ≤ w0) :
    SearchRCE β lam c (Measure.dirac w0) (fun U => lam * (1 - U))
      (fun w _ => (w + β * lam * w0 / (1 - β)) / (1 - β * (1 - lam))) (fun _ => w0 / (1 - β))
      (fun U => (1 - β * (1 - lam)) * (cU c U + β * (w0 / (1 - β))) -
        β * lam * w0 / (1 - β)) := by
  have h1 : 0 < 1 - β := by linarith
  have hq : 0 < 1 - β * (1 - lam) := by nlinarith
  have he0 : (w0 + β * lam * w0 / (1 - β)) / (1 - β * (1 - lam)) = w0 / (1 - β) := by
    field_simp; ring
  have hacc : ∀ w U, cU c U + β * (w0 / (1 - β)) ≤
      (w + β * lam * w0 / (1 - β)) / (1 - β * (1 - lam)) ↔
      (1 - β * (1 - lam)) * (cU c U + β * (w0 / (1 - β))) - β * lam * w0 / (1 - β) ≤ w := by
    intro w U
    rw [le_div_iff₀ hq]
    constructor <;> intro h <;> linarith
  have hw0 : ∀ U, cU c U + β * (w0 / (1 - β)) ≤ w0 / (1 - β) := by
    intro U
    have := cU_le hc U
    have : cU c U ≤ w0 := by linarith
    have e : w0 / (1 - β) = w0 + β * (w0 / (1 - β)) := by field_simp; ring
    linarith
  refine ⟨⟨fun w U => ?_, fun U => ?_⟩, hacc, fun U => ?_⟩
  · field_simp; ring
  · simp only [integral_dirac]
    rw [he0, max_eq_left (hw0 U)]
  · have hmem : w0 ∈ Set.Ici ((1 - β * (1 - lam)) * (cU c U + β * (w0 / (1 - β))) -
        β * lam * w0 / (1 - β)) := by
      have := (hacc w0 U).1 (by rw [he0]; exact hw0 U)
      exact this
    rw [searchLaw, Measure.dirac_apply_of_mem hmem]
    simp

/-- LS, Exercise 7.7, p. 248: the law of motion maps `[0, 1]` into itself when `λ ∈ [0, 1]` and
`φ(U) ∈ [0, 1]`. -/
theorem exercise_7_7_law {lam : ℝ} {φ : ℝ → ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {U : ℝ}
    (hU : U ∈ Set.Icc (0 : ℝ) 1) (hφ : φ U ∈ Set.Icc (0 : ℝ) 1) :
    searchLaw lam φ U ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hU0, hU1⟩ := hU
  obtain ⟨hφ0, hφ1⟩ := hφ
  simp only [searchLaw, Set.mem_Icc]
  constructor <;> nlinarith [mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ 1 - U),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - φ U) hU0, mul_nonneg hφ0 hU0]

end LS.RecursiveEquilibriumI
