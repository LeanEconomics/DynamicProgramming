/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import HMNonlinearEquations.NewtonSystems
import HMNonlinearEquations.Broyden

/-!
# Transition paths

Heer and Maußner (HM), §10.4, pp. 579–589, and §10.5.3, pp. 598–609.

Algorithms 10.4.1 and 10.5.1 guess a path `x = {(K_t, L_t, …)}_{t=1}^{t_c}`, compute the households'
responses and aggregate them to `Φ(x) = x*`, and solve `g(x) = Φ(x) − x = 0` (p. 587, p. 608).
Proved, for any response map `Φ`:

* the equilibrium paths are exactly the roots of `g` (`transition_root_iff_fixed`);
* the linear update `x ↦ φx + (1 − φ)Φ(x)` (`φ = 0.8` on p. 586, `ψ = 0.9` on p. 609) has the
  same fixed points for `φ ≠ 1` (`transition_linear_update_fixed_iff`);
* the Newton update (15.13) on `g` has exactly the roots of `g` as fixed points where the Jacobian
  is invertible (`transition_newton_fixed_iff`, using `HM.NonlinearEquations.newtonMap`);
* Broyden's update satisfies the secant condition along the step (`transition_broyden_secant`,
  from `HM.NonlinearEquations.eq_15_14`);
* the initial Jacobian `I_{300} ⊗ J_ss` of p. 608 (and Ludwig's diagonal initialisation of p. 588)
  is block diagonal across periods (`transition_kronecker_block_diagonal`) and inverts blockwise,
  `(I ⊗ J_ss)^{−1} = I ⊗ J_ss^{−1}` (`transition_kronecker_inverse`);
* an unexpected policy change at `t = 1` leaves `K_1 = K_0`: every cohort's `k^s_1` was chosen at
  `t = 0` under the old steady-state policy (p. 587, `transition_unexpected_K1`).

Departure (p. 584): the first guess `(K⁰₂₀, K⁰₂₁, …) = (0.663, 0.667, …)` should read
`(0.0663, 0.0667, …)`; the linear interpolation between `K₀ = 0.0590` and `K₂₁ = 0.0667` gives
`K₂₀ ∈ (0.0663, 0.0664)` (`transition_initial_guess`).
-/

namespace HM.OLGPerfectForesight

open Matrix
open scoped Kronecker

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- HM, Algorithm 10.4.1, Step 5, and p. 587: the transition residual `g(x) = Φ(x) − x`, where
`Φ(x)` aggregates the household responses to the guessed path `x`. -/
def transGap {X : Type*} [AddCommGroup X] (Φ : X → X) (x : X) : X := Φ x - x

/-- HM, p. 587: a path is an equilibrium (`Φ(x) = x`) iff it solves `g(x) = 0`. -/
theorem transition_root_iff_fixed {X : Type*} [AddCommGroup X] (Φ : X → X) (x : X) :
    transGap Φ x = 0 ↔ Φ x = x := sub_eq_zero

/-- HM, p. 586: the linear update `x ↦ φx + (1 − φ)Φ(x)`. -/
def transLinearUpdate (φ : ℝ) (Φ : E → E) (x : E) : E := φ • x + (1 - φ) • Φ x

/-- HM, p. 586 and p. 609: for `φ ≠ 1` the fixed points of the linear update are the
equilibrium paths. -/
theorem transition_linear_update_fixed_iff {φ : ℝ} (hφ : φ ≠ 1) (Φ : E → E) (x : E) :
    transLinearUpdate φ Φ x = x ↔ Φ x = x := by
  unfold transLinearUpdate
  have h1 : (1 - φ) ≠ 0 := sub_ne_zero.2 (Ne.symm hφ)
  constructor
  · intro h
    have : (1 - φ) • (Φ x - x) = 0 := by
      rw [smul_sub]
      have e : x = φ • x + (1 - φ) • x := by rw [← add_smul]; simp
      calc (1 - φ) • Φ x - (1 - φ) • x
          = (φ • x + (1 - φ) • Φ x) - (φ • x + (1 - φ) • x) := by abel
        _ = 0 := by rw [h, ← e, sub_self]
    rcases smul_eq_zero.1 this with h2 | h2
    · exact absurd h2 h1
    · exact sub_eq_zero.1 h2
  · intro h
    rw [h, ← add_smul]
    simp

/-- HM, p. 587 and (15.13): where the Jacobian `J(x)` of `g` is invertible, the Newton update
`x − J(x)^{−1}g(x)` fixes `x` iff `g(x) = 0`. -/
theorem transition_newton_fixed_iff {g : E → E} {J : E → E →L[ℝ] E} {x : E}
    (hJ : (J x).IsInvertible) : HM.NonlinearEquations.newtonMap g J x = x ↔ g x = 0 := by
  unfold HM.NonlinearEquations.newtonMap
  obtain ⟨e, he⟩ := hJ
  rw [← he, ContinuousLinearMap.inverse_equiv]
  constructor
  · intro h
    have h0 : e.symm (g x) = 0 := sub_eq_self.1 h
    have : g x = e (e.symm (g x)) := (e.apply_symm_apply _).symm
    rw [this, h0, map_zero]
  · intro h
    rw [h, map_zero, sub_zero]

/-- HM, pp. 588 and 608 (Broyden's update, §15.3.2): the updated Jacobian approximation maps the
step `w = x^{i+1} − x^i` to the observed change `y = g(x^{i+1}) − g(x^i)`. -/
theorem transition_broyden_secant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {x x' : Fin n → ℝ}
    (hw : x' - x ≠ 0) (g : (Fin n → ℝ) → Fin n → ℝ) :
    HM.NonlinearEquations.broydenUpdate A (x' - x) (g x' - g x) *ᵥ (x' - x) = g x' - g x :=
  HM.NonlinearEquations.eq_15_14 A hw _

/-- HM, p. 608 (and p. 588): the initial Jacobian `I_m ⊗ J_ss` (periods `t` × variables) is block
diagonal: the guess for period `t′` has no effect on the residual of period `t ≠ t′`, and within a
period it is the steady-state Jacobian. -/
theorem transition_kronecker_block_diagonal {m k : ℕ} (Jss : Matrix (Fin k) (Fin k) ℝ)
    (t t' : Fin m) (i j : Fin k) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Jss) (t, i) (t', j) = if t = t' then Jss i j else 0 := by
  rw [kronecker_apply, one_apply]
  split_ifs <;> simp

/-- HM, p. 608: the Kronecker initial Jacobian inverts blockwise,
`(I_m ⊗ J_ss)^{−1} = I_m ⊗ J_ss^{−1}`, so the first Broyden step needs only the inverse of the
`5 × 5` steady-state Jacobian. -/
theorem transition_kronecker_inverse {m k : ℕ} (Jss : Matrix (Fin k) (Fin k) ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Jss)⁻¹ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Jss⁻¹ := by
  rw [inv_kronecker, inv_one]

/-- HM, p. 587: an unexpected policy change at `t = 1`. In the old steady state `k̄¹ = 0` and the
old policy maps `k̄^s ↦ k̄^{s+1}`; at `t = 1` newborns hold `k¹₁ = 0` and every other cohort holds
what it chose at `t = 0` from `k̄^s` under the old policy. Then `Σ_s k^s_1 = Σ_s k̄^s`, so
`K_1 = K_0 = K̄`. -/
theorem transition_unexpected_K1 {T : ℕ} {kbar k1 : ℕ → ℝ} {pol : ℕ → ℝ → ℝ} (hbar1 : kbar 1 = 0)
    (hpol : ∀ s, pol s (kbar s) = kbar (s + 1)) (hk11 : k1 1 = 0)
    (hk1 : ∀ s, k1 (s + 1 + 1) = pol (s + 1) (kbar (s + 1))) :
    ∑ s ∈ Finset.range T, k1 (s + 1) = ∑ s ∈ Finset.range T, kbar (s + 1) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s with _ | s
  · rw [hk11, hbar1]
  · rw [hk1, hpol]

/-- HM, p. 584 (corrected): linear interpolation `K_t = K₀ + (t/21)(K₂₁ − K₀)` between the old
steady state `K₀ = 0.0590` and the new one `K₂₁ = 0.0667` (p. 582) gives
`K₂₀ ∈ (0.0663, 0.0664)`: the printed `0.663` is off by a factor of ten. -/
theorem transition_initial_guess :
    (0.0663 : ℝ) < 0.0590 + 20 / 21 * (0.0667 - 0.0590) ∧
      (0.0590 : ℝ) + 20 / 21 * (0.0667 - 0.0590) < 0.0664 := by
  norm_num

/-- HM, pp. 579, 590 and footnote 48, p. 608: the transition unknowns number `2 × 20 = 40` in
Example 10.4.1 and `5 × 300 = 1500` in §10.5; the oldest household alive in period 1 of the
70-period model is born in `t = −68`. -/
theorem transition_dimensions :
    Fintype.card (Fin 20 × Fin 2) = 40 ∧ Fintype.card (Fin 300 × Fin 5) = 1500 ∧
      (-68 : ℤ) + 70 - 1 = 1 := by
  simp

end HM.OLGPerfectForesight
