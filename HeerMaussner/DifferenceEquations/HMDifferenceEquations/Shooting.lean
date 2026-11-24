/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferenceEquations.LinearStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Boundary value problems and shooting

HM, §16.2.3, pp. 854–856.

**The example `x'' + x = 0`.** In the book's first-order form `z′ = [0 1; −1 0]z`, `z = (x, y)`,
`y = x′` (`IsOscSol`):
* `sin` and `cos` solve the equation (`isOscSol_sin`, `isOscSol_cos`), every solution is
  `x(t) = x(0)cos t + x′(0)sin t` (`oscSol_eq`), so solutions are determined by `z(0)`
  (`oscSol_unique`) and `sin` is the only solution with `x(0) = 0`, `x′(0) = 1` (`ivp_sin`).
* **Correction.** The book's boundary value problem `x(0) = 1`, `x(π) = −1` does not determine
  `cos`: every `cos t + c sin t` solves it (`bvp_printed_not_unique`). Its system version
  `z₁(0) = 0`, `z₁(π) = −1` has no solution at all (`bvp_printed_system_no_solution`). A boundary
  value problem that does determine `cos` is `x(0) = 1`, `x(π/2) = 0` (`bvp_cos_unique`).

**Shooting** for `x_t = f(x_{t−1})` (16.4):
* forward shooting: `x₀` meets the terminal condition iff the residual `fᵀ(x₀) − x_T` vanishes
  (`shoot_residual_eq_zero_iff`);
* backward iteration with an inverse `g = f⁻¹` from `x_T` gives a path of (16.4) ending at `x_T`
  (`backward_path_solves`, `backward_path_terminal`), and cannot start at the fixed point, where
  it stays put (`backward_from_fixed`);
* **reverse shooting along the saddle path** (p. 856): for a `2 × 2` system `A = MΛM⁻¹` with
  `|λ₁| < 1 ≤ |λ₂|` and `T⁻¹ = M⁻¹ = (tᵢⱼ)`, the perturbation `(dK, dC)` converges to zero iff
  `t₂₁dK + t₂₂dC = 0` (`saddle_2x2_tendsto_iff`), i.e. `dC = −(t₂₁/t₂₂)dK` (`saddle_slope`).
-/

namespace HM.DifferenceEquations

open Filter Topology Matrix Real
open scoped Matrix

/-! ### The example `x'' + x = 0` -/

/-- HM, p. 855: `(x, y)` solves the first-order system `x′ = y`, `y′ = −x` (that is,
`x'' + x = 0` with `y = x′`). -/
def IsOscSol (x y : ℝ → ℝ) : Prop := ∀ t, HasDerivAt x (y t) t ∧ HasDerivAt y (-x t) t

/-- HM, p. 855: `sin` satisfies `x'' + x = 0`. -/
theorem isOscSol_sin : IsOscSol sin cos := fun t => ⟨hasDerivAt_sin t, hasDerivAt_cos t⟩

/-- HM, p. 855: `cos` satisfies `x'' + x = 0`. -/
theorem isOscSol_cos : IsOscSol cos (fun t => -sin t) := fun t =>
  ⟨hasDerivAt_cos t, (hasDerivAt_sin t).neg⟩

/-- Solutions with zero initial values vanish (the energy `x² + y²` is constant). -/
theorem oscSol_zero {x y : ℝ → ℝ} (h : IsOscSol x y) (hx : x 0 = 0) (hy : y 0 = 0) :
    ∀ t, x t = 0 ∧ y t = 0 := by
  have hE : ∀ t, HasDerivAt (fun s => x s ^ 2 + y s ^ 2) 0 t := fun t => by
    have := ((h t).1.pow 2).add ((h t).2.pow 2)
    convert this using 1
    simp only [Nat.cast_ofNat]
    ring
  have hconst : ∀ t, x t ^ 2 + y t ^ 2 = x 0 ^ 2 + y 0 ^ 2 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  intro t
  have := hconst t
  rw [hx, hy] at this
  constructor <;> nlinarith [sq_nonneg (x t), sq_nonneg (y t)]

/-- HM, p. 855: every solution of `x'' + x = 0` is `x(t) = x(0)cos t + x′(0)sin t`. -/
theorem oscSol_eq {x y : ℝ → ℝ} (h : IsOscSol x y) (t : ℝ) :
    x t = x 0 * cos t + y 0 * sin t ∧ y t = -x 0 * sin t + y 0 * cos t := by
  set u := fun s => x s - (x 0 * cos s + y 0 * sin s)
  set v := fun s => y s - (-x 0 * sin s + y 0 * cos s)
  have huv : IsOscSol u v := fun s => by
    refine ⟨((h s).1.sub (((hasDerivAt_cos s).const_mul (x 0)).add
      ((hasDerivAt_sin s).const_mul (y 0)))).congr_deriv (by simp only [v]; ring),
      ((h s).2.sub ((((hasDerivAt_sin s).const_mul (-x 0))).add
      ((hasDerivAt_cos s).const_mul (y 0)))).congr_deriv (by simp only [u]; ring)⟩
  have h0 := oscSol_zero huv (by simp [u]) (by simp [v])
  constructor
  · have := (h0 t).1; simp only [u] at this; linarith
  · have := (h0 t).2; simp only [v] at this; linarith

/-- HM, p. 855: a solution is determined by its initial value `z(0) = (x(0), x′(0))`. -/
theorem oscSol_unique {x y x' y' : ℝ → ℝ} (h : IsOscSol x y) (h' : IsOscSol x' y')
    (hx : x 0 = x' 0) (hy : y 0 = y' 0) : x = x' ∧ y = y' := by
  refine ⟨funext fun t => ?_, funext fun t => ?_⟩
  · rw [(oscSol_eq h t).1, (oscSol_eq h' t).1, hx, hy]
  · rw [(oscSol_eq h t).2, (oscSol_eq h' t).2, hx, hy]

/-- HM, p. 855: "`sin(t)` is the only function that satisfies the initial conditions `x(0) = 0`
and `x′(0) = 1`" (initial condition `z(0) = (0, 1)′`). -/
theorem ivp_sin {x y : ℝ → ℝ} (h : IsOscSol x y) (hx : x 0 = 0) (hy : y 0 = 1) : x = sin :=
  (oscSol_unique h isOscSol_sin (by simp [hx]) (by simp [hy])).1

/-- HM, p. 855, **correction**: the boundary value problem `x(0) = 1`, `x(π) = −1` does not
single out `cos`: every `cos t + c sin t` solves `x'' + x = 0` and satisfies both boundary
conditions, and `cos + sin ≠ cos`. -/
theorem bvp_printed_not_unique (c : ℝ) :
    IsOscSol (fun t => cos t + c * sin t) (fun t => -sin t + c * cos t) ∧
      cos 0 + c * sin 0 = 1 ∧ cos π + c * sin π = -1 ∧
      (fun t => cos t + 1 * sin t) ≠ cos := by
  refine ⟨fun t => ⟨((hasDerivAt_cos t).add ((hasDerivAt_sin t).const_mul c)).congr_deriv
      (by ring), ((hasDerivAt_sin t).neg.add ((hasDerivAt_cos t).const_mul c)).congr_deriv
      (by ring)⟩, by simp, by simp, fun hc => ?_⟩
  have := congrFun hc (π / 2)
  simp at this

/-- HM, p. 855, **correction**: the printed system boundary condition `z₁(0) = 0`, `z₁(π) = −1`
has no solution (`x(0) = 0` forces `x = x′(0) sin`, so `x(π) = 0`). -/
theorem bvp_printed_system_no_solution {x y : ℝ → ℝ} (h : IsOscSol x y) (hx : x 0 = 0) :
    x π ≠ -1 := by
  rw [(oscSol_eq h π).1, hx]
  simp

/-- A boundary value problem that does determine `cos`: `x(0) = 1`, `x(π/2) = 0`. -/
theorem bvp_cos_unique {x y : ℝ → ℝ} (h : IsOscSol x y) (h0 : x 0 = 1) (h1 : x (π / 2) = 0) :
    x = cos := by
  have hy : y 0 = 0 := by
    have := (oscSol_eq h (π / 2)).1
    rw [h1, h0] at this
    simpa using this.symm
  funext t
  rw [(oscSol_eq h t).1, h0, hy]
  ring

/-! ### Forward and backward shooting -/

variable {E : Type*}

/-- HM, p. 855: the forward-shooting residual `fᵀ(x₀) − x_T`. -/
def shootResidual [AddGroup E] (f : E → E) (T : ℕ) (xT x₀ : E) : E := f^[T] x₀ - xT

/-- HM, p. 855: the initial value `x₀` meets the terminal condition iff the forward-shooting
residual is zero. -/
theorem shoot_residual_eq_zero_iff [AddGroup E] (f : E → E) (T : ℕ) (xT x₀ : E) :
    shootResidual f T xT x₀ = 0 ↔ f^[T] x₀ = xT := sub_eq_zero

/-- HM, p. 855: backward iteration `x_t = f⁻¹(x_{t+1})` from `x_T`: the path
`x_t = g^{T−t}(x_T)` (`g = f⁻¹`) solves `x_{t+1} = f(x_t)` for `t < T`. -/
theorem backward_path_solves (f g : E → E) (hfg : ∀ x, f (g x) = x) (T : ℕ) (xT : E) {t : ℕ}
    (ht : t < T) : f (g^[T - t] xT) = g^[T - (t + 1)] xT := by
  rw [show T - t = (T - (t + 1)) + 1 by omega, Function.iterate_succ_apply', hfg]

/-- The backward path ends at the terminal value. -/
theorem backward_path_terminal (g : E → E) (T : ℕ) (xT : E) : g^[T - T] xT = xT := by simp

/-- HM, p. 856: "backward iterations cannot start at the fixed point `x*` since
`x* = f⁻¹(x*)`": started at `x*` they stay there. -/
theorem backward_from_fixed (f g : E → E) (hgf : ∀ x, g (f x) = x) {xs : E} (hfix : f xs = xs)
    (t : ℕ) : g^[t] xs = xs := by
  have hg : g xs = xs := by
    have := hgf xs
    rwa [hfix] at this
  exact Function.iterate_fixed hg t

/-! ### Reverse shooting along the saddle path -/

/-- HM, p. 856: for a `2 × 2` saddle `A = MΛM⁻¹`, `Λ = diag(λ₁, λ₂)`, `|λ₁| < 1 ≤ |λ₂|`, with
`M⁻¹ = (tᵢⱼ)`, a perturbation `(dK, dC)` of the stationary point converges to zero under `A` iff
`t₂₁dK + t₂₂dC = 0`. -/
theorem saddle_2x2_tendsto_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsUnit M.det) (l1 l2 : ℝ)
    (h1 : |l1| < 1) (h2 : 1 ≤ |l2|) (dK dC : ℝ) :
    Tendsto (fun t : ℕ => ((M * diagonal ![l1, l2] * M⁻¹) ^ t) *ᵥ ![dK, dC]) atTop (𝓝 0) ↔
      M⁻¹ 1 0 * dK + M⁻¹ 1 1 * dC = 0 := by
  rw [diag_similar_tendsto_iff M hM]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    exact h.2 h2
  · intro h
    exact ⟨fun h' => absurd h' (not_le.2 h1), fun _ => h⟩

/-- HM, p. 856: the tangent to the saddle path is `dC = −(t₂₁/t₂₂)dK`, when `t₂₂ ≠ 0`. -/
theorem saddle_slope (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsUnit M.det) (l1 l2 : ℝ)
    (h1 : |l1| < 1) (h2 : 1 ≤ |l2|) (ht : M⁻¹ 1 1 ≠ 0) (dK dC : ℝ) :
    Tendsto (fun t : ℕ => ((M * diagonal ![l1, l2] * M⁻¹) ^ t) *ᵥ ![dK, dC]) atTop (𝓝 0) ↔
      dC = -(M⁻¹ 1 0 / M⁻¹ 1 1) * dK := by
  rw [saddle_2x2_tendsto_iff M hM l1 l2 h1 h2]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

end HM.DifferenceEquations
