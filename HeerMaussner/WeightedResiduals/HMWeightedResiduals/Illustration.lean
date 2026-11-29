/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The illustration `x' + x = 0`

HM, §5.2.5, pp. 241–243. The differential equation `x'(t) + x(t) = 0`, `x(0) = 1`, on
`X = [0, 2]`, with exact solution `e^{−t}`, approximated by a spectral and a finite element
collocation solution.

Proved:
* the exact solution (`ill_exact`);
* (5.13): with `x̂(t) = 1 + γ₁t + γ₂t²` the residual is `γ₁ + 2γ₂t + 1 + γ₁t + γ₂t²`
  (`eq_5_13`);
* the collocation system at `t = 1, 2` is `−1 = 2γ₁ + 3γ₂`, `−1 = 3γ₁ + 8γ₂`, with the unique
  solution `γ₁ = −5/7`, `γ₂ = 1/7` (`ill_collocation_system`, `ill_collocation_unique`);
* (5.14) and the finite element step: the midpoint condition gives
  `bᵢ = −aᵢ/(1 + (tᵢ₊₁ − tᵢ)/2)`, continuity gives `aᵢ₊₁ = aᵢ + bᵢ(tᵢ₊₁ − tᵢ)`, so
  `aᵢ₊₁ = aᵢ(1 − Δ/2)/(1 + Δ/2)` and on `I` equal elements of `[0, 2]`
  `aᵢ = ((I − 1)/(I + 1))^{i−1}` (`eq_5_14`, `ill_fe_midpoint`, `ill_fe_step`, `ill_fe_closed`);
* footnote 7 (an exercise): the cubic `1 + γ₁t + γ₂t² + γ₃t³` collocated at `t = 2/3, 4/3, 2`
  (the cubic analogue of the points `1, 2`; the book leaves the points open) has the unique
  solution `γ₁ = −85/93`, `γ₂ = 21/62`, `γ₃ = −3/62` (`ill_cubic_unique`).
-/

namespace HM.WeightedResiduals

/-- HM, p. 241: `x(t) = e^{−t}` solves `x' + x = 0` with `x(0) = 1`. -/
theorem ill_exact (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t ∧ Real.exp (-(0 : ℝ)) = 1 := by
  refine ⟨?_, by simp⟩
  have h := (hasDerivAt_neg t).exp
  simpa using h

/-- The residual (5.13) of the quadratic `x̂(t) = 1 + γ₁t + γ₂t²`. -/
noncomputable def illResidual (γ₁ γ₂ t : ℝ) : ℝ := γ₁ + 2 * γ₂ * t + 1 + γ₁ * t + γ₂ * t ^ 2

/-- **HM, (5.13)**, p. 241: with `x̂_γ(t) = γ₀ + γ₁t + γ₂t²` and `γ₀ = 1` (from `x̂(0) = 1`),
`dx̂/dt = γ₁ + 2γ₂t` and the residual `dx̂/dt + x̂` is `γ₁ + 2γ₂t + 1 + γ₁t + γ₂t²`. -/
theorem eq_5_13 (γ₀ γ₁ γ₂ t : ℝ) (h0 : γ₀ + γ₁ * 0 + γ₂ * 0 ^ 2 = 1) :
    γ₀ = 1 ∧ HasDerivAt (fun s => γ₀ + γ₁ * s + γ₂ * s ^ 2) (γ₁ + 2 * γ₂ * t) t ∧
      (γ₁ + 2 * γ₂ * t) + (γ₀ + γ₁ * t + γ₂ * t ^ 2) = illResidual γ₁ γ₂ t := by
  have hγ : γ₀ = 1 := by simpa using h0
  refine ⟨hγ, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s => γ₁ * s) (γ₁ * 1) t := (hasDerivAt_id t).const_mul γ₁
    have h2 : HasDerivAt (fun s => γ₂ * s ^ 2) (γ₂ * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul γ₂
    have h3 := (h1.const_add γ₀).add h2
    convert h3 using 1
    ring
  · rw [illResidual, hγ]
    ring

/-- HM, p. 242: the collocation conditions `R(x̂_γ, 1) = R(x̂_γ, 2) = 0` are the two equations
`−1 = 2γ₁ + 3γ₂` and `−1 = 3γ₁ + 8γ₂`. -/
theorem ill_collocation_system (γ₁ γ₂ : ℝ) :
    (illResidual γ₁ γ₂ 1 = 0 ∧ illResidual γ₁ γ₂ 2 = 0) ↔
      (-1 = 2 * γ₁ + 3 * γ₂ ∧ -1 = 3 * γ₁ + 8 * γ₂) := by
  simp only [illResidual]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- HM, p. 242: the collocation system has the unique solution `γ₁ = −5/7`, `γ₂ = 1/7`
(determinant `2·8 − 3·3 = 7`). -/
theorem ill_collocation_unique (γ₁ γ₂ : ℝ) :
    (illResidual γ₁ γ₂ 1 = 0 ∧ illResidual γ₁ γ₂ 2 = 0) ↔ (γ₁ = -5 / 7 ∧ γ₂ = 1 / 7) := by
  rw [ill_collocation_system]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- **HM, (5.14)**, p. 242: on `[tᵢ, tᵢ₊₁]` the linear piece `x̂(t) = aᵢ + bᵢ(t − tᵢ)` has
derivative `bᵢ`, so its residual is `bᵢ + aᵢ + bᵢ(t − tᵢ)`. -/
theorem eq_5_14 (a b tᵢ t : ℝ) :
    HasDerivAt (fun s => a + b * (s - tᵢ)) b t ∧
      b + (a + b * (t - tᵢ)) = b + a + b * (t - tᵢ) := by
  refine ⟨?_, by ring⟩
  have h := (((hasDerivAt_id t).sub_const tᵢ).const_mul b).const_add a
  simpa using h

/-- HM, p. 242: the residual (5.14) vanishes at the midpoint `(tᵢ + tᵢ₊₁)/2` iff
`bᵢ = −aᵢ/(1 + (tᵢ₊₁ − tᵢ)/2)` (for `tᵢ < tᵢ₊₁`). -/
theorem ill_fe_midpoint {tᵢ tᵢ₁ : ℝ} (h : tᵢ < tᵢ₁) (a b : ℝ) :
    b + a + b * ((tᵢ₁ + tᵢ) / 2 - tᵢ) = 0 ↔ b = -a / (1 + (tᵢ₁ - tᵢ) / 2) := by
  have hpos : 0 < 1 + (tᵢ₁ - tᵢ) / 2 := by linarith
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h' <;> linarith

/-- HM, pp. 242–243: joining the pieces, `x̂_{aᵢ,bᵢ}(tᵢ₊₁) = x̂_{aᵢ₊₁,bᵢ₊₁}(tᵢ₊₁)` gives
`aᵢ₊₁ = aᵢ + bᵢ(tᵢ₊₁ − tᵢ)`; with the midpoint slope this is `aᵢ₊₁ = aᵢ(1 − Δ/2)/(1 + Δ/2)`,
`Δ = tᵢ₊₁ − tᵢ`. -/
theorem ill_fe_step {Δ : ℝ} (hΔ : 0 < Δ) (a b a' b' : ℝ) (hb : b = -a / (1 + Δ / 2))
    (hjoin : a + b * Δ = a' + b' * 0) : a' = a * (1 - Δ / 2) / (1 + Δ / 2) := by
  have hpos : 0 < 1 + Δ / 2 := by linarith
  rw [hb] at hjoin
  field_simp at hjoin ⊢
  linarith

/-- The finite element levels `aᵢ` of `I` equal elements on `[0, 2]` (`Δ = 2/I`), indexed from
`a₁ = 1`: `aᵢ₊₁ = aᵢ(1 − Δ/2)/(1 + Δ/2)`. -/
noncomputable def illFE (I : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => illFE I i * (1 - (2 / I) / 2) / (1 + (2 / I) / 2)

/-- HM, pp. 242–243: on `I ≥ 1` equal elements of `[0, 2]` the levels are
`a_{i+1} = ((I − 1)/(I + 1))^i`; for the book's `I = 4`, `(3/5)^i`. -/
theorem ill_fe_closed {I : ℕ} (hI : 1 ≤ I) (i : ℕ) :
    illFE I i = (((I : ℝ) - 1) / (I + 1)) ^ i := by
  have hI' : (0 : ℝ) < I := by exact_mod_cast hI
  induction i with
  | zero => simp [illFE]
  | succ n ih =>
    rw [illFE, ih, pow_succ]
    field_simp

/-- The residual of the cubic `1 + γ₁t + γ₂t² + γ₃t³` of footnote 7. -/
noncomputable def illCubicResidual (γ₁ γ₂ γ₃ t : ℝ) : ℝ :=
  (γ₁ + 2 * γ₂ * t + 3 * γ₃ * t ^ 2) + (1 + γ₁ * t + γ₂ * t ^ 2 + γ₃ * t ^ 3)

/-- HM, p. 243, footnote 7 (exercise): the cubic spectral solution collocated at
`t = 2/3, 4/3, 2` has the unique coefficients `γ₁ = −85/93`, `γ₂ = 21/62`, `γ₃ = −3/62`
(`γ₀ = 1`). -/
theorem ill_cubic_unique (γ₁ γ₂ γ₃ : ℝ) :
    (illCubicResidual γ₁ γ₂ γ₃ (2 / 3) = 0 ∧ illCubicResidual γ₁ γ₂ γ₃ (4 / 3) = 0 ∧
        illCubicResidual γ₁ γ₂ γ₃ 2 = 0) ↔
      (γ₁ = -85 / 93 ∧ γ₂ = 21 / 62 ∧ γ₃ = -3 / 62) := by
  simp only [illCubicResidual]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end HM.WeightedResiduals
