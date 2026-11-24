/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import HMOLGPerfectForesight.Shooting

/-!
# The exogenous-labour steady state as a linear system

Heer and Maußner (HM), §10.5.3, pp. 602–604.

With labour fixed, the stationary Euler equation (10.53b) of the Cobb–Douglas utility (10.44),
`(c̃^s)^{e}Λ_s = β(1 + g_A)^{e}φ^sR(c̃^{s+1})^{e}Λ_{s+1}` with `e = γ(1 − η) − 1` and leisure
factor `Λ_s = (1 − l^s)^{(1−γ)(1−η)}`, is linear: `c̃^s = κ_s c̃^{s+1}` with
`κ_s = (1 + g_A)[βφ^sRΛ_{s+1}/Λ_s]^{1/e}`, the printed
`κ = (1 + g_A)[βφ¹(1 + (1 − τ^k)r)]^{1/(γ(1−η)−1)}` when `l^s = l^{s+1}` (`eq_10_53b_linear`).
Substituting the budgets `c̃^s = y^s + Rã^s − (1 + g_A)ã^{s+1}` gives a linear system in
`ã², …, ã^T` (`ã¹ = ã^{T+1} = 0`).

Proved: the lifetime budget (telescoping, `exog_lifetime_budget`), and that for `R > 0`,
`1 + g_A > 0` and `κ_s > 0` the linear system has a unique solution (`exog_linear_system_unique`,
`exog_linear_system_exists`): consumption is `c̃^{s+1} = θ_s c̃¹` with `θ_s > 0`, and `c̃¹` is the
present value of income divided by `Σθ_sρ^s`, `ρ = (1 + g_A)/R`.

Departures: the system for `T = 70` has the `T − 1 = 69` Euler equations of ages `1, …, 69` in the
69 unknowns `ã², …, ã⁷⁰`, not "another 73" after the first (p. 603, `exog_equation_count`); the
flat-consumption guess `1/β = φ^s(1 + (1 − τ^k)r)` (p. 603) omits the growth factor: a flat
stationary profile requires `1 = β(1 + g_A)^{e}φ^sR` (`exog_flat_consumption`), which is the
printed condition only for `g_A = 0`.
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.53b) with exogenous labour, p. 603: for positive consumption and leisure factors,
`c^eΛ = β(1 + g)^eφRc′^eΛ′` iff `c = (1 + g)(βφRΛ′/Λ)^{1/e}c′`. -/
theorem eq_10_53b_linear {e β φ R g Λ Λ' c c' : ℝ} (he : e ≠ 0) (hβφR : 0 < β * φ * R)
    (hg : 0 < 1 + g) (hΛ : 0 < Λ) (hΛ' : 0 < Λ') (hc : 0 < c) (hc' : 0 < c') :
    c ^ e * Λ = β * (1 + g) ^ e * φ * R * c' ^ e * Λ'
      ↔ c = (1 + g) * (β * φ * R * Λ' / Λ) ^ (1 / e) * c' := by
  have hx : 0 < β * φ * R * Λ' / Λ := div_pos (mul_pos hβφR hΛ') hΛ
  have hgc : 0 < (1 + g) * c' := mul_pos hg hc'
  have key : c ^ e * Λ = β * (1 + g) ^ e * φ * R * c' ^ e * Λ'
      ↔ c ^ e = β * φ * R * Λ' / Λ * ((1 + g) * c') ^ e := by
    rw [Real.mul_rpow hg.le hc'.le]
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp
  rw [key, euler_power_iff he hx hc hgc]
  constructor <;> intro h <;> rw [h] <;> ring

/-- HM, p. 603: a flat stationary consumption profile `c̃^s = c̃^{s+1}` with equal labour at `s` and
`s + 1` satisfies (10.53b) iff `1 = β(1 + g_A)^{e}φ^sR`; the printed guess
`1/β = φ^s(1 + (1 − τ^k)r)` is the case `g_A = 0`. -/
theorem exog_flat_consumption {e β φ R g Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) :
    c ^ e * Λ = β * (1 + g) ^ e * φ * R * c ^ e * Λ ↔ 1 = β * (1 + g) ^ e * φ * R := by
  have h1 : 0 < c ^ e * Λ := mul_pos (Real.rpow_pos_of_pos hc _) hΛ
  constructor
  · intro h
    have : c ^ e * Λ * (1 - β * (1 + g) ^ e * φ * R) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 h1.ne'
    · linarith
  · intro h
    rw [← h]
    ring

/-- HM, p. 603: the printed flat-consumption guess at `g_A = 0`. -/
theorem exog_flat_consumption_no_growth {e β φ R : ℝ} (hβ : β ≠ 0) :
    1 = β * (1 + 0) ^ e * φ * R ↔ 1 / β = φ * R := by
  rw [add_zero, Real.one_rpow, mul_one]
  constructor
  · intro h; field_simp; linarith
  · intro h; field_simp at h; linarith

/-- HM, p. 603 (lifetime budget): with `c̃^s = y^s + Rã^s − Gã^{s+1}` for `s = 1, …, T` and
`ρ = G/R`, `Σ_{s=1}^{T}(y^s − c̃^s)ρ^{s−1} = R(ρ^Tã^{T+1} − ã¹)`. -/
theorem exog_lifetime_budget {T : ℕ} {R G : ℝ} (hR : R ≠ 0) {a c y : ℕ → ℝ}
    (hbud : ∀ s ∈ range T, c (s + 1) = y (s + 1) + R * a (s + 1) - G * a (s + 1 + 1)) :
    ∑ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s
      = R * ((G / R) ^ T * a (T + 1) - a 1) := by
  have e : ∀ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s
      = R * ((G / R) ^ (s + 1) * a (s + 1 + 1) - (G / R) ^ s * a (s + 1)) := by
    intro s hs
    rw [hbud s hs, pow_succ]
    field_simp
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum,
    Finset.sum_range_sub (fun s => (G / R) ^ s * a (s + 1)) T]
  simp

/-- The consumption profile implied by `c̃^s = κ_s c̃^{s+1}`: `c̃^{s+1} = θ_s c̃¹`, `θ₀ = 1`,
`θ_{s+1} = θ_s/κ_{s+1}`. -/
noncomputable def exogTheta (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => exogTheta κ s / κ (s + 1)

/-- The consumption weights `θ_s` are positive when every `κ_s > 0`. -/
theorem exogTheta_pos {κ : ℕ → ℝ} (hκ : ∀ s, 0 < κ s) (s : ℕ) : 0 < exogTheta κ s := by
  induction s with
  | zero => simp [exogTheta]
  | succ s ih => exact div_pos ih (hκ _)

/-- HM, p. 603: under the linear Euler equations, `c̃^{s+1} = θ_s c̃¹` for `s + 1 ≤ T`. -/
theorem exog_consumption_profile {T : ℕ} {κ c : ℕ → ℝ} (hκ : ∀ s, 0 < κ s)
    (heul : ∀ s ∈ range (T - 1), c (s + 1) = κ (s + 1) * c (s + 1 + 1)) :
    ∀ s ∈ range T, c (s + 1) = exogTheta κ s * c 1 := by
  intro s hs
  induction s with
  | zero => simp [exogTheta]
  | succ s ih =>
    have hsT : s + 1 < T := Finset.mem_range.1 hs
    have h := heul s (Finset.mem_range.2 (by omega))
    rw [ih (Finset.mem_range.2 (by omega))] at h
    simp only [exogTheta]
    have := (hκ (s + 1)).ne'
    field_simp
    linarith

/-- HM, §10.5.3, p. 603: the exogenous-labour linear system has at most one solution. If
`(ã, c̃)` and `(ã′, c̃′)` both satisfy the budgets for `s = 1, …, T`, the Euler equations
`c̃^s = κ_s c̃^{s+1}` (`κ_s > 0`) for `s = 1, …, T − 1`, `ã¹ = 0` and `ã^{T+1} = 0`, with `R > 0`,
`G = 1 + g_A > 0`, then they coincide. -/
theorem exog_linear_system_unique {T : ℕ} (hT : 1 ≤ T) {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    {κ a c a' c' y : ℕ → ℝ} (hκ : ∀ s, 0 < κ s)
    (hbud : ∀ s ∈ range T, c (s + 1) = y (s + 1) + R * a (s + 1) - G * a (s + 1 + 1))
    (hbud' : ∀ s ∈ range T, c' (s + 1) = y (s + 1) + R * a' (s + 1) - G * a' (s + 1 + 1))
    (heul : ∀ s ∈ range (T - 1), c (s + 1) = κ (s + 1) * c (s + 1 + 1))
    (heul' : ∀ s ∈ range (T - 1), c' (s + 1) = κ (s + 1) * c' (s + 1 + 1))
    (ha1 : a 1 = 0) (ha1' : a' 1 = 0) (haT : a (T + 1) = 0) (haT' : a' (T + 1) = 0) :
    (∀ s ∈ range T, c (s + 1) = c' (s + 1)) ∧ ∀ s, s ≤ T → a (s + 1) = a' (s + 1) := by
  have hρ : 0 < G / R := div_pos hG hR
  have hc1 : c 1 = c' 1 := by
    have l1 := exog_lifetime_budget hR.ne' hbud
    have l2 := exog_lifetime_budget hR.ne' hbud'
    rw [ha1, haT] at l1
    rw [ha1', haT'] at l2
    have p1 := exog_consumption_profile hκ heul
    have p2 := exog_consumption_profile hκ heul'
    have hS : 0 < ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s :=
      Finset.sum_pos (fun s _ => mul_pos (exogTheta_pos hκ s) (pow_pos hρ s))
        (Finset.nonempty_range_iff.2 (by omega))
    have e1 : ∑ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s
        = ∑ s ∈ range T, y (s + 1) * (G / R) ^ s
          - c 1 * ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s hs => by rw [p1 s hs]; ring
    have e2 : ∑ s ∈ range T, (y (s + 1) - c' (s + 1)) * (G / R) ^ s
        = ∑ s ∈ range T, y (s + 1) * (G / R) ^ s
          - c' 1 * ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s hs => by rw [p2 s hs]; ring
    have : (c 1 - c' 1) * ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s = 0 := by
      have z1 : R * ((G / R) ^ T * 0 - 0) = 0 := by ring
      rw [z1] at l1 l2
      linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hS.ne'
  have hc : ∀ s ∈ range T, c (s + 1) = c' (s + 1) := by
    intro s hs
    rw [exog_consumption_profile hκ heul s hs, exog_consumption_profile hκ heul' s hs, hc1]
  refine ⟨hc, ?_⟩
  intro s hs
  induction s with
  | zero => simp [ha1, ha1']
  | succ s ih =>
    have h1 := hbud s (Finset.mem_range.2 (by omega))
    have h2 := hbud' s (Finset.mem_range.2 (by omega))
    have h3 := hc s (Finset.mem_range.2 (by omega))
    have h4 := ih (by omega)
    have : G * (a (s + 1 + 1) - a' (s + 1 + 1)) = 0 := by
      rw [h4] at h1
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hG.ne'
    · linarith

/-- HM, §10.5.3, p. 603: the exogenous-labour linear system has a solution: with
`c̃¹ = Σ_s y^{s+1}ρ^s / Σ_s θ_sρ^s`, `c̃^{s+1} = θ_s c̃¹`, `ã¹ = 0` and the budgets solved forward,
all budgets and Euler equations hold and `ã^{T+1} = 0`. -/
theorem exog_linear_system_exists {T : ℕ} (hT : 1 ≤ T) {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    {κ y : ℕ → ℝ} (hκ : ∀ s, 0 < κ s) :
    ∃ a c : ℕ → ℝ, a 1 = 0 ∧ a (T + 1) = 0 ∧
      (∀ s ∈ range T, c (s + 1) = y (s + 1) + R * a (s + 1) - G * a (s + 1 + 1)) ∧
      ∀ s ∈ range (T - 1), c (s + 1) = κ (s + 1) * c (s + 1 + 1) := by
  have hρ : 0 < G / R := div_pos hG hR
  set S := ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s with hSdef
  have hS : 0 < S := Finset.sum_pos (fun s _ => mul_pos (exogTheta_pos hκ s) (pow_pos hρ s))
    (Finset.nonempty_range_iff.2 (by omega))
  set x := (∑ s ∈ range T, y (s + 1) * (G / R) ^ s) / S with hx
  let c : ℕ → ℝ := fun s => exogTheta κ (s - 1) * x
  let a : ℕ → ℝ := fun s => Nat.rec (motive := fun _ => ℝ) 0
    (fun m am => (y (m + 1) + R * am - c (m + 1)) / G) (s - 1)
  have ha1 : a 1 = 0 := rfl
  have hstep : ∀ s, a (s + 1 + 1) = (y (s + 1) + R * a (s + 1) - c (s + 1)) / G := fun s => rfl
  have hbud : ∀ s ∈ range T, c (s + 1) = y (s + 1) + R * a (s + 1) - G * a (s + 1 + 1) := by
    intro s _
    rw [hstep]
    field_simp
    ring
  refine ⟨a, c, ha1, ?_, hbud, ?_⟩
  · have l := exog_lifetime_budget hR.ne' hbud
    have e : ∑ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s = 0 := by
      have : ∑ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s
          = ∑ s ∈ range T, y (s + 1) * (G / R) ^ s - x * S := by
        rw [hSdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by simp only [c, Nat.add_sub_cancel]; ring
      rw [this, hx]
      field_simp
      ring
    rw [e, ha1] at l
    have hpow : 0 < (G / R) ^ T := pow_pos hρ T
    have : (G / R) ^ T * a (T + 1) = 0 := by
      have := l.symm
      rw [sub_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hR.ne'
      · exact h
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpow.ne'
    · exact h
  · intro s _
    simp only [c, Nat.add_sub_cancel, exogTheta]
    have := (hκ (s + 1)).ne'
    field_simp

/-- HM, p. 603 (corrected): for `T = 70` the Euler equations of ages `s = 1, …, 69` number
`69`, matching the `69` unknowns `ã², …, ã⁷⁰`; the printed `1 + 73 = 74` equations do not. -/
theorem exog_equation_count :
    (Finset.Icc 1 69).card = 69 ∧ (Finset.Icc 2 70).card = 69 ∧ 1 + 73 ≠ 69 := by
  simp

end HM.OLGPerfectForesight
