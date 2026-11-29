/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSMatchingMechanics.DirectedSearch

/-!
# Directed search: the planner and Hosios efficiency

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.5.4, pp. 1310-1311.

The planner of one generation maximises
`zu₁ − θ₁u₁c + ∑_{i≥2} β^{i−1}{y[(1 − s)(1 − u_{i−1}) + θ_{i−1}q(θ_{i−1})u_{i−1}] + zuᵢ − θᵢuᵢc}`
subject to `uᵢ = [1 − θ_{i−1}q(θ_{i−1})]u_{i−1} + s(1 − u_{i−1})`, with multipliers
`β^{i−1}λᵢ`.

* The `θᵢ` and `uᵢ` derivatives of the Lagrangian (`dsp_foc_theta`, `dsp_foc_u`). The `uᵢ`
  derivative has `+β^iλ_{i+1}[1 − θᵢq(θᵢ) − s]`; the book prints a minus sign, which does not give
  (30.5.18): the printed condition gives (30.5.18) iff `β(1 − θq − s)λ_{i+1} = 0`
  (`dsp_printed_sign`).
* (30.5.17)-(30.5.19) (`eq_30_5_17`, `eq_30_5_18`, `eq_30_5_19`); with `D = y − λ` they give the
  equilibrium recursion with `φ = α` (`dsp_recursion`), so the planner's tightnesses are the
  equilibrium ones at `φ = α` (`dsp_planner_eq_eqm`), and (30.5.20) holds (`eq_30_5_20`).
* **Hosios**: the equilibrium tightnesses equal the planner's iff `φ = α` (`dsp_hosios`).
-/

namespace LS.MatchingMechanics

open Filter Topology LS.SearchMatchingLotteries

/-- LS, p. 1310: the derivative in `θᵢ` of the terms of the Lagrangian involving `θᵢ`,
`−β^{i−1}uᵢθc + β^i yθq(θ)uᵢ + β^iλ_{i+1}[(1 − θq(θ))uᵢ + s(1 − uᵢ) − u_{i+1}]`, is the printed
`−β^{i−1}uᵢc + β^i y[q + θq′]uᵢ − β^iλ_{i+1}[q + θq′]uᵢ`. -/
theorem dsp_foc_theta {q : ℝ → ℝ} {q' θ β c y u u' s lam' : ℝ} (i : ℕ) (hq : HasDerivAt q q' θ) :
    HasDerivAt (fun t ↦ -(β ^ (i - 1) * u * t * c) + β ^ i * y * (t * q t) * u
        + β ^ i * lam' * ((1 - t * q t) * u + s * (1 - u) - u'))
      (-(β ^ (i - 1) * u * c) + β ^ i * y * (q θ + θ * q') * u
        - β ^ i * lam' * (q θ + θ * q') * u) θ := by
  have hf : HasDerivAt (fun t ↦ t * q t) (q θ + θ * q') θ := by
    have := (hasDerivAt_id' θ).mul hq
    exact this.congr_deriv (by ring)
  have h1 := (((hasDerivAt_id' θ).const_mul (β ^ (i - 1) * u)).mul_const c).neg
  have h2 := (hf.const_mul (β ^ i * y)).mul_const u
  have h3 := ((((hf.const_sub 1).mul_const u).add_const (s * (1 - u))).sub_const u').const_mul
    (β ^ i * lam')
  exact ((h1.add h2).add h3).congr_deriv (by ring)

/-- LS, p. 1311: the derivative in `uᵢ` (`2 ≤ i ≤ T − 1`) of the terms of the Lagrangian
involving `uᵢ` is `β^{i−1}[z − θᵢc] − β^{i−1}λᵢ + β^i y[−(1 − s) + θᵢq(θᵢ)] +
β^iλ_{i+1}[1 − θᵢq(θᵢ) − s]`, with a **plus** sign on the last term. -/
theorem dsp_foc_u {β z θ c y s f lam lam' a' u' : ℝ} (i : ℕ) (x : ℝ) :
    HasDerivAt (fun u ↦ β ^ (i - 1) * (z * u - θ * u * c) + β ^ i * y * ((1 - s) * (1 - u) + f * u)
        + β ^ (i - 1) * lam * (a' - u) + β ^ i * lam' * ((1 - f) * u + s * (1 - u) - u'))
      (β ^ (i - 1) * (z - θ * c) - β ^ (i - 1) * lam + β ^ i * y * (-(1 - s) + f)
        + β ^ i * lam' * (1 - f - s)) x := by
  have h := hasDerivAt_id' x
  have h1 := ((h.const_mul z).sub ((h.const_mul θ).mul_const c)).const_mul (β ^ (i - 1))
  have h2 := ((((h.const_sub 1).const_mul (1 - s)).add (h.const_mul f))).const_mul (β ^ i * y)
  have h3 := (h.const_sub a').const_mul (β ^ (i - 1) * lam)
  have h4 := ((((h.const_mul (1 - f)).add ((h.const_sub 1).const_mul s)).sub_const u')).const_mul
    (β ^ i * lam')
  exact (((h1.add h2).add h3).add h4).congr_deriv (by ring)

/-- LS, (30.5.18), p. 1311 (printed sign): the `uᵢ` condition with the printed term
`−β^iλ_{i+1}[1 − θq − s]` solves to `λᵢ = z − θc − β(1 − θq − s)(y + λ_{i+1})`, while the correct
condition (`dsp_foc_u`) solves to (30.5.18), `λᵢ = z − θc − β(1 − θq − s)(y − λ_{i+1})`. The two
agree iff `β(1 − θq − s)λ_{i+1} = 0`. -/
theorem dsp_printed_sign {β z θ c y s f lam lam' : ℝ} (i : ℕ) (hi : 1 ≤ i) (hβ : 0 < β) :
    (β ^ (i - 1) * (z - θ * c) - β ^ (i - 1) * lam + β ^ i * y * (-(1 - s) + f)
        - β ^ i * lam' * (1 - f - s) = 0 ↔
      lam = z - θ * c - β * (1 - f - s) * (y + lam')) ∧
    (β ^ (i - 1) * (z - θ * c) - β ^ (i - 1) * lam + β ^ i * y * (-(1 - s) + f)
        + β ^ i * lam' * (1 - f - s) = 0 ↔
      lam = z - θ * c - β * (1 - f - s) * (y - lam')) ∧
    (z - θ * c - β * (1 - f - s) * (y + lam') = z - θ * c - β * (1 - f - s) * (y - lam') ↔
      β * (1 - f - s) * lam' = 0) := by
  have hp : 0 < β ^ (i - 1) := pow_pos hβ _
  have hb : β ^ i = β ^ (i - 1) * β := by rw [← pow_succ, Nat.sub_add_cancel hi]
  rw [hb]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have : β ^ (i - 1) * (lam - (z - θ * c - β * (1 - f - s) * (y + lam'))) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hp.ne'
    · linarith
  · rw [h]; ring
  · have : β ^ (i - 1) * (lam - (z - θ * c - β * (1 - f - s) * (y - lam'))) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hp.ne'
    · linarith
  · rw [h]; ring
  · linarith
  · linarith

/-- LS, (30.5.17), p. 1311: with `q + θq′ = (1 − α)q`, `uᵢ ≠ 0` and `β > 0`, the `θᵢ` condition
is `c = βq(θᵢ)(1 − α)(y − λ_{i+1})`. -/
theorem eq_30_5_17 {β c y u qθ q' θ α lam' : ℝ} (i : ℕ) (hi : 1 ≤ i) (hβ : 0 < β) (hu : u ≠ 0)
    (hel : qθ + θ * q' = (1 - α) * qθ)
    (hfoc : -(β ^ (i - 1) * u * c) + β ^ i * y * (qθ + θ * q') * u
        - β ^ i * lam' * (qθ + θ * q') * u = 0) :
    c = β * qθ * (1 - α) * (y - lam') := by
  have hp : 0 < β ^ (i - 1) := pow_pos hβ _
  have hb : β ^ i = β ^ (i - 1) * β := by rw [← pow_succ, Nat.sub_add_cancel hi]
  rw [hb, hel] at hfoc
  have : β ^ (i - 1) * u * (β * qθ * (1 - α) * (y - lam') - c) = 0 := by
    linear_combination hfoc
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hp.ne' hu)
  · linarith

/-- LS, (30.5.18), p. 1311: the (correctly signed) `uᵢ` condition is
`λᵢ = z − θᵢc − β[1 − θᵢq(θᵢ) − s](y − λ_{i+1})`. -/
theorem eq_30_5_18 {β z θ c y s f lam lam' : ℝ} (i : ℕ) (hi : 1 ≤ i) (hβ : 0 < β)
    (hfoc : β ^ (i - 1) * (z - θ * c) - β ^ (i - 1) * lam + β ^ i * y * (-(1 - s) + f)
        + β ^ i * lam' * (1 - f - s) = 0) :
    lam = z - θ * c - β * (1 - f - s) * (y - lam') :=
  ((dsp_printed_sign i hi hβ).2.1).1 hfoc

/-- LS, (30.5.19), p. 1311: the `u_T` condition `β^{T−1}[z − θ_Tc] − β^{T−1}λ_T = 0` with
`θ_T = 0` gives `λ_T = z`. -/
theorem eq_30_5_19 {β z c lam : ℝ} (T : ℕ) (hβ : 0 < β)
    (hfoc : β ^ (T - 1) * (z - 0 * c) - β ^ (T - 1) * lam = 0) : lam = z := by
  have hp : 0 < β ^ (T - 1) := pow_pos hβ _
  have : β ^ (T - 1) * (z - lam) = 0 := by linear_combination hfoc
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp.ne'
  · linarith

/-- LS, p. 1311: with `D = y − λ`, (30.5.17)-(30.5.18) give `q(θᵢ) = c/(β(1 − α)D_{i+1})` and
`Dᵢ = y − z − αcθᵢ/(1 − α) + β(1 − s)D_{i+1}`: the equilibrium surplus recursion (30.5.9) with
`φ = α`. -/
theorem dsp_recursion {β z θ c y s qθ α lam lam' : ℝ} (hβ : 0 < β) (hα : α < 1)
    (hD : 0 < y - lam') (h17 : c = β * qθ * (1 - α) * (y - lam'))
    (h18 : lam = z - θ * c - β * (1 - θ * qθ - s) * (y - lam')) :
    qθ = c / (β * (1 - α) * (y - lam')) ∧
    y - lam = y - z - α / (1 - α) * c * θ + β * (1 - s) * (y - lam') := by
  have h1 : 0 < 1 - α := by linarith
  refine ⟨by rw [h17]; field_simp, ?_⟩
  rw [h18, h17]; field_simp; ring

/-- LS, p. 1311: **the planner solves the equilibrium recursion at `φ = α`.** If the planner's
multipliers `λ(n)` and tightnesses `θ(n)` (time to retirement) satisfy `λ(0) = z`, `θ(0) = 0`,
(30.5.17) with `θ(n + 1) > 0` and (30.5.18), and `y − λ(n) > 0`, then `y − λ(n) = S(n)` and
`θ(n) = θ(n)` of the equilibrium recursion with bargaining weight `φ = α`. -/
theorem dsp_planner_eq_eqm {A α β s c y z : ℝ} {lam θ : ℕ → ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hl0 : lam 0 = z) (hθ0 : θ 0 = 0)
    (hθpos : ∀ n, 0 < θ (n + 1)) (hD : ∀ n, 0 < y - lam n)
    (h17 : ∀ n, c = β * cdq A α (θ (n + 1)) * (1 - α) * (y - lam n))
    (h18 : ∀ n, lam (n + 1) = z - θ (n + 1) * c -
      β * (1 - θ (n + 1) * cdq A α (θ (n + 1)) - s) * (y - lam n)) (n : ℕ) :
    y - lam n = dsS A α β s α c y z n ∧ θ n = dsTight A α β s α c y z n := by
  induction n with
  | zero => exact ⟨by rw [hl0]; rfl, hθ0⟩
  | succ n ih =>
    obtain ⟨hq, hrec⟩ := dsp_recursion hβ hα1 (hD n) (h17 n) (h18 n)
    have hSn : 0 < dsS A α β s α c y z n := ih.1 ▸ hD n
    have hθe : θ (n + 1) = dsTight A α β s α c y z (n + 1) :=
      (ds_theta_q hA hα0 hβ hα1 hc hSn).2.2 _ (hθpos n) (by rw [hq, ih.1])
    refine ⟨?_, hθe⟩
    rw [hrec, ih.1, hθe]
    rfl

/-- LS, (30.5.20), p. 1311: the optimal tightness satisfies
`(1 − β̃^{T−i})[y − z] = [(r + s)/((1 − α)q(θᵢ)) + (1 − β̃)α/(1 − α)·∑ β̃^jθ_{i+1+j}]c`
(the equilibrium recursion at `φ = α`, by `dsp_planner_eq_eqm`). -/
theorem eq_30_5_20 {A α β r s c y z : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ : β * (1 + r) = 1) (hα1 : α < 1) (hc : 0 < c) (n : ℕ)
    (hS : 0 < dsS A α β s α c y z n) :
    (1 - (β * (1 - s)) ^ (n + 1)) * (y - z) =
      ((r + s) / ((1 - α) * cdq A α (dsTight A α β s α c y z (n + 1))) +
        (1 - β * (1 - s)) * (α / (1 - α)) *
          ∑ j ∈ Finset.range (n + 1), (β * (1 - s)) ^ j * dsTight A α β s α c y z (n - j)) * c := by
  have h := (ds_eqm_30_5_14 (r := r) hA hα0 hβ0 hβ hα1 hc n hS).2
  have e : (r + s) / ((1 - α) * cdq A α (dsTight A α β s α c y z (n + 1))) * c =
      (r + s) * c / ((1 - α) * cdq A α (dsTight A α β s α c y z (n + 1))) := by ring
  rw [add_mul, e]
  linarith

/-- LS, p. 1311, **Hosios**: with `y > z`, the equilibrium tightnesses (bargaining weight `φ`)
coincide with the planner's (the recursion at `φ = α`) at every age iff `φ = α`. -/
theorem dsp_hosios {A α β s φ c y z : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hβ : 0 < β)
    (hφ1 : φ < 1) (hα1 : α < 1) (hc : 0 < c) (hyz : z < y) :
    (∀ n, dsTight A α β s φ c y z n = dsTight A α β s α c y z n) ↔ φ = α := by
  constructor
  · intro h
    have h1 := h 1
    change (A * β * (1 - φ) * (y - z) / c) ^ α⁻¹ = (A * β * (1 - α) * (y - z) / c) ^ α⁻¹ at h1
    have p1 : 0 < A * β * (1 - φ) * (y - z) / c := by
      have : 0 < 1 - φ := by linarith
      have : 0 < y - z := by linarith
      positivity
    have p2 : 0 < A * β * (1 - α) * (y - z) / c := by
      have : 0 < 1 - α := by linarith
      have : 0 < y - z := by linarith
      positivity
    have h2 := congrArg (fun x ↦ x ^ α) h1
    simp only [Real.rpow_inv_rpow p1.le hα0.ne', Real.rpow_inv_rpow p2.le hα0.ne'] at h2
    have hK : 0 < A * β * (y - z) / c := by
      have : 0 < y - z := by linarith
      positivity
    have : A * β * (y - z) / c * (1 - φ) = A * β * (y - z) / c * (1 - α) := by
      calc A * β * (y - z) / c * (1 - φ) = A * β * (1 - φ) * (y - z) / c := by ring
        _ = A * β * (1 - α) * (y - z) / c := h2
        _ = A * β * (y - z) / c * (1 - α) := by ring
    have := mul_left_cancel₀ hK.ne' this
    linarith
  · rintro rfl n; rfl

end LS.MatchingMechanics
