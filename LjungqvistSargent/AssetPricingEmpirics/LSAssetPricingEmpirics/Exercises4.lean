/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Exercises1

/-!
# Exercise 14.8: a two-state Lucas tree and Modigliani–Miller

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercise 14.8,
pp. 616–617.

Log utility, `C_t = y_t`, a Markov chain `P` on a finite state space (two states in the book).

* (a) the discount factor `m(s, s') = βu′(y_{s'})/u′(y_s) = βy_s/y_{s'}` (`exercise_14_8_a`)
  and the risk-free gross return `1/∑_{s'}P(s, s')m(s, s')` (`exercise_14_8_a_riskfree`).
* (b) the tree price `p(s) = βy_s/(1 − β)` solves the Euler equation (`exercise_14_8_b`) and is
  its only solution (`exercise_14_8_b_unique`, from the contraction argument
  `ex148_homog_zero`).
* (c) the gross return on the tree is `y_{s'}/(βy_s)` (`exercise_14_8_c`).
* (d) with two states, the perpetual bond paying `η` has value `B(s) = y_sx_s`, `x` the explicit
  solution of a `2 × 2` linear system with determinant `(1 − β)(1 + β(1 − π_L − π_H)) > 0`
  (`ex148_det_pos`, `exercise_14_8_d`), unique (`exercise_14_8_d_unique`).
* (e)–(f) the equity paying `y − η` is worth `p − B`, its unique value (`exercise_14_8_e`), so
  bonds plus equity are worth the tree (Modigliani–Miller, `exercise_14_8_f`).
-/

namespace LS.AssetPricingEmpirics

variable {S : Type*} [Fintype S]

/-- LS, Exercise 14.8(a): the log-utility discount factor `m(s, s') = βy_s/y_{s'}`. -/
noncomputable def ex148_m (β : ℝ) (y : S → ℝ) (s s' : S) : ℝ := β * y s / y s'

omit [Fintype S] in
/-- LS, Exercise 14.8(a), p. 617: with `u = log`, `m(s, s') = βu′(y_{s'})/u′(y_s)`. -/
theorem exercise_14_8_a (β : ℝ) {y : S → ℝ} (hy : ∀ s, 0 < y s) (s s' : S) :
    β * (1 / y s') / (1 / y s) = ex148_m β y s s' := by
  have := (hy s).ne'
  have := (hy s').ne'
  rw [ex148_m]
  field_simp

/-- LS, Exercise 14.8(a), p. 617: the one-period risk-free bond costs `∑_{s'}P(s, s')m(s, s')`,
which is positive, so the risk-free gross return is its reciprocal. -/
theorem exercise_14_8_a_riskfree {β : ℝ} (hβ : 0 < β) {y : S → ℝ} (hy : ∀ s, 0 < y s)
    {P : S → S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1) (s : S) :
    0 < ∑ s', P s s' * ex148_m β y s s' ∧
      (1 / ∑ s', P s s' * ex148_m β y s s') * ∑ s', P s s' * ex148_m β y s s' = 1 := by
  have hpos : 0 < ∑ s', P s s' * ex148_m β y s s' := by
    obtain ⟨s', hs'⟩ : ∃ s', 0 < P s s' := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have : ∑ s', P s s' = 0 := Finset.sum_eq_zero fun s' _ => le_antisymm (h s') (hP0 s s')
      rw [hP1] at this
      exact one_ne_zero this
    refine lt_of_lt_of_le (mul_pos hs' (div_pos (mul_pos hβ (hy s)) (hy s'))) ?_
    exact Finset.single_le_sum (f := fun k => P s k * ex148_m β y s k)
      (fun k _ => mul_nonneg (hP0 s k) (div_pos (mul_pos hβ (hy s)) (hy k)).le)
      (Finset.mem_univ s')
  exact ⟨hpos, by field_simp⟩

/-- LS, Exercise 14.8(b), p. 617: `p(s) = βy_s/(1 − β)` solves
`p(s) = ∑_{s'}P(s, s')m(s, s')(p(s') + y_{s'})`. -/
theorem exercise_14_8_b {β : ℝ} (hβ : β ≠ 1) {y : S → ℝ} (hy : ∀ s, 0 < y s)
    {P : S → S → ℝ} (hP1 : ∀ s, ∑ s', P s s' = 1) (s : S) :
    β * y s / (1 - β) = ∑ s', P s s' * ex148_m β y s s' * (β * y s' / (1 - β) + y s') := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have e : ∀ s', P s s' * ex148_m β y s s' * (β * y s' / (1 - β) + y s') =
      β * y s / (1 - β) * P s s' := by
    intro s'
    have := (hy s').ne'
    rw [ex148_m]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun s' _ => e s', ← Finset.mul_sum, hP1, mul_one]

/-- A function with `g(s) = β∑_{s'}P(s, s')g(s')`, `0 ≤ β < 1`, `P` stochastic, is zero. -/
theorem ex148_homog_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {P : S → S → ℝ}
    (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1) {g : S → ℝ}
    (h : ∀ s, g s = β * ∑ s', P s s' * g s') : g = 0 := by
  rcases isEmpty_or_nonempty S with hS | hS
  · funext s; exact isEmptyElim s
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s => |g s|) Finset.univ_nonempty
  have hle : |g s₀| ≤ β * |g s₀| := by
    calc |g s₀| = β * |∑ s', P s₀ s' * g s'| := by rw [h s₀, abs_mul, abs_of_nonneg hβ0]
      _ ≤ β * ∑ s', P s₀ s' * |g s'| := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun s' _ => by rw [abs_mul, abs_of_nonneg (hP0 s₀ s')]
      _ ≤ β * ∑ s', P s₀ s' * |g s₀| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ => ?_) hβ0
          exact mul_le_mul_of_nonneg_left (hs₀ s' (Finset.mem_univ _)) (hP0 s₀ s')
      _ = β * |g s₀| := by rw [← Finset.sum_mul, hP1, one_mul]
  have h0 : |g s₀| = 0 := by
    have := abs_nonneg (g s₀)
    nlinarith
  funext s
  have := hs₀ s (Finset.mem_univ _)
  rw [h0] at this
  exact abs_nonpos_iff.1 this

/-- Two solutions of a pricing equation `f(s) = ∑_{s'}P(s, s')m(s, s')(d(s') + f(s'))` with the
log-utility `m` coincide. -/
theorem ex148_pricing_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : S → ℝ}
    (hy : ∀ s, 0 < y s) {P : S → S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (d f₁ f₂ : S → ℝ) (h₁ : ∀ s, f₁ s = ∑ s', P s s' * ex148_m β y s s' * (d s' + f₁ s'))
    (h₂ : ∀ s, f₂ s = ∑ s', P s s' * ex148_m β y s s' * (d s' + f₂ s')) : f₁ = f₂ := by
  have hg := ex148_homog_zero hβ0 hβ1 hP0 hP1 (g := fun s => (f₁ s - f₂ s) / y s) (fun s => by
    have := (hy s).ne'
    rw [h₁ s, h₂ s, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have := (hy s').ne'
    rw [ex148_m]
    field_simp
    ring)
  funext s
  have := congrFun hg s
  simp only [Pi.zero_apply, div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · exact absurd h (hy s).ne'

/-- LS, Exercise 14.8(b), p. 617: `βy_s/(1 − β)` is the only solution of the Euler equation. -/
theorem exercise_14_8_b_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : S → ℝ}
    (hy : ∀ s, 0 < y s) {P : S → S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    {p : S → ℝ} (hp : ∀ s, p s = ∑ s', P s s' * ex148_m β y s s' * (p s' + y s')) (s : S) :
    p s = β * y s / (1 - β) := by
  have := ex148_pricing_unique hβ0 hβ1 hy hP0 hP1 y p (fun s => β * y s / (1 - β))
    (fun s => by rw [hp s]; exact Finset.sum_congr rfl fun s' _ => by ring)
    (fun s => by
      rw [exercise_14_8_b hβ1.ne hy hP1 s]
      exact Finset.sum_congr rfl fun s' _ => by ring)
  exact congrFun this s

omit [Fintype S] in
/-- LS, Exercise 14.8(c), p. 617: the gross return on the tree from `s` to `s'` is
`(p(s') + y_{s'})/p(s) = y_{s'}/(βy_s)`. -/
theorem exercise_14_8_c {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : S → ℝ} (hy : ∀ s, 0 < y s)
    (s s' : S) :
    (β * y s' / (1 - β) + y s') / (β * y s / (1 - β)) = y s' / (β * y s) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have := (hy s).ne'
  have := hβ0.ne'
  field_simp
  ring

/-- The determinant `(1 − β)(1 + β(1 − π_L − π_H))` of the two-state bond system. -/
noncomputable def ex148_D (β πL πH : ℝ) : ℝ := (1 - β) * (1 + β * (1 - πL - πH))

/-- The determinant is positive for `0 ≤ β < 1` and `π_L, π_H < 1`. -/
theorem ex148_det_pos {β πL πH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL : πL < 1) (hH : πH < 1) :
    0 < ex148_D β πL πH := by
  unfold ex148_D
  apply mul_pos (by linarith)
  nlinarith

/-- LS, Exercise 14.8(d): the bond value per unit of dividend in state `L`,
`x_L = (r_L(1 − βπ_H) + β(1 − π_L)r_H)/D`, `r_L = β(π_Lη/y_L + (1 − π_L)η/y_H)`,
`r_H = β((1 − π_H)η/y_L + π_Hη/y_H)`. -/
noncomputable def ex148_xL (β πL πH η yL yH : ℝ) : ℝ :=
  (β * (πL * (η / yL) + (1 - πL) * (η / yH)) * (1 - β * πH) +
    β * (1 - πL) * (β * ((1 - πH) * (η / yL) + πH * (η / yH)))) / ex148_D β πL πH

/-- LS, Exercise 14.8(d): `x_H = ((1 − βπ_L)r_H + β(1 − π_H)r_L)/D`. -/
noncomputable def ex148_xH (β πL πH η yL yH : ℝ) : ℝ :=
  ((1 - β * πL) * (β * ((1 - πH) * (η / yL) + πH * (η / yH))) +
    β * (1 - πH) * (β * (πL * (η / yL) + (1 - πL) * (η / yH)))) / ex148_D β πL πH

/-- LS, Exercise 14.8(d): the bond value `B(s) = y_sx_s`. -/
noncomputable def ex148_B (β πL πH η yL yH : ℝ) : Fin 2 → ℝ :=
  ![yL * ex148_xL β πL πH η yL yH, yH * ex148_xH β πL πH η yL yH]

/-- LS, Exercise 14.8(d), p. 617: the perpetual risk-free bond paying `η` from `t̄ + 1` on is worth
`B(s) = y_sx_s`, which solves `B(s) = ∑_{s'}P(s, s')m(s, s')(η + B(s'))`. -/
theorem exercise_14_8_d {β πL πH yL yH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL : πL < 1)
    (hH : πH < 1) (hyL : 0 < yL) (hyH : 0 < yH) (η : ℝ) (s : Fin 2) :
    ex148_B β πL πH η yL yH s = ∑ s', ex142_P πL πH s s' * ex148_m β ![yL, yH] s s' *
      (η + ex148_B β πL πH η yL yH s') := by
  have hD := (ex148_det_pos hβ0 hβ1 hL hH).ne'
  have := hyL.ne'
  have := hyH.ne'
  rw [Fin.sum_univ_two]
  fin_cases s <;>
  · simp only [ex148_B, ex142_P, ex148_m, ex148_xL, ex148_xH]
    simp
    field_simp
    unfold ex148_D
    ring

/-- LS, Exercise 14.8(d): the bond value is the unique solution of its pricing equation. -/
theorem exercise_14_8_d_unique {β πL πH yL yH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL0 : 0 ≤ πL)
    (hL : πL < 1) (hH0 : 0 ≤ πH) (hH : πH < 1) (hyL : 0 < yL) (hyH : 0 < yH) (η : ℝ)
    {B : Fin 2 → ℝ}
    (hB : ∀ s, B s = ∑ s', ex142_P πL πH s s' * ex148_m β ![yL, yH] s s' * (η + B s')) :
    B = ex148_B β πL πH η yL yH := by
  have hy : ∀ s, 0 < (![yL, yH] : Fin 2 → ℝ) s := fun s => by fin_cases s <;> simp [hyL, hyH]
  have hP0 : ∀ s s', 0 ≤ ex142_P πL πH s s' := fun s s' => by
    fin_cases s <;> fin_cases s' <;> simp [ex142_P] <;> linarith
  have hP1 : ∀ s, ∑ s', ex142_P πL πH s s' = 1 := fun s => by
    fin_cases s <;> simp [ex142_P, Fin.sum_univ_two]
  exact ex148_pricing_unique hβ0 hβ1 hy hP0 hP1 (fun _ => η) B _ hB
    (exercise_14_8_d hβ0 hβ1 hL hH hyL hyH η)

/-- LS, Exercise 14.8(e), p. 617: equity paying `y_s − η` is worth `E(s) = p(s) − B(s)`: this
solves `E(s) = ∑_{s'}P(s, s')m(s, s')(y_{s'} − η + E(s'))`, and any solution equals it. -/
theorem exercise_14_8_e {β πL πH yL yH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL0 : 0 ≤ πL)
    (hL : πL < 1) (hH0 : 0 ≤ πH) (hH : πH < 1) (hyL : 0 < yL) (hyH : 0 < yH) (η : ℝ) :
    let p : Fin 2 → ℝ := fun s => β * (![yL, yH] : Fin 2 → ℝ) s / (1 - β)
    (∀ s, p s - ex148_B β πL πH η yL yH s = ∑ s', ex142_P πL πH s s' *
      ex148_m β ![yL, yH] s s' * ((![yL, yH] : Fin 2 → ℝ) s' - η +
        (p s' - ex148_B β πL πH η yL yH s'))) ∧
    ∀ E : Fin 2 → ℝ, (∀ s, E s = ∑ s', ex142_P πL πH s s' * ex148_m β ![yL, yH] s s' *
      ((![yL, yH] : Fin 2 → ℝ) s' - η + E s')) → ∀ s, E s = p s - ex148_B β πL πH η yL yH s := by
  intro p
  have hy : ∀ s, 0 < (![yL, yH] : Fin 2 → ℝ) s := fun s => by fin_cases s <;> simp [hyL, hyH]
  have hP0 : ∀ s s', 0 ≤ ex142_P πL πH s s' := fun s s' => by
    fin_cases s <;> fin_cases s' <;> simp [ex142_P] <;> linarith
  have hP1 : ∀ s, ∑ s', ex142_P πL πH s s' = 1 := fun s => by
    fin_cases s <;> simp [ex142_P, Fin.sum_univ_two]
  have hE : ∀ s, p s - ex148_B β πL πH η yL yH s = ∑ s', ex142_P πL πH s s' *
      ex148_m β ![yL, yH] s s' * ((![yL, yH] : Fin 2 → ℝ) s' - η +
        (p s' - ex148_B β πL πH η yL yH s')) := by
    intro s
    have h1 := exercise_14_8_b hβ1.ne hy hP1 s
    have h2 := exercise_14_8_d hβ0 hβ1 hL hH hyL hyH η s
    simp only [p]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  refine ⟨hE, fun E hE' s => ?_⟩
  exact congrFun (ex148_pricing_unique hβ0 hβ1 hy hP0 hP1 (fun s => (![yL, yH] : Fin 2 → ℝ) s - η)
    E (fun s => p s - ex148_B β πL πH η yL yH s) hE' hE) s

/-- LS, Exercise 14.8(f), p. 617: Modigliani–Miller: whatever the coupon `η`, the values of the
bonds and of the equity add up to the value of the tree, `B(s) + E(s) = βy_s/(1 − β)`. -/
theorem exercise_14_8_f {β πL πH yL yH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL0 : 0 ≤ πL)
    (hL : πL < 1) (hH0 : 0 ≤ πH) (hH : πH < 1) (hyL : 0 < yL) (hyH : 0 < yH) (η : ℝ)
    {E : Fin 2 → ℝ} (hE : ∀ s, E s = ∑ s', ex142_P πL πH s s' * ex148_m β ![yL, yH] s s' *
      ((![yL, yH] : Fin 2 → ℝ) s' - η + E s')) (s : Fin 2) :
    ex148_B β πL πH η yL yH s + E s = β * (![yL, yH] : Fin 2 → ℝ) s / (1 - β) := by
  rw [(exercise_14_8_e hβ0 hβ1 hL0 hL hH0 hH hyL hyH η).2 E hE s]
  ring

end LS.AssetPricingEmpirics
