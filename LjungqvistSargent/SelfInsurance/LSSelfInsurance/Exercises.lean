/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSelfInsurance.PeriodicEndowment
import LSSelfInsurance.IIDDivergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exercises 17.1–17.5

Ljungqvist and Sargent (LS), Chapter 17 exercises, pp. 779–783.

* **Exercise 17.1** (`y_t = λ^t`, `β(1 + r) = 1`). Part I (no borrowing): for `λ < 1` constant
  consumption `(1 − β)/(1 − βλ)` with debt `b_t = (λ^t − 1)/(1 − βλ) ≤ 0` is optimal
  (`exercise_17_1_a`); for `1 < λ < 1/β` consumption equals income and `b_t = 0`
  (`exercise_17_1_b`). Part II (natural limits): `b̄_t = λ^t/(1 − βλ)` (`exercise_17_1_c`); for
  either `λ` the constant `(1 − β)/(1 − βλ)` is optimal with `b_t = (λ^t − 1)/(1 − βλ) ≤ b̄_t`
  (`exercise_17_1_de`, `exercise_17_1_de_optimal`).
* **Exercise 17.2** (log utility, two random dates). With `y₁` known from `t = 1` on, the
  continuation plan is constant, `c_t = y₁ + rs` (`exercise_17_2_tail`), so the date-0 problem
  is `max_s log(y₀ − s) + (1/r) E log(y₁ + rs)`. For `y₀ = 2` the saving is the positive root of
  `r(r + 1)s² + (r + 2 − π)s − 2(1 − π) = 0` (`exercise_17_2_b`); for `y₀ = 1` the constraint
  binds, `s = 0` (`exercise_17_2_c`); the limit distribution of `u'(c_t)` is non-degenerate
  (`exercise_17_2_d`), because income is not "sufficiently stochastic": `x_t` is constant from
  `t = 1` on (`exercise_17_2_e`). Part (a) (the tree) is a drawing.
* **Exercise 17.3**: the natural debt limit `(1 + r)⁻¹ b_{t+1} ≤ y₁/r` (`exercise_17_3_a`), its
  asset form (`exercise_17_3_b`), and divergence (`exercise_17_3_c`, for every debt limit
  tighter than the natural one). Part (d) is open-ended and not formalised.
* **Exercise 17.4** (quadratic utility, negatively correlated random walks). Aggregate endowment
  is constant (`exercise_17_4_endowment`); the equal-weight Pareto allocation splits it equally
  (`exercise_17_4_b`); expected endowments are constant, so the complete-markets budget holds at
  constant consumption (`exercise_17_4_c`); with incomplete markets the no-trade guess is
  verified with `R_t = β⁻¹`, `b_{it} = 0`: each household's Euler equation holds
  (`exercise_17_4_d`, from `E_t ε_{t+1} = 0`, `exercise_17_4_d_increment`).
* **Exercise 17.5** (CRRA, lognormal growth, `μ = γσ²/2`): `E(y_{t+1}/y_t)^{−γ} = 1`
  (`exercise_17_5_a`), so `b_{t+1} = 0`, `c_t = y_t` satisfies the Euler equation and the budget
  (`exercise_17_5_a_euler`): there is no precautionary saving (part c). Part (b) is discussion.

**Departures.** Exercise 17.2 is solved by reducing to the date-0 saving choice with optimal
continuation; the optimality of the constant continuation is proved among positive plans (log
utility). In Exercise 17.4(d) "verify" is the Euler equation, budget, and bond-market clearing;
Exercise 17.3(c) is proved for every borrowing limit strictly tighter than the natural one
(Miao's model needs `b < y₁/r`).
-/

open Filter Topology MeasureTheory ProbabilityTheory

namespace LS.SelfInsurance

/-! ### Exercise 17.1 -/

theorem ex17_1_sav_a {β lam : ℝ} (hβ : 0 < β) (hbl : β * lam < 1) (t : ℕ) :
    nbSav β 1 (fun t => lam ^ t) (fun _ => (1 - β) / (1 - β * lam)) t =
      β * (1 - lam ^ (t + 1)) / (1 - β * lam) := by
  have h1 : 1 - β * lam ≠ 0 := by linarith
  have hb : β ≠ 0 := hβ.ne'
  induction t with
  | zero => simp only [nbSav]; field_simp; ring
  | succ t ih =>
    rw [nb_sav_succ, ih]
    field_simp
    ring

/-- LS, Exercise 17.1(a), p. 780: with the no-borrowing constraint and `0 < λ < 1`, constant
consumption `(1 − β)/(1 − βλ)` is optimal, and debt is `b_t = (λ^t − 1)/(1 − βλ) ≤ 0` (the
constraint never binds). -/
theorem exercise_17_1_a (u du : ℝ → ℝ)
    (htan : ∀ c, 0 < c → ∀ x, 0 ≤ x → u x ≤ u c + du c * (x - c))
    (hdu : StrictAntiOn du (Set.Ioi 0)) (hdu0 : ∀ c, 0 < c → 0 < du c) {β lam : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hl0 : 0 < lam) (hl1 : lam < 1) :
    nbOptimal β 1 (fun t => lam ^ t) u (fun _ => (1 - β) / (1 - β * lam)) ∧
      ∀ t, lam ^ t - nbAssets β 1 (fun t => lam ^ t) (fun _ => (1 - β) / (1 - β * lam)) t =
        (lam ^ t - 1) / (1 - β * lam) ∧ (lam ^ t - 1) / (1 - β * lam) ≤ 0 := by
  have hbl : β * lam < 1 := by nlinarith
  have h1 : 0 < 1 - β * lam := by linarith
  have hsav := ex17_1_sav_a hβ hbl
  have hpl : ∀ t, lam ^ t ≤ 1 := fun t => pow_le_one₀ hl0.le hl1.le
  have hs0 : ∀ t, 0 ≤ β * (1 - lam ^ (t + 1)) / (1 - β * lam) := fun t =>
    div_nonneg (mul_nonneg hβ.le (by linarith [hpl (t + 1)])) h1.le
  have hc : 0 < (1 - β) / (1 - β * lam) := div_pos (by linarith) h1
  refine ⟨nb_sufficiency_tan u du htan hdu hdu0 hβ (fun t => ⟨hc.le, by rw [hsav]; exact hs0 t⟩)
    (fun _ => hc) (fun _ => le_rfl) (fun t h => absurd h (lt_irrefl _)) ?_, fun t => ⟨?_, ?_⟩⟩
  · have hlim : Tendsto (fun t : ℕ => β ^ t * (β / (1 - β * lam))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (β / (1 - β * lam))
      rwa [zero_mul] at this
    refine squeeze_zero (fun t => by rw [hsav]; exact mul_nonneg (pow_pos hβ t).le (hs0 t))
      (fun t => ?_) hlim
    rw [hsav]
    have hle : β * (1 - lam ^ (t + 1)) / (1 - β * lam) ≤ β / (1 - β * lam) :=
      div_le_div_of_nonneg_right (by nlinarith [pow_pos hl0 (t + 1)]) h1.le
    have := mul_le_mul_of_nonneg_left hle (pow_pos hβ t).le
    linarith
  · simp only [nbAssets, hsav]
    field_simp
    ring
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hpl t]) h1.le

/-- LS, Exercise 17.1(b), p. 780: with the no-borrowing constraint and `1 < λ < 1/β`, the
consumer consumes his income, `c_t = λ^t`, holds no assets (`b_{t+1} = 0`), and this is
optimal. -/
theorem exercise_17_1_b (u du : ℝ → ℝ)
    (htan : ∀ c, 0 < c → ∀ x, 0 ≤ x → u x ≤ u c + du c * (x - c))
    (hdu : StrictAntiOn du (Set.Ioi 0)) (hdu0 : ∀ c, 0 < c → 0 < du c) {β lam : ℝ}
    (hβ : 0 < β) (hl1 : 1 < lam) :
    nbOptimal β 1 (fun t => lam ^ t) u (fun t => lam ^ t) ∧
      ∀ t, nbSav β 1 (fun t => lam ^ t) (fun t => lam ^ t) t = 0 := by
  have hsav : ∀ t, nbSav β 1 (fun t => lam ^ t) (fun t => lam ^ t) t = 0 := fun t => by
    induction t with
    | zero => simp [nbSav]
    | succ t ih => rw [nb_sav_succ, ih]; ring
  refine ⟨nb_sufficiency_tan u du htan hdu hdu0 hβ (fun t => ⟨(pow_pos (by linarith) t).le,
    (hsav t).ge⟩) (fun t => pow_pos (by linarith) t)
    (fun t => pow_le_pow_right₀ hl1.le (Nat.le_succ t)) (fun t _ => hsav t) ?_, hsav⟩
  simp only [hsav, mul_zero]
  exact tendsto_const_nhds

/-- LS, Exercise 17.1(c), p. 780: the natural borrowing limits are `b̄_t = λ^t/(1 − βλ)`. -/
theorem exercise_17_1_c {β lam : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hbl : β * lam < 1) (t : ℕ) :
    nlDebtLimit β (fun t => lam ^ t) t = lam ^ t / (1 - β * lam) := by
  unfold nlDebtLimit
  have : ∀ j : ℕ, β ^ j * lam ^ (t + j) = lam ^ t * (β * lam) ^ j := fun j => by
    rw [pow_add, mul_pow]; ring
  rw [tsum_congr this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hbl]
  field_simp

/-- LS, Exercise 17.1(d)–(e), p. 780: under the natural limits, for either `λ < 1` or
`1 < λ < 1/β`, the constant consumption level is `(1 − β)/(1 − βλ)`, the debt
`b_t = (λ^t − 1)/(1 − βλ)` (with `b₀ = 0`) satisfies the budget with equality and stays below
the natural limit. -/
theorem exercise_17_1_de {β lam : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hbl : β * lam < 1) :
    nlConstCons β (fun t => lam ^ t) = (1 - β) / (1 - β * lam) ∧
      (lam ^ 0 - 1) / (1 - β * lam) = 0 ∧
      (∀ t, (1 - β) / (1 - β * lam) + (lam ^ t - 1) / (1 - β * lam) =
        β * ((lam ^ (t + 1) - 1) / (1 - β * lam)) + lam ^ t) ∧
      ∀ t, (lam ^ t - 1) / (1 - β * lam) ≤ nlDebtLimit β (fun t => lam ^ t) t := by
  have h1 : 0 < 1 - β * lam := by linarith
  refine ⟨?_, by simp, fun t => ?_, fun t => ?_⟩
  · unfold nlConstCons
    have := exercise_17_1_c hβ hl0 hbl 0
    unfold nlDebtLimit at this
    simp only [zero_add, pow_zero, one_div] at this
    rw [this]; ring
  · field_simp; ring
  · rw [exercise_17_1_c hβ hl0 hbl t]
    exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- LS, Exercise 17.1(d)–(e), p. 780: the constant plan is optimal among all plans `c' ≥ 0`
satisfying the present-value budget, for any utility with a supergradient at the constant
level. -/
theorem exercise_17_1_de_optimal (u : ℝ → ℝ) {m β lam : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (c' : ℕ → ℝ)
    (htan : ∀ x, 0 ≤ x → u x ≤ u ((1 - β) / (1 - β * lam)) + m * (x - (1 - β) / (1 - β * lam)))
    (hm : 0 ≤ m) (hl0 : 0 < lam) (hbl : β * lam < 1) (hc' : ∀ t, 0 ≤ c' t)
    (hcs : Summable fun t => β ^ t * c' t) (hus : Summable fun t => β ^ t * u (c' t))
    (hpv : ∑' t, β ^ t * c' t ≤ ∑' t, β ^ t * lam ^ t) :
    ∑' t, β ^ t * u (c' t) ≤ u ((1 - β) / (1 - β * lam)) / (1 - β) := by
  have hc := (exercise_17_1_de hβ hl0 hbl).1
  rw [← hc] at htan ⊢
  have h := nl_constant_optimal_tan u hβ.le hβ1 (fun t => lam ^ t) c' htan hm hc' hcs hus hpv
  rw [← h.2]
  exact h.1

/-! ### Exercise 17.2 -/

/-- LS, Exercise 17.2, p. 780: from date `1` on income is constant at `y₁`; with assets
`a₁ = (1 + r)s + y₁` the constant plan `c = y₁ + rs` keeps savings at `s` forever and is
optimal (log utility, among positive plans). -/
theorem exercise_17_2_tail {β y1 s : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hy1 : 0 < y1) (hs : 0 ≤ s) :
    (∀ t, nbSav β (β⁻¹ * s + y1) (fun _ => y1) (fun _ => y1 + (β⁻¹ - 1) * s) t = s) ∧
      ∀ c', nbFeasible β (β⁻¹ * s + y1) (fun _ => y1) c' → (∀ t, 0 < c' t) →
        ¬ nbImproves β Real.log (fun _ => y1 + (β⁻¹ - 1) * s) c' := by
  have hsav : ∀ t, nbSav β (β⁻¹ * s + y1) (fun _ => y1) (fun _ => y1 + (β⁻¹ - 1) * s) t = s :=
    fun t => by
      induction t with
      | zero => simp only [nbSav]; ring
      | succ t ih => rw [nb_sav_succ, ih]; ring
  have hβi : 1 < β⁻¹ := one_lt_inv_iff₀.2 ⟨hβ, hβ1⟩
  have hc : 0 < y1 + (β⁻¹ - 1) * s := by nlinarith
  refine ⟨hsav, fun c' hfeas' hpos => ?_⟩
  refine nb_no_improve hβ (fun t => ⟨hc.le, by rw [hsav]; exact hs⟩) Real.log
    (fun _ => (y1 + (β⁻¹ - 1) * s)⁻¹) (fun _ => (inv_pos.2 hc).le) (fun _ => le_rfl)
    (fun t h => absurd h (lt_irrefl _)) ?_ c' hfeas' (fun t => ?_)
  · simp only [hsav]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const s |>.congr
      (fun t => rfl) |> fun h => by simpa using h
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (hpos t) hc)
    rw [Real.log_div (hpos t).ne' hc.ne'] at h1
    have : c' t / (y1 + (β⁻¹ - 1) * s) - 1 = (y1 + (β⁻¹ - 1) * s)⁻¹ *
        (c' t - (y1 + (β⁻¹ - 1) * s)) := by rw [div_sub_one hc.ne', div_eq_inv_mul]
    linarith

/-- The date-0 objective of Exercise 17.2 given income `y₀` and saving `s`:
`log(y₀ − s) + (1/r)[π log(2 + rs) + (1 − π) log(1 + rs)]` (`β/(1 − β) = 1/r`). -/
noncomputable def ex17_2_F (r p y0 s : ℝ) : ℝ :=
  Real.log (y0 - s) + r⁻¹ * (p * Real.log (2 + r * s) + (1 - p) * Real.log (1 + r * s))

theorem ex17_2_log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a ≤ Real.log b + (a - b) / b := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have : a / b - 1 = (a - b) / b := by field_simp
  linarith

/-- The concavity bound: `F(s) ≤ F(s*) + (s − s*)F'(s*)` with
`F'(s*) = −1/(y₀ − s*) + π/(2 + rs*) + (1 − π)/(1 + rs*)`. -/
theorem ex17_2_F_le {r p y0 s s0 : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (hs0 : 0 ≤ s0) (hy : s < y0) (hy0 : s0 < y0) :
    ex17_2_F r p y0 s ≤ ex17_2_F r p y0 s0 +
      (s - s0) * (-(1 / (y0 - s0)) + p / (2 + r * s0) + (1 - p) / (1 + r * s0)) := by
  have h1 := ex17_2_log_tangent (a := y0 - s) (b := y0 - s0) (by linarith) (by linarith)
  have h2 := ex17_2_log_tangent (a := 2 + r * s) (b := 2 + r * s0) (by positivity) (by positivity)
  have h3 := ex17_2_log_tangent (a := 1 + r * s) (b := 1 + r * s0) (by positivity) (by positivity)
  have hb2 : 0 < 2 + r * s0 := by positivity
  have hb3 : 0 < 1 + r * s0 := by positivity
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have e2 : r⁻¹ * (p * Real.log (2 + r * s)) ≤
      r⁻¹ * (p * (Real.log (2 + r * s0) + (2 + r * s - (2 + r * s0)) / (2 + r * s0))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hp0) hri.le
  have e3 : r⁻¹ * ((1 - p) * Real.log (1 + r * s)) ≤
      r⁻¹ * ((1 - p) * (Real.log (1 + r * s0) + (1 + r * s - (1 + r * s0)) / (1 + r * s0))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by linarith)) hri.le
  have key : r⁻¹ * (p * ((2 + r * s - (2 + r * s0)) / (2 + r * s0))) +
      r⁻¹ * ((1 - p) * ((1 + r * s - (1 + r * s0)) / (1 + r * s0))) +
      (y0 - s - (y0 - s0)) / (y0 - s0) =
      (s - s0) * (-(1 / (y0 - s0)) + p / (2 + r * s0) + (1 - p) / (1 + r * s0)) := by
    have : y0 - s0 ≠ 0 := by linarith
    field_simp
    ring
  unfold ex17_2_F
  nlinarith [key, e2, e3, h1]

/-- LS, Exercise 17.2(b), p. 780: with `y₀ = 2` the optimal saving is
`s* = (−B + √(B² + 4AC))/(2A)`, `A = r(r + 1)`, `B = r + 2 − π`, `C = 2(1 − π)`, the positive
root of `As² + Bs − C = 0`; `0 < s* < 2`, the Euler equation
`1/(2 − s*) = π/(2 + rs*) + (1 − π)/(1 + rs*)` holds, and `s*` maximises the date-0 objective
over `[0, 2)`. Consumption is `c₀ = 2 − s*` and `c_t = y₁ + rs*` for `t ≥ 1`. -/
theorem exercise_17_2_b {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    let A := r * (r + 1)
    let B := r + 2 - p
    let C := 2 * (1 - p)
    let s := (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
    0 < s ∧ s < 2 ∧ 1 / (2 - s) = p / (2 + r * s) + (1 - p) / (1 + r * s) ∧
      ∀ s' ∈ Set.Ico (0 : ℝ) 2, ex17_2_F r p 2 s' ≤ ex17_2_F r p 2 s := by
  intro A B C s
  have hA : 0 < A := by positivity
  have hB : 0 < B := by simp only [B]; linarith
  have hC : 0 < C := by simp only [C]; linarith
  have hD : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  have hsq := Real.sq_sqrt hD
  have hsqrt0 := Real.sqrt_nonneg (B ^ 2 + 4 * A * C)
  have hgt : B < Real.sqrt (B ^ 2 + 4 * A * C) :=
    (Real.lt_sqrt hB.le).2 (by nlinarith [mul_pos hA hC])
  have hroot : A * s ^ 2 + B * s - C = 0 := by
    have e : A * s ^ 2 + B * s - C =
        (Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 - B ^ 2 - 4 * A * C) / (4 * A) := by
      simp only [s]
      field_simp
      ring
    rw [e, hsq]
    ring
  have hs0 : 0 < s := div_pos (by linarith) (by positivity)
  have hs2 : s < 2 := by
    have hq2 : 0 < A * 2 ^ 2 + B * 2 - C := by simp only [A, B, C]; nlinarith
    by_contra hge
    push Not at hge
    nlinarith
  have hb2 : 0 < 2 + r * s := by positivity
  have hb3 : 0 < 1 + r * s := by positivity
  have heul : 1 / (2 - s) = p / (2 + r * s) + (1 - p) / (1 + r * s) := by
    have h2s : 2 - s ≠ 0 := by linarith
    rw [div_add_div _ _ hb2.ne' hb3.ne', div_eq_div_iff h2s (by positivity)]
    simp only [A, B, C] at hroot
    nlinarith [hroot]
  refine ⟨hs0, hs2, heul, fun s' hs' => ?_⟩
  have h := ex17_2_F_le hr hp0.le hp1.le hs'.1 hs0.le hs'.2 hs2
  have hz : -(1 / (2 - s)) + p / (2 + r * s) + (1 - p) / (1 + r * s) = 0 := by
    rw [heul]; ring
  rw [hz, mul_zero, add_zero] at h
  exact h

/-- LS, Exercise 17.2(c), p. 780: with `y₀ = 1` the no-borrowing constraint binds: `s = 0`
maximises the date-0 objective over `[0, 1)`, so `c₀ = 1` and `c_t = y₁` for `t ≥ 1`. -/
theorem exercise_17_2_c {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, ex17_2_F r p 1 s ≤ ex17_2_F r p 1 0 := by
  intro s hs
  have h := ex17_2_F_le hr hp0.le hp1.le hs.1 le_rfl hs.2 one_pos
  have hz : -(1 / (1 - 0)) + p / (2 + r * 0) + (1 - p) / (1 + r * 0) = -(p / 2) := by ring
  rw [hz] at h
  nlinarith [hs.1]

/-- LS, Exercise 17.2(d), p. 781: for `t ≥ 1`, `u'(c_t) = 1/(y₁ + rs)` takes the two distinct
positive values `1/(2 + rs)` (probability `π`) and `1/(1 + rs)` (probability `1 − π`): the
limiting distribution of marginal utility is non-degenerate (with `s = s*` if `y₀ = 2`, `s = 0`
if `y₀ = 1`). -/
theorem exercise_17_2_d {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    0 < (2 + r * s)⁻¹ ∧ 0 < (1 + r * s)⁻¹ ∧ (2 + r * s)⁻¹ ≠ (1 + r * s)⁻¹ := by
  have h2 : 0 < 2 + r * s := by positivity
  have h1 : 0 < 1 + r * s := by positivity
  refine ⟨inv_pos.2 h2, inv_pos.2 h1, fun h => ?_⟩
  have := inv_injective h
  linarith

/-- LS, Exercise 17.2(e), p. 781: from `t = 1` on income is constant, so the annuity value
`x_t = y₁` is known: Chamberlain–Wilson's condition `P(α ≤ x_t ≤ α + ε | I_t) < 1 − ε` fails
(the probability is `1` for `α = y₁`), which is why marginal utility need not converge to `0`. -/
theorem exercise_17_2_e {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y1 : ℝ) (t : ℕ) :
    nbAnnuity β (fun _ => y1) t = y1 := by
  unfold nbAnnuity nlDebtLimit
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  have : 1 - β ≠ 0 := by linarith
  field_simp

/-! ### Exercise 17.3 -/

/-- LS, Exercise 17.3(a), p. 781: if income can be `y₁` at every future date, a debt that can be
repaid almost surely (with `c ≥ 0` and `β^n b_{t+1+n} → 0` along that path) satisfies
`b_{t+1} ≤ y₁/(1 − β)`, i.e. `(1 + r)⁻¹ b_{t+1} ≤ y₁/r`. -/
theorem exercise_17_3_a {β r y1 : ℝ} (hr : 0 < r) (hβr : β * (1 + r) = 1) (hy1 : 0 ≤ y1)
    (b c : ℕ → ℝ) (t : ℕ) (hc : ∀ j, 0 ≤ c (t + 1 + j))
    (hbud : ∀ j, c (t + 1 + j) + b (t + 1 + j) ≤ β * b (t + 1 + j + 1) + y1)
    (htv : Tendsto (fun n => β ^ n * b (t + 1 + n)) atTop (𝓝 0)) :
    b (t + 1) ≤ y1 / (1 - β) ∧ β * b (t + 1) ≤ y1 / r := by
  have hβ : β = (1 + r)⁻¹ := eq_inv_of_mul_eq_one_left hβr
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β < 1 := by rw [hβ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have h := nl_debt_le_limit hβ0.le hβ1 (y := fun _ => y1) (fun _ => hy1) (fun _ => le_rfl)
    b c (t + 1) hc hbud htv
  have hD : nlDebtLimit β (fun _ => y1) (t + 1) = y1 / (1 - β) := by
    unfold nlDebtLimit
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1]
    ring
  rw [hD] at h
  refine ⟨h, ?_⟩
  have e : β * (y1 / (1 - β)) = y1 / r := by
    have hR : 1 + r ≠ 0 := by linarith
    have h1b : 1 - β = r * β := by rw [hβ]; field_simp; ring
    rw [h1b]
    field_simp
  have := mul_le_mul_of_nonneg_left h hβ0.le
  linarith

/-- LS, Exercise 17.3(b), p. 781: with `a_{t+1} = −b_{t+1} + y_{t+1}`, the natural debt limit
`(1 + r)⁻¹ b_{t+1} ≤ y₁/r` is `a_{t+1} − y_{t+1} ≥ −(1 + r)y₁/r`. -/
theorem exercise_17_3_b {r y1 b a y : ℝ} (hr : 0 < r) (ha : a = -b + y) :
    (1 + r)⁻¹ * b ≤ y1 / r ↔ -((1 + r) * y1 / r) ≤ a - y := by
  have hR : 0 < 1 + r := by linarith
  rw [ha, inv_mul_le_iff₀ hR, mul_div_assoc]
  constructor <;> intro h <;> linarith

open Miao.IncompleteMarkets in
/-- LS, Exercise 17.3(c), p. 781: under a debt limit `b` (assets `≥ −b`, Miao's model, any
`b < y₁/r`, arbitrarily close to the natural limit) and non-degenerate i.i.d. income, optimal
consumption diverges to `+∞` almost surely. -/
theorem exercise_17_3_c {M : SIModel} (S : M.Solution) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hβR : M.β * M.R = 1) (Y : ℕ → Ω → ℝ)
    (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P) (hlaw : ∀ t, P.map (Y t) = M.law)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ < M.ymax - M.ymin)
    (hlow : 0 < M.law (Set.Iic (M.ymin + δ))) (hhigh : 0 < M.law (Set.Ici (M.ymax - δ))) :
    ∀ᵐ ω ∂P, Tendsto (fun t => S.cons (iidPath S Y t ω)) atTop atTop := by
  filter_upwards [iid_divergence S hβR Y hY hind hlaw hδ0 hδ hlow hhigh] with ω h
  exact h.2.1

/-! ### Exercise 17.4 -/

/-- LS, Exercise 17.4, (2)–(3), p. 781: with `y₁,t+1 = y₁t + σε_{t+1}`,
`y₂,t+1 = y₂t − σε_{t+1}` and `y₁₀ = y₂₀`, the aggregate endowment is constant,
`y₁t + y₂t = 2y₁₀`. -/
theorem exercise_17_4_endowment {Ω : Type*} (y₁ y₂ ε : ℕ → Ω → ℝ) (σ : ℝ)
    (h1 : ∀ t ω, y₁ (t + 1) ω = y₁ t ω + σ * ε (t + 1) ω)
    (h2 : ∀ t ω, y₂ (t + 1) ω = y₂ t ω - σ * ε (t + 1) ω) (h0 : ∀ ω, y₂ 0 ω = y₁ 0 ω)
    (t : ℕ) (ω : Ω) : y₁ t ω + y₂ t ω = 2 * y₁ 0 ω := by
  induction t with
  | zero => rw [h0]; ring
  | succ t ih => rw [h1, h2]; linarith

/-- LS, Exercise 17.4(b), p. 782: the equal-weight Pareto problem. With
`u(c) = u₁c − ½u₂c²`, `u₂ > 0`, among allocations with `c₁ + c₂ = Y`, `u(c₁) + u(c₂)` is
maximised exactly at `c₁ = c₂ = Y/2`; with `Y_t = 2y₁₀` each household consumes `y₁₀`. -/
theorem exercise_17_4_b {u1 u2 : ℝ} (hu2 : 0 < u2) (Y c₁ c₂ : ℝ) (hY : c₁ + c₂ = Y) :
    (u1 * c₁ - u2 * c₁ ^ 2 / 2) + (u1 * c₂ - u2 * c₂ ^ 2 / 2) ≤
        2 * (u1 * (Y / 2) - u2 * (Y / 2) ^ 2 / 2) ∧
      ((u1 * c₁ - u2 * c₁ ^ 2 / 2) + (u1 * c₂ - u2 * c₂ ^ 2 / 2) =
        2 * (u1 * (Y / 2) - u2 * (Y / 2) ^ 2 / 2) ↔ c₁ = c₂) := by
  subst hY
  have key : 2 * (u1 * ((c₁ + c₂) / 2) - u2 * ((c₁ + c₂) / 2) ^ 2 / 2) -
      ((u1 * c₁ - u2 * c₁ ^ 2 / 2) + (u1 * c₂ - u2 * c₂ ^ 2 / 2)) = u2 * (c₁ - c₂) ^ 2 / 4 := by
    ring
  refine ⟨by nlinarith [sq_nonneg (c₁ - c₂)], ⟨fun h => ?_, fun h => by subst h; ring⟩⟩
  have : u2 * (c₁ - c₂) ^ 2 / 4 = 0 := by linarith
  have h2 : (c₁ - c₂) ^ 2 = 0 := by
    rcases mul_eq_zero.1 (show u2 * (c₁ - c₂) ^ 2 = 0 by linarith) with h | h
    · linarith
    · exact h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  linarith

/-- LS, Exercise 17.4(c), p. 782: with mean-zero integrable shocks the expected endowment is
constant, `E y₁t = y₁₀`; hence at constant consumption `y₁₀` and Arrow–Debreu prices
`β^t × probability` every date's contribution `β^t(c − E y₁t)` to the budget vanishes. -/
theorem exercise_17_4_c {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (y₁ ε : ℕ → Ω → ℝ) (σ y10 β : ℝ) (hy0 : ∀ ω, y₁ 0 ω = y10)
    (h1 : ∀ t ω, y₁ (t + 1) ω = y₁ t ω + σ * ε (t + 1) ω) (hεi : ∀ t, Integrable (ε t) μ)
    (hε0 : ∀ t, ∫ ω, ε t ω ∂μ = 0) (t : ℕ) :
    Integrable (y₁ t) μ ∧ ∫ ω, y₁ t ω ∂μ = y10 ∧ β ^ t * (y10 - ∫ ω, y₁ t ω ∂μ) = 0 := by
  have main : Integrable (y₁ t) μ ∧ ∫ ω, y₁ t ω ∂μ = y10 := by
    induction t with
    | zero =>
      have : y₁ 0 = fun _ => y10 := funext hy0
      rw [this]
      exact ⟨integrable_const _, by simp⟩
    | succ t ih =>
      have hfun : y₁ (t + 1) = fun ω => y₁ t ω + σ * ε (t + 1) ω := funext (h1 t)
      rw [hfun]
      refine ⟨ih.1.add ((hεi (t + 1)).const_mul σ), ?_⟩
      rw [integral_add ih.1 ((hεi (t + 1)).const_mul σ), integral_const_mul, hε0, ih.2]
      ring
  exact ⟨main.1, main.2, by rw [main.2]; ring⟩

/-- LS, Exercise 17.4(d), p. 783: a shock independent of `ℱ_t` with mean zero has
`E_t ε_{t+1} = 0`. -/
theorem exercise_17_4_d_increment {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} (ε : Ω → ℝ) (hε : Measurable ε) (t : ℕ)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap ε inferInstance) (ℱ t) μ)
    (hε0 : ∫ ω, ε ω ∂μ = 0) : μ[ε | ℱ t] =ᵐ[μ] 0 := by
  have h := condExp_indep_eq hε.comap_le (ℱ.le t)
    (comap_measurable ε).stronglyMeasurable hind
  rw [hε0] at h
  exact h

/-- LS, Exercise 17.4(d), p. 783: **no trade is an equilibrium.** With `u'(c) = u₁ − u₂c`,
`R_t = β⁻¹`, `c_it = y_it`, `b_it = 0`, the budget (4) and the bond-market clearing hold, and
each household's Euler equation `u'(c_t) = βR_t E_t u'(c_{t+1})` holds because
`y_{t+1} = y_t ± σε_{t+1}` with `E_t ε_{t+1} = 0`. -/
theorem exercise_17_4_d {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} (y ε : ℕ → Ω → ℝ) (σ u1 u2 β : ℝ)
    (hβ : 0 < β) (t : ℕ) (hy : ∀ ω, y (t + 1) ω = y t ω + σ * ε (t + 1) ω)
    (hyt : StronglyMeasurable[ℱ t] (y t)) (hyi : Integrable (y t) μ)
    (hεi : Integrable (ε (t + 1)) μ) (hεc : μ[ε (t + 1) | ℱ t] =ᵐ[μ] 0) :
    (μ[fun ω => β * β⁻¹ * (u1 - u2 * y (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => u1 - u2 * y t ω) ∧
      (∀ ω, y t ω + β⁻¹⁻¹ * 0 = y t ω + 0) ∧ (0 : ℝ) + 0 = 0 := by
  refine ⟨?_, fun ω => by ring, by ring⟩
  have hfun : (fun ω => β * β⁻¹ * (u1 - u2 * y (t + 1) ω)) =
      (fun _ => u1) + ((-u2) • y t + (-(u2 * σ)) • ε (t + 1)) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy]
    field_simp
    ring
  rw [hfun]
  have hA := condExp_add (integrable_const u1)
    ((hyi.smul (-u2)).add (hεi.smul (-(u2 * σ)))) (ℱ t) (μ := μ)
  have hB := condExp_add (hyi.smul (-u2)) (hεi.smul (-(u2 * σ))) (ℱ t) (μ := μ)
  have hC := condExp_smul (-u2) (y t) (ℱ t) (μ := μ)
  have hD := condExp_smul (-(u2 * σ)) (ε (t + 1)) (ℱ t) (μ := μ)
  have hconst : μ[fun _ => u1 | ℱ t] = fun _ => u1 := condExp_const (ℱ.le t) u1
  have hyy : μ[y t | ℱ t] = y t := condExp_of_stronglyMeasurable (ℱ.le t) hyt hyi
  filter_upwards [hA, hB, hC, hD, hεc] with ω hA hB hC hD hE
  rw [hA, Pi.add_apply, hB, Pi.add_apply, hC, hD, hconst]
  simp only [Pi.smul_apply, smul_eq_mul, hyy, hE, Pi.zero_apply]
  ring

/-! ### Exercise 17.5 -/

/-- LS, Exercise 17.5(a), p. 783: with `ε ~ N(0, 1)` and `μ = ½γσ²`, the growth factor
`g = exp(σε + μ)` satisfies `E g^{−γ} = 1` (Hint 1). -/
theorem exercise_17_5_a (γ σ : ℝ) :
    ∫ x, (Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ) ∂(gaussianReal 0 1) = 1 := by
  have hfun : (fun x => (Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ)) =
      fun x => Real.exp (-γ * (γ * σ ^ 2 / 2)) * Real.exp ((-γ * σ) * x) := by
    funext x
    rw [← Real.exp_mul, ← Real.exp_add]
    ring_nf
  rw [hfun, integral_const_mul]
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-γ * σ)
  simp only [mgf, id] at hm
  rw [hm, ← Real.exp_add]
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
  rw [show -γ * (γ * σ ^ 2 / 2) + (-γ * σ) ^ 2 / 2 = 0 by ring, Real.exp_zero]

/-- LS, Exercise 17.5(a), p. 783: **the guess `b_{t+1} = 0`, `c_t = y_t` is verified.** For every
`y_t > 0`, `E[(y_t g)^{−γ}] = y_t^{−γ}`, so with `R = β⁻¹` the Euler equation
`c_t^{−γ} = βR E_t c_{t+1}^{−γ}` holds at `c = y`; the budget `c_t + R⁻¹b_{t+1} = y_t + b_t`
holds with `b ≡ 0`, within the natural limit. Hence no precautionary saving (part c). -/
theorem exercise_17_5_a_euler (γ σ β : ℝ) (hβ : 0 < β) {yt : ℝ} (hyt : 0 < yt) :
    β * β⁻¹ * ∫ x, (yt * Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ) ∂(gaussianReal 0 1) =
      yt ^ (-γ) ∧ yt + β * 0 = yt + 0 := by
  refine ⟨?_, by ring⟩
  have hfun : (fun x => (yt * Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ)) =
      fun x => yt ^ (-γ) * (Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ) := by
    funext x
    rw [Real.mul_rpow hyt.le (Real.exp_pos _).le]
  rw [hfun, integral_const_mul, exercise_17_5_a, mul_inv_cancel₀ hβ.ne']
  ring

end LS.SelfInsurance
