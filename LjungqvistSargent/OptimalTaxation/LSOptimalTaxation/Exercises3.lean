/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exercises 16.5 and 16.6: tax smoothing with quasi-linear utility (LS, pp. 743–746)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16. Both exercises have
preferences linear in consumption and quadratic in labour and a linear technology, so the
interest rate is fixed at `β⁻¹` and the Ramsey problem separates across dates.

* **Exercise 16.6** (`c − u₁n − .5u₂n²`, `y = n`): in a competitive equilibrium `q_t = βᵗ` and
  `1 − τ_t = u₁ + u₂n_t` (`exercise_16_6_a`). Welfare is `∑βᵗ[w(n_t) − g_t]` with
  `w(n) = (1 − u₁)n − .5u₂n²` and tax revenue is `r(n) = τn = (1 − u₁)n − u₂n²`. For a multiplier
  `λ > −1/2`, `w + λr` is maximised at `n* = (1 + λ)(1 − u₁)/((1 + 2λ)u₂)`
  (`exercise_16_6_b_pointwise`), so a constant `n*` that balances the budget beats every
  budget-feasible plan (`exercise_16_6_b`): the Ramsey plan sets constant labour and a constant
  tax rate (tax smoothing). Sequences A `{0, g, 0, g, …}` and B `{βg, 0, βg, 0, …}` have the
  same present value `βg/(1 − β²)` (`exercise_16_6_c`), and on the side of the Laffer curve where
  `n*` lies revenue determines labour (`exercise_16_6_c_unique`), so the Ramsey tax rates are
  the same and the interest rate is `β⁻¹ − 1` in both equilibria.
* **Exercise 16.5** (`u = c − .5(1 − x)²`, the case `u₁ = 0`, `u₂ = 1`, `n = 1 − x`):
  `q_t = β`, `x_t = τ_t` (`exercise_16_5_a`); the sequence of budgets with `b₀ = 0` and
  `βᵗb_t → 0` gives the single intertemporal constraint (`exercise_16_5_b`); the Ramsey
  condition gives `τ_t = λ/(1 + 2λ)` at every date (`exercise_16_5_c_foc`), the constant tax is
  optimal (`exercise_16_5_c_optimal`) and solves `τ(1 − τ) = (1 − β)PV(g)` on the low side of the
  Laffer curve, `τ = (1 − √(1 − 4(1 − β)PV(g)))/2` (`exercise_16_5_closed`). For `β = .95`:
  in (c) `(1 − β)PV(g) = 19/195`, `τ = (1 − √(119/195))/2 ≈ .109405` (`exercise_16_5_c`); in
  (d) `(1 − β)PV(g) = 4/39`, `τ = (1 − √(23/39))/2 ≈ .116026` (`exercise_16_5_d`), larger
  because purchases come earlier. `τ = 0` iff `g ≡ 0` (`exercise_16_5_f`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- Present value of an alternating sequence: `∑βᵗ{a if t even, b if t odd} = (a + βb)/(1 − β²)`
for `0 ≤ β < 1` (used for the purchase sequences of Exercises 16.5 and 16.6). -/
theorem exercise_16_5_alternating_pv {β : ℝ} (a b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * (if Even t then a else b)) ((a + β * b) / (1 - β ^ 2)) := by
  have hb2 : β ^ 2 < 1 := by nlinarith
  have hg := hasSum_geometric_of_lt_one (sq_nonneg β) hb2
  set f : ℕ → ℝ := fun t => β ^ t * (if Even t then a else b) with hf
  have he : HasSum (fun k : ℕ => f (2 * k)) (a * (1 - β ^ 2)⁻¹) := by
    have e : ∀ k : ℕ, f (2 * k) = a * (β ^ 2) ^ k := by
      intro k
      have hk : Even (2 * k) := even_two_mul k
      simp only [hf, hk, ↓reduceIte, pow_mul]
      ring
    simp_rw [e]
    exact hg.mul_left a
  have ho : HasSum (fun k : ℕ => f (2 * k + 1)) (β * b * (1 - β ^ 2)⁻¹) := by
    have e : ∀ k : ℕ, f (2 * k + 1) = β * b * (β ^ 2) ^ k := by
      intro k
      have hk : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)
      simp only [hf, hk, ↓reduceIte, pow_succ, pow_mul]
      ring
    simp_rw [e]
    exact hg.mul_left (β * b)
  have := he.even_add_odd ho
  rw [show (a + β * b) / (1 - β ^ 2) = a * (1 - β ^ 2)⁻¹ + β * b * (1 - β ^ 2)⁻¹ by ring]
  exact this

/-- LS, Exercise 16.6(a), p. 746: in a competitive equilibrium the household's first-order
conditions `βᵗ = λq_t` (consumption) and `βᵗ(u₁ + u₂n_t) = λq_t(1 − τ_t)` (labour), with
`q_0 = 1`, give `q_t = βᵗ` and `1 − τ_t = u₁ + u₂n_t`. -/
theorem exercise_16_6_a {β lam q u1 u2 n τ : ℝ} (t : ℕ) (hβ : β ≠ 0) (h0 : β ^ 0 = lam * 1)
    (hc : β ^ t = lam * q) (hn : β ^ t * (u1 + u2 * n) = lam * q * (1 - τ)) :
    q = β ^ t ∧ 1 - τ = u1 + u2 * n := by
  have hl : lam = 1 := by simpa using h0.symm
  subst hl
  have hq : q = β ^ t := by linarith
  refine ⟨hq, ?_⟩
  have e : β ^ t * ((u1 + u2 * n) - (1 - τ)) = 0 := by
    rw [hq] at hn; linear_combination hn
  linarith [(mul_eq_zero.1 e).resolve_left (pow_ne_zero t hβ)]

/-- LS, Exercise 16.6(b), p. 746: for `u₂ > 0` and `1 + 2λ > 0`, the period Lagrangian
`w(n) + λr(n)`, with `w(n) = (1 − u₁)n − .5u₂n²` and `r(n) = (1 − u₁)n − u₂n²`, is maximised at
`n* = (1 + λ)(1 − u₁)/((1 + 2λ)u₂)`; indeed `[w + λr](n*) − [w + λr](n) = (1/2 + λ)u₂(n − n*)²`. -/
theorem exercise_16_6_b_pointwise {u1 u2 lam : ℝ} (hu2 : 0 < u2) (hl : 0 < 1 + 2 * lam)
    (n : ℝ) :
    let ns := (1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2)
    ((1 - u1) * ns - u2 / 2 * ns ^ 2 + lam * ((1 - u1) * ns - u2 * ns ^ 2)) -
        ((1 - u1) * n - u2 / 2 * n ^ 2 + lam * ((1 - u1) * n - u2 * n ^ 2)) =
      (1 / 2 + lam) * u2 * (n - ns) ^ 2 ∧
    (1 - u1) * n - u2 / 2 * n ^ 2 + lam * ((1 - u1) * n - u2 * n ^ 2) ≤
      (1 - u1) * ns - u2 / 2 * ns ^ 2 + lam * ((1 - u1) * ns - u2 * ns ^ 2) := by
  intro ns
  have e : ((1 - u1) * ns - u2 / 2 * ns ^ 2 + lam * ((1 - u1) * ns - u2 * ns ^ 2)) -
      ((1 - u1) * n - u2 / 2 * n ^ 2 + lam * ((1 - u1) * n - u2 * n ^ 2)) =
      (1 / 2 + lam) * u2 * (n - ns) ^ 2 := by
    have hns : ns * ((1 + 2 * lam) * u2) = (1 + lam) * (1 - u1) := by
      have h1 : 1 + 2 * lam ≠ 0 := hl.ne'
      have h2 : u2 ≠ 0 := hu2.ne'
      exact div_mul_cancel₀ _ (mul_ne_zero h1 h2)
    linear_combination (n - ns) * hns
  refine ⟨e, ?_⟩
  have : 0 ≤ (1 / 2 + lam) * u2 * (n - ns) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hu2.le) (sq_nonneg _)
  linarith

/-- LS, Exercise 16.6(b), p. 746: the Ramsey plan. Let `n*` maximise `w + λr` with `1 + 2λ > 0`
and balance the budget, `∑βᵗr(n*) = G` (`G` the present value of purchases). Every
budget-feasible labour plan, `∑βᵗr(n_t) = G`, has welfare `∑βᵗw(n_t) ≤ ∑βᵗw(n*)`: constant
labour and hence the constant tax `τ = 1 − u₁ − u₂n*` are optimal (tax smoothing). -/
theorem exercise_16_6_b {β u1 u2 lam G W : ℝ} {n : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hu2 : 0 < u2) (hl : 0 < 1 + 2 * lam)
    (hW : HasSum (fun t => β ^ t * ((1 - u1) * n t - u2 / 2 * n t ^ 2)) W)
    (hG : HasSum (fun t => β ^ t * ((1 - u1) * n t - u2 * n t ^ 2)) G)
    (hGs : HasSum (fun t : ℕ => β ^ t * ((1 - u1) * ((1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2))
      - u2 * ((1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2)) ^ 2)) G) :
    W ≤ ((1 - u1) * ((1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2)) -
      u2 / 2 * ((1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2)) ^ 2) / (1 - β) := by
  set ns := (1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2) with hns
  have hgeo := hasSum_geometric_of_lt_one hβ0 hβ1
  have hWs : HasSum (fun t : ℕ => β ^ t * ((1 - u1) * ns - u2 / 2 * ns ^ 2))
      (((1 - u1) * ns - u2 / 2 * ns ^ 2) / (1 - β)) := by
    have := hgeo.mul_right ((1 - u1) * ns - u2 / 2 * ns ^ 2)
    convert this using 1
    rw [div_eq_mul_inv, mul_comm]
  have h1 := hW.add (hG.mul_left lam)
  have h2 := hWs.add (hGs.mul_left lam)
  have hle := hasSum_le (fun t => ?_) h1 h2
  · linarith
  · have hp := (exercise_16_6_b_pointwise (u1 := u1) hu2 hl (n t)).2
    have hb : 0 ≤ β ^ t := pow_nonneg hβ0 t
    nlinarith [mul_le_mul_of_nonneg_left hp hb]

/-- LS, Exercise 16.6(c), p. 746: sequences A `g_t = {0, g, 0, g, …}` and
B `g_t = {βg, 0, βg, 0, …}` have the same present value `βg/(1 − β²)` at the Ramsey prices
`q_t = βᵗ`. -/
theorem exercise_16_6_c {β g : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * (if Even t then 0 else g)) (β * g / (1 - β ^ 2)) ∧
      HasSum (fun t : ℕ => β ^ t * (if Even t then β * g else 0)) (β * g / (1 - β ^ 2)) := by
  constructor
  · simpa using exercise_16_5_alternating_pv 0 g hβ0 hβ1
  · simpa using exercise_16_5_alternating_pv (β * g) 0 hβ0 hβ1

/-- LS, Exercise 16.6(c), p. 746: on the side of the Laffer curve `r(n) = (1 − u₁)n − u₂n²` at or
beyond its peak `n ≥ (1 − u₁)/(2u₂)` (where `n*` of `exercise_16_6_b_pointwise` lies), equal
revenue means equal labour; so equal present values of purchases give the same constant Ramsey
labour supply and tax rate. -/
theorem exercise_16_6_c_unique {u1 u2 n1 n2 : ℝ} (hu2 : 0 < u2) (h1 : (1 - u1) / (2 * u2) ≤ n1)
    (h2 : (1 - u1) / (2 * u2) ≤ n2)
    (hr : (1 - u1) * n1 - u2 * n1 ^ 2 = (1 - u1) * n2 - u2 * n2 ^ 2) : n1 = n2 := by
  have h1' : 1 - u1 ≤ 2 * u2 * n1 := by rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  have h2' : 1 - u1 ≤ 2 * u2 * n2 := by rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  have e : (n1 - n2) * ((1 - u1) - u2 * (n1 + n2)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · nlinarith

/-- LS, Exercise 16.6(b), p. 746: the Ramsey labour supply lies beyond the revenue peak. For
`u₁ < 1`, `u₂ > 0` and `1 + 2λ > 0`, `n* = (1 + λ)(1 − u₁)/((1 + 2λ)u₂) ≥ (1 − u₁)/(2u₂)`. -/
theorem exercise_16_6_b_beyond_peak {u1 u2 lam : ℝ} (hu1 : u1 < 1) (hu2 : 0 < u2)
    (hl : 0 < 1 + 2 * lam) :
    (1 - u1) / (2 * u2) ≤ (1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < 1 - u1 := by linarith
  nlinarith [mul_pos this hu2]

/-- LS, Exercise 16.5(a), p. 744: with `u = c − .5(1 − x)²`, `u_c = 1` and `u_x = 1 − x`; the
household's Euler equation `q_t u_c(t) = βu_c(t+1)` and labour condition
`(1 − τ_t)u_c = u_x` give `q_t = β` and `x_t = τ_t`. -/
theorem exercise_16_5_a {β q x τ : ℝ} (hq : q * 1 = β * 1) (hx : (1 - τ) * 1 = 1 - x) :
    q = β ∧ x = τ :=
  ⟨by linarith, by linarith⟩

/-- LS, Exercise 16.5(b), p. 744: if the budgets (2) hold with equality and `q_t = β`,
`c_t − (1 − x_t)(1 − τ_t) = b_t − βb_{t+1}`, then with `b₀ = 0` and `βᵗb_t → 0` the partial sums
of `∑βᵗ[c_t − (1 − x_t)(1 − τ_t)]` tend to `0`. -/
theorem exercise_16_5_b {β : ℝ} {c x τ b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hbud : ∀ t, c t + β * b (t + 1) = (1 - τ t) * (1 - x t) + b t)
    (htvc : Tendsto (fun t => β ^ t * b t) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, β ^ t * (c t - (1 - x t) * (1 - τ t))) atTop
      (𝓝 0) := by
  have e : ∀ T, ∑ t ∈ Finset.range T, β ^ t * (c t - (1 - x t) * (1 - τ t)) =
      b 0 - β ^ T * b T := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      have := hbud T
      rw [pow_succ]
      linear_combination β ^ T * this
  simp_rw [e, hb0, zero_sub]
  simpa using htvc.neg

/-- LS, Exercise 16.5(c), p. 744: with `c_t = 1 − τ_t − g_t` (from (0) and (4)), the period
terms of the Ramsey Lagrangian `u + λ[τ(1 − τ) − g]` are
`L(τ) = 1 − τ − g − .5(1 − τ)² + λ[τ(1 − τ) − g]`, with derivative `−τ + λ(1 − 2τ)`; it vanishes
iff `τ = λ/(1 + 2λ)` (`1 + 2λ ≠ 0`), the same at every date. -/
theorem exercise_16_5_c_foc {lam g τ : ℝ} (hl : 1 + 2 * lam ≠ 0) :
    HasDerivAt (fun y => 1 - y - g - (1 - y) ^ 2 / 2 + lam * (y * (1 - y) - g))
      (-τ + lam * (1 - 2 * τ)) τ ∧ (-τ + lam * (1 - 2 * τ) = 0 ↔ τ = lam / (1 + 2 * lam)) := by
  constructor
  · have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) τ := by
      simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' τ)
    have h2 := HasDerivAt.add (HasDerivAt.sub (HasDerivAt.sub_const g h1)
      (HasDerivAt.div_const (h1.pow 2) 2))
      (HasDerivAt.const_mul lam (HasDerivAt.sub_const g (HasDerivAt.mul (hasDerivAt_id' τ) h1)))
    convert h2 using 1
    push_cast
    ring
  · rw [eq_div_iff hl]
    constructor <;> intro h <;> linarith

/-- LS, Exercise 16.5(c), p. 744: optimality of the constant tax. Let `1 + 2λ > 0`,
`τ* = λ/(1 + 2λ)`, and let `τ*` raise the present value `G` of purchases,
`∑βᵗτ*(1 − τ*) = G`. Every plan with `∑βᵗτ_t(1 − τ_t) = G` has
`∑βᵗ[(1 − τ_t) − .5(1 − τ_t)²] ≤ ∑βᵗ[(1 − τ*) − .5(1 − τ*)²]`: the Ramsey tax is constant. -/
theorem exercise_16_5_c_optimal {β lam G W : ℝ} {τ : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hl : 0 < 1 + 2 * lam)
    (hW : HasSum (fun t => β ^ t * ((1 - τ t) - 1 / 2 * (1 - τ t) ^ 2)) W)
    (hG : HasSum (fun t => β ^ t * (τ t * (1 - τ t))) G)
    (hGs : HasSum (fun t : ℕ => β ^ t * (lam / (1 + 2 * lam) * (1 - lam / (1 + 2 * lam)))) G) :
    W ≤ ((1 - lam / (1 + 2 * lam)) - 1 / 2 * (1 - lam / (1 + 2 * lam)) ^ 2) / (1 - β) := by
  have hns : (1 + lam) * (1 - 0) / ((1 + 2 * lam) * 1) = 1 - lam / (1 + 2 * lam) := by
    rw [sub_zero, mul_one, mul_one, eq_sub_iff_add_eq, ← add_div,
      show 1 + lam + lam = 1 + 2 * lam by ring, div_self hl.ne']
  have h := exercise_16_6_b (u1 := 0) (u2 := 1) (lam := lam) (G := G) (W := W)
    (n := fun t => 1 - τ t) hβ0 hβ1 one_pos hl ?_ ?_ ?_
  · rw [hns] at h
    convert h using 2
    ring
  · convert hW using 2; ring
  · convert hG using 2; ring
  · rw [hns]; convert hGs using 2; ring

/-- LS, Exercise 16.5(c), p. 744: a constant tax `τ ≤ 1/2` (the low side of the Laffer curve,
where `τ* = λ/(1 + 2λ) < 1/2` lies) with `τ(1 − τ) = R` is `τ = (1 − √(1 − 4R))/2`. -/
theorem exercise_16_5_closed {τ R : ℝ} (hτ : τ ≤ 1 / 2) (h : τ * (1 - τ) = R) :
    τ = (1 - Real.sqrt (1 - 4 * R)) / 2 := by
  have e : 1 - 4 * R = (1 - 2 * τ) ^ 2 := by rw [← h]; ring
  rw [e, Real.sqrt_sq (by linarith)]
  ring

/-- LS, Exercise 16.5(c), p. 744, with `β = .95` and `g = 0, .2, 0, .2, …`:
`(1 − β)PV(g) = 19/195` and the Ramsey tax `τ = (1 − √(119/195))/2` lies in
`(.10940, .10941)`. -/
theorem exercise_16_5_c {τ : ℝ} (hτ : τ ≤ 1 / 2)
    (h : τ * (1 - τ) = (1 - 19 / 20) * (19 / 20 * (1 / 5) / (1 - (19 / 20) ^ 2))) :
    HasSum (fun t : ℕ => (19 / 20 : ℝ) ^ t * (if Even t then 0 else 1 / 5))
        (19 / 20 * (1 / 5) / (1 - (19 / 20) ^ 2)) ∧
      τ = (1 - Real.sqrt (119 / 195)) / 2 ∧ 0.10940 < τ ∧ τ < 0.10941 := by
  have hs := exercise_16_5_alternating_pv (β := (19 / 20 : ℝ)) 0 (1 / 5) (by norm_num)
    (by norm_num)
  refine ⟨by simpa using hs, ?_, ?_, ?_⟩
  · rw [exercise_16_5_closed hτ h]; norm_num
  · norm_num at h; nlinarith
  · norm_num at h; nlinarith

/-- LS, Exercise 16.5(d), p. 745, with `β = .95` and `g = .2, 0, .2, 0, …`:
`(1 − β)PV(g) = 4/39`, the Ramsey tax `τ = (1 − √(23/39))/2` lies in `(.11602, .11603)`, and
it exceeds the tax of part (c). -/
theorem exercise_16_5_d {τ τc : ℝ} (hτ : τ ≤ 1 / 2)
    (h : τ * (1 - τ) = (1 - 19 / 20) * (1 / 5 / (1 - (19 / 20) ^ 2)))
    (hc : τc < 0.10941) :
    HasSum (fun t : ℕ => (19 / 20 : ℝ) ^ t * (if Even t then 1 / 5 else 0))
        (1 / 5 / (1 - (19 / 20) ^ 2)) ∧
      τ = (1 - Real.sqrt (23 / 39)) / 2 ∧ 0.11602 < τ ∧ τ < 0.11603 ∧ τc < τ := by
  have hlo : 0.11602 < τ := by norm_num at h; nlinarith
  have hs := exercise_16_5_alternating_pv (β := (19 / 20 : ℝ)) (1 / 5) 0 (by norm_num)
    (by norm_num)
  refine ⟨by simpa using hs, ?_, hlo, ?_, by linarith⟩
  · rw [exercise_16_5_closed hτ h]; norm_num
  · norm_num at h; nlinarith

/-- LS, Exercise 16.5(f), p. 745: with `τ < 1` and `τ(1 − τ) = (1 − β)G`, `β < 1`, the Ramsey
tax is zero iff `G = 0`; with `g_t ≥ 0` and `β > 0`, `G = ∑βᵗg_t = 0` iff `g_t = 0` for all `t`. -/
theorem exercise_16_5_f {β G τ : ℝ} {g : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : τ < 1)
    (h : τ * (1 - τ) = (1 - β) * G) (hg : ∀ t, 0 ≤ g t) (hG : HasSum (fun t => β ^ t * g t) G) :
    (τ = 0 ↔ G = 0) ∧ (G = 0 ↔ ∀ t, g t = 0) := by
  constructor
  · constructor
    · intro h0
      rw [h0, zero_mul] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (by linarith)
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (by linarith)
  · constructor
    · intro h0
      rw [h0] at hG
      have := (hasSum_zero_iff_of_nonneg (fun t => mul_nonneg (pow_nonneg hβ0.le t) (hg t))).1 hG
      intro t
      have ht := congrFun this t
      exact (mul_eq_zero.1 ht).resolve_left (pow_ne_zero t hβ0.ne')
    · intro h0
      have : (fun t => β ^ t * g t) = fun _ => 0 := funext fun t => by rw [h0 t, mul_zero]
      rw [this] at hG
      exact hG.unique hasSum_zero

end LS.OptimalTaxation
