/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.Algebra.InfiniteSum.Order
import LSOptimalTaxation.TaxSmoothing

/-!
# Exercises 16.10 and 16.13: quasi-linear Lucas–Stokey and positive initial debt (LS, pp. 749–755)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16.

* **Exercise 16.10**: `u = c + H(ℓ)`, `c + g = 1 − ℓ`, a labour tax and state-contingent debt.
  (a) With `u_c = 1` the implementability condition is `∑βᵗπ[c − H'(ℓ)(1 − ℓ)] = b₀`; substituting
  `c = 1 − ℓ − g`, the derivative in `ℓ` of each node's term of the Lagrangian is
  `(1 + Φ)(H'(ℓ) − 1) − ΦH''(ℓ)(1 − ℓ)`, which does not involve `g` (and, since `u_c(0) = 1`, the
  date-0 term is the same) (`exercise_16_10_a`). (b) Whenever this residual has one root, leisure
  and the tax `τ = 1 − H'(ℓ)` are the same at every node and consumption absorbs `g` one for one
  (`exercise_16_10_b`). (c) With `g = 0` before `T` and, from `T` on, `g = .5` forever with
  probability `α` (else `0` forever), the constant revenue `x = τn` satisfies
  `x = (1 − β)b₀ + αβᵀ/2`; the debt is `b_H = (x − 1/2)/(1 − β)` and `b_L = x/(1 − β)` after `T`
  (insurance: `b_H < b_L`) and `b_t = (x − αβ^{T−t}/2)/(1 − β)` before `T`; with `b₀ = 0` the
  government accumulates assets until `T` (`exercise_16_10_c`, `exercise_16_10_c_assets`).
* **Exercise 16.13** (examples 1–3 of §16.13 with `b₀ > 0`): `Φ ≠ 0` even with `g ≡ 0`
  (`exercise_16_13_phi`); the allocation at dates `t ≥ 1` obeys (16.12.4), so it depends on `g_t`
  only exactly as with `b₀ = 0`, but the date-0 allocation differs from the continuation one for
  the same `g` (`exercise_16_13_period0`); with `u = log c + κℓ`, `c₀ > c`, `τ₀ < τ` and
  `p₀ > β` (`exercise_16_13_log`). In example 2 the debt between `1` and `T` follows
  `b_t = r + βb_{t+1}`, so it falls exactly while `(1 − β)b_t < r`: with `b₀ > 0` it need not be
  negative (`exercise_16_13_ex2`).
-/

namespace LS.OptimalTaxation

open Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

/-- LS, Exercise 16.10(a), p. 750: with `u = c + H(ℓ)` and `c = 1 − ℓ − g`, a node's term of the
Ramsey Lagrangian is `1 − ℓ − g + H(ℓ) + Φ[1 − ℓ − g − H'(ℓ)(1 − ℓ)]`; its derivative in `ℓ` is
`(1 + Φ)(H'(ℓ) − 1) − ΦH''(ℓ)(1 − ℓ)`, independent of `g`. -/
theorem exercise_16_10_a {Φ g l Hp Hpp : ℝ} {H H' : ℝ → ℝ} (hH : HasDerivAt H Hp l)
    (hH' : HasDerivAt H' Hpp l) (hHp : H' l = Hp) :
    HasDerivAt (fun y => 1 - y - g + H y + Φ * (1 - y - g - H' y * (1 - y)))
      ((1 + Φ) * (Hp - 1) - Φ * Hpp * (1 - l)) l := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) l := by
    simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' l)
  have h2 := ((h1.sub_const g).add hH).add
    (((h1.sub_const g).sub (hH'.mul h1)).const_mul Φ)
  convert h2 using 1
  rw [hHp]
  ring

omit [Fintype S] in
/-- LS, Exercise 16.10(b), p. 750: if the residual `D(ℓ) = (1 + Φ)(H'(ℓ) − 1) − ΦH''(ℓ)(1 − ℓ)` of
`exercise_16_10_a` has at most one root and vanishes at every node, then leisure, the labour
tax `τ = 1 − H'(ℓ)` (the household's condition with `u_c = 1`, wage one) and `c + g` are the
same at every node: `c` falls one for one with `g`. -/
theorem exercise_16_10_b {D H' : ℝ → ℝ} (huniq : ∀ l l', D l = 0 → D l' = 0 → l = l')
    {l τ c g : List S → ℝ} (hD : ∀ h, D (l h) = 0) (hτ : ∀ h, H' (l h) = 1 - τ h)
    (hfeas : ∀ h, c h + g h = 1 - l h) (h h' : List S) :
    l h = l h' ∧ τ h = τ h' ∧ c h - c h' = g h' - g h := by
  have hl := huniq _ _ (hD h) (hD h')
  refine ⟨hl, ?_, ?_⟩
  · have e1 := hτ h
    have e2 := hτ h'
    rw [hl] at e1
    linarith
  · have e1 := hfeas h
    have e2 := hfeas h'
    rw [hl] at e1
    linarith

/-- LS, Exercise 16.10(c), p. 750: debt under the Ramsey plan with constant revenue `x = τn`.
After `T` the budgets `b_H = x − 1/2 + βb_H` and `b_L = x + βb_L` give
`b_H = (x − 1/2)/(1 − β)`, `b_L = x/(1 − β)` and `b_H < b_L`. Before `T`, with
`b_t = x + βb_{t+1}` (`t < T`) and `b_T = αb_H + (1 − α)b_L` the expected debt at `T`,
`b_t = (x − αβ^{T−t}/2)/(1 − β)` for `t ≤ T`, and so `x = (1 − β)b₀ + αβᵀ/2`. -/
theorem exercise_16_10_c {β α x bH bL : ℝ} {T : ℕ} {b : ℕ → ℝ} (hβ1 : β < 1)
    (hH : bH = x - 1 / 2 + β * bH) (hL : bL = x + β * bL) (hT : b T = α * bH + (1 - α) * bL)
    (hrec : ∀ t < T, b t = x + β * b (t + 1)) :
    bH = (x - 1 / 2) / (1 - β) ∧ bL = x / (1 - β) ∧ bH < bL ∧
      (∀ t ≤ T, b t = (x - α * β ^ (T - t) / 2) / (1 - β)) ∧
      x = (1 - β) * b 0 + α * β ^ T / 2 := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have eH : bH = (x - 1 / 2) / (1 - β) := by rw [eq_div_iff h1]; linarith
  have eL : bL = x / (1 - β) := by rw [eq_div_iff h1]; linarith
  have hlt : bH < bL := by
    rw [eH, eL]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hb : ∀ k ≤ T, b (T - k) = (x - α * β ^ k / 2) / (1 - β) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hT, eH, eL, pow_zero]
      field_simp
      ring
    | succ k ih =>
      intro hk
      have e := hrec (T - (k + 1)) (by omega)
      rw [show T - (k + 1) + 1 = T - k by omega, ih (by omega)] at e
      rw [e, pow_succ]
      field_simp
      ring
  have hb' : ∀ t ≤ T, b t = (x - α * β ^ (T - t) / 2) / (1 - β) := by
    intro t ht
    have := hb (T - t) (by omega)
    rwa [show T - (T - t) = t by omega] at this
  refine ⟨eH, eL, hlt, hb', ?_⟩
  have := hb' 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at this
  rw [this]
  field_simp
  ring

/-- LS, Exercise 16.10(c), p. 750: with `b₀ = 0`, `0 < α`, `0 < β < 1`, the government holds
assets from date `1` until `T` and they grow: `b_{t+1} < b_t` and `b_{t+1} < 0` for `t < T`; at
`T` it is insured: it holds assets in the high-purchase state, `b_H < 0`, and owes debt in the
low state, `b_L > 0`. -/
theorem exercise_16_10_c_assets {β α x bH bL : ℝ} {T : ℕ} {b : ℕ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α < 1) (hb0 : b 0 = 0)
    (hH : bH = x - 1 / 2 + β * bH) (hL : bL = x + β * bL) (hT : b T = α * bH + (1 - α) * bL)
    (hrec : ∀ t < T, b t = x + β * b (t + 1)) :
    (∀ t < T, b (t + 1) < b t ∧ b (t + 1) < 0) ∧ bH < 0 ∧ 0 < bL := by
  obtain ⟨eH, eL, -, hb, hx⟩ := exercise_16_10_c hβ1 hH hL hT hrec
  rw [hb0, mul_zero, zero_add] at hx
  have h1 : 0 < 1 - β := by linarith
  have hβT : β ^ T ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [hb t ht.le, hb (t + 1) ht, hx]
    have hp : β ^ T < β ^ (T - (t + 1)) :=
      pow_lt_pow_right_of_lt_one₀ hβ0 hβ1 (show T - (t + 1) < T by omega)
    have hp' : β ^ (T - t) < β ^ (T - (t + 1)) :=
      pow_lt_pow_right_of_lt_one₀ hβ0 hβ1 (show T - (t + 1) < T - t by omega)
    have i1 := mul_lt_mul_of_pos_left hp' hα0
    have i2 := mul_lt_mul_of_pos_left hp hα0
    constructor
    · apply div_lt_div_of_pos_right _ h1; linarith
    · apply div_neg_of_neg_of_pos _ h1
      have : 0 < α * β ^ (T - (t + 1)) := mul_pos hα0 (pow_pos hβ0 _)
      nlinarith
  · rw [eH, hx]; apply div_neg_of_neg_of_pos _ h1; nlinarith
  · rw [eL, hx]; positivity

/-- LS, Exercise 16.13, p. 755: with `b₀ > 0`, nonnegative purchases and `u_c > 0`, the
multiplier on the implementability condition is nonzero even when `g ≡ 0`: with `Φ = 0`,
(16.12.9) would make the present value of purchases equal to `−b₀ < 0`. -/
theorem exercise_16_13_phi {β Φ b0 : ℝ} {P : POProb S}
    {c n g θ uc ul ucc ucl ull : List S → ℝ} (hβ : 0 ≤ β) (hb0 : 0 < b0) (hg : ∀ h, 0 ≤ g h)
    (huc : ∀ h, 0 < uc h) (hfeas : ∀ h, c h + g h = n h)
    (ha : ∀ h, (1 + Φ) * uc h + Φ * (ucc h * (c h - luB0 b0 h) - ucl h * n h) - θ h = 0)
    (hb : ∀ h, -(1 + Φ) * ul h - Φ * (ucl h * (c h - luB0 b0 h) - ull h * n h) + θ h = 0)
    (hImpl : HasSum (fun t => stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t)
      (uc [] * b0)) : Φ ≠ 0 := by
  intro hΦ
  have hu : ∀ h, uc h = θ h ∧ ul h = θ h := fun h => eq_16_12_9 hΦ (ha h) (hb h)
  have hpv := lu_phi_zero_pv hfeas hu (huc []).ne' hImpl
  have hnn : ∀ t, 0 ≤ stNodeSum (fun h => luW β P h * uc h / uc [] * g h) [] t := by
    intro t
    have hG : ∀ h, (fun _ : List S => (0 : ℝ)) h ≤ luW β P h * uc h / uc [] * g h := by
      intro h
      have hw : 0 ≤ luW β P h := mul_nonneg (pow_nonneg hβ _) (P.nonneg h)
      exact mul_nonneg (div_nonneg (mul_nonneg hw (huc h).le) (huc []).le) (hg h)
    simpa [lu_nodeSum_zero] using lu_nodeSum_mono hG t []
  have := hasSum_le hnn hasSum_zero hpv
  linarith

/-- LS, Exercise 16.13, p. 755: the date-0 allocation differs from the continuation allocation
for the same purchases. If (16.12.4) and (16.12.5) hold at the same `(c, g)` with the same
marginal utilities, then `Φb₀(u_cc − u_cℓ) = 0`; so with `Φ ≠ 0`, `b₀ ≠ 0` and `u_cc ≠ u_cℓ`,
`c₀ ≠ c`. -/
theorem exercise_16_13_period0 {Φ uc ul ucc ucl ull c g b0 : ℝ} (hΦ : Φ ≠ 0) (hb0 : b0 ≠ 0)
    (hu : ucc ≠ ucl)
    (h4 : (1 + Φ) * uc + Φ * (c * ucc - (c + g) * ucl) =
      (1 + Φ) * ul + Φ * (c * ucl - (c + g) * ull))
    (h5 : (1 + Φ) * uc + Φ * (c * ucc - (c + g) * ucl) - Φ * ucc * b0 =
      (1 + Φ) * ul + Φ * (c * ucl - (c + g) * ull) - Φ * ucl * b0) : False := by
  have : Φ * b0 * (ucc - ucl) = 0 := by linear_combination h4 - h5
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact hΦ h'
    · exact hb0 h'
  · exact hu (sub_eq_zero.1 h)

/-- LS, Exercise 16.13, p. 755, with `u = log c + κℓ` (§16.13.4): for `b₀ > 0` and `Φ, κ > 0`,
(16.13.1a,b) give `c₀ > c`, the period-0 labour tax is below the continuation tax
(`1 − τ = κc`), and the period-0 one-period bond price `β(1/c)/(1/c₀)` exceeds `β`. -/
theorem exercise_16_13_log {β Φ κ c c0 b0 τ τ0 : ℝ} (hβ : 0 < β) (hΦ : 0 < Φ) (hκ : 0 < κ)
    (hc : 0 < c) (hc0 : 0 < c0) (hb0 : 0 < b0) (h1a : 1 / c = (1 + Φ) * κ)
    (h1b : 1 / c0 + Φ * b0 / c0 ^ 2 = (1 + Φ) * κ) (ht : 1 - τ = κ * c)
    (ht0 : 1 - τ0 = κ * c0) : c < c0 ∧ τ0 < τ ∧ β < β * (1 / c) / (1 / c0) := by
  have hcc := (sm_c0_vs_c hΦ hc hc0 h1a h1b).1.2 hb0
  exact ⟨hcc, (sm_tax_order hκ ht ht0).2 hcc, (sm_price_order hβ hc).2 hcc⟩

/-- LS, Exercise 16.13, p. 755, example 2 with `b₀ > 0`: between date `1` and `T` the allocation
and the bond price `β` are constant, so the debt satisfies `b_t = r + βb_{t+1}` with `r > 0` the
constant revenue. Then `b_{t+1} = (b_t − r)/β`, and the debt falls, `b_{t+1} < b_t`, iff
`(1 − β)b_t < r`; in particular it is not negative in general (compare `sm_ex2_debt` for
`b₀ = 0`). -/
theorem exercise_16_13_ex2 {β r bt bt1 : ℝ} (hβ0 : 0 < β) (hrec : bt = r + β * bt1) :
    bt1 = (bt - r) / β ∧ (bt1 < bt ↔ (1 - β) * bt < r) := by
  have e : bt1 = (bt - r) / β := by rw [eq_div_iff hβ0.ne']; linarith
  refine ⟨e, ?_⟩
  rw [e, div_lt_iff₀ hβ0]
  constructor <;> intro h <;> linarith

end LS.OptimalTaxation
