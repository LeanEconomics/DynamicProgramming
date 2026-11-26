/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOptimalTaxation.Exercises6

/-!
# Exercise 16.12: a Lucas–Stokey economy with a labour tax (LS, pp. 752–755)

Ljungqvist and Sargent (LS), Exercise 16.12: `u(c) + l`, `y = n = 1 − l`, a labour tax and
history-contingent debt; `g = .1` except at `t = 2` and `t = 3`, where `g = .2` or `.1` with
probability `.5` (read as independent draws).

* (a) The printed hint reuses the five states of Exercise 16.11, in which `g_3 = g_L` for sure:
  every history with `g_3 = g_H` has probability zero (`exercise_16_12_a_hint`). Seven states are
  needed, `(0, g_L), (1, g_L), (2, g_L), (2, g_H), (3, g_L), (3, g_H), (t ≥ 4, g_L)` (`Fin 7`
  values `0, …, 6`): `exercise_16_12_a` (stochastic matrix) and (b) `exercise_16_12_b`: each of
  the four histories `(1, 2, {3, 4}, {5, 6})` has probability `1/4` at `t = 3`, all others zero.
* (c–e) With `u_ℓ = 1` the household's conditions give `(1 − τ_t)u'(c_t) = 1` and the Arrow prices
  `p(s'|sᵗ) = βP(s, s')u'(c_{t+1})/u'(c_t)` (`exercise_16_12_e`).
* (g, h) A constant tax `τ̄` fixes `c` (`u'(c) = 1/(1 − τ̄)`), so `p = βP`; expected purchases
  have present value `.1/(1 − β) + (β² + β³)/20` and the budget (2) is
  `b₀ = τ̄c/(1 − β) − (1 − τ̄)(.1/(1 − β) + (β² + β³)/20)` (`exercise_16_12_g`); the
  state-contingent debt pays `(1 − τ̄)(g_H − g_L)` less after each high draw, at `t = 2` and at
  `t = 3` (`exercise_16_12_h`).
* (i–k) With `n = c + g` the node term of the Ramsey Lagrangian has derivative
  `u'(c) − 1 + Φ[u''(c)c + u'(c) − 1]`, independent of `g`; at `t = 0` the term `−Φu''(c₀)b₀` is
  added (`exercise_16_12_i`). Consumption and the tax are constant for `t ≥ 1` while labour
  absorbs `g` (`exercise_16_12_i_const`), and a continuation of the Ramsey plan is a Ramsey plan
  only if the inherited debt is zero (`exercise_16_12_k`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.12(a), p. 754: the printed five-state hint cannot represent the economy:
with `g = g_H` only in state `(2, g_H)`, every history `s_0, …, s_3` with `g_3 = g_H` has
probability zero under the chain of Exercise 16.11, whereas `Pr(g_3 = g_H) = .5`. -/
theorem exercise_16_12_a_hint (s : ℕ → Fin 5) (h3 : (s 3).val = 3) :
    exercise_16_11_prob s 3 = 0 := by
  rw [exercise_16_11_b s 3 (by norm_num)]
  have : ¬ ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
      ∀ i, 3 ≤ i → i ≤ 3 → (s i).val = 4) := fun h => by
    have := h.2.2.2 3 le_rfl le_rfl; omega
  rw [ite_eq_right this]

/-- LS, Exercise 16.12(a), p. 754: the transition matrix on the seven states
`(0, g_L), (1, g_L), (2, g_L), (2, g_H), (3, g_L), (3, g_H), (t ≥ 4, g_L)`. -/
noncomputable def exercise_16_12_P (i j : Fin 7) : ℝ :=
  if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ (j.val = 2 ∨ j.val = 3) then 1 / 2
  else if (i.val = 2 ∨ i.val = 3) ∧ (j.val = 4 ∨ j.val = 5) then 1 / 2
  else if 4 ≤ i.val ∧ j.val = 6 then 1 else 0

/-- LS, Exercise 16.12(a), p. 754: the initial distribution, concentrated on `(0, g_L)`. -/
noncomputable def exercise_16_12_pi0 (i : Fin 7) : ℝ := if i.val = 0 then 1 else 0

/-- LS, Exercise 16.12(a), p. 754: `P` is a stochastic matrix and `π₀` a distribution. -/
theorem exercise_16_12_a :
    (∀ i j, 0 ≤ exercise_16_12_P i j) ∧ (∀ i, ∑ j, exercise_16_12_P i j = 1) ∧
      (∀ i, 0 ≤ exercise_16_12_pi0 i) ∧ ∑ i, exercise_16_12_pi0 i = 1 := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · unfold exercise_16_12_P; split_ifs <;> norm_num
  · rw [Fin.sum_univ_seven]; fin_cases i <;> norm_num [exercise_16_12_P]
  · unfold exercise_16_12_pi0; split_ifs <;> norm_num
  · rw [Fin.sum_univ_seven]; norm_num [exercise_16_12_pi0]

/-- LS, Exercise 16.12(b), p. 754: the probability of a history `s_0, s_1, s_2, s_3` is `1/4` if it
is one of `(1, 2, {3, 4}, {5, 6})` and `0` otherwise; so `g_2` and `g_3` are independent and each
equals `g_H` with probability `1/2`. -/
theorem exercise_16_12_b (a b c d : Fin 7) :
    exercise_16_12_pi0 a * exercise_16_12_P a b * exercise_16_12_P b c * exercise_16_12_P c d =
      if a.val = 0 ∧ b.val = 1 ∧ (c.val = 2 ∨ c.val = 3) ∧ (d.val = 4 ∨ d.val = 5) then 1 / 4
      else 0 := by
  have hab : exercise_16_12_pi0 a * exercise_16_12_P a b =
      if a.val = 0 ∧ b.val = 1 then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [exercise_16_12_P, exercise_16_12_pi0]
  rw [hab]
  by_cases h1 : a.val = 0 ∧ b.val = 1
  · have hb : b = 1 := Fin.ext h1.2
    subst hb
    have hc : exercise_16_12_P 1 c = if c.val = 2 ∨ c.val = 3 then 1 / 2 else 0 := by
      fin_cases c <;> norm_num [exercise_16_12_P]
    rw [ite_eq_left h1, one_mul, hc]
    by_cases h2 : c.val = 2 ∨ c.val = 3
    · have hd : exercise_16_12_P c d = if d.val = 4 ∨ d.val = 5 then 1 / 2 else 0 := by
        have h' : ∀ c' d' : Fin 7, (c'.val = 2 ∨ c'.val = 3) →
            exercise_16_12_P c' d' = if d'.val = 4 ∨ d'.val = 5 then 1 / 2 else 0 := by
          intro c' d' hc'
          fin_cases c' <;> fin_cases d' <;> simp_all [exercise_16_12_P]
        exact h' c d h2
      rw [ite_eq_left h2, hd]
      by_cases h3 : d.val = 4 ∨ d.val = 5
      · rw [ite_eq_left h3, ite_eq_left ⟨h1.1, rfl, h2, h3⟩]; norm_num
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.2.2.2), mul_zero]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2.2.1), zero_mul]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), zero_mul, zero_mul]

/-- LS, Exercise 16.12(c–e), p. 754: with `u_ℓ = 1` and wage one the household's conditions
`βᵗΠ_t u'(c_t) = λq_t` and `βᵗΠ_t = λq_t(1 − τ_t)` give `(1 − τ_t)u'(c_t) = 1`; with
`Π_{t+1} = Π_tP(s, s')` the Arrow price is `p(s'|sᵗ) = βP(s, s')u'(c_{t+1})/u'(c_t)`. -/
theorem exercise_16_12_e {β lam pr Pss q q1 τ up up1 : ℝ} (t : ℕ) (hβ : β ≠ 0) (hpr : pr ≠ 0)
    (hlam : lam ≠ 0) (hup : up ≠ 0) (hc : β ^ t * pr * up = lam * q)
    (hn : β ^ t * pr = lam * q * (1 - τ)) (hc1 : β ^ (t + 1) * (pr * Pss) * up1 = lam * q1) :
    (1 - τ) * up = 1 ∧ q1 / q = β * Pss * up1 / up := by
  have hb : β ^ t * pr ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) hpr
  have hq : q ≠ 0 := by
    intro h; rw [h, mul_zero] at hc; exact mul_ne_zero hb hup hc
  constructor
  · have : β ^ t * pr * ((1 - τ) * up - 1) = 0 := by linear_combination (1 - τ) * hc - hn
    linarith [(mul_eq_zero.1 this).resolve_left hb]
  · rw [div_eq_div_iff hq hup]
    have : lam * (q1 * up - β * Pss * up1 * q) = 0 := by
      rw [pow_succ] at hc1; linear_combination β * Pss * up1 * hc - up * hc1
    linarith [(mul_eq_zero.1 this).resolve_left hlam]

/-- LS, Exercise 16.12(g), p. 754: under a constant tax `τ̄`, `c` is constant and `q_t = βᵗΠ_t`.
Expected purchases are `.1` except `.15` at `t = 2, 3`, with present value
`.1/(1 − β) + (β² + β³)/20`; the budget (2), `∑βᵗE[τ̄(c + g_t) − g_t] = b₀`, is
`b₀ = τ̄c/(1 − β) − (1 − τ̄)(.1/(1 − β) + (β² + β³)/20)`. -/
theorem exercise_16_12_g {β τ c b0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbud : HasSum (fun t : ℕ => β ^ t * (τ * c - (1 - τ) *
      (1 / 10 + if t = 2 ∨ t = 3 then 1 / 20 else 0))) b0) :
    HasSum (fun t : ℕ => β ^ t * (1 / 10 + if t = 2 ∨ t = 3 then 1 / 20 else 0))
        (1 / 10 / (1 - β) + (β ^ 2 + β ^ 3) / 20) ∧
      b0 = τ * c / (1 - β) - (1 - τ) * (1 / 10 / (1 - β) + (β ^ 2 + β ^ 3) / 20) := by
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  have hpv : HasSum (fun t : ℕ => β ^ t * (1 / 10 + if t = 2 ∨ t = 3 then 1 / 20 else 0))
      (1 / 10 / (1 - β) + (β ^ 2 + β ^ 3) / 20) := by
    have h2 := ((hg.mul_right (1 / 10)).add (hasSum_ite_eq 2 (β ^ 2 / 20))).add
      (hasSum_ite_eq 3 (β ^ 3 / 20))
    convert h2 using 1
    · funext t
      by_cases h2 : t = 2
      · subst h2; simp; ring
      · by_cases h3 : t = 3
        · subst h3; simp; ring
        · simp [h2, h3]
    · rw [div_eq_mul_inv]; ring
  refine ⟨hpv, ?_⟩
  have h3 := (hg.mul_right (τ * c)).sub (hpv.mul_left (1 - τ))
  have e := hbud.unique (by convert h3 using 1; funext t; ring)
  rw [e, div_eq_mul_inv]; ring

/-- LS, Exercise 16.12(g, h), p. 754: under the constant tax the debt is the value of future
surpluses `σ(g) = τ̄(c + g) − g`: `b₆ = σ_L + βb₆`, `b₄ = σ_L + βb₆`, `b₅ = σ_H + βb₆`,
`b₂ = σ_L + β(b₄ + b₅)/2`, `b₃ = σ_H + β(b₄ + b₅)/2`. Then `b₄ = b₆` and each high draw lowers
the payout by `(1 − τ̄)(g_H − g_L) > 0` (for `τ̄ < 1`): `b₅ < b₄` at `t = 3` and `b₃ < b₂` at
`t = 2`; every history `(1, 2, a, d, 7, 7, …)` receives `b_a` at `t = 2`, `b_d` at `t = 3` and
`b₆ = b₄` afterwards. -/
theorem exercise_16_12_h {β τ c gL gH b2 b3 b4 b5 b6 : ℝ} (hτ : τ < 1) (hg : gL < gH)
    (h6 : b6 = τ * (c + gL) - gL + β * b6) (h4 : b4 = τ * (c + gL) - gL + β * b6)
    (h5 : b5 = τ * (c + gH) - gH + β * b6)
    (h2 : b2 = τ * (c + gL) - gL + β * ((b4 + b5) / 2))
    (h3 : b3 = τ * (c + gH) - gH + β * ((b4 + b5) / 2)) :
    b4 = b6 ∧ b5 = b4 - (1 - τ) * (gH - gL) ∧ b3 = b2 - (1 - τ) * (gH - gL) ∧ b5 < b4 ∧
      b3 < b2 := by
  have hp : 0 < (1 - τ) * (gH - gL) := mul_pos (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- LS, Exercise 16.12(i), p. 755: with `n = c + g`, the node term of the Ramsey Lagrangian,
`u(c) + 1 − c − g + Φ[u'(c)c − c − g]`, has derivative `u'(c) − 1 + Φ[u''(c)c + u'(c) − 1]`
(independent of `g`); the date-0 term, which adds `−Φu'(c₀)b₀`, has the extra derivative
`−Φu''(c₀)b₀`. -/
theorem exercise_16_12_i {Φ g b0 c up upp : ℝ} {u u' : ℝ → ℝ} (hu : HasDerivAt u up c)
    (hu' : HasDerivAt u' upp c) (hup : u' c = up) :
    HasDerivAt (fun y => u y + 1 - (y + g) + Φ * (u' y * y - (y + g)))
        (up - 1 + Φ * (upp * c + up - 1)) c ∧
      HasDerivAt (fun y => u y + 1 - (y + g) + Φ * (u' y * y - (y + g)) - Φ * u' y * b0)
        (up - 1 + Φ * (upp * c + up - 1) - Φ * upp * b0) c := by
  have hy : HasDerivAt (fun y : ℝ => y + g) 1 c := (hasDerivAt_id' c).add_const g
  have h1 := ((hu.add_const 1).sub hy).add (((hu'.mul (hasDerivAt_id' c)).sub hy).const_mul Φ)
  have h1' : HasDerivAt (fun y => u y + 1 - (y + g) + Φ * (u' y * y - (y + g)))
      (up - 1 + Φ * (upp * c + up - 1)) c := by
    convert h1 using 1; rw [hup]; ring
  exact ⟨h1', h1'.sub ((hu'.const_mul Φ).mul_const b0)⟩

/-- LS, Exercise 16.12(i, j), p. 755: if the residual `D(c) = u'(c) − 1 + Φ[u''(c)c + u'(c) − 1]`
has one root and vanishes at every node of date `t ≥ 1`, then consumption and the labour tax
`τ = 1 − 1/u'(c)` (from `(1 − τ)u'(c) = 1`) are the same at all those nodes while labour
`n = c + g` moves one for one with `g`. -/
theorem exercise_16_12_i_const {ι : Type*} {D up : ℝ → ℝ}
    (huniq : ∀ x y, D x = 0 → D y = 0 → x = y) {c τ n g : ι → ℝ} (hD : ∀ i, D (c i) = 0)
    (hτ : ∀ i, (1 - τ i) * up (c i) = 1) (hn : ∀ i, n i = c i + g i) (i j : ι) :
    c i = c j ∧ τ i = τ j ∧ n i - n j = g i - g j := by
  have hc := huniq _ _ (hD i) (hD j)
  refine ⟨hc, ?_, by rw [hn i, hn j, hc]; ring⟩
  have e1 := hτ i
  have e2 := hτ j
  rw [hc] at e1
  have hne : up (c j) ≠ 0 := by intro h; rw [h, mul_zero] at e2; exact zero_ne_one e2
  have : up (c j) * (τ j - τ i) = 0 := by linear_combination e1 - e2
  linarith [(mul_eq_zero.1 this).resolve_left hne]

/-- LS, Exercise 16.12(k), p. 755: a continuation of the Ramsey plan is not a Ramsey plan. If the
continuation consumption satisfies the date-`t ≥ 1` condition and also the date-0 condition of
a planner inheriting debt `b` (with the same `Φ ≠ 0`), then `Φu''(c)b = 0`, so `b = 0` when
`u'' ≠ 0`. -/
theorem exercise_16_12_k {Φ b c up upp : ℝ} (hΦ : Φ ≠ 0) (hu : upp ≠ 0)
    (h1 : up - 1 + Φ * (upp * c + up - 1) = 0)
    (h0 : up - 1 + Φ * (upp * c + up - 1) - Φ * upp * b = 0) : b = 0 := by
  have : Φ * upp * b = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hΦ hu)

end LS.OptimalTaxation
