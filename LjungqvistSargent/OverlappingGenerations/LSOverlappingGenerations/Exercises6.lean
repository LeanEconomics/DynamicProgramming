/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Exercises5
import LSOverlappingGenerations.DeficitFinance

/-!
# Exercises 9.9 (social security and the price level) and 9.10 (seigniorage)

LS, Exercises 9.9–9.10, pp. 373–375. Log utility.

**Exercise 9.9.** Each young agent is endowed with `(y, 0)`; currency `m` per young agent (the
book's `H/N`).
* (a) Economy I has exactly one equilibrium with valued currency: `νₜ = y/(2m)`, i.e.
  `p = 2m/y` (`exercise_9_9_a`), since the young save `y/2` whatever the return
  (`ls_ex99_saving`).
* (b) With social security `τ ∈ (0, y)` the effective endowment is `(y − τ, τ)`; an equilibrium
  with valued currency exists iff `τ < y/2` (`exercise_9_9_b`).
* (c) It is not unique: the equilibria are `pₜ = 2m/(y − 2τ) + c((y − τ)/τ)ᵗ`, `c ≥ 0`
  (`exercise_9_9_c`).
* (d) The stationary one is unique, `p = 2m/(y − 2τ)`, and the price level rises (the value of
  currency falls) with the size `τ` of the system (`exercise_9_9_d`).

**Exercise 9.10.** `N₁` lenders `(α, 0)`, `N₂` borrowers `(0, β)`; write `a = N₁α`, `b = N₂β`,
`b < a`. Money grows as `H(t) = zH(t−1)`, `z ≥ 1`, and finances `Gₜ = (H(t) − H(t−1))/p(t)`.
* (a) Without valued currency `R = b/a < 1` (`exercise_9_10_a`).
* (b) That equilibrium is not Pareto optimal: a transfer `δ = α(1 − R)/4` from every young lender
  to the old lenders (the initial old receive the first one) makes every lender generation and
  the initial old strictly better off, the borrowers unaffected (`exercise_9_10_b`).
* (c) If `1/z > b/a` there is a continuum: `p(t) = zᵗ(P* + c(a/(bz))ᵗ)`, `c ≥ 0`
  (`exercise_9_10_c`).
* (d) The stationary one is the quantity theory `p(t) = qH(t)`, `q = 2/(a − bz)`, with return
  `1/z` on currency and loans (`exercise_9_10_d`).
* (e) If `1/z ≤ b/a` there is no equilibrium with valued currency (`exercise_9_10_e`).
* (f) Stationary seigniorage `G(z) = (1 − 1/z)(a − bz)/2` is a Laffer curve in `1/z`, maximised
  exactly at `z* = √a/√b`, which lies strictly between `1` and the largest admissible value
  `a/b` (`exercise_9_10_f`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **The saving of a young agent `(y, 0)`** (LS, Exercise 9.9). With log utility, values of
currency `ν₁, ν₂ > 0` and `m > 0`, holding `m` is optimal iff real balances are `ν₁m = y/2`,
whatever the return. -/
theorem ls_ex99_saving {y ν₁ ν₂ m : ℝ} (hy : 0 < y) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hm : 0 < m) :
    lsMoneyOpt Real.log ν₁ ν₂ y 0 m ↔ ν₁ * m = y / 2 := by
  have hU : ∀ m', 0 < y - ν₁ * m' → 0 < 0 + ν₂ * m' →
      Real.log (y - ν₁ * m') + Real.log (0 + ν₂ * m') =
        Real.log ((y - ν₁ * m') * (ν₁ * m')) + Real.log (ν₂ / ν₁) := by
    intro m' h1 h2
    have hm' : 0 < m' := by nlinarith
    rw [zero_add, Real.log_mul h1.ne' (by positivity), Real.log_div hν₂.ne' hν₁.ne',
      Real.log_mul hν₂.ne' hm'.ne', Real.log_mul hν₁.ne' hm'.ne']
    ring
  have amgm : ∀ x : ℝ, (y - x) * x ≤ y / 2 * (y / 2) := fun x => by
    nlinarith [sq_nonneg (x - y / 2)]
  have hstar : y - ν₁ * (y / 2 / ν₁) = y / 2 ∧ ν₁ * (y / 2 / ν₁) = y / 2 :=
    ⟨by field_simp; ring, by field_simp⟩
  constructor
  · rintro ⟨-, h1, h2, h⟩
    have h3 := h (y / 2 / ν₁) (by positivity) (by rw [hstar.1]; positivity)
      (by rw [zero_add]; positivity)
    rw [hU _ (by rw [hstar.1]; positivity) (by rw [zero_add]; positivity), hU m h1 h2,
      hstar.1, hstar.2] at h3
    have h4 : Real.log (y / 2 * (y / 2)) ≤ Real.log ((y - ν₁ * m) * (ν₁ * m)) := by linarith
    rw [Real.log_le_log_iff (by positivity) (mul_pos h1 (by positivity))] at h4
    nlinarith [sq_nonneg (ν₁ * m - y / 2)]
  · intro h
    refine ⟨hm.le, by rw [h]; linarith, by rw [zero_add]; positivity, fun m' _ h1 h2 => ?_⟩
    rw [hU m' h1 h2, hU m (by rw [h]; linarith) (by rw [zero_add]; positivity), h]
    have := Real.log_le_log (mul_pos h1 (by nlinarith)) (amgm (ν₁ * m'))
    rw [show y - y / 2 = y / 2 by ring]
    linarith

/-- **Exercise 9.9(a): economy I** (LS, p. 373). For `y, m > 0`, `ν` is an equilibrium with valued
currency (with the money-equilibrium allocation) iff `νₜ = y/(2m)` for all `t ≥ 1`: it exists and
is unique, with price level `p = 2m/y`. -/
theorem exercise_9_9_a {y m : ℝ} {ν : ℕ → ℝ} (hy : 0 < y) (hm : 0 < m) :
    (lsMoneyEquilibrium Real.log (fun _ => y) (fun _ => 0) m ν (fun i => y - ν i * m)
        (fun t => 0 + ν t * m) ∧ lsMonetary ν) ↔ ∀ t ≥ 1, ν t = y / (2 * m) := by
  have hν0 : 0 < y / (2 * m) := by positivity
  constructor
  · rintro ⟨⟨-, -, h⟩, hν⟩ t ht
    have := (ls_ex99_saving hy (hν t ht) (hν (t + 1) (by omega)) hm).1 (h t ht).1
    rw [eq_div_iff (by positivity)]
    linarith
  · intro h
    have hν : ∀ t ≥ 1, 0 < ν t := fun t ht => by rw [h t ht]; exact hν0
    refine ⟨⟨fun t ht => (hν t ht).le, rfl, fun i hi => ⟨?_, rfl, rfl⟩⟩, hν⟩
    refine (ls_ex99_saving hy (hν i hi) (hν (i + 1) (by omega)) hm).2 ?_
    rw [h i hi]; field_simp

/-- **Exercise 9.9(b)–(c): economy II** (LS, p. 373). With social security `τ ∈ (0, y)` and
`m > 0`, positive prices `p` are an equilibrium with valued currency iff
`pₜ = 2m/((y − τ)(1 − τ/(y − τ))) + c((y − τ)/τ)ᵗ` for some `c ≥ 0`, provided `τ < y/2`. -/
theorem exercise_9_9_c {y τ m : ℝ} {p : ℕ → ℝ} (hτ : 0 < τ) (hτ2 : τ < y / 2) (hm : 0 < m)
    (hp : ∀ t ≥ 1, 0 < p t) :
    lsMoneyEquilibrium Real.log (fun _ => y - τ) (fun _ => τ) m (fun t => (p t)⁻¹)
        (fun i => y - τ - (p i)⁻¹ * m) (fun t => τ + (p t)⁻¹ * m) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1,
        p t = 2 * m / ((y - τ) * (1 - τ / (y - τ))) + c * ((y - τ) / τ) ^ t := by
  rw [ls_log_monetary_iff hm (by linarith) hτ hp, ← eq_9_4_8 hm (by linarith) hτ]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

/-- **Exercise 9.9(b): existence iff `τ < y/2`** (LS, p. 373). For `τ ∈ (0, y)` and `m > 0`, an
equilibrium of economy II with valued currency exists iff `τ < y/2`. -/
theorem exercise_9_9_b {y τ m : ℝ} (hτ : 0 < τ) (hτy : τ < y) (hm : 0 < m) :
    (∃ p : ℕ → ℝ, (∀ t ≥ 1, 0 < p t) ∧
      lsMoneyEquilibrium Real.log (fun _ => y - τ) (fun _ => τ) m (fun t => (p t)⁻¹)
        (fun i => y - τ - (p i)⁻¹ * m) (fun t => τ + (p t)⁻¹ * m)) ↔ τ < y / 2 := by
  constructor
  · rintro ⟨p, hp, he⟩
    by_contra hge
    push Not at hge
    have hrec := (ls_log_monetary_iff hm (by linarith) hτ hp).1 he
    exact ls_ex_947_none hm (by linarith) (by linarith) hp hrec
  · intro hτ2
    have hpos : 0 < 2 * m / ((y - τ) * (1 - τ / (y - τ))) := by
      have : (y - τ) * (1 - τ / (y - τ)) = y - 2 * τ := by
        field_simp [(by linarith : y - τ ≠ 0)]; ring
      rw [this]; exact div_pos (by positivity) (by linarith)
    refine ⟨fun _ => 2 * m / ((y - τ) * (1 - τ / (y - τ))), fun _ _ => hpos, ?_⟩
    exact (exercise_9_9_c hτ hτ2 hm fun _ _ => hpos).2 ⟨0, le_rfl, fun t _ => by ring⟩

/-- **Exercise 9.9(d): the stationary equilibrium and the size of social security** (LS, p. 373).
For `0 < τ < y/2` the stationary price level is `2m/((y − τ)(1 − τ/(y − τ))) = 2m/(y − 2τ)`; it is
strictly increasing in `τ` on `[0, y/2)` (economy I is `τ = 0`). -/
theorem exercise_9_9_d {y τ τ' m : ℝ} (hm : 0 < m) (hτ : 0 ≤ τ) (hττ : τ < τ') (hτ2 : τ' < y / 2) :
    2 * m / ((y - τ') * (1 - τ' / (y - τ'))) = 2 * m / (y - 2 * τ') ∧
      2 * m / (y - 2 * τ) < 2 * m / (y - 2 * τ') := by
  refine ⟨?_, div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)⟩
  have : (y - τ') * (1 - τ' / (y - τ')) = y - 2 * τ' := by
    field_simp [(by linarith : y - τ' ≠ 0)]; ring
  rw [this]

/-- **Exercise 9.10(a)** (LS, p. 374). Without valued currency the gross interest rate is
`R = N₂β/(N₁α)`, below `1` by assumption. -/
theorem exercise_9_10_a {N₁ N₂ α β R : ℝ} (hN₁ : 0 < N₁) (hα : 0 < α) (hR : 0 < R)
    (hb : N₂ * β < N₁ * α) :
    (N₁ * (α / 2) + N₂ * (-(β / (2 * R))) = 0 ↔ R = N₂ * β / (N₁ * α)) ∧
      N₂ * β / (N₁ * α) < 1 :=
  ⟨ls_het_nonmonetary_log hN₁ hα hR, by rw [div_lt_one (by positivity)]; exact hb⟩

/-- **Exercise 9.10(b): the equilibrium without valued currency is not Pareto optimal** (LS,
p. 374). Lenders consume `(α/2, Rα/2)` with `R < 1`. Let every young lender hand
`δ = α(1 − R)/4 > 0` to the old lenders (the initial old receive the first transfer): each
period's resources are unchanged, borrowers are unaffected, the initial old gain `δ`, and every
lender generation is strictly better off. -/
theorem exercise_9_10_b {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (hR1 : R < 1) :
    0 < α * (1 - R) / 4 ∧ 0 < α / 2 - α * (1 - R) / 4 ∧
      (α / 2 - α * (1 - R) / 4) + (R * (α / 2) + α * (1 - R) / 4) = α / 2 + R * (α / 2) ∧
      Real.log (α / 2) + Real.log (R * (α / 2)) <
        Real.log (α / 2 - α * (1 - R) / 4) + Real.log (R * (α / 2) + α * (1 - R) / 4) := by
  have hδ : 0 < α * (1 - R) / 4 := by have : 0 < 1 - R := by linarith
                                      positivity
  refine ⟨hδ, by nlinarith, by ring, ?_⟩
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by nlinarith) (by positivity)]
  apply Real.log_lt_log (by positivity)
  -- `(α/2 − δ)(Rα/2 + δ) − (α/2)(Rα/2) = δ(α(1 − R)/2 − δ) = δ²`
  nlinarith [mul_pos hδ hδ]

/-- **Exercise 9.10(c): a continuum of equilibria** (LS, p. 374). With `H(t) = zᵗH₀`, `H₀ > 0`,
`z > 0`, and `0 < bz < a` (i.e. `1/z > b/a`), positive prices `p` clear the market,
`(a − b·p(t+1)/p(t))/2 = H(t)/p(t)`, at every `t ≥ 1` iff
`p(t)/zᵗ = 2H₀/(a(1 − bz/a)) + c(a/(bz))ᵗ` for some `c ≥ 0`. -/
theorem exercise_9_10_c {a b z H₀ : ℝ} {p : ℕ → ℝ} (hb : 0 < b) (hz : 0 < z) (hbz : b * z < a)
    (hH : 0 < H₀) (hp : ∀ t ≥ 1, 0 < p t) :
    (∀ t ≥ 1, (a - b * (p (t + 1) / p t)) / 2 = z ^ t * H₀ / p t) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1,
        p t / z ^ t = 2 * H₀ / (a * (1 - b * z / a)) + c * (a / (b * z)) ^ t := by
  have ha : 0 < a := (mul_pos hb hz).trans hbz
  rw [← eq_9_4_8 (p := fun t => p t / z ^ t) hH hbz (by positivity)]
  have step : ∀ t ≥ 1, ((a - b * (p (t + 1) / p t)) / 2 = z ^ t * H₀ / p t ↔
      p t / z ^ t = 2 * H₀ / a + b * z / a * (p (t + 1) / z ^ (t + 1))) := by
    intro t ht
    have hpt := hp t ht
    rw [← eq_9_4_7 ha (by positivity : 0 < p t / z ^ t)]
    have e1 : H₀ / (p t / z ^ t) = z ^ t * H₀ / p t := by field_simp
    have e2 : p (t + 1) / z ^ (t + 1) / (p t / z ^ t) * (b * z) = b * (p (t + 1) / p t) := by
      rw [pow_succ]; field_simp
    rw [e1, e2, eq_comm]
  constructor
  · intro h
    exact ⟨fun t ht => by have := hp t ht; positivity, fun t ht => (step t ht).1 (h t ht)⟩
  · rintro ⟨-, h⟩ t ht
    exact (step t ht).2 (h t ht)

/-- **Exercise 9.10(d): the quantity theory** (LS, p. 375). With `0 < bz < a`, the stationary
equilibrium `p(t) = qH(t)`, `q = 2/(a − bz)`, clears every market, its return on currency (and on
consumption loans) is `p(t)/p(t+1) = 1/z`, and it is the `c = 0` member of the continuum. -/
theorem exercise_9_10_d {a b z H₀ : ℝ} (hb : 0 < b) (hz : 0 < z) (hbz : b * z < a) (hH : 0 < H₀)
    (t : ℕ) :
    (a - b * (2 / (a - b * z) * (z ^ (t + 1) * H₀) / (2 / (a - b * z) * (z ^ t * H₀)))) / 2 =
        z ^ t * H₀ / (2 / (a - b * z) * (z ^ t * H₀)) ∧
      2 / (a - b * z) * (z ^ t * H₀) / (2 / (a - b * z) * (z ^ (t + 1) * H₀)) = 1 / z ∧
      2 / (a - b * z) * (z ^ t * H₀) / z ^ t = 2 * H₀ / (a * (1 - b * z / a)) + 0 := by
  have hd : 0 < a - b * z := by linarith
  have hzt : 0 < z ^ t := pow_pos hz t
  have ha : a ≠ 0 := ((mul_pos hb hz).trans hbz).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_succ]; field_simp
  · rw [pow_succ]; field_simp
  · rw [add_zero]
    have : a * (1 - b * z / a) = a - b * z := by field_simp
    rw [this]; field_simp

/-- **Exercise 9.10(e): no valued currency when `1/z ≤ b/a`** (LS, p. 375). If `0 < a ≤ bz`, no
positive price sequence clears the markets. -/
theorem exercise_9_10_e {a b z H₀ : ℝ} {p : ℕ → ℝ} (ha : 0 < a) (hz : 0 < z) (hbz : a ≤ b * z)
    (hH : 0 < H₀) (hp : ∀ t ≥ 1, 0 < p t)
    (h : ∀ t ≥ 1, (a - b * (p (t + 1) / p t)) / 2 = z ^ t * H₀ / p t) : False := by
  refine ls_ex_947_none (P := fun t => p t / z ^ t) hH ha hbz
    (fun t ht => by have := hp t ht; positivity) fun t ht => ?_
  have hpt := hp t ht
  rw [← eq_9_4_7 ha (by positivity : 0 < p t / z ^ t)]
  have e1 : H₀ / (p t / z ^ t) = z ^ t * H₀ / p t := by field_simp
  have e2 : p (t + 1) / z ^ (t + 1) / (p t / z ^ t) * (b * z) = b * (p (t + 1) / p t) := by
    rw [pow_succ]; field_simp
  rw [e1, e2]
  exact (h t ht).symm

/-- **Exercise 9.10(f): the seigniorage-maximising growth rate** (LS, p. 375). For `0 < b < a`,
stationary seigniorage `G(z) = (1 − 1/z)(a − bz)/2` satisfies `G(z) ≤ (√a − √b)²/2` for all
`z > 0`, with equality iff `z = √a/√b`; and `1 < √a/√b < a/b`: the maximiser is admissible and
strictly below the largest growth rate `a/b` compatible with valued currency. -/
theorem exercise_9_10_f {a b z : ℝ} (hb : 0 < b) (hab : b < a) (hz : 0 < z) :
    (1 - 1 / z) * ((a - b * z) / 2) ≤ (√a - √b) ^ 2 / 2 ∧
      ((1 - 1 / z) * ((a - b * z) / 2) = (√a - √b) ^ 2 / 2 ↔ z = √a / √b) ∧
      1 < √a / √b ∧ √a / √b < a / b := by
  have ha : 0 < a := hb.trans hab
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hlt : √b < √a := Real.sqrt_lt_sqrt hb.le hab
  have e : (1 - 1 / z) * ((a - b * z) / 2) = (a / 2 - b / (2 * (1 / z))) * (1 - 1 / z) := by
    field_simp
  obtain ⟨h1, h2⟩ := ls_laffer_max ha hb.le (one_div_pos.2 hz)
  rw [e]
  refine ⟨h1, h2.trans ?_, by rw [one_lt_div hsb]; exact hlt, ?_⟩
  · rw [one_div, inv_eq_iff_eq_inv, inv_div]
  · rw [div_lt_div_iff₀ hsb hb]
    have h3 : √a * √a = a := Real.mul_self_sqrt ha.le
    have h4 : √b * √b = b := Real.mul_self_sqrt hb.le
    nlinarith [mul_pos hsa hsb]

end LS.OverlappingGenerations
