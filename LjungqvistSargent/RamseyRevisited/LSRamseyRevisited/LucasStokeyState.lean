/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import LSOptimalTaxation

/-!
# The Lucas–Stokey economy: the state variable and time inconsistency (LS §20.2, pp. 857–864)

Ljungqvist and Sargent (LS), Chapter 20, §20.2: the Lucas–Stokey (1983) economy of §16.12 with a
finite Markov state `s`, transition matrix `Π(s′|s)` (here `pc s′ = Π(s′|sₜ)` at a node) and
government purchases `g(s)`.

* **(20.2.8)** (`eq_20_2_8`): substituting the household's first-order conditions (20.2.5),
  (20.2.6) and feasibility (20.2.2) into its budget (20.2.4), the scaled debt `x = u_c b`
  satisfies `x = u_c(n − g) − u_ℓn + β∑Π(s′|s)x′(s′)`; the proof reuses the Chapter 16 node
  budget `LS.OptimalTaxation.eq_16_12_11`. The same identity at the root with `x₀ = u_c(s₀)b₀`
  is the time-0 implementability condition (20.2.13) (`eq_20_2_13`).
* **§20.2.6–20.2.8** (pp. 862–864): the extra term `−Φ₀(u_cc − u_cℓ)b₀` of the time-0
  first-order condition (20.2.19) vanishes exactly in the three special cases (a)–(c)
  (`lr_special_cases`); outside them the time-0 labour supply differs from the time-`t ≥ 1`
  one at the same Markov state (`lr_time0_differs`); for `t ≥ 1` the allocation is a
  time-invariant function of the state when the first-order condition has one root
  (`lr_time_invariant`, which applies the Chapter 16 uniqueness argument
  `LS.OptimalTaxation.lu_history_independent` in Markov form); and the one-period Arrow prices
  are the same function of `(sₜ₊₁, sₜ)` for `t ≥ 1` but differ at `t = 0` unless
  `u_c(s₀)` takes its `t ≥ 1` value (`lr_arrow_prices`, `lr_arrow_price0_iff`).
* The recursive conditions (20.2.16) and (20.2.19) agree with the sequence conditions (16.12.4)
  and (16.12.5) of Chapter 16 (`lr_agrees_16_12_4`, `lr_agrees_16_12_5`). Given `Φ₀`, the
  degenerate state vector solves (16.12.14) (`lr_x_resolvent`).
-/

namespace LS.RamseyRevisited

variable {S : Type*} [Fintype S]

/-- **(20.2.8)** (LS, p. 859): with the budget (20.2.4) `c + ∑ p(s′)b′(s′) = (1 − τⁿ)n + b`, the
labour first-order condition (20.2.5) `1 − τⁿ = u_ℓ/u_c`, the Arrow prices (20.2.6)
`p(s′) = βΠ(s′|s)u_c(s′)/u_c`, feasibility (20.2.2) `c + g = n`, and the scaled debts
`x = u_c b`, `x′(s′) = u_c(s′)b′(s′)`, one has `x = u_c(n − g) − u_ℓn + β∑Π(s′|s)x′(s′)`. -/
theorem eq_20_2_8 {β uc ul c n g τ b x : ℝ} {pc ucs bs p xs : S → ℝ} (huc : uc ≠ 0)
    (h204 : c + ∑ s, p s * bs s = (1 - τ) * n + b) (h205 : 1 - τ = ul / uc)
    (h206 : ∀ s, p s = β * pc s * ucs s / uc) (h202 : c + g = n) (hx : x = uc * b)
    (hxs : ∀ s, xs s = ucs s * bs s) :
    x = uc * (n - g) - ul * n + β * ∑ s, pc s * xs s := by
  have h5a : ul = uc * (1 - τ) := by rw [h205]; field_simp
  have e := LS.OptimalTaxation.eq_16_12_11 huc h204 h202 h206 h5a
  simp only [hxs, hx]
  linear_combination -e

/-- **(20.2.13)** (LS, p. 861): at time 0 the same substitution gives the time-0
implementability condition `u_c b₀ = u_c(n₀ − g₀) − u_ℓn₀ + β∑Π(s₁|s₀)x′(s₁)`, in which the
time-0 planner faces `b₀` (not `x₀ = u_c b₀`) as its state. -/
theorem eq_20_2_13 {β uc ul c n g τ b0 : ℝ} {pc ucs bs p xs : S → ℝ} (huc : uc ≠ 0)
    (h204 : c + ∑ s, p s * bs s = (1 - τ) * n + b0) (h205 : 1 - τ = ul / uc)
    (h206 : ∀ s, p s = β * pc s * ucs s / uc) (h202 : c + g = n)
    (hxs : ∀ s, xs s = ucs s * bs s) :
    uc * b0 = uc * (n - g) - ul * n + β * ∑ s, pc s * xs s :=
  eq_20_2_8 huc h204 h205 h206 h202 rfl hxs

/-- LS, p. 862, cases (a)–(c): the extra term `Φ₀(u_cc − u_cℓ)b₀` of (20.2.19) is zero exactly
when (a) `b₀ = 0`, or (b) `u_cc = u_cℓ` (quasi-linear preferences have `u_cc = u_cℓ = 0`), or
(c) `Φ₀ = 0`. -/
theorem lr_special_cases (Φ0 ucc ucl b0 : ℝ) :
    Φ0 * (ucc - ucl) * b0 = 0 ↔ b0 = 0 ∨ ucc - ucl = 0 ∨ Φ0 = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  · rintro (h | h | h) <;> simp [h]

/-- LS, pp. 862–863: comparing (20.2.16) and (20.2.19). Write `D(n)` for the left side of the
time-`t ≥ 1` condition (20.2.16) at the Markov state `s₀` (with `Φ = Φ₀`, the partial
derivatives being functions of `n`). If `n₁` solves `D(n₁) = 0` and the time-0 labour supply
`n₀` solves (20.2.19) `D(n₀) − Φ₀(u_cc(n₀) − u_cℓ(n₀))b₀ = 0`, and the extra term is non-zero at
`n₁` (none of the special cases (a)–(c)), then `n₀ ≠ n₁`: the allocation and the labour tax at
`t = 0` differ from their values at later dates with the same state. -/
theorem lr_time0_differs {Φ0 g b0 n0 n1 : ℝ} {uc ul ucc ucl ulc ull : ℝ → ℝ}
    (h16 : (1 + Φ0) * (uc n1 - ul n1) +
      Φ0 * (n1 * (ull n1 - ulc n1) + (n1 - g) * (ucc n1 - ucl n1)) = 0)
    (h19 : (1 + Φ0) * (uc n0 - ul n0) +
      Φ0 * (n0 * (ull n0 - ulc n0) + (n0 - g) * (ucc n0 - ucl n0)) -
        Φ0 * (ucc n0 - ucl n0) * b0 = 0)
    (hne : Φ0 * (ucc n1 - ucl n1) * b0 ≠ 0) : n0 ≠ n1 := by
  rintro rfl
  exact hne (by linear_combination h16 - h19)

omit [Fintype S] in
/-- LS, p. 864: for `t ≥ 1` the allocation is a time-invariant function of the Markov state.
If, given `Φ`, the residual `D(n, g)` of (20.2.16) has at most one root in `n` for each `g`,
and the labour supply `nₜ` solves `D(nₜ, g(sₜ)) = 0` at every `t ≥ 1`, then `nₜ = nₜ′` whenever
`sₜ = sₜ′` (`t, t′ ≥ 1`), and so are `cₜ = nₜ − g(sₜ)` and `u_c(sₜ)`. -/
theorem lr_time_invariant {D : ℝ → ℝ → ℝ} (huniq : ∀ g n n', D n g = 0 → D n' g = 0 → n = n')
    {g : S → ℝ} {s : ℕ → S} {n : ℕ → ℝ} (hD : ∀ t, 1 ≤ t → D (n t) (g (s t)) = 0) {t t' : ℕ}
    (ht : 1 ≤ t) (ht' : 1 ≤ t') (hs : s t = s t') :
    n t = n t' ∧ n t - g (s t) = n t' - g (s t') := by
  have hn : n t = n t' := huniq _ _ _ (hD t ht) (hs ▸ hD t' ht')
  exact ⟨hn, by rw [hn, hs]⟩

omit [Fintype S] in
/-- LS, p. 864: if `u_c(sₜ) = U(sₜ)` for `t ≥ 1`, the Arrow prices (20.2.6)
`pₜ₊₁(sₜ₊₁|sᵗ) = βΠ(sₜ₊₁|sₜ)u_c(sₜ₊₁)/u_c(sₜ)` are, for `t ≥ 1`, the time-invariant function
`p(s′|s) = βΠ(s′|s)U(s′)/U(s)`. -/
theorem lr_arrow_prices {β : ℝ} {P : S → S → ℝ} {U : S → ℝ} {s : ℕ → S} {uc : ℕ → ℝ}
    (hU : ∀ t, 1 ≤ t → uc t = U (s t)) (t : ℕ) (ht : 1 ≤ t) :
    β * P (s t) (s (t + 1)) * uc (t + 1) / uc t =
      β * P (s t) (s (t + 1)) * U (s (t + 1)) / U (s t) := by
  rw [hU t ht, hU (t + 1) (by omega)]

/-- LS, p. 864: the time-0 Arrow price `p₀(s₁|s₀) = βΠ(s₁|s₀)U(s₁)/u_c(s₀)` equals the
time-invariant `p(s₁|s₀) = βΠ(s₁|s₀)U(s₁)/U(s₀)` iff `u_c(s₀) = U(s₀)` (with `βΠ(s₁|s₀)U(s₁) ≠ 0`
and both marginal utilities non-zero): the time-0 prices differ except when the date-0
allocation coincides with the `t ≥ 1` allocation at `s₀` (for instance `b₀ = 0`). -/
theorem lr_arrow_price0_iff {β Pr U1 U0 uc0 : ℝ} (hn : β * Pr * U1 ≠ 0) (hU0 : U0 ≠ 0)
    (huc0 : uc0 ≠ 0) : β * Pr * U1 / uc0 = β * Pr * U1 / U0 ↔ uc0 = U0 := by
  constructor
  · intro h
    rw [div_eq_div_iff huc0 hU0] at h
    exact mul_left_cancel₀ hn h.symm
  · rintro rfl
    rfl

omit [Fintype S] in
/-- LS, p. 863: the recursive condition (20.2.16) agrees with the sequence condition (16.12.4) of
Chapter 16. With `n = c + g` and `u_ℓc = u_cℓ`, (20.2.16) is the residual of
`LS.OptimalTaxation.eq_16_12_4` moved to one side. -/
theorem lr_agrees_16_12_4 (Φ uc ul ucc ucl ull c g : ℝ) :
    (1 + Φ) * (uc - ul) + Φ * ((c + g) * (ull - ucl) + ((c + g) - g) * (ucc - ucl)) =
      ((1 + Φ) * uc + Φ * (c * ucc - (c + g) * ucl)) -
        ((1 + Φ) * ul + Φ * (c * ucl - (c + g) * ull)) := by
  ring

omit [Fintype S] in
/-- LS, p. 863: the time-0 condition (20.2.19) agrees with (16.12.5)
(`LS.OptimalTaxation.eq_16_12_5`). The extra term `−Φ₀(u_cc − u_cℓ)b₀` is the difference of the
two `b₀` terms of (16.12.5). -/
theorem lr_agrees_16_12_5 (Φ uc ul ucc ucl ull c0 g0 b0 : ℝ) :
    (1 + Φ) * (uc - ul) + Φ * ((c0 + g0) * (ull - ucl) + ((c0 + g0) - g0) * (ucc - ucl)) -
        Φ * (ucc - ucl) * b0 =
      ((1 + Φ) * uc + Φ * (c0 * ucc - (c0 + g0) * ucl) - Φ * ucc * b0) -
        ((1 + Φ) * ul + Φ * (c0 * ucl - (c0 + g0) * ull) - Φ * ucl * b0) := by
  ring

/-- LS, p. 863: given `Φ₀`, the degenerate state `x(s)` for `t ≥ 1` solves (16.12.14). If the
time-invariant allocation gives `v(s) = u_c(n(s) − g(s)) − u_ℓn(s)` and the promises obey (20.2.10)
`x(s) = v(s) + β∑Π(s′|s)x(s′)`, then `x = (I − βΠ)⁻¹v`, by
`LS.OptimalTaxation.eq_16_12_14`. -/
theorem lr_x_resolvent [DecidableEq S] {β : ℝ} {P : S → S → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1) {v x : S → ℝ}
    (h2010 : ∀ s, x s = v s + β * ∑ s', P s s' * x s') :
    x = (1 - β • Matrix.of P)⁻¹.mulVec v := by
  refine (LS.OptimalTaxation.eq_16_12_14 (Pm := Matrix.of P) hβ0 hβ1 (fun i j => hP0 i j)
    (fun i => hP1 i) v x).1 ?_
  funext s
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  rw [h2010 s, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s' _ => by ring

end LS.RamseyRevisited
