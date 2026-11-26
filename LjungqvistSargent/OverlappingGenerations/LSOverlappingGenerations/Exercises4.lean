/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.LogSaving
import AKMMMoney.KarekenWallace

/-!
# Exercise 9.6: exchange-rate (in)determinacy

LS, Exercise 9.6, pp. 369–370 (Kareken–Wallace with storage and indexed bonds). In each of two
countries `N` poor `(α, 0)` and `N` rich agents are born each period, log utility. Poor agents can
hold only the two currencies; the rich store or lend at `R > 1`. Prices `pᵢ(t)`, values of
currency `1/pᵢ(t)`.

* (a) The poor's portfolio problem (`lsEx96PoorOpt`); a currency with a strictly lower return
  is not held (`ls_ex96_dominated`, `ls_ex96_poorOpt_comm`); with equal returns a poor agent's
  optimal real balances are `α/2` whatever the split (`ls_ex96_poor_saving`), so the currency
  markets clear iff `H₁(t)/p₁(t) + H₂(t)/p₂(t) = A := Nα` (`lsEx96Currency`).
* (b) If both currencies are valued and held, their returns are equal and the exchange rate
  `p₁(t)/p₂(t)` is constant (`exercise_9_6_b`, using `kw_e_constant` from AKMM §17.4.1).
* (c) Policy `Gᵢ, Tᵢ` fixed, `Bᵢ = 0`: money finances the deficits `dᵢ = Gᵢ − Tᵢ`. For
  `dᵢ ≥ 0`, `d₁ + d₂ < A`, every exchange rate `e > 0` is an equilibrium exchange rate
  (`exercise_9_6_c`): it is indeterminate.
* (d) Policy `Gᵢ, Tᵢ`, `Hᵢ(t) = Hᵢ(1)`, `Bᵢ(t) = Bᵢ(1)`: if `B₁(1) ≠ 0`, the date-1 budget pins
  `p₁(1) = (H₁(1) − H₁(0))/(−RB₁(1))`, the price levels are constant, and all equilibria have the
  same prices, hence the same exchange rate (`exercise_9_6_d`). **Correction**: if
  `B₁(1) = B₂(1) = 0` the policy is (c) with zero deficits and the exchange rate is
  indeterminate (`exercise_9_6_d_zero_debt`).
* (e) **Correction**: with only `s₁`, `G₁`, `B₂(t) = B₂(1)`, `G₂` exogenous (taxes, country 1's
  debt and country 2's money adjusting), the exchange rate is not determinate: for every `e > 0`
  there is an equilibrium with exchange rate `e` (`exercise_9_6_e_counterexample`).

The rich never hold currency in these equilibria: its return is below `1 < R`.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, Exercise 9.6(a), p. 370: holdings `(m₁, m₂) ≥ 0` of the two currencies, bought at values
`ν₁, ν₂` and sold at `ν₁′, ν₂′`, are optimal for a poor agent `(α, 0)` with log utility
(consumption kept positive). -/
def lsEx96PoorOpt (α ν₁ ν₂ ν₁' ν₂' m₁ m₂ : ℝ) : Prop :=
  0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 < α - ν₁ * m₁ - ν₂ * m₂ ∧ 0 < ν₁' * m₁ + ν₂' * m₂ ∧
    ∀ m₁' m₂', 0 ≤ m₁' → 0 ≤ m₂' → 0 < α - ν₁ * m₁' - ν₂ * m₂' → 0 < ν₁' * m₁' + ν₂' * m₂' →
      Real.log (α - ν₁ * m₁' - ν₂ * m₂') + Real.log (ν₁' * m₁' + ν₂' * m₂') ≤
        Real.log (α - ν₁ * m₁ - ν₂ * m₂) + Real.log (ν₁' * m₁ + ν₂' * m₂)

/-- The poor's problem is symmetric in the two currencies. -/
theorem ls_ex96_poorOpt_comm {α ν₁ ν₂ ν₁' ν₂' m₁ m₂ : ℝ} :
    lsEx96PoorOpt α ν₁ ν₂ ν₁' ν₂' m₁ m₂ ↔ lsEx96PoorOpt α ν₂ ν₁ ν₂' ν₁' m₂ m₁ := by
  have e1 : ∀ a b, α - ν₁ * a - ν₂ * b = α - ν₂ * b - ν₁ * a := fun a b => by ring
  have e2 : ∀ a b, ν₁' * a + ν₂' * b = ν₂' * b + ν₁' * a := fun a b => by ring
  unfold lsEx96PoorOpt
  simp only [e1, e2]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h3, h4, fun a b ha hb hc hd => h5 b a hb ha hc hd⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h3, h4, fun a b ha hb hc hd => h5 b a hb ha hc hd⟩

/-- **A dominated currency is not held** (LS, Exercise 9.6(b)). If currency 1 has a strictly lower
return, `ν₁′/ν₁ < ν₂′/ν₂`, holding `m₁ > 0` is not optimal: converting it into currency 2 keeps
young consumption and raises old consumption. -/
theorem ls_ex96_dominated {α ν₁ ν₂ ν₁' ν₂' m₁ m₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hret : ν₁' / ν₁ < ν₂' / ν₂) (hm₁ : 0 < m₁) : ¬ lsEx96PoorOpt α ν₁ ν₂ ν₁' ν₂' m₁ m₂ := by
  rintro ⟨-, hm₂, hy, ho, h⟩
  set m₂' := m₂ + ν₁ * m₁ / ν₂ with hm₂'
  have hy' : α - ν₁ * 0 - ν₂ * m₂' = α - ν₁ * m₁ - ν₂ * m₂ := by rw [hm₂']; field_simp; ring
  have hgain : ν₁' * m₁ + ν₂' * m₂ < ν₁' * 0 + ν₂' * m₂' := by
    rw [div_lt_div_iff₀ hν₁ hν₂] at hret
    have h1 : ν₁' * m₁ < ν₂' * (ν₁ * m₁) / ν₂ := by rw [lt_div_iff₀ hν₂]; nlinarith
    have e : ν₁' * 0 + ν₂' * m₂' = ν₂' * m₂ + ν₂' * (ν₁ * m₁) / ν₂ := by rw [hm₂']; ring
    rw [e]; linarith
  have := h 0 m₂' le_rfl (by positivity) (by rw [hy']; exact hy) (ho.trans hgain)
  rw [hy'] at this
  have := Real.log_lt_log ho hgain
  linarith

/-- **The poor's saving with equal returns** (LS, Exercise 9.6). If both currencies return
`R > 0` (`νᵢ′ = Rνᵢ`, `νᵢ > 0`) and `m₁, m₂ ≥ 0`, the portfolio is optimal iff its real value is
`ν₁m₁ + ν₂m₂ = α/2`. -/
theorem ls_ex96_poor_saving {α ν₁ ν₂ R m₁ m₂ : ℝ} (hα : 0 < α) (hν₁ : 0 < ν₁)
    (hR : 0 < R) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    lsEx96PoorOpt α ν₁ ν₂ (R * ν₁) (R * ν₂) m₁ m₂ ↔ ν₁ * m₁ + ν₂ * m₂ = α / 2 := by
  have e1 : ∀ a b, α - ν₁ * a - ν₂ * b = α - (ν₁ * a + ν₂ * b) := fun a b => by ring
  have e2 : ∀ a b, R * ν₁ * a + R * ν₂ * b = R * (ν₁ * a + ν₂ * b) := fun a b => by ring
  -- `log(α − x) + log(Rx)` is maximised on `(0, α)` exactly at `x = α/2`
  have amgm : ∀ x, (α - x) * x ≤ α / 2 * (α / 2) := fun x => by nlinarith [sq_nonneg (x - α / 2)]
  have hU : ∀ x, 0 < α - x → 0 < x →
      Real.log (α - x) + Real.log (R * x) = Real.log ((α - x) * x) + Real.log R := by
    intro x h1 h2
    rw [Real.log_mul h1.ne' h2.ne', Real.log_mul hR.ne' h2.ne']; ring
  unfold lsEx96PoorOpt
  simp only [e1, e2]
  constructor
  · rintro ⟨-, -, hy, ho, h⟩
    set x := ν₁ * m₁ + ν₂ * m₂
    have hx : 0 < x := pos_of_mul_pos_right ho hR.le
    have ex : ν₁ * (α / 2 / ν₁) + ν₂ * 0 = α / 2 := by rw [mul_zero, add_zero]; field_simp
    have hstar := h (α / 2 / ν₁) 0 (by positivity) le_rfl (by rw [ex]; linarith)
      (by rw [ex]; positivity)
    rw [ex, hU (α / 2) (by linarith) (by positivity), hU x hy hx] at hstar
    have h3 : α / 2 * (α / 2) ≤ (α - x) * x := by
      have := Real.log_le_log_iff (mul_pos (by linarith) (by linarith)) (by nlinarith) |>.1
        (by linarith :
        Real.log ((α - α / 2) * (α / 2)) ≤ Real.log ((α - x) * x))
      nlinarith
    nlinarith [sq_nonneg (x - α / 2)]
  · intro hx
    rw [hx]
    refine ⟨hm₁, hm₂, by linarith, by positivity, fun a b _ _ hy ho => ?_⟩
    set x := ν₁ * a + ν₂ * b
    have hx0 : 0 < x := pos_of_mul_pos_right ho hR.le
    rw [hU x hy hx0, hU (α / 2) (by linarith) (by positivity)]
    have := Real.log_le_log (by nlinarith) (amgm x)
    rw [show α - α / 2 = α / 2 by ring]
    linarith

/-- LS, Exercise 9.6(a), p. 370: the currency markets of an equilibrium with two valued
currencies, for `t ≥ 1`: positive prices and stocks, the poor's total real balances
`H₁(t)/p₁(t) + H₂(t)/p₂(t) = A` (`A = Nα`: `2N` poor saving `α/2` each), and equal returns
`p₁(t)/p₁(t+1) = p₂(t)/p₂(t+1)`. -/
def lsEx96Currency (A : ℝ) (p₁ p₂ H₁ H₂ : ℕ → ℝ) : Prop :=
  ∀ t ≥ 1, 0 < p₁ t ∧ 0 < p₂ t ∧ 0 < H₁ t ∧ 0 < H₂ t ∧ H₁ t / p₁ t + H₂ t / p₂ t = A ∧
    p₁ t / p₁ (t + 1) = p₂ t / p₂ (t + 1)

/-- **Exercise 9.6(b): a constant exchange rate** (LS, p. 370). If at every date both currencies
are valued and a poor agent optimally holds positive amounts of both (as clearing both markets
requires), the returns are equal and the exchange rate `p₁(t)/p₂(t) = ν₂(t)/ν₁(t)` is constant. -/
theorem exercise_9_6_b {α : ℝ} {ν₁ ν₂ m₁ m₂ : ℕ → ℝ} (hν₁ : ∀ t, 0 < ν₁ t) (hν₂ : ∀ t, 0 < ν₂ t)
    (hm₁ : ∀ t, 0 < m₁ t) (hm₂ : ∀ t, 0 < m₂ t)
    (hopt : ∀ t, lsEx96PoorOpt α (ν₁ t) (ν₂ t) (ν₁ (t + 1)) (ν₂ (t + 1)) (m₁ t) (m₂ t)) :
    (∀ t, ν₁ (t + 1) / ν₁ t = ν₂ (t + 1) / ν₂ t) ∧ ∀ t, ν₂ t / ν₁ t = ν₂ 0 / ν₁ 0 := by
  have heq : ∀ t, ν₁ (t + 1) / ν₁ t = ν₂ (t + 1) / ν₂ t := by
    intro t
    rcases lt_trichotomy (ν₁ (t + 1) / ν₁ t) (ν₂ (t + 1) / ν₂ t) with h | h | h
    · exact absurd (hopt t) (ls_ex96_dominated (hν₁ t) (hν₂ t) h (hm₁ t))
    · exact h
    · exact absurd (ls_ex96_poorOpt_comm.1 (hopt t)) (ls_ex96_dominated (hν₂ t) (hν₁ t) h (hm₂ t))
  exact ⟨heq, AKMM.Money.kw_e_constant hν₂ hν₁ fun t => (heq t).symm⟩

/-- **Exercise 9.6(c): the exchange rate is indeterminate** (LS, p. 370). With `Bᵢ = 0` and
constant deficits `dᵢ = Gᵢ − Tᵢ ≥ 0` financed by money, `Hᵢ(t) − Hᵢ(t−1) = pᵢ(t)dᵢ`, initial
stocks `Hᵢ(0) > 0`, poor demand `A > d₁ + d₂` and `R > 1`: for every `e > 0` there is an
equilibrium with exchange rate `p₁(t)/p₂(t) = e` for all `t`, in which the return on currency is
below `R` (so the rich do not hold it). -/
theorem exercise_9_6_c {A d₁ d₂ H₁₀ H₂₀ R e : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hA : d₁ + d₂ < A) (hH₁ : 0 < H₁₀) (hH₂ : 0 < H₂₀) (hR : 1 < R) (he : 0 < e) :
    ∃ p₁ p₂ H₁ H₂ : ℕ → ℝ, lsEx96Currency A p₁ p₂ H₁ H₂ ∧ H₁ 0 = H₁₀ ∧ H₂ 0 = H₂₀ ∧
      (∀ t ≥ 1, H₁ t - H₁ (t - 1) = p₁ t * d₁ ∧ H₂ t - H₂ (t - 1) = p₂ t * d₂) ∧
      (∀ t, p₁ t / p₂ t = e) ∧ ∀ t, p₁ t / p₁ (t + 1) < R := by
  obtain ⟨D, hD⟩ : ∃ D, D = d₁ + d₂ := ⟨_, rfl⟩
  have hA0 : 0 < A := by linarith
  have hAD : 0 < A - D := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = A / (A - D) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hA0 hAD
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hAD]; linarith
  have hρA : (A - D) * ρ = A := by rw [hρ]; field_simp
  obtain ⟨π, hπ⟩ : ∃ π, π = (H₁₀ + e * H₂₀) / A := ⟨_, rfl⟩
  have hπ0 : 0 < π := by rw [hπ]; positivity
  have hH : H₁₀ + e * H₂₀ = π * A := by rw [hπ]; field_simp
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun t => ∑ s ∈ Finset.range t, ρ ^ (s + 1) := ⟨_, rfl⟩
  have hS0 : ∀ t, 0 ≤ S t := fun t => by
    rw [hS]; exact Finset.sum_nonneg fun s _ => by positivity
  have hSs : ∀ k, S (k + 1) = S k + ρ ^ (k + 1) := fun k => by
    rw [hS]; exact Finset.sum_range_succ _ _
  have hSz : S 0 = 0 := by rw [hS]; exact Finset.sum_range_zero _
  -- `A + D·S(t) = Aρᵗ`
  have hgeo : ∀ t : ℕ, A + D * S t = A * ρ ^ t := by
    intro t
    induction t with
    | zero => rw [hSz]; ring
    | succ t ih =>
      rw [hSs, mul_add, ← add_assoc, ih]
      linear_combination (-(ρ ^ t)) * hρA
  refine ⟨fun t => π * ρ ^ t, fun t => π * ρ ^ t / e, fun t => H₁₀ + d₁ * (π * S t),
    fun t => H₂₀ + d₂ * (π * S t) / e, fun t _ => ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩,
    by beta_reduce; rw [hSz]; ring, by beta_reduce; rw [hSz]; ring,
    fun t ht => ⟨?_, ?_⟩, fun t => by field_simp, fun t => ?_⟩
  · have := hS0 t; beta_reduce; positivity
  · have := hS0 t; beta_reduce; positivity
  · have hp : 0 < π * ρ ^ t := by positivity
    have e2 : (H₂₀ + d₂ * (π * S t) / e) / (π * ρ ^ t / e) =
        (e * H₂₀ + d₂ * (π * S t)) / (π * ρ ^ t) := by field_simp
    rw [e2, ← add_div, div_eq_iff hp.ne']
    linear_combination hH + π * hgeo t - π * S t * hD
  · beta_reduce; rw [pow_succ]; field_simp
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel, hSs]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel, hSs]; ring
  · have : π * ρ ^ t / (π * ρ ^ (t + 1)) = 1 / ρ := by rw [pow_succ]; field_simp
    rw [this]
    calc 1 / ρ ≤ 1 := by rw [div_le_one hρ0]; exact hρ1
      _ < R := hR

/-- **Exercise 9.6(d): the exchange rate is determinate** (LS, p. 370). Policy: `Hᵢ(t) = Hᵢ(1)`
and `Bᵢ(t) = Bᵢ(1) =: Bᵢ` for `t ≥ 1`; the budgets (1) are
`G₁ = B₁ + (H₁(1) − H₁(0))/p₁(1) + T₁` at `t = 1` and `G₁ + RB₁ = B₁ + T₁` at `t ≥ 2`. If
`R > 0` and `B₁ ≠ 0`, any two equilibria with this policy have the same price levels, hence the
same exchange rate; in each, `p₁(t) = (H₁(0) − H₁(1))/(RB₁)` for all `t ≥ 1`. -/
theorem exercise_9_6_d {A R G₁ T₁ B₁ H₁₀ H₁₁ H₂₁ : ℝ} {p₁ p₂ p₁' p₂' : ℕ → ℝ} (hA : 0 < A)
    (hR : 0 < R) (hB : B₁ ≠ 0) (hbud2 : G₁ + R * B₁ = B₁ + T₁)
    (he : lsEx96Currency A p₁ p₂ (fun _ => H₁₁) (fun _ => H₂₁))
    (hb1 : G₁ = B₁ + (H₁₁ - H₁₀) / p₁ 1 + T₁)
    (he' : lsEx96Currency A p₁' p₂' (fun _ => H₁₁) (fun _ => H₂₁))
    (hb1' : G₁ = B₁ + (H₁₁ - H₁₀) / p₁' 1 + T₁) :
    (∀ t ≥ 1, p₁ t = (H₁₀ - H₁₁) / (R * B₁)) ∧ ∀ t ≥ 1, p₁ t = p₁' t ∧ p₂ t = p₂' t := by
  -- with constant stocks and equal returns, prices are constant
  have hconst : ∀ (q₁ q₂ : ℕ → ℝ), lsEx96Currency A q₁ q₂ (fun _ => H₁₁) (fun _ => H₂₁) →
      ∀ t ≥ 1, q₁ t = q₁ 1 ∧ q₂ t = q₂ 1 := by
    intro q₁ q₂ hq t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      obtain ⟨a1, a2, -, -, m1, r1⟩ := hq (k + 1) (by omega)
      obtain ⟨b1, b2, -, -, m2, -⟩ := hq (k + 1 + 1) (by omega)
      obtain ⟨i1, i2⟩ := ih (by omega)
      -- `q₂(k+2) = q₂(k+1)·q₁(k+2)/q₁(k+1)`, so the market at `k + 2` is the one at `k + 1`
      -- scaled by `q₁(k+1)/q₁(k+2)`
      have hr : q₂ (k + 1 + 1) = q₂ (k + 1) * (q₁ (k + 1 + 1) / q₁ (k + 1)) := by
        rw [div_eq_div_iff b1.ne' b2.ne'] at r1; field_simp; linarith
      have hscale : H₁₁ / q₁ (k + 1 + 1) + H₂₁ / q₂ (k + 1 + 1) =
          (H₁₁ / q₁ (k + 1) + H₂₁ / q₂ (k + 1)) * (q₁ (k + 1) / q₁ (k + 1 + 1)) := by
        rw [hr]; field_simp
      rw [m1, m2] at hscale
      have h1 : q₁ (k + 1 + 1) = q₁ (k + 1) := by
        have : q₁ (k + 1) / q₁ (k + 1 + 1) = 1 := by
          have := mul_left_cancel₀ hA.ne' (hscale.symm.trans (mul_one A).symm)
          exact this
        rw [div_eq_one_iff_eq b1.ne'] at this; exact this.symm
      refine ⟨h1.trans i1, ?_⟩
      rw [hr, h1, div_self a1.ne', mul_one, i2]
  have hGT : G₁ - T₁ = B₁ - R * B₁ := by linarith
  have hRB : R * B₁ ≠ 0 := mul_ne_zero hR.ne' hB
  have hp1 : ∀ (q₁ : ℕ → ℝ), 0 < q₁ 1 → G₁ = B₁ + (H₁₁ - H₁₀) / q₁ 1 + T₁ →
      q₁ 1 = (H₁₀ - H₁₁) / (R * B₁) := by
    intro q₁ hq h
    have : (H₁₁ - H₁₀) / q₁ 1 = -(R * B₁) := by linarith
    rw [eq_div_iff hRB]
    field_simp at this
    linarith
  have c := hconst p₁ p₂ he
  have c' := hconst p₁' p₂' he'
  have e1 := hp1 p₁ (he 1 le_rfl).1 hb1
  have e1' := hp1 p₁' (he' 1 le_rfl).1 hb1'
  refine ⟨fun t ht => (c t ht).1.trans e1, fun t ht => ⟨?_, ?_⟩⟩
  · rw [(c t ht).1, (c' t ht).1, e1, e1']
  · rw [(c t ht).2, (c' t ht).2]
    obtain ⟨-, a2, -, h2, m, -⟩ := he 1 le_rfl
    obtain ⟨-, b2, -, -, m', -⟩ := he' 1 le_rfl
    have hsame : H₂₁ / p₂ 1 = H₂₁ / p₂' 1 := by
      have : p₁ 1 = p₁' 1 := e1.trans e1'.symm
      simp only at m m'
      rw [this] at m
      linarith
    rw [div_eq_div_iff a2.ne' b2.ne'] at hsame
    exact (mul_left_cancel₀ h2.ne' (by linarith : H₂₁ * p₂ 1 = H₂₁ * p₂' 1))

/-- **Exercise 9.6(d) without debt: indeterminacy** (LS, p. 370; correction). If
`B₁(1) = B₂(1) = 0` the budgets force `Gᵢ = Tᵢ` and `Hᵢ(t) = Hᵢ(0)`; then for every `e > 0` there
is an equilibrium with constant money stocks and exchange rate `e`. -/
theorem exercise_9_6_d_zero_debt {A H₁₀ H₂₀ R e : ℝ} (hA : 0 < A) (hH₁ : 0 < H₁₀)
    (hH₂ : 0 < H₂₀) (hR : 1 < R) (he : 0 < e) :
    ∃ p₁ p₂ : ℕ → ℝ, lsEx96Currency A p₁ p₂ (fun _ => H₁₀) (fun _ => H₂₀) ∧
      ∀ t, p₁ t / p₂ t = e := by
  obtain ⟨p₁, p₂, H₁, H₂, hc, h10, h20, hb, he', -⟩ :=
    exercise_9_6_c (A := A) le_rfl le_rfl (by simpa using hA) hH₁ hH₂ hR he
  have hH : ∀ t, H₁ t = H₁₀ ∧ H₂ t = H₂₀ := by
    intro t
    induction t with
    | zero => exact ⟨h10, h20⟩
    | succ t ih =>
      have := hb (t + 1) (by omega)
      simp only [mul_zero, Nat.add_sub_cancel] at this
      exact ⟨by linarith [ih.1, this.1], by linarith [ih.2, this.2]⟩
  refine ⟨p₁, p₂, fun t ht => ?_, he'⟩
  have := hc t ht
  rw [(hH t).1, (hH t).2] at this
  exact this

/-- **Exercise 9.6(e): counterexample to determinacy** (LS, p. 370; correction). Policy as printed:
country 1 fixes real seigniorage `s₁ = (H₁(t) − H₁(t−1))/p₁(t)` for `t ≥ 2` and `G₁`; country 2
fixes `B₂(t) = B₂(1)` (here `0`) and `G₂`; taxes (and country 1's debt, here `0`) adjust. For
`0 < s₁ < A/2` and every `e > 0` there is an equilibrium with exchange rate `e`: real balances
`2s₁` and `A − 2s₁`, prices `pᵢ(t) ∝ 2ᵗ`, and taxes read off the budgets (1). -/
theorem exercise_9_6_e_counterexample {A s₁ G₁ G₂ R H₁₀ H₂₀ e : ℝ} (hs : 0 < s₁)
    (hsA : s₁ < A / 2) (he : 0 < e) :
    ∃ p₁ p₂ H₁ H₂ T₁ T₂ : ℕ → ℝ, lsEx96Currency A p₁ p₂ H₁ H₂ ∧ H₁ 0 = H₁₀ ∧ H₂ 0 = H₂₀ ∧
      (∀ t ≥ 2, (H₁ t - H₁ (t - 1)) / p₁ t = s₁) ∧
      (∀ t ≥ 1, G₁ + R * 0 = 0 + (H₁ t - H₁ (t - 1)) / p₁ t + T₁ t ∧
        G₂ + R * 0 = 0 + (H₂ t - H₂ (t - 1)) / p₂ t + T₂ t) ∧
      (∀ t, p₁ t / p₂ t = e) ∧ ∀ t, p₁ t / p₁ (t + 1) = 1 / 2 := by
  set p₁ : ℕ → ℝ := fun t => 2 ^ t with hp₁
  set p₂ : ℕ → ℝ := fun t => 2 ^ t / e with hp₂
  set H₁ : ℕ → ℝ := fun t => if t = 0 then H₁₀ else 2 * s₁ * p₁ t with hH₁
  set H₂ : ℕ → ℝ := fun t => if t = 0 then H₂₀ else (A - 2 * s₁) * p₂ t with hH₂
  refine ⟨p₁, p₂, H₁, H₂, fun t => G₁ - (H₁ t - H₁ (t - 1)) / p₁ t,
    fun t => G₂ - (H₂ t - H₂ (t - 1)) / p₂ t, fun t ht => ?_, by simp [hH₁], by simp [hH₂],
    fun t ht => ?_, fun t _ => ⟨by ring, by ring⟩, fun t => ?_, fun t => ?_⟩
  · have ht0 : t ≠ 0 := by omega
    have hA2 : 0 < A - 2 * s₁ := by linarith
    simp only [hH₁, hH₂, hp₁, hp₂, ht0, ↓reduceIte]
    refine ⟨by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
    · field_simp; ring
    · rw [pow_succ]; field_simp
  · have ht0 : t ≠ 0 := by omega
    have ht1 : t - 1 ≠ 0 := by omega
    simp only [hH₁, hp₁, ht0, ht1, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring
  · simp only [hp₁, hp₂]; field_simp
  · simp only [hp₁, pow_succ]; field_simp

end LS.OverlappingGenerations
