/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Exercises3

/-!
# Exercises 9.7 (credit controls) and 9.8 (inside money and real bills)

LS, Exercises 9.7–9.8, pp. 370–373. Log utility throughout; quantities per head.

**Exercise 9.7.** Half of each generation is endowed with `(y, 0)` (lenders), half with `(0, y)`
(borrowers); currency `H` per head. This is Exercise 9.2's economy with `w₁ = w₂ = y`
(`lsEx92Equilibrium`).
* (a)–(b) Without valued currency the loan market clears at `R = 1` and everybody consumes
  `(y/2, y/2)` (`exercise_9_7_b`); the initial old consume nothing.
* (c)–(d) There is **no** equilibrium with valued currency (`exercise_9_7_d`): the equilibrium
  condition is `pₜ = 4H/y + p_{t+1}` (`ls_ex97_step`), whose positive solutions would fall by
  `4H/y` each period (`ls_ex_947_none`).
* (e) Under the borrowing limit `l(1 + r) ≥ −y/4` the borrower borrows `y/(4R)` whatever
  `R > 0` (`ls_ex97_borrow`); without valued currency `R = 1/2`, lenders consume `(y/2, y/4)`,
  borrowers `(y/2, 3y/4)` (`exercise_9_7_e`).
* (f) With the limit there is a quantity-theory equilibrium `p = qH`, `q = 8/y`, return on
  currency and loans `1`; lenders consume `(y/2, y/2)`, borrowers `(y/4, 3y/4)`, the initial old
  `y/8` (`exercise_9_7_f`); it is the only constant-price equilibrium.
* (g) Lenders are indifferent between economies b and f, borrowers strictly prefer b, the initial
  old strictly prefer f (`exercise_9_7_g`).

**Exercise 9.8.** `N₁` agents `(y, 0)`, `N₂` agents `(0, Y)`, currency `H₀`.
* (a) Without valued currency `1 + r = N₂Y/(N₁y)` (`exercise_9_8_a`).
* (b) If `1 + r > 1` (`N₂Y > N₁y`) no constant price level `p = qH₀` is an equilibrium
  (`exercise_9_8_b`).
* (c) If `N₂Y < N₁y`, `p = qH₀` with `q = 2/(N₁y − N₂Y)` is one (`exercise_9_8_c`); it is not
  Pareto superior: the borrowers `(0, Y)` are strictly worse off than at `R = N₂Y/(N₁y)`
  (`exercise_9_8_c_pareto`).
* (d)(i) Government purchases of `L_g` loans financed by inside money `M_I(t) = L_gp(t)` leave the
  stationary price level at `p̄ = qH₀`, and the inside money stock is self-financing at `R = 1`
  (`exercise_9_8_d`). Parts (d)(ii)–(iii) ask for explanations (not formalised; see the real bills
  irrelevance theorem `ls_real_bills_irrelevance` of §9.8).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **Exercise 9.7(a)–(b): the equilibrium without valued currency** (LS, p. 371). Per head the
loan market `½(y/2) + ½(−y/(2R)) = 0` clears iff `R = 1`; lenders consume `(y − y/2, R·y/2)` and
borrowers `(y/(2R), y − y/2)`, i.e. everybody `(y/2, y/2)`. -/
theorem exercise_9_7_b {y R : ℝ} (hy : 0 < y) (hR : 0 < R) :
    ((1 / 2 : ℝ) * (y / 2) + 1 / 2 * (-(y / (2 * R))) = 0 ↔ R = 1) ∧
      (R = 1 → y - y / 2 = y / 2 ∧ R * (y / 2) = y / 2 ∧ y / (2 * R) = y / 2) := by
  refine ⟨?_, fun h => by subst h; refine ⟨by ring, by ring, by ring⟩⟩
  rw [(exercise_9_2_b hy hy hR).1, div_self hy.ne']

/-- LS, Exercise 9.7(c), p. 371: in an equilibrium of the lender–borrower economy with endowments
`(w₁, 0)`, `(0, w₂)` (`w₁, w₂ > 0`) and currency `M > 0`, prices solve
`pₜ = 2(2M)/w₁ + (w₂/w₁)p_{t+1}`. -/
theorem ls_ex97_step {w₁ w₂ M : ℝ} {p sA sB : ℕ → ℝ} (hw₁ : 0 < w₁)
    (he : lsEx92Equilibrium w₁ w₂ M p sA sB) :
    ∀ t ≥ 1, p t = 2 * (2 * M) / w₁ + w₂ / w₁ * p (t + 1) := by
  obtain ⟨hp, h⟩ := he
  intro t ht
  obtain ⟨hA, hB, hm⟩ := h t ht
  have hpt := hp t ht
  have hpt1 := hp (t + 1) (by omega)
  have hR : 0 < p t / p (t + 1) := div_pos hpt hpt1
  have eA := ((exercise_9_2_a (w₂ := w₂) hR).1 hA.1 hA.2.1).1 hA
  have eB := ((exercise_9_2_a (w₁ := w₁) hR).2 hB.1 hB.2.1).1 hB
  rw [eA, eB] at hm
  rw [← eq_9_4_7 hw₁ hpt]
  field_simp at hm ⊢
  linarith

/-- **Exercise 9.7(d): no equilibrium with valued currency** (LS, p. 371). For `y, H > 0` the
economy with lenders `(y, 0)` and borrowers `(0, y)` has no equilibrium with valued currency. -/
theorem exercise_9_7_d {y H : ℝ} (hy : 0 < y) (hH : 0 < H) :
    ¬ ∃ p sA sB, lsEx92Equilibrium y y H p sA sB := by
  rintro ⟨p, sA, sB, he⟩
  exact ls_ex_947_none (M := 2 * H) (by positivity) hy le_rfl he.1 (ls_ex97_step hy he)

/-- LS, Exercise 9.7(e), p. 371: a borrower `(0, y)` facing the limit `R·s ≥ −y/4` on repayments
optimally saves `s < 0` (borrows `−s`). -/
def lsEx97BorrowOpt (R y s : ℝ) : Prop :=
  0 < 0 - s ∧ 0 < y + R * s ∧ -(y / 4) ≤ R * s ∧
    ∀ s', 0 < 0 - s' → 0 < y + R * s' → -(y / 4) ≤ R * s' →
      Real.log (0 - s') + Real.log (y + R * s') ≤ Real.log (0 - s) + Real.log (y + R * s)

/-- **Exercise 9.7(e): the borrowing limit binds** (LS, p. 371). For `R, y > 0` the constrained
borrower's optimum is `s = −y/(4R)`: he repays exactly `y/4` (unconstrained he would repay `y/2`)
and consumes `(y/(4R), 3y/4)`. -/
theorem ls_ex97_borrow {R y s : ℝ} (hR : 0 < R) (hy : 0 < y) :
    lsEx97BorrowOpt R y s ↔ s = -(y / (4 * R)) := by
  -- with repayment `x = −Rs ∈ (0, y/4]`, utility is `log(x(y − x)) − log R`
  have hU : ∀ s', 0 < 0 - s' → 0 < y + R * s' →
      Real.log (0 - s') + Real.log (y + R * s') =
        Real.log ((-(R * s')) * (y + R * s')) - Real.log R := by
    intro s' h1 h2
    have : 0 - s' = (-(R * s')) / R := by field_simp; ring
    rw [this, Real.log_div (by nlinarith) hR.ne', Real.log_mul (by nlinarith) h2.ne']
    ring
  have key : ∀ x, 0 < x → x ≤ y / 4 → x * (y - x) ≤ y / 4 * (3 * y / 4) := by
    intro x hx hx4; nlinarith
  have hstar : 0 < 0 - -(y / (4 * R)) ∧ 0 < y + R * -(y / (4 * R)) ∧
      -(y / 4) ≤ R * -(y / (4 * R)) := by
    refine ⟨by have : 0 < y / (4 * R) := by positivity
               linarith, ?_, ?_⟩
    · have : R * -(y / (4 * R)) = -(y / 4) := by field_simp
      rw [this]; linarith
    · have : R * -(y / (4 * R)) = -(y / 4) := by field_simp
      rw [this]
  have e4 : R * -(y / (4 * R)) = -(y / 4) := by field_simp
  constructor
  · rintro ⟨h1, h2, h3, h⟩
    have h4 := h _ hstar.1 hstar.2.1 hstar.2.2
    rw [hU _ h1 h2, hU _ hstar.1 hstar.2.1, e4] at h4
    have h5 : Real.log ((-(-(y / 4))) * (y + -(y / 4))) ≤ Real.log ((-(R * s)) * (y + R * s)) :=
      by linarith
    have hx : 0 < -(R * s) := by nlinarith
    rw [Real.log_le_log_iff (by nlinarith) (mul_pos hx h2)] at h5
    have h6 := key (-(R * s)) hx (by linarith)
    -- equality forces `x = y/4`
    have h7 : (y / 4 - -(R * s)) * (3 * y / 4 - -(R * s)) = 0 := by nlinarith
    rcases mul_eq_zero.1 h7 with h8 | h8
    · rw [eq_neg_iff_add_eq_zero]; field_simp; nlinarith
    · nlinarith
  · intro hs
    subst hs
    refine ⟨hstar.1, hstar.2.1, hstar.2.2, fun s' h1 h2 h3 => ?_⟩
    rw [hU _ h1 h2, hU _ hstar.1 hstar.2.1, e4]
    have hx : 0 < -(R * s') := by nlinarith
    have hk := key (-(R * s')) hx (by linarith)
    rw [show y - -(R * s') = y + R * s' by ring] at hk
    have := Real.log_le_log (mul_pos hx h2) hk
    have e : -(-(y / 4)) * (y + -(y / 4)) = y / 4 * (3 * y / 4) := by ring
    rw [e]
    linarith

/-- **Exercise 9.7(e): the equilibrium without valued currency under the limit** (LS, p. 371).
Lenders save `y/2`, borrowers `−y/(4R)`; the loan market `½(y/2) + ½(−y/(4R)) = 0` clears iff
`R = 1/2`. Then lenders consume `(y/2, Ry/2) = (y/2, y/4)` and borrowers
`(y/(4R), 3y/4) = (y/2, 3y/4)`. -/
theorem exercise_9_7_e {y R : ℝ} (hy : 0 < y) (hR : 0 < R) :
    ((1 / 2 : ℝ) * (y / 2) + 1 / 2 * (-(y / (4 * R))) = 0 ↔ R = 1 / 2) ∧
      (R = 1 / 2 → R * (y / 2) = y / 4 ∧ y / (4 * R) = y / 2 ∧
        y + R * -(y / (4 * R)) = 3 * y / 4) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · field_simp at h
    rcases mul_eq_zero.1 (by linarith : y * (4 * R - 2) = 0) with h0 | h0 <;> linarith
  · subst h; field_simp; ring
  · subst h; refine ⟨by ring, by field_simp; ring, by field_simp; ring⟩

/-- LS, Exercise 9.7(f), p. 371: an equilibrium with valued currency under the borrowing limit:
positive prices; lenders' optimal saving `sA`, borrowers' constrained optimum `sB` at
`Rₜ = pₜ/p_{t+1}`; per-head saving equals real balances `H/pₜ`. -/
def lsEx97Equilibrium (y H : ℝ) (p sA sB : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 < p t) ∧ ∀ t ≥ 1,
    lsSaveOpt Real.log (p t / p (t + 1)) y 0 (sA t) ∧ lsEx97BorrowOpt (p t / p (t + 1)) y (sB t) ∧
      (sA t + sB t) / 2 = H / p t

/-- **Exercise 9.7(f): the quantity-theory equilibrium** (LS, p. 371). For `y, H > 0` the constant
price level `p = qH`, `q = 8/y`, with savings `y/2` and `−y/4`, is an equilibrium; return on
currency and loans `1`; lenders consume `(y/2, y/2)`, borrowers `(y/4, 3y/4)`, the initial old
`H/p = y/8`. Every constant-price equilibrium has `p = 8H/y`. -/
theorem exercise_9_7_f {y H : ℝ} (hy : 0 < y) (hH : 0 < H) :
    lsEx97Equilibrium y H (fun _ => 8 / y * H) (fun _ => y / 2) (fun _ => -(y / 4)) ∧
      H / (8 / y * H) = y / 8 ∧
      ∀ p : ℝ, (∃ sA sB, lsEx97Equilibrium y H (fun _ => p) sA sB) → p = 8 / y * H := by
  have hp : 0 < 8 / y * H := by positivity
  refine ⟨⟨fun _ _ => hp, fun t _ => ⟨?_, ?_, ?_⟩⟩, by field_simp, ?_⟩
  · rw [div_self hp.ne']
    exact ((exercise_9_2_a (w₂ := y) one_pos).1 (by linarith) (by linarith)).2 rfl
  · rw [div_self hp.ne', ls_ex97_borrow one_pos hy]; ring
  · field_simp; ring
  · rintro p ⟨sA, sB, hpos, h⟩
    obtain ⟨hA, hB, hm⟩ := h 1 le_rfl
    have hp1 := hpos 1 le_rfl
    simp only at hA hB hm hp1
    rw [div_self hp1.ne'] at hA hB
    have eA := ((exercise_9_2_a (w₂ := y) one_pos).1 hA.1 hA.2.1).1 hA
    have eB := (ls_ex97_borrow one_pos hy).1 hB
    rw [eA, eB] at hm
    field_simp at hm ⊢
    linarith

/-- **Exercise 9.7(g): welfare** (LS, p. 371). Lenders get `(y/2, y/2)` in both economies b and f;
borrowers get `(y/2, y/2)` in b and `(y/4, 3y/4)` in f, strictly worse; the initial old get `0` in
b and `y/8 > 0` in f. -/
theorem exercise_9_7_g {y : ℝ} (hy : 0 < y) :
    Real.log (y / 4) + Real.log (3 * y / 4) < Real.log (y / 2) + Real.log (y / 2) ∧
      (0 : ℝ) < y / 8 := by
  refine ⟨?_, by positivity⟩
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity)
    (by positivity)]
  exact Real.log_lt_log (by positivity) (by nlinarith)

/-- **Exercise 9.8(a)** (LS, p. 372). Without valued currency the loan market
`N₁(y/2) + N₂(−Y/(2R)) = 0` clears iff `1 + r = R = N₂Y/(N₁y)`. -/
theorem exercise_9_8_a {N₁ N₂ y Y R : ℝ} (hN₁ : 0 < N₁) (hy : 0 < y) (hR : 0 < R) :
    N₁ * (y / 2) + N₂ * (-(Y / (2 * R))) = 0 ↔ R = N₂ * Y / (N₁ * y) :=
  ls_het_nonmonetary_log hN₁ hy hR

/-- **Exercise 9.8(b): no quantity-theory equilibrium when `1 + r > 1`** (LS, p. 372). A constant
price level gives return `1`, where the optimal savings are `y/2` and `−Y/2`; if `N₂Y > N₁y` the
aggregate saving `N₁y/2 − N₂Y/2` is negative and cannot equal real balances `H₀/p > 0`. -/
theorem exercise_9_8_b {N₁ N₂ y Y H₀ p s₁ s₂ : ℝ} (hH : 0 < H₀)
    (hp : 0 < p) (hr : N₁ * y < N₂ * Y) (h₁ : lsSaveOpt Real.log 1 y 0 s₁)
    (h₂ : lsSaveOpt Real.log 1 0 Y s₂) : N₁ * s₁ + N₂ * s₂ ≠ H₀ / p := by
  have e1 := ((exercise_9_2_a (w₂ := Y) one_pos).1 h₁.1 h₁.2.1).1 h₁
  have e2 := ((exercise_9_2_a (w₁ := y) one_pos).2 h₂.1 h₂.2.1).1 h₂
  rw [e1, e2]
  have : 0 < H₀ / p := div_pos hH hp
  intro h
  nlinarith

/-- **Exercise 9.8(c): the quantity-theory equilibrium** (LS, p. 372). If `N₂Y < N₁y` the constant
price level `p = qH₀`, `q = 2/(N₁y − N₂Y)`, clears the market at return `1`:
`N₁(y/2) + N₂(−Y/2) = H₀/p`; it is the only constant price level that does. -/
theorem exercise_9_8_c {N₁ N₂ y Y H₀ : ℝ} (hH : 0 < H₀) (hr : N₂ * Y < N₁ * y) :
    N₁ * (y / 2) + N₂ * (-(Y / 2)) = H₀ / (2 / (N₁ * y - N₂ * Y) * H₀) ∧
      ∀ p, 0 < p → N₁ * (y / 2) + N₂ * (-(Y / 2)) = H₀ / p → p = 2 / (N₁ * y - N₂ * Y) * H₀ := by
  have hd : 0 < N₁ * y - N₂ * Y := by linarith
  refine ⟨by field_simp; ring, fun p hp h => ?_⟩
  field_simp at h ⊢
  linarith

/-- **Exercise 9.8(c): not Pareto superior** (LS, p. 372). A borrower `(0, Y)` consumes
`(Y/(2R), Y/2)`; for `0 < R < 1` (the nonmonetary `1 + r < 1`) he is strictly better off than at
the monetary return `1`. -/
theorem exercise_9_8_c_pareto {Y R : ℝ} (hY : 0 < Y) (hR : 0 < R) (hR1 : R < 1) :
    Real.log (Y / (2 * 1)) + Real.log (Y / 2) < Real.log (Y / (2 * R)) + Real.log (Y / 2) := by
  have := Real.log_lt_log (by positivity)
    (div_lt_div_of_pos_left hY (by positivity) (by linarith : 2 * R < 2 * 1))
  linarith

/-- **Exercise 9.8(d)(i): inside money is not inflationary** (LS, p. 372). The government holds
`L_g` of private loans and issues inside money `M_I = L_gp`. At a constant price level (return
`1`) the private sector's net saving must equal its net holdings of government paper,
`S = (H₀ + M_I)/p − L_g`; this is `S = H₀/p`, so the price level of part (c) is unchanged; and the
government budget `M_I(t) − M_I(t−1) = p(L_g − 1·L_g)` holds with `M_I` constant. -/
theorem exercise_9_8_d {S H₀ Lg p : ℝ} (hp : 0 < p) :
    (S = (H₀ + Lg * p) / p - Lg ↔ S = H₀ / p) ∧ Lg * p - Lg * p = p * (Lg - 1 * Lg) := by
  refine ⟨?_, by ring⟩
  have : (H₀ + Lg * p) / p - Lg = H₀ / p := by field_simp; ring
  rw [this]

end LS.OverlappingGenerations
