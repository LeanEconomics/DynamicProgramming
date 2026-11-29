/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRicardianEquivalence.NoBorrowing

/-!
# Examples 1–5 and the failure of Proposition 1 under no borrowing

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2.1–§10.2.2 and §10.3,
pp. 381–386. Throughout `βR = 1`, `0 < β < 1`, `b₀ = 0`, no taxes, and `U` is any utility
satisfying the chapter's assumptions.

* Example 1 (`example_1`): endowments `y_h, y_l, y_h, …`; the unique optimum under no borrowing is
  `c̄ = (y_h + βy_l)/(1 + β)`, with savings `(y_h − y_l)/(1 + β)` after even dates and `0` after odd
  dates; the multiplier is always zero (`example_1_unconstrained`, footnote 4).
* Example 2 (`example_2`): endowments `y_l, y_h, …`; `c₀ = y_l`, `b₁ = 0`, then Example 1; the
  household is constrained exactly at `t = 0` (`example_2_constrained`).
* Example 3 (`example_3`): `y_t = λᵗ` with `1 < λ < R`; `c_t = λᵗ`, `b_t = 0`, always constrained.
* Example 4 (`example_4`, `eq_10_2_7`): natural debt limit, `ĉ = (1 − β)/(1 − λβ)` and
  `b_t = (1 − λᵗ)/(1 − βλ) > b̃_t = −λᵗ/(1 − βλ)`; for `λ > 1` debt grows and `ĉ` violates no
  borrowing.
* Example 5 (`example_5`): `λ < 1`, the same plan is optimal under no borrowing.
* `prop_1_fails_no_borrowing` (p. 386): a present-value-preserving tax change that makes the
  no-borrowing constraint bind leaves the old consumption plan infeasible, although it stays
  feasible under the natural debt limit.

The multiplier on `b_{t+1} ≥ 0` (footnote 4) is `u'(c_t) − βR u'(c_{t+1})`.
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- LS, footnote 4, p. 381: the Lagrange multiplier on `b_{t+1} ≥ 0`, `u'(c_t) − βR u'(c_{t+1})`;
the household is borrowing constrained at `t` when it is nonzero. -/
noncomputable def multiplier (U : Utility) (β R : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  U.du (c t) - β * R * U.du (c (t + 1))

/-- The present value of an alternating stream `a, b, a, b, …`:
`∑ βᵗ y_t = (a + βb)/(1 − β²)`. -/
theorem examples_alt_hasSum {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a b : ℝ) :
    HasSum (fun t => β ^ t * (if t % 2 = 0 then a else b)) ((a + β * b) / (1 - β ^ 2)) := by
  have hβ2 : β ^ 2 < 1 := by nlinarith
  have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ β ^ 2) hβ2
  have he : HasSum (fun k => β ^ (2 * k) * (if 2 * k % 2 = 0 then a else b))
      ((1 - β ^ 2)⁻¹ * a) := by
    refine (hg.mul_right a).congr_fun fun k => ?_
    simp only [Nat.mul_mod_right, ↓reduceIte, pow_mul]
  have ho : HasSum (fun k => β ^ (2 * k + 1) * (if (2 * k + 1) % 2 = 0 then a else b))
      ((1 - β ^ 2)⁻¹ * (β * b)) := by
    refine (hg.mul_right (β * b)).congr_fun fun k => ?_
    have hk : (2 * k + 1) % 2 = 1 := by omega
    simp only [hk, one_ne_zero, ↓reduceIte]
    rw [pow_succ, pow_mul]
    ring
  have h := HasSum.even_add_odd (f := fun t => β ^ t * (if t % 2 = 0 then a else b)) he ho
  convert h using 1
  rw [div_eq_inv_mul]
  ring

/-- `R⁻¹ = β` from `βR = 1`. -/
theorem examples_inv {β R : ℝ} (hβR : β * R = 1) : R⁻¹ = β :=
  (eq_inv_of_mul_eq_one_left hβR).symm

/-- `R > 0` from `βR = 1` and `β > 0`. -/
theorem examples_R_pos {β R : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) : 0 < R := by
  by_contra h
  push Not at h
  nlinarith

/-- Example 1's endowment `y_h, y_l, y_h, y_l, …` (LS, p. 381). -/
def ex1y (yh yl : ℝ) (t : ℕ) : ℝ := if t % 2 = 0 then yh else yl

/-- Example 1's savings: `(y_h − y_l)/(1 + β)` at odd dates (chosen at even dates), else `0`. -/
noncomputable def ex1b (β yh yl : ℝ) (t : ℕ) : ℝ := if t % 2 = 1 then (yh - yl) / (1 + β) else 0

/-- LS, p. 381, Example 1: the present value of the endowment is `(y_h + βy_l)/(1 − β²)`, and its
annuity value is `c̄ = (y_h + βy_l)/(1 + β)`: `c̄/(1 − β) = (y_h + βy_l)/(1 − β²)`. -/
theorem example_1_pv {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (yh yl : ℝ) :
    ∑' t, β ^ t * ex1y yh yl t = (yh + β * yl) / (1 - β ^ 2) ∧
      (yh + β * yl) / (1 + β) / (1 - β) = (yh + β * yl) / (1 - β ^ 2) := by
  refine ⟨(examples_alt_hasSum hβ0 hβ1 yh yl).tsum_eq, ?_⟩
  have h1 : (1 : ℝ) - β ≠ 0 := by linarith
  have h2 : (1 : ℝ) + β ≠ 0 := by linarith
  have h3 : (1 : ℝ) - β ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **Example 1** (LS, p. 381). With `b₀ = 0` and endowments `y_h, y_l, …` (`y_h > y_l > 0`), the
constant plan `c_t = c̄ = (y_h + βy_l)/(1 + β)` with `b_{t+1} = (y_h − y_l)/(1 + β)` for
even `t` and
`b_{t+1} = 0` for odd `t` is optimal under no borrowing, and every other feasible consumption plan
is strictly worse. -/
theorem example_1 (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {yh yl : ℝ} (hyl : 0 < yl) (hyh : yl < yh) :
    NBOptimal (U.lifetime β) R (ex1y yh yl) 0 0 (fun _ => (yh + β * yl) / (1 + β))
      (ex1b β yh yl) ∧
    ∀ c' b', NBFeasible R (ex1y yh yl) 0 0 c' b' → c' ≠ (fun _ => (yh + β * yl) / (1 + β)) →
      U.lifetime β c' < U.lifetime β (fun _ => (yh + β * yl) / (1 + β)) := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hκ : 0 < (yh + β * yl) / (1 + β) := div_pos (by nlinarith) h1β
  have hy : Summable fun s => R⁻¹ ^ s * ex1y yh yl s := by
    rw [hRβ]
    exact (examples_alt_hasSum hβ0 hβ1 yh yl).summable
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hfeas : NBFeasible R (ex1y yh yl) 0 0 (fun _ => (yh + β * yl) / (1 + β))
      (ex1b β yh yl) := by
    refine ⟨by simp [ex1b], fun _ => hκ.le, fun t => ?_, fun t => ?_⟩
    · rw [hRβ]
      simp only [ex1y, ex1b, Pi.zero_apply, sub_zero]
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · have h' : (t + 1) % 2 = 1 := by omega
        simp only [h, h', ↓reduceIte, zero_ne_one]
        field_simp
        ring_nf
        linarith
      · have h' : (t + 1) % 2 = 0 := by omega
        simp only [h, h', ↓reduceIte, one_ne_zero, zero_ne_one]
        field_simp
        ring_nf
        linarith
    · simp only [ex1b]
      split_ifs
      · exact div_nonneg (by linarith) h1β.le
      · exact le_rfl
  have hcomp : ∀ c' b', NBFeasible R (ex1y yh yl) 0 0 c' b' →
      (Summable fun t => β ^ t * c' t) ∧
        ∑' t, β ^ t * c' t ≤ (yh + β * yl) / (1 + β) / (1 - β) := by
    intro c' b' h'
    obtain ⟨hs, hpv⟩ := nb_pv_le hR hy hτ h'
    rw [hRβ] at hs hpv
    refine ⟨hs, ?_⟩
    rw [(example_1_pv hβ0 hβ1 yh yl).2]
    simp only [Pi.zero_apply, sub_zero, zero_add] at hpv
    rwa [(example_1_pv hβ0 hβ1 yh yl).1] at hpv
  refine ⟨⟨hfeas, fun c' b' h' => ?_⟩, fun c' b' h' hne => ?_⟩
  · obtain ⟨hs, hpv⟩ := hcomp c' b' h'
    exact (U.constant_optimal hβ0 hβ1 hκ h'.2.1 hs hpv).1
  · obtain ⟨hs, hpv⟩ := hcomp c' b' h'
    exact (U.constant_optimal hβ0 hβ1 hκ h'.2.1 hs hpv).2 hne

/-- LS, p. 381 and footnote 4: in Example 1 "the consumer is never borrowing constrained": the
multiplier is zero at every date, although `b_{t+1} = 0` at odd dates. -/
theorem example_1_unconstrained (U : Utility) {β R : ℝ} (hβR : β * R = 1) (yh yl : ℝ) (t : ℕ) :
    multiplier U β R (fun _ => (yh + β * yl) / (1 + β)) t = 0 ∧
      (t % 2 = 1 → ex1b β yh yl (t + 1) = 0) := by
  refine ⟨by simp [multiplier, hβR], fun h => ?_⟩
  simp only [ex1b, show (t + 1) % 2 ≠ 1 by omega, ↓reduceIte]

/-- Example 2's endowment `y_l, y_h, y_l, y_h, …` (LS, p. 381). -/
def ex2y (yh yl : ℝ) (t : ℕ) : ℝ := if t % 2 = 0 then yl else yh

/-- Example 2's consumption: `c₀ = y_l`, then `c̄`. -/
noncomputable def ex2c (β yh yl : ℝ) (t : ℕ) : ℝ := if t = 0 then yl else (yh + β * yl) / (1 + β)

/-- Example 2's savings: `b₁ = 0`, then Example 1's savings from period 1 on. -/
noncomputable def ex2b (β yh yl : ℝ) (t : ℕ) : ℝ :=
  if t % 2 = 0 ∧ t ≠ 0 then (yh - yl) / (1 + β) else 0

/-- **Example 2** (LS, p. 381). With `b₀ = 0` and endowments `y_l, y_h, …` (`y_h > y_l > 0`), the
plan `c₀ = y_l`, `b₁ = 0`, followed by Example 1's plan from period 1 on, is optimal under no
borrowing. -/
theorem example_2 (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {yh yl : ℝ} (hyl : 0 < yl) (hyh : yl < yh) :
    NBOptimal (U.lifetime β) R (ex2y yh yl) 0 0 (ex2c β yh yl) (ex2b β yh yl) ∧
      ex2c β yh yl 0 = yl ∧ ex2b β yh yl 1 = 0 ∧
      ∀ t, ex2c β yh yl (t + 1) = (yh + β * yl) / (1 + β) ∧
        ex2b β yh yl (t + 1) = ex1b β yh yl t ∧ ex2y yh yl (t + 1) = ex1y yh yl t := by
  have hRβ := examples_inv hβR
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hκ : 0 < (yh + β * yl) / (1 + β) := div_pos (by nlinarith) h1β
  have hylc : yl < (yh + β * yl) / (1 + β) := by
    rw [lt_div_iff₀ h1β]
    linarith
  have hy : Summable fun s => R⁻¹ ^ s * ex2y yh yl s := by
    rw [hRβ]
    exact (examples_alt_hasSum hβ0 hβ1 yl yh).summable
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hcpos : ∀ t, 0 < ex2c β yh yl t := by
    intro t
    simp only [ex2c]
    split_ifs
    · exact hyl
    · exact hκ
  have hdu := U.du_anti hyl hylc.le
  have hD : 0 ≤ (yh - yl) / (1 + β) := div_nonneg (by linarith) h1β.le
  have hopt : NBOptimal (U.lifetime β) R (ex2y yh yl) 0 0 (ex2c β yh yl) (ex2b β yh yl) := by
    refine kkt_sufficient U hβ0 hβ1 hβR hy hτ hcpos (by simp [ex2b]) (fun t => ?_)
      (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_
    · rw [hRβ]
      simp only [ex2c, ex2b, ex2y, Pi.zero_apply, sub_zero, Nat.add_one_ne_zero, ne_eq,
        not_false_eq_true, and_true]
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        simp
      · have ht : t ≠ 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one t with h | h
        · have h' : (t + 1) % 2 = 1 := by omega
          simp only [ht, h, h', ↓reduceIte, one_ne_zero, not_false_eq_true, and_self]
          field_simp
          ring
        · have h' : (t + 1) % 2 = 0 := by omega
          simp only [ht, h, h', ↓reduceIte, one_ne_zero, false_and, not_false_eq_true]
          field_simp
          ring
    · simp only [ex2b]
      split_ifs
      · exact hD
      · exact le_rfl
    · simp only [hβR, one_mul, ex2c, Nat.add_one_ne_zero, ↓reduceIte]
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        simpa using hdu
      · simp only [Nat.pos_iff_ne_zero.1 hpos, ↓reduceIte, le_refl]
    · intro hlt
      simp only [hβR, one_mul, ex2c, Nat.add_one_ne_zero, ↓reduceIte] at hlt
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        simp [ex2b]
      · simp only [Nat.pos_iff_ne_zero.1 hpos, ↓reduceIte, lt_self_iff_false] at hlt
    · have hlim : Tendsto (fun T : ℕ => β ^ (T + 1) * (U.du ((yh + β * yl) / (1 + β)) *
          ((yh - yl) / (1 + β)))) atTop (𝓝 0) := by
        have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp
          (tendsto_add_atTop_nat 1)).mul_const (U.du ((yh + β * yl) / (1 + β)) *
            ((yh - yl) / (1 + β)))
        rw [zero_mul] at h
        exact h
      refine squeeze_zero (fun T => ?_) (fun T => ?_) hlim
      · have := hcpos T
        have := U.du_pos (hcpos T)
        have : 0 ≤ ex2b β yh yl (T + 1) := by
          simp only [ex2b]
          split_ifs
          · exact hD
          · exact le_rfl
        positivity
      · have hp := pow_pos hβ0 (T + 1)
        rcases Nat.eq_zero_or_pos T with h0 | hpos
        · subst h0
          simp only [ex2b, zero_add, show (1 : ℕ) % 2 = 1 by norm_num, one_ne_zero, false_and,
            ↓reduceIte, mul_zero]
          have := U.du_pos hκ
          positivity
        · simp only [ex2c, Nat.pos_iff_ne_zero.1 hpos, ↓reduceIte]
          have hd := U.du_pos hκ
          have hb : ex2b β yh yl (T + 1) ≤ (yh - yl) / (1 + β) := by
            simp only [ex2b]
            split_ifs
            · exact le_rfl
            · exact hD
          have := mul_le_mul_of_nonneg_left hb (mul_pos hp hd).le
          linarith
  refine ⟨hopt, by simp [ex2c], by simp [ex2b], fun t => ⟨by simp [ex2c], ?_, ?_⟩⟩
  · simp only [ex2b, ex1b, Nat.add_one_ne_zero, ne_eq, not_false_eq_true, and_true]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · simp [h, show (t + 1) % 2 = 1 by omega]
    · simp [h, show (t + 1) % 2 = 0 by omega]
  · simp only [ex2y, ex1y]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · simp [h, show (t + 1) % 2 = 1 by omega]
    · simp [h, show (t + 1) % 2 = 0 by omega]

/-- LS, p. 381, Example 2: "the consumer is borrowing constrained the first period": the
multiplier is positive at `t = 0` and zero afterwards. -/
theorem example_2_constrained (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1)
    {yh yl : ℝ} (hyl : 0 < yl) (hyh : yl < yh) :
    0 < multiplier U β R (ex2c β yh yl) 0 ∧ ∀ t, multiplier U β R (ex2c β yh yl) (t + 1) = 0 := by
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hylc : yl < (yh + β * yl) / (1 + β) := by
    rw [lt_div_iff₀ h1β]
    linarith
  refine ⟨?_, fun t => by simp [multiplier, ex2c, hβR]⟩
  simp only [multiplier, ex2c, hβR, one_mul, zero_add, one_ne_zero, ↓reduceIte, sub_pos]
  exact U.du_strictAnti hyl hylc

/-- LS, p. 382, Example 3: `1 < λ < R` implies `λβ < 1`. -/
theorem example_3_lam_beta {β R lam : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hlam : lam < R) :
    lam * β < 1 := by
  rw [← hβR, mul_comm β R]
  exact mul_lt_mul_of_pos_right hlam hβ0

/-- **Example 3** (LS, p. 382). With `b₀ = 0`, `y_t = λᵗ` and `1 < λ < R`, the plan `c_t = λᵗ`,
`b_t = 0` is optimal under no borrowing, and the consumer is borrowing constrained at every date. -/
theorem example_3 (U : Utility) {β R lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    (hlam1 : 1 < lam) (hlamR : lam < R) :
    NBOptimal (U.lifetime β) R (fun t => lam ^ t) 0 0 (fun t => lam ^ t) 0 ∧
      ∀ t, 0 < multiplier U β R (fun t => lam ^ t) t := by
  have hRβ := examples_inv hβR
  have hlb := example_3_lam_beta hβ0 hβR hlamR
  have hlam0 : 0 < lam := by linarith
  have hy : Summable fun s => R⁻¹ ^ s * (fun t => lam ^ t) s := by
    rw [hRβ]
    refine (summable_geometric_of_lt_one (by positivity) (by linarith : β * lam < 1)).congr
      fun s => ?_
    simp [mul_pow]
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hstep : ∀ t : ℕ, lam ^ t < lam ^ (t + 1) := fun t => pow_lt_pow_right₀ hlam1 (by omega)
  refine ⟨kkt_sufficient U hβ0 hβ1 hβR hy hτ (fun t => by positivity) rfl (fun t => by simp)
    (fun t => le_rfl) (fun t => ?_) (fun t _ => rfl) (by simp), fun t => ?_⟩
  · rw [hβR, one_mul]
    exact U.du_anti (by positivity) (hstep t).le
  · simp only [multiplier, hβR, one_mul, sub_pos]
    exact U.du_strictAnti (by positivity) (hstep t)

/-- Example 4's consumption `ĉ = (1 − β)/(1 − λβ)` (LS, p. 382). -/
noncomputable def ex4c (β lam : ℝ) : ℝ := (1 - β) / (1 - lam * β)

/-- LS, (10.2.7), p. 382: Example 4's assets `b_t = (1 − λᵗ)/(1 − βλ)`. -/
noncomputable def ex4b (β lam : ℝ) (t : ℕ) : ℝ := (1 - lam ^ t) / (1 - β * lam)

/-- LS, p. 382, Example 4: the endowment `λᵗ` has present value `1/(1 − λβ)`, and the constant
consumption with the same present value is `ĉ = (1 − β)/(1 − λβ)`. -/
theorem example_4_pv {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam)
    (hlb : lam * β < 1) :
    HasSum (fun t => β ^ t * lam ^ t) (1 / (1 - lam * β)) ∧
      ex4c β lam / (1 - β) = 1 / (1 - lam * β) := by
  refine ⟨?_, ?_⟩
  · have h := hasSum_geometric_of_lt_one (by positivity : 0 ≤ lam * β) hlb
    rw [one_div]
    exact h.congr_fun fun t => by rw [mul_pow, mul_comm]
  · have h1 : (1 : ℝ) - β ≠ 0 := by linarith
    have h2 : (1 : ℝ) - lam * β ≠ 0 := by linarith
    unfold ex4c
    field_simp

/-- LS, p. 382, Example 4: the natural debt limit for `y_t = λᵗ` is `b̃_t = −λᵗ/(1 − βλ)`. -/
theorem example_4_natDebtLimit {β R lam : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hlam : 0 < lam)
    (hlb : lam * β < 1) (t : ℕ) :
    natDebtLimit R (fun s => lam ^ s) 0 t = -(lam ^ t / (1 - β * lam)) := by
  have hRβ := examples_inv hβR
  have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ β * lam)
    (by linarith : β * lam < 1)).mul_left (-lam ^ t)
  unfold natDebtLimit fwdPV
  rw [(h.congr_fun fun j => ?_).tsum_eq]
  · rw [div_eq_mul_inv]
    ring
  · rw [hRβ]
    simp only [Pi.zero_apply, zero_sub]
    rw [pow_add, mul_pow]
    ring

/-- The discounted endowment `R^{-s} λˢ = (βλ)ˢ` is summable when `λβ < 1`. -/
theorem examples_lam_summable {β R lam : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hlam : 0 < lam)
    (hlb : lam * β < 1) : Summable fun s => R⁻¹ ^ s * (fun t => lam ^ t) s := by
  rw [examples_inv hβR]
  refine (summable_geometric_of_lt_one (by positivity) (by linarith : β * lam < 1)).congr
    fun s => ?_
  simp [mul_pow]

/-- LS, (10.2.7), p. 382: in Example 4, `b_t = (1 − λᵗ)/(1 − βλ)` starts at `b₀ = 0`, satisfies the
budget (10.2.2) at equality with `c_t = ĉ`, and is the forward solution (10.3.4) of that budget. -/
theorem eq_10_2_7 {β R lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    (hlam : 0 < lam) (hlb : lam * β < 1) :
    ex4b β lam 0 = 0 ∧
      (∀ t, ex4c β lam + R⁻¹ * ex4b β lam (t + 1) = lam ^ t - (0 : ℕ → ℝ) t + ex4b β lam t) ∧
      ∀ t, ex4b β lam t = fwdPV R (fun s => ex4c β lam + (0 : ℕ → ℝ) s - lam ^ s) t := by
  have hRβ := examples_inv hβR
  have h1 : (1 : ℝ) - β * lam ≠ 0 := by linarith
  have h2 : (1 : ℝ) - lam * β ≠ 0 := by linarith
  have hbud : ∀ t, ex4c β lam + R⁻¹ * ex4b β lam (t + 1) = lam ^ t - (0 : ℕ → ℝ) t +
      ex4b β lam t := by
    intro t
    rw [hRβ, Pi.zero_apply, sub_zero]
    unfold ex4c ex4b
    rw [pow_succ]
    field_simp
    ring
  refine ⟨by simp [ex4b], hbud, fun t => ?_⟩
  have hsum : Summable fun s => R⁻¹ ^ s * (ex4c β lam + (0 : ℕ → ℝ) s - lam ^ s) := by
    have hg := summable_geometric_of_lt_one hβ0.le hβ1
    have hl := examples_lam_summable hβ0 hβR hlam hlb
    rw [hRβ] at hl ⊢
    refine ((hg.mul_right (ex4c β lam)).sub hl).congr fun s => ?_
    simp only [Pi.zero_apply, add_zero]
    ring
  refine eq_10_3_4 (examples_R_pos hβ0 hβR).ne' hsum hbud t ?_
  -- transversality: `β^T (1 − λ^{t+T})/(1 − βλ) → 0`
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ β * lam)
    (by linarith : β * lam < 1)
  have h := (hg.sub (hl.const_mul (lam ^ t))).div_const (1 - β * lam)
  rw [mul_zero, sub_zero, zero_div] at h
  refine h.congr fun T => ?_
  rw [hRβ]
  unfold ex4b
  rw [pow_add, mul_pow]
  ring

/-- **Example 4** (LS, p. 382). Under the natural debt limit, with `b₀ = 0`, `y_t = λᵗ`, `λ > 0` and
`λβ < 1`, the constant plan `ĉ = (1 − β)/(1 − λβ)` with `b_t` from (10.2.7) is optimal, every other
feasible consumption plan is strictly worse, and `b_t > b̃_t = −λᵗ/(1 − βλ)` at every date. -/
theorem example_4 (U : Utility) {β R lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    (hlam : 0 < lam) (hlb : lam * β < 1) :
    NatOptimal (U.lifetime β) R (fun t => lam ^ t) 0 0 (fun _ => ex4c β lam) (ex4b β lam) ∧
      (∀ c' b', NatFeasible R (fun t => lam ^ t) 0 0 c' b' → c' ≠ (fun _ => ex4c β lam) →
        U.lifetime β c' < U.lifetime β (fun _ => ex4c β lam)) ∧
      ∀ t, natDebtLimit R (fun s => lam ^ s) 0 t < ex4b β lam t := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have h1 : (0 : ℝ) < 1 - β * lam := by linarith
  have hc : 0 < ex4c β lam := div_pos (by linarith) (by linarith)
  have hy := examples_lam_summable hβ0 hβR hlam hlb
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hlim : ∀ t, natDebtLimit R (fun s => lam ^ s) 0 t < ex4b β lam t := by
    intro t
    rw [example_4_natDebtLimit hβ0 hβR hlam hlb t]
    unfold ex4b
    rw [← sub_pos, sub_neg_eq_add, ← add_div]
    exact div_pos (by linarith) h1
  obtain ⟨hb0, hbud, -⟩ := eq_10_2_7 hβ0 hβ1 hβR hlam hlb
  have hcomp : ∀ c' b', NatFeasible R (fun t => lam ^ t) 0 0 c' b' →
      (Summable fun t => β ^ t * c' t) ∧ ∑' t, β ^ t * c' t ≤ ex4c β lam / (1 - β) := by
    intro c' b' h'
    obtain ⟨-, hs, hpv⟩ := (natFeasible_iff hR hy hτ).1 ⟨b', h'⟩
    rw [hRβ] at hs hpv
    refine ⟨hs, ?_⟩
    rw [(example_4_pv hβ0 hβ1 hlam hlb).2, ← (example_4_pv hβ0 hβ1 hlam hlb).1.tsum_eq]
    simpa using hpv
  refine ⟨⟨⟨hb0, fun _ => hc.le, fun t => (hbud t).le, fun t => (hlim t).le⟩,
    fun c' b' h' => ?_⟩, fun c' b' h' hne => ?_, hlim⟩
  · obtain ⟨hs, hpv⟩ := hcomp c' b' h'
    exact (U.constant_optimal hβ0 hβ1 hc h'.2.1 hs hpv).1
  · obtain ⟨hs, hpv⟩ := hcomp c' b' h'
    exact (U.constant_optimal hβ0 hβ1 hc h'.2.1 hs hpv).2 hne

/-- LS, p. 382, Example 4 with `1 < λ`: "the consumer issues more and more debt as time passes"
(`b_t` strictly decreasing and negative after date 0), and the plan violates no borrowing: no
asset path finances `c_t = ĉ` with `b_{t+1} ≥ 0`. -/
theorem example_4_debt {β R lam : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hlam : 1 < lam)
    (hlb : lam * β < 1) :
    StrictAnti (ex4b β lam) ∧ (∀ t, ex4b β lam (t + 1) < 0) ∧
      ¬ ∃ b, NBFeasible R (fun t => lam ^ t) 0 0 (fun _ => ex4c β lam) b := by
  have h1 : (0 : ℝ) < 1 - β * lam := by linarith
  refine ⟨strictAnti_nat_of_succ_lt fun t => ?_, fun t => ?_, ?_⟩
  · unfold ex4b
    rw [div_lt_div_iff_of_pos_right h1]
    have := pow_lt_pow_right₀ hlam (by omega : t < t + 1)
    linarith
  · unfold ex4b
    refine div_neg_of_neg_of_pos ?_ h1
    have := one_lt_pow₀ hlam (by omega : t + 1 ≠ 0)
    linarith
  · rintro ⟨b, h0, -, hb, hnb⟩
    have hb0 := hb 0
    rw [h0] at hb0
    have hRβ := examples_inv hβR
    rw [hRβ] at hb0
    have := mul_nonneg hβ0.le (hnb 0)
    simp only [pow_zero, Pi.zero_apply, sub_zero, add_zero] at hb0
    have hc1 : 1 < ex4c β lam := by
      unfold ex4c
      rw [one_lt_div (by linarith)]
      nlinarith
    linarith

/-- **Example 5** (LS, p. 382). With `0 < λ < 1`, the plan of Example 4 has `b_t ≥ 0`, so the
constant plan `ĉ` is optimal even when the borrowing constraint `b_t ≥ 0` is imposed. -/
theorem example_5 (U : Utility) {β R lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∀ t, 0 ≤ ex4b β lam t) ∧
      NBOptimal (U.lifetime β) R (fun t => lam ^ t) 0 0 (fun _ => ex4c β lam) (ex4b β lam) := by
  have hlb : lam * β < 1 := by nlinarith
  have hR := examples_R_pos hβ0 hβR
  have hy := examples_lam_summable hβ0 hβR hlam0 hlb
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hnn : ∀ t, 0 ≤ ex4b β lam t := by
    intro t
    unfold ex4b
    refine div_nonneg ?_ (by nlinarith)
    have := pow_le_one₀ hlam0.le hlam1.le (n := t)
    linarith
  obtain ⟨⟨hfeas, hopt⟩, -, -⟩ := example_4 U hβ0 hβ1 hβR hlam0 hlb
  refine ⟨hnn, ⟨⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun t => hnn (t + 1)⟩, fun c' b' h' => ?_⟩⟩
  exact hopt c' b' (nbFeasible_natFeasible hR hy hτ h')

/-- The tax change of `prop_1_fails_no_borrowing`: a tax of `1` at `t = 0` repaid by a transfer
of `R` at `t = 1`. -/
noncomputable def cexTax (R : ℝ) (t : ℕ) : ℝ := if t = 0 then 1 else if t = 1 then -R else 0

/-- LS, p. 386: Proposition 1 fails under the no-borrowing constraint. With `y_t = 1`, `b₀ = 0` and
no taxes, `c_t = 1`, `b_t = 0` is optimal under no borrowing. The tax change `cexTax` has the same
present value (zero) as no taxes, and under it the plan `c_t = 1` is still feasible under the
natural debt limit, but no asset path finances it under no borrowing. -/
theorem prop_1_fails_no_borrowing (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) :
    NBOptimal (U.lifetime β) R (fun _ => 1) 0 0 (fun _ => 1) 0 ∧
      ∑' t, R⁻¹ ^ t * cexTax R t = ∑' t, R⁻¹ ^ t * (0 : ℕ → ℝ) t ∧
      (∃ b, NatFeasible R (fun _ => 1) (cexTax R) 0 (fun _ => 1) b) ∧
      ¬ ∃ b, NBFeasible R (fun _ => 1) (cexTax R) 0 (fun _ => 1) b := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have hg := summable_geometric_of_lt_one hβ0.le hβ1
  have hy : Summable fun s => R⁻¹ ^ s * (fun _ : ℕ => (1 : ℝ)) s := by
    rw [hRβ]
    simpa using hg
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hfin : ∀ t ∉ Finset.range 2, R⁻¹ ^ t * cexTax R t = 0 := by
    intro t ht
    rw [Finset.mem_range, not_lt] at ht
    simp [cexTax, show t ≠ 0 by omega, show t ≠ 1 by omega]
  have hpv : ∑' t, R⁻¹ ^ t * cexTax R t = 0 := by
    rw [tsum_eq_sum hfin]
    simp [Finset.sum_range_succ, cexTax, hR.ne']
  have hτh : Summable fun s => R⁻¹ ^ s * cexTax R s := summable_of_ne_finset_zero hfin
  have hgeo : ∑' t, β ^ t * (1 : ℝ) = 1 / (1 - β) := by
    simp [tsum_geometric_of_lt_one hβ0.le hβ1]
  refine ⟨⟨⟨rfl, fun _ => zero_le_one, fun t => by simp, fun t => le_rfl⟩, fun c' b' h' => ?_⟩,
    by rw [hpv]; simp, ?_, ?_⟩
  · obtain ⟨hs, hpv'⟩ := nb_pv_le hR hy hτ h'
    rw [hRβ] at hs hpv'
    simp only [Pi.zero_apply, sub_zero, zero_add] at hpv'
    rw [hgeo] at hpv'
    exact (U.constant_optimal hβ0 hβ1 one_pos h'.2.1 hs hpv').1
  · refine (natFeasible_iff hR hy hτh).2 ⟨fun _ => zero_le_one, ?_, ?_⟩
    · simpa using hy
    · have hy' : Summable fun s => R⁻¹ ^ s * (1 : ℝ) := by simpa using hy
      have : ∑' s, R⁻¹ ^ s * (1 - cexTax R s) =
          ∑' s, R⁻¹ ^ s * (1 : ℝ) - ∑' s, R⁻¹ ^ s * cexTax R s := by
        rw [← hy'.tsum_sub hτh]
        congr 1
        funext s
        ring
      rw [this, hpv]
      simp
  · rintro ⟨b, h0, -, hb, hnb⟩
    have hb0 := hb 0
    rw [h0] at hb0
    have := mul_nonneg (inv_nonneg.2 hR.le) (hnb 0)
    simp [cexTax] at hb0
    linarith

end LS.RicardianEquivalence
