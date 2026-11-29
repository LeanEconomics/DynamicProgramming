/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.TermStructure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exercises 11.9–11.10: linear utility, and the term structure (LS, pp. 461–463)

**Exercise 11.9** (maximise `∑_{t≤T} βᵗc_t` subject to `∑_{t≤T} R^{−t}(c_t − y_t) = 0`,
`c_t ≥ 0`), with `W = ∑ R^{−t}y_t`.
* a: if `βR ≤ 1` every feasible plan has `∑βᵗc_t ≤ W` (`exercise_11_9_a_bound`), attained by
  consuming `W` at `t = 0` (`exercise_11_9_a_attain`); if `βR < 1` every optimal plan consumes
  nothing after `t = 0` (`exercise_11_9_a_unique`);
* b: if `βR ≥ 1` every feasible plan has `∑βᵗc_t ≤ (βR)^T W` (`exercise_11_9_b_bound`),
  attained by consuming `R^T W` at `T` (`exercise_11_9_b_attain`); if `βR > 1` every optimal
  plan consumes nothing before `T` (`exercise_11_9_b_unique`);
* c: if `βR = 1` every feasible plan gives `∑βᵗc_t = W`: the optimum is indeterminate
  (`exercise_11_9_c`).

**Exercise 11.10.**
* a: at the steady state (constant `c > 0`) `q_t ∝ βᵗ` and the yield curve is flat at
  `log(1 + ρ)`: `r_{t,t+1} = r_{t,t+s} = log(1 + ρ)` (`exercise_11_10_a`);
* d: after the unforeseen rise in `τ_k` consumption falls (`exercise_11_7_b_cons`), and
  falling consumption pushes `r_{t,t+1}` below `log(1 + ρ)` (`exercise_11_10_d_rate`); a long
  rate averages short rates, so it is also below `log(1 + ρ)` (`exercise_11_10_d_long`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset

/-- `βᵗ = (βR)ᵗ(R⁻¹)ᵗ` for `R ≠ 0` (LS, Exercise 11.9). -/
theorem ex_lin_weight {β R : ℝ} (hR : R ≠ 0) (t : ℕ) : β ^ t = (β * R) ^ t * (R⁻¹) ^ t := by
  rw [← mul_pow, mul_assoc, mul_inv_cancel₀ hR, mul_one]

/-- The budget of Exercise 11.9 gives `∑ R^{−t}c_t = ∑ R^{−t}y_t`. -/
theorem ex_lin_pv {R : ℝ} {c y : ℕ → ℝ} {T : ℕ}
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0) :
    ∑ t ∈ range (T + 1), (R⁻¹) ^ t * c t = ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  simp only [mul_sub, sum_sub_distrib] at hb
  linarith

/-- **Exercise 11.9a** (LS, p. 461): if `0 ≤ βR ≤ 1` and `R > 0`, every feasible plan
(`c_t ≥ 0`, budget balanced) has `∑_{t≤T} βᵗc_t ≤ ∑_{t≤T} R^{−t}y_t`. -/
theorem exercise_11_9_a_bound {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hβ : 0 ≤ β) (hR : 0 < R)
    (hβR : β * R ≤ 1) (hc : ∀ t, 0 ≤ c t)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0) :
    ∑ t ∈ range (T + 1), β ^ t * c t ≤ ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  rw [← ex_lin_pv hb]
  refine sum_le_sum fun t _ => ?_
  rw [ex_lin_weight hR.ne', mul_assoc]
  have h0 : 0 ≤ (R⁻¹) ^ t * c t := mul_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) t) (hc t)
  exact mul_le_of_le_one_left h0 (pow_le_one₀ (mul_nonneg hβ hR.le) hβR)

/-- **Exercise 11.9a** (LS, p. 461): consuming `W = ∑ R^{−t}y_t` at `t = 0` and nothing after
is feasible and attains `∑ βᵗc_t = W`. -/
theorem exercise_11_9_a_attain {β R : ℝ} {y : ℕ → ℝ} {T : ℕ} :
    ∑ t ∈ range (T + 1), (R⁻¹) ^ t * ((if t = 0 then ∑ s ∈ range (T + 1), (R⁻¹) ^ s * y s
      else 0) - y t) = 0 ∧
    ∑ t ∈ range (T + 1), β ^ t * (if t = 0 then ∑ s ∈ range (T + 1), (R⁻¹) ^ s * y s else 0) =
      ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  have h0 : 0 ∈ range (T + 1) := mem_range.mpr (Nat.succ_pos T)
  constructor
  · simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', h0, ↓reduceIte, pow_zero,
      one_mul, sub_self]
  · simp only [mul_ite, mul_zero, sum_ite_eq', h0, ↓reduceIte, pow_zero, one_mul]

/-- **Exercise 11.9a** (LS, p. 461): if `0 ≤ βR < 1` and `R > 0`, a feasible plan attaining
`∑ βᵗc_t = W` has `c_t = 0` for every `1 ≤ t ≤ T`: all consumption at `t = 0`. -/
theorem exercise_11_9_a_unique {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hβ : 0 ≤ β) (hR : 0 < R)
    (hβR : β * R < 1) (hc : ∀ t, 0 ≤ c t)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0)
    (hopt : ∑ t ∈ range (T + 1), β ^ t * c t = ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t)
    {t : ℕ} (ht0 : t ≠ 0) (htT : t ≤ T) : c t = 0 := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  set d : ℕ → ℝ := fun s => (1 - (β * R) ^ s) * ((R⁻¹) ^ s * c s)
  have hd0 : ∀ s ∈ range (T + 1), 0 ≤ d s := fun s _ =>
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (mul_nonneg hβ hR.le) hβR.le))
      (mul_nonneg (pow_nonneg hRi.le s) (hc s))
  have hsum : ∑ s ∈ range (T + 1), d s = 0 := by
    have e : ∀ s, d s = (R⁻¹) ^ s * c s - β ^ s * c s := fun s => by
      have hRs : R ^ s * (R⁻¹) ^ s = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
      simp only [d]
      rw [mul_pow]
      linear_combination (-(β ^ s) * c s) * hRs
    simp only [e, sum_sub_distrib, ex_lin_pv hb, hopt, sub_self]
  have hz := (sum_eq_zero_iff_of_nonneg hd0).mp hsum t (mem_range.mpr (by omega))
  have h1 : 0 < 1 - (β * R) ^ t := sub_pos.mpr (pow_lt_one₀ (mul_nonneg hβ hR.le) hβR ht0)
  rcases mul_eq_zero.mp hz with h | h
  · linarith
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (pow_pos hRi t).ne'
    · exact h'

/-- **Exercise 11.9b** (LS, p. 461): if `βR ≥ 1` and `R > 0`, every feasible plan has
`∑_{t≤T} βᵗc_t ≤ (βR)^T ∑_{t≤T} R^{−t}y_t`. -/
theorem exercise_11_9_b_bound {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hR : 0 < R)
    (hβR : 1 ≤ β * R) (hc : ∀ t, 0 ≤ c t)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0) :
    ∑ t ∈ range (T + 1), β ^ t * c t ≤ (β * R) ^ T * ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  rw [← ex_lin_pv hb, mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [ex_lin_weight hR.ne', mul_assoc]
  have h0 : 0 ≤ (R⁻¹) ^ t * c t := mul_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) t) (hc t)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hβR (Nat.lt_succ_iff.mp (mem_range.mp ht))) h0

/-- **Exercise 11.9b** (LS, p. 461): consuming `R^T W` at `T` and nothing before is feasible and
attains `∑ βᵗc_t = (βR)^T W` (`R ≠ 0`). -/
theorem exercise_11_9_b_attain {β R : ℝ} {y : ℕ → ℝ} {T : ℕ} (hR : R ≠ 0) :
    ∑ t ∈ range (T + 1), (R⁻¹) ^ t * ((if t = T then R ^ T * ∑ s ∈ range (T + 1),
      (R⁻¹) ^ s * y s else 0) - y t) = 0 ∧
    ∑ t ∈ range (T + 1), β ^ t * (if t = T then R ^ T * ∑ s ∈ range (T + 1),
      (R⁻¹) ^ s * y s else 0) = (β * R) ^ T * ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  have hT : T ∈ range (T + 1) := mem_range.mpr (Nat.lt_succ_self T)
  have hRT : (R⁻¹) ^ T * R ^ T = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR, one_pow]
  constructor
  · simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', hT, ↓reduceIte]
    rw [← mul_assoc, hRT, one_mul, sub_self]
  · simp only [mul_ite, mul_zero, sum_ite_eq', hT, ↓reduceIte]
    rw [mul_pow, mul_assoc]

/-- **Exercise 11.9b** (LS, p. 461): if `βR > 1` and `R > 0`, a feasible plan attaining
`(βR)^T W` has `c_t = 0` for every `t < T`: all consumption at `T`. -/
theorem exercise_11_9_b_unique {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hR : 0 < R)
    (hβR : 1 < β * R) (hc : ∀ t, 0 ≤ c t)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0)
    (hopt : ∑ t ∈ range (T + 1), β ^ t * c t =
      (β * R) ^ T * ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t)
    {t : ℕ} (htT : t < T) : c t = 0 := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  set d : ℕ → ℝ := fun s => ((β * R) ^ T - (β * R) ^ s) * ((R⁻¹) ^ s * c s)
  have hd0 : ∀ s ∈ range (T + 1), 0 ≤ d s := fun s hs =>
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hβR.le (Nat.lt_succ_iff.mp (mem_range.mp hs))))
      (mul_nonneg (pow_nonneg hRi.le s) (hc s))
  have hsum : ∑ s ∈ range (T + 1), d s = 0 := by
    have e : ∀ s, d s = (β * R) ^ T * ((R⁻¹) ^ s * c s) - β ^ s * c s := fun s => by
      have hRs : R ^ s * (R⁻¹) ^ s = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
      simp only [d]
      rw [mul_pow β R s]
      linear_combination (-(β ^ s) * c s) * hRs
    simp only [e, sum_sub_distrib, ← mul_sum, ex_lin_pv hb, hopt, sub_self]
  have hz := (sum_eq_zero_iff_of_nonneg hd0).mp hsum t (mem_range.mpr (by omega))
  have h1 : 0 < (β * R) ^ T - (β * R) ^ t := sub_pos.mpr (pow_lt_pow_right₀ hβR htT)
  rcases mul_eq_zero.mp hz with h | h
  · linarith
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (pow_pos hRi t).ne'
    · exact h'

/-- **Exercise 11.9c** (LS, p. 461): if `βR = 1` every feasible plan gives
`∑_{t≤T} βᵗc_t = ∑_{t≤T} R^{−t}y_t`, so every feasible plan is optimal. -/
theorem exercise_11_9_c {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hR : R ≠ 0) (hβR : β * R = 1)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0) :
    ∑ t ∈ range (T + 1), β ^ t * c t = ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  rw [← ex_lin_pv hb]
  refine sum_congr rfl fun t _ => ?_
  rw [ex_lin_weight hR t, hβR, one_pow, one_mul]

/-- **Exercise 11.10a** (LS, p. 462): at the steady state (constant `c > 0`, `β = 1/(1 + ρ)`,
`ρ > −1`), the prices `q_t = βᵗc^{−γ}` give a flat yield curve:
`r_{t,t+1} = log(1 + ρ)` and `r_{t,t+s} = log(1 + ρ)` for every `s ≥ 1`. -/
theorem exercise_11_10_a {ρ γ c : ℝ} (hρ : -1 < ρ) (hc : 0 < c) (t : ℕ) {s : ℕ} (hs : s ≠ 0) :
    tsRate (fun i => (1 / (1 + ρ)) ^ i * c ^ (-γ)) t = Real.log (1 + ρ) ∧
      tsLongRate (fun i => (1 / (1 + ρ)) ^ i * c ^ (-γ)) t s = Real.log (1 + ρ) := by
  have h1 : 0 < 1 + ρ := by linarith
  have hcp : 0 < c ^ (-γ) := Real.rpow_pos_of_pos hc _
  have hq : ∀ i, 0 < (1 / (1 + ρ)) ^ i * c ^ (-γ) := fun i => by positivity
  have hstep : ∀ i, (1 / (1 + ρ)) ^ (i + 1) * c ^ (-γ) =
      1 / (1 + ρ) * ((1 / (1 + ρ)) ^ i * c ^ (-γ)) := fun i => by rw [pow_succ]; ring
  have hlog : -Real.log (1 / (1 + ρ)) = Real.log (1 + ρ) := by
    rw [one_div, Real.log_inv, neg_neg]
  constructor
  · unfold tsRate tsGross
    beta_reduce
    rw [hstep t, div_mul_cancel_right₀ (hq t).ne', one_div, inv_inv]
  · rw [ts_flat_yield_curve hstep hq t hs, hlog]

/-- **Exercise 11.10d(i)** (LS, p. 463): with `q_t = βᵗc_t^{−γ}`, `γ > 0` and `β > 0`, falling
consumption `c_{t+1} < c_t` gives `r_{t,t+1} < −log β = log(1 + ρ)`. -/
theorem exercise_11_10_d_rate {β γ : ℝ} {c : ℕ → ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hc : ∀ t, 0 < c t) {t : ℕ} (hfall : c (t + 1) < c t) :
    tsRate (fun s => β ^ s * c s ^ (-γ)) t < -Real.log β := by
  rw [ts_crra_rate hβ hc t]
  have hr : 0 < c (t + 1) / c t := div_pos (hc (t + 1)) (hc t)
  have hr1 : c (t + 1) / c t < 1 := (div_lt_one (hc t)).mpr hfall
  have h1 : 1 < (c (t + 1) / c t) ^ (-γ) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr1 (by linarith)
  have h2 : Real.log β < Real.log (β * (c (t + 1) / c t) ^ (-γ)) :=
    Real.log_lt_log hβ (by nlinarith)
  linarith

/-- **Exercise 11.10d(ii)** (LS, p. 463): the `s`-period rate averages one-period rates
(11.3.3), so if `r_{t+i,t+i+1} < r̄` for every `i < s` (`s ≥ 1`), then `r_{t,t+s} < r̄`. -/
theorem exercise_11_10_d_long {q : ℕ → ℝ} {rb : ℝ} {t s : ℕ} (hs : s ≠ 0)
    (hr : ∀ i < s, tsRate q (t + i) < rb) : tsLongRate q t s < rb := by
  unfold tsLongRate
  have hsp : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hlt : ∑ i ∈ range s, tsRate q (t + i) < ∑ _i ∈ range s, rb :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hs) (fun i hi => hr i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at hlt
  rw [inv_mul_lt_iff₀ hsp]
  linarith

end LS.FiscalPoliciesGrowth
