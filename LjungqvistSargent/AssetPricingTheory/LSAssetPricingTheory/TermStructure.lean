/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.Basics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The term structure of interest rates

Ljungqvist and Sargent, §13.8, pp. 516–518.

The state `sₜ = yₜ` follows a finite Markov chain with stochastic matrix `P`, `cₜ = yₜ`, and
`mu s = u'(s) > 0`.

* (13.8.7) `ts_Rinv`: the price of a sure claim to one unit at `t + j`,
  `R_{jt}⁻¹ = βʲEₜ[u'(s_{t+j})]/u'(sₜ) = βʲ(Pʲu')(s)/u'(s)`; (13.8.5) `eq_13_8_5`; (13.8.6)
  `eq_13_8_6` and in general `eq_13_8_7_rec`: the law of iterated expectations
  `R_{j+1,t}⁻¹ = βEₜ[u'(sₜ₊₁)/u'(sₜ) R_{j,t+1}⁻¹]`.
* (13.8.8) `eq_13_8_8`: the yield to maturity
  `R̃_{jt} = R_{jt}^{1/j} = β⁻¹{u'(sₜ)[Eₜu'(s_{t+j})]⁻¹}^{1/j}`.
* i.i.d. dividends (`ts_iid_pow`, `ts_iid_yield_rel`, `ts_iid_upward`): `R̃_{jt} =
  R̃_{kt}{u'(sₜ)[Eu'(s)]⁻¹}^{(k−j)/(kj)}`, and the term structure is upward sloping when
  `u'(sₜ) < Eu'(s)`.
* (13.8.9) `eq_13_8_9`: `R_{2t}⁻¹ = R_{1t}⁻¹EₜR_{1,t+1}⁻¹ + covₜ(βu'(sₜ₊₁)/u'(sₜ), R_{1,t+1}⁻¹)`,
  and the pure expectations theory under linear utility (`ts_expectations_linear`) or no
  uncertainty (`ts_expectations_certain`).
-/

namespace LS.AssetPricingTheory

open Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (13.8.7), p. 517: `R_j(s)⁻¹ = βʲ E[u'(s_{t+j}) | sₜ = s]/u'(s)`. -/
noncomputable def ts_Rinv (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ) (j : ℕ) (s : S) : ℝ :=
  β ^ j * ((P ^ j) *ᵥ mu) s / mu s

/-- LS, (13.8.5), p. 517: `R₁(s)⁻¹ = βEₜ[u'(sₜ₊₁)/u'(sₜ)]`. -/
theorem eq_13_8_5 (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ) (s : S) :
    ts_Rinv P mu β 1 s = β * ∑ s', P s s' * (mu s' / mu s) := by
  simp only [ts_Rinv, pow_one, mulVec, dotProduct, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- LS, (13.8.7), p. 517, recursively (the law of iterated expectations):
`R_{j+1}(s)⁻¹ = βΣ_{s'}P(s, s')u'(s')/u'(s) R_j(s')⁻¹`. -/
theorem eq_13_8_7_rec (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (j : ℕ)
    (s : S) :
    ts_Rinv P mu β (j + 1) s = β * ∑ s', P s s' * (mu s' / mu s) * ts_Rinv P mu β j s' := by
  simp only [ts_Rinv]
  rw [pow_succ' P j, pow_succ' β j, ← mulVec_mulVec]
  simp only [mulVec, dotProduct, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have := (hmu s').ne'
  have := (hmu s).ne'
  field_simp

/-- LS, (13.8.6), p. 517: `R₂(s)⁻¹ = βEₜ[u'(sₜ₊₁)/u'(sₜ) R_{1,t+1}⁻¹] = β²Eₜu'(sₜ₊₂)/u'(sₜ)`. -/
theorem eq_13_8_6 (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (s : S) :
    β * ∑ s', P s s' * (mu s' / mu s) * ts_Rinv P mu β 1 s' =
      β ^ 2 * ((P ^ 2) *ᵥ mu) s / mu s :=
  (eq_13_8_7_rec P hmu β 1 s).symm

omit [DecidableEq S] in
/-- LS, (13.8.8), p. 517: with `R_j = (R_j⁻¹)⁻¹ = u'(s)/(βʲEu'(s_{t+j}))`, the yield to maturity
is `R_j^{1/j} = β⁻¹{u'(s)[Eu'(s_{t+j})]⁻¹}^{1/j}` (`E = Eₜu'(s_{t+j}) > 0`). -/
theorem eq_13_8_8 {β m E : ℝ} (hβ : 0 < β) (hm : 0 < m) (hE : 0 < E) {j : ℕ} (hj : j ≠ 0) :
    (β ^ j * E / m)⁻¹ ^ (1 / (j : ℝ)) = β⁻¹ * (m / E) ^ (1 / (j : ℝ)) := by
  have e : (β ^ j * E / m)⁻¹ = (β⁻¹) ^ j * (m / E) := by
    rw [inv_div, inv_pow]
    field_simp
  rw [e, Real.mul_rpow (pow_nonneg (inv_nonneg.2 hβ.le) _) (div_pos hm hE).le, one_div,
    Real.pow_rpow_inv_natCast (inv_nonneg.2 hβ.le) hj]

/-- LS, p. 518: with i.i.d. dividends (`P(s, s') = q(s')`), `Eₜu'(s_{t+j}) = Eu'(s)` for every
`j ≥ 1`. -/
theorem ts_iid_pow {q : S → ℝ} (hq : ∑ s, q s = 1) (mu : S → ℝ) {j : ℕ} (hj : j ≠ 0) (s : S) :
    (((Matrix.of fun (_ : S) s' => q s') ^ j) *ᵥ mu) s = apb_E q mu := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  induction k generalizing s with
  | zero => simp [mulVec, dotProduct, apb_E]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    simp only [mulVec, dotProduct, Matrix.of_apply]
    have : ∀ s', (((Matrix.of fun (_ : S) s' => q s') ^ (k + 1)) *ᵥ mu) s' = apb_E q mu :=
      fun s' => ih s' (Nat.succ_ne_zero k)
    simp only [mulVec, dotProduct] at this
    simp only [this, ← Finset.sum_mul, hq, one_mul]

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 518: under i.i.d. dividends, with `X = u'(sₜ)[Eu'(s)]⁻¹` the yields
`R̃_j = β⁻¹X^{1/j}` satisfy `R̃_j = R̃_k X^{(k−j)/(kj)}`. -/
theorem ts_iid_yield_rel {β X : ℝ} (hX : 0 < X) {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) :
    β⁻¹ * X ^ (1 / (j : ℝ)) = β⁻¹ * X ^ (1 / (k : ℝ)) * X ^ (((k : ℝ) - j) / (k * j)) := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [mul_assoc, ← Real.rpow_add hX]
  congr 2
  field_simp
  ring

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 518: the term structure is upward sloping (`R̃_j < R̃_k` for `1 ≤ j < k`) whenever
`u'(sₜ) < Eu'(s)`, i.e. `X < 1`. -/
theorem ts_iid_upward {β X : ℝ} (hβ : 0 < β) (hX0 : 0 < X) (hX1 : X < 1) {j k : ℕ}
    (hj : j ≠ 0) (hjk : j < k) : β⁻¹ * X ^ (1 / (j : ℝ)) < β⁻¹ * X ^ (1 / (k : ℝ)) := by
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt hX0 hX1 ?_) (inv_pos.2 hβ)
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 (Nat.pos_of_ne_zero hj)
  have hjk' : (j : ℝ) < k := Nat.cast_lt.2 hjk
  exact one_div_lt_one_div_of_lt hj' hjk'

/-- LS, (13.8.9), p. 518: `R_{2t}⁻¹ = R_{1t}⁻¹ EₜR_{1,t+1}⁻¹ + covₜ(βu'(sₜ₊₁)/u'(sₜ),
R_{1,t+1}⁻¹)`, the covariance being taken under `P(s, ·)`. -/
theorem eq_13_8_9 {P : Matrix S S ℝ} (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ}
    (hmu : ∀ s, 0 < mu s) (β : ℝ) (s : S) :
    ts_Rinv P mu β 2 s = ts_Rinv P mu β 1 s * apb_E (P s) (ts_Rinv P mu β 1) +
      apb_cov (P s) (fun s' => β * (mu s' / mu s)) (ts_Rinv P mu β 1) := by
  have h2 := eq_13_8_7_rec P hmu β 1 s
  have hE : apb_E (P s) (fun s' => β * (mu s' / mu s)) = ts_Rinv P mu β 1 s := by
    rw [eq_13_8_5]
    unfold apb_E
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [← hE, ← apb_E_mul_eq_add_cov (hsum s), h2]
  unfold apb_E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- LS, p. 518: with linear utility (`u'` constant), `R₁ = β⁻¹` and the covariance in (13.8.9)
vanishes, so the pure expectations theory `R_{2t}⁻¹ = R_{1t}⁻¹EₜR_{1,t+1}⁻¹` holds. -/
theorem ts_expectations_linear {P : Matrix S S ℝ} (hsum : ∀ s, ∑ s', P s s' = 1) {m : ℝ}
    (hm : 0 < m) (β : ℝ) (s : S) :
    ts_Rinv P (fun _ => m) β 1 s = β ∧
      ts_Rinv P (fun _ => m) β 2 s =
        ts_Rinv P (fun _ => m) β 1 s * apb_E (P s) (ts_Rinv P (fun _ => m) β 1) := by
  have h1 : ∀ s, ts_Rinv P (fun _ => m) β 1 s = β := fun s => by
    rw [eq_13_8_5]
    simp only [div_self hm.ne', mul_one, hsum]
  refine ⟨h1 s, ?_⟩
  rw [eq_13_8_9 hsum (fun _ => hm) β s]
  have : apb_cov (P s) (fun s' => β * (m / m)) (ts_Rinv P (fun _ => m) β 1) = 0 :=
    apb_cov_const_left (hsum s) _ _
  rw [this, add_zero]

/-- LS, p. 518: without uncertainty (`P(s, ·)` degenerate at `s₀`) the covariance in (13.8.9)
vanishes and the pure expectations theory holds. -/
theorem ts_expectations_certain {P : Matrix S S ℝ} (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ}
    (hmu : ∀ s, 0 < mu s) (β : ℝ) {s s₀ : S} (hdet : P s = fun s' => if s' = s₀ then 1 else 0) :
    ts_Rinv P mu β 2 s = ts_Rinv P mu β 1 s * apb_E (P s) (ts_Rinv P mu β 1) := by
  rw [eq_13_8_9 hsum hmu β s, hdet, apb_cov_degenerate, add_zero]

end LS.AssetPricingTheory
