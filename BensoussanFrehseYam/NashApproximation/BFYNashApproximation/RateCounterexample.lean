/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.Rate
import Mathlib.Data.Fin.Tuple.Basic

/-!
# No `O(1/√N)` rate for a general weak*-continuous coefficient

Bensoussan, Frehse and Yam (2013), Sections 5.3–5.4, pp. 36–42, at level (a). The book obtains
`f_{0N}(x, m) → f₀(x, m)` from the law of large numbers for any `f₀(x, ·)` bounded and continuous
for the weak* topology, and then asserts `O(1/√N)` errors ((5.36), p. 42). Almost sure convergence
gives no rate, and the rate is false at this generality.

**Counterexample.** Two states (`Bool`), `m` uniform, and `f₀(μ) = √|μ(true) − 1/2|`, which is
continuous and bounded by `1` on probability vectors. Then `f_{0N}(m) → f₀(m) = 0`
(`na_ce_tendsto`, an instance of `na_fN_tendsto`), but
`f_{0N}(m) − f₀(m) ≥ (1/12)√(√(n/2)/(2n))`, of order `n^{-1/4}` (`na_ce_lower`), so no bound
`C/√n` holds (`na_ce_not_rate`). With `n` fair signs and `σ = Σ ±1`, the proof uses the moments
`Σ σ² = n 2ⁿ` and `Σ σ⁴ = (3n² − 2n) 2ⁿ` (`na_ce_m2`, `na_ce_m4`, by induction over
`Fin.consEquiv`) and a Paley–Zygmund count: at least `2ⁿ/12` of the samples have `σ² ≥ n/2`
(`na_ce_card_large`).
-/

namespace BFY.NashApproximation

/-- The sum of signs `σ(y) = Σ_k ±1` of a sample of `Bool`s. -/
def na_ceSigma {n : ℕ} (y : Fin n → Bool) : ℝ := ∑ k, if y k then 1 else -1

/-- The coefficient `f₀(μ) = √|μ(true) − 1/2|` of the counterexample. -/
noncomputable def na_ceF (μ : Bool → ℝ) : ℝ := √|μ true - 1 / 2|

/-- The uniform law on `Bool`. -/
noncomputable def na_ceHalf : Bool → ℝ := fun _ => 1 / 2

/-- BFY, (5.36), p. 40 [level (a)]: peeling off the first sign:
`Σ_{y ∈ Bool^{n+1}} g(σ(y)) = Σ_{y ∈ Boolⁿ} (g(σ(y) + 1) + g(σ(y) − 1))`. -/
theorem na_ce_step {n : ℕ} (g : ℝ → ℝ) :
    ∑ y : Fin (n + 1) → Bool, g (na_ceSigma y) =
      ∑ y : Fin n → Bool, (g (na_ceSigma y + 1) + g (na_ceSigma y - 1)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, na_ceSigma, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, ite_true, Bool.false_eq_true, ite_false]
  rw [add_comm (1 : ℝ), add_comm (-1 : ℝ), sub_eq_add_neg]

/-- BFY, (5.36), p. 40 [level (a)]: the second moment `Σ_y σ(y)² = n 2ⁿ`. -/
theorem na_ce_m2 (n : ℕ) : ∑ y : Fin n → Bool, na_ceSigma y ^ 2 = n * 2 ^ n := by
  induction n with
  | zero => simp [na_ceSigma]
  | succ n ih =>
    rw [na_ce_step (fun x => x ^ 2)]
    have e : ∀ y : Fin n → Bool, (na_ceSigma y + 1) ^ 2 + (na_ceSigma y - 1) ^ 2 =
        2 * na_ceSigma y ^ 2 + 2 := fun y => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- BFY, (5.36), p. 40 [level (a)]: the fourth moment `Σ_y σ(y)⁴ = (3n² − 2n) 2ⁿ`. -/
theorem na_ce_m4 (n : ℕ) :
    ∑ y : Fin n → Bool, na_ceSigma y ^ 4 = (3 * (n : ℝ) ^ 2 - 2 * n) * 2 ^ n := by
  induction n with
  | zero => simp [na_ceSigma]
  | succ n ih =>
    rw [na_ce_step (fun x => x ^ 4)]
    have e : ∀ y : Fin n → Bool, (na_ceSigma y + 1) ^ 4 + (na_ceSigma y - 1) ^ 4 =
        2 * na_ceSigma y ^ 4 + 12 * na_ceSigma y ^ 2 + 2 := fun y => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ih, na_ce_m2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- BFY, (5.26), p. 36 [level (a)]: the empirical frequency of `true` minus `1/2` is `σ/(2n)`. -/
theorem na_ce_empVec {n : ℕ} (hn : 1 ≤ n) (y : Fin n → Bool) :
    na_empVec y true - 1 / 2 = na_ceSigma y / (2 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : na_ceSigma y = 2 * (∑ k, if y k = true then (1 : ℝ) else 0) - n := by
    simp only [na_ceSigma, Finset.mul_sum]
    rw [show (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases y k <;> norm_num
  rw [na_empVec, hs]
  field_simp

/-- BFY, (5.36), p. 40 [level (a)]: **the Paley–Zygmund count**: at least `2ⁿ/12` samples have
`σ² ≥ n/2`. -/
theorem na_ce_card_large {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / 12 ≤ ((Finset.univ.filter fun y : Fin n → Bool =>
      (n : ℝ) / 2 ≤ na_ceSigma y ^ 2).card : ℝ) := by
  set A := Finset.univ.filter fun y : Fin n → Bool => (n : ℝ) / 2 ≤ na_ceSigma y ^ 2 with hA
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  -- most of the second moment sits on `A`
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y : Fin n → Bool => (n : ℝ) / 2 ≤ na_ceSigma y ^ 2) fun y => na_ceSigma y ^ 2
  have hsmall : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
      ¬ (n : ℝ) / 2 ≤ na_ceSigma y ^ 2), na_ceSigma y ^ 2 ≤ 2 ^ n * (n / 2) := by
    calc ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
          ¬ (n : ℝ) / 2 ≤ na_ceSigma y ^ 2), na_ceSigma y ^ 2
        ≤ ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
          ¬ (n : ℝ) / 2 ≤ na_ceSigma y ^ 2), (n : ℝ) / 2 :=
          Finset.sum_le_sum fun y hy => (not_le.1 (Finset.mem_filter.1 hy).2).le
      _ ≤ ∑ _y : Fin n → Bool, (n : ℝ) / 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = 2 ^ n * (n / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hA2 : (n : ℝ) * 2 ^ n / 2 ≤ ∑ y ∈ A, na_ceSigma y ^ 2 := by
    rw [na_ce_m2] at hsplit
    linarith
  -- Cauchy–Schwarz on `A` and the fourth moment
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) fun y => na_ceSigma y ^ 2
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h4 : ∑ y ∈ A, (na_ceSigma y ^ 2) ^ 2 ≤ 3 * (n : ℝ) ^ 2 * 2 ^ n := by
    calc ∑ y ∈ A, (na_ceSigma y ^ 2) ^ 2 ≤ ∑ y : Fin n → Bool, na_ceSigma y ^ 4 := by
          have e : ∀ y : Fin n → Bool, (na_ceSigma y ^ 2) ^ 2 = na_ceSigma y ^ 4 :=
            fun y => by ring
          simp only [e]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = (3 * (n : ℝ) ^ 2 - 2 * n) * 2 ^ n := na_ce_m4 n
      _ ≤ 3 * (n : ℝ) ^ 2 * 2 ^ n := by nlinarith
  have hc0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have key : 3 * (n : ℝ) ^ 2 * 2 ^ n * (2 ^ n / 12) ≤ 3 * (n : ℝ) ^ 2 * 2 ^ n * A.card := by
    have hsq : ((n : ℝ) * 2 ^ n / 2) ^ 2 ≤ (∑ y ∈ A, na_ceSigma y ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA2 2
    calc 3 * (n : ℝ) ^ 2 * 2 ^ n * (2 ^ n / 12) = ((n : ℝ) * 2 ^ n / 2) ^ 2 := by ring
      _ ≤ (∑ y ∈ A, na_ceSigma y ^ 2) ^ 2 := hsq
      _ ≤ A.card * ∑ y ∈ A, (na_ceSigma y ^ 2) ^ 2 := hcs
      _ ≤ A.card * (3 * (n : ℝ) ^ 2 * 2 ^ n) := mul_le_mul_of_nonneg_left h4 hc0
      _ = 3 * (n : ℝ) ^ 2 * 2 ^ n * A.card := by ring
  exact le_of_mul_le_mul_left key (by positivity)

/-- BFY, (5.36), p. 40 [level (a)]: **the error is at least of order `n^{-1/4}`**:
`f_{0N}(m) − f₀(m) ≥ (1/12)√(√(n/2)/(2n))` for the counterexample. -/
theorem na_ce_lower {n : ℕ} (hn : 1 ≤ n) :
    √(√((n : ℝ) / 2) / (2 * n)) / 12 ≤
      na_fN (fun _ μ (_ : Unit) => na_ceF μ) n true na_ceHalf () - na_ceF na_ceHalf := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c := √(√((n : ℝ) / 2) / (2 * n)) with hc
  set A := Finset.univ.filter fun y : Fin n → Bool => (n : ℝ) / 2 ≤ na_ceSigma y ^ 2
  have hF0 : na_ceF na_ceHalf = 0 := by simp [na_ceF, na_ceHalf]
  have hprod : ∀ y : Fin n → Bool, ∏ k, na_ceHalf (y k) = (1 / 2) ^ n := fun y => by
    simp [na_ceHalf]
  have hterm : ∀ y ∈ A, c ≤ na_ceF (na_empVec y) := by
    intro y hy
    have hy2 := (Finset.mem_filter.1 hy).2
    rw [na_ceF, na_ce_empVec hn y, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hy2
  rw [hF0, sub_zero, na_fN]
  simp only [hprod]
  have h2n : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc c / 12 = (2 ^ n / 12) * c * (1 / 2) ^ n := by
        rw [show (2 ^ n / 12) * c * (1 / 2) ^ n = (2 ^ n * (1 / 2) ^ n) * c / 12 by ring, h2n,
          one_mul]
    _ ≤ A.card * c * (1 / 2) ^ n := by
        gcongr
        exact na_ce_card_large hn
    _ = ∑ _y ∈ A, c * (1 / 2) ^ n := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ y ∈ A, na_ceF (na_empVec y) * (1 / 2) ^ n :=
        Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hterm y hy) (by positivity)
    _ ≤ ∑ y : Fin n → Bool, na_ceF (na_empVec y) * (1 / 2) ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => mul_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- BFY, (5.26), p. 36 [level (a)]: the law of large numbers does apply to the counterexample:
`f₀` is continuous and bounded by `1` on probability vectors, so `f_{0N}(m) → f₀(m)`. -/
theorem na_ce_tendsto :
    Filter.Tendsto (fun n => na_fN (fun _ μ (_ : Unit) => na_ceF μ) n true na_ceHalf ())
      Filter.atTop (nhds (na_ceF na_ceHalf)) := by
  refine na_fN_tendsto _ true () na_ceHalf (fun _ => by norm_num [na_ceHalf])
    (by simp [na_ceHalf]) ?_ 1 ?_
  · exact (Real.continuous_sqrt.comp
      ((continuous_apply true).sub continuous_const).abs).continuousAt
  · intro μ hμ0 hμ1
    rw [Fintype.sum_bool] at hμ1
    have h1 : μ true ≤ 1 := by linarith [hμ0 false]
    have h2 : |μ true - 1 / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hμ0 true]
    rw [na_ceF, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √|μ true - 1 / 2| ≤ √1 := Real.sqrt_le_sqrt h2
      _ = 1 := Real.sqrt_one

/-- BFY, (5.36), p. 40, and p. 42 [level (a)]: **the `O(1/√N)` claim fails for a general bounded
weak*-continuous coefficient**: for the counterexample there is no `C` with
`|f_{0N}(m) − f₀(m)| ≤ C/√n` for all `n ≥ 1`. -/
theorem na_ce_not_rate :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |na_fN (fun _ μ (_ : Unit) => na_ceF μ) n true na_ceHalf () - na_ceF na_ceHalf| ≤
        C / √(n : ℝ) := by
  rintro ⟨C, hC⟩
  set M : ℝ := 288 * C ^ 2 + 1 with hM
  have hM1 : 1 ≤ M := by nlinarith [sq_nonneg C]
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * M ^ 2)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlow := na_ce_lower hn1
  have hup := (le_abs_self _).trans (hC n hn1)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  -- `c/12 ≤ C/√n` with `c = √(√(n/2)/(2n))`; multiply by `√n` and square
  set r := √((n : ℝ) / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrM : M ≤ r := by
    rw [hr, Real.le_sqrt (by linarith) (by positivity)]
    linarith
  have hcsq : √(r / (2 * n)) ^ 2 = r / (2 * n) := Real.sq_sqrt (by positivity)
  have h1 : √(r / (2 * n)) / 12 * √(n : ℝ) ≤ C := by
    have := mul_le_mul_of_nonneg_right (hlow.trans hup) hsn.le
    rwa [div_mul_cancel₀ _ hsn.ne'] at this
  have h0 : 0 ≤ √(r / (2 * n)) / 12 * √(n : ℝ) := by positivity
  have h2 : (√(r / (2 * n)) / 12 * √(n : ℝ)) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (√(r / (2 * n)) / 12 * √(n : ℝ)) ^ 2 = r / 288 := by
    rw [mul_pow, div_pow, hcsq, Real.sq_sqrt hn0.le]
    field_simp
    ring
  rw [h3] at h2
  linarith

end BFY.NashApproximation
