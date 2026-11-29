/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.TermStructure
import OperatorsFixedPoints.SpectralRadius
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Exercises 8.4, 8.6, 8.20 and 8.25: Markov growth economies

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.4, 8.6, 8.20, 8.25, pp. 306–309, 322–323,
326–327.

A representative consumer with `u(c) = c^{1−γ}/(1−γ)` consumes the endowment
`y_{t+1} = λ_{t+1} y_t`,
the growth rate `λ_t = λ(s_t)` following a Markov chain `P`. The one-period Arrow price is
`Q(j|i) = β P_{ij} λ_j^{−γ}` (`ls_growthQ`).

* Euler equation: `β P_{ij} u'(λ_j y)/u'(y) = Q(j|i)` for every endowment level `y > 0`
  (`exercise_8_4_b`), so prices are a function of the Markov state only.
* The time-0 price of a history is `βᵗ π_t (y_t/y_0)^{−γ} = Π_k Q(s_{k+1}|s_k)`
  (`exercise_8_6_b`; Exercise 8.6(b)–(c) are its evaluations at two histories).
* `j`-period claims: contingent on `s_j = k` they cost `(Q^j)_{ik}`, the risk-free one costs
  `Σ_k (Q^j)_{ik}`; so the risk-free price is the sum of the contingent prices, and `j = 0` gives
  `1` and the indicator (`exercise_8_4_g`, Exercise 8.4(d)–(g) and 8.6(e), (i)).
* Claims on the endowment: with `B_{ij} = β P_{ij} λ_j^{1−γ}` the price-dividend vector
  `v = (I − B)⁻¹ 1` satisfies `v = 1 + B v`, the natural debt limit `Ā(y, i) = y v_i` satisfies the
  recursion `Ā(y, i) = y + Σ_j Q(j|i) Ā(λ_j y, j)` of (8.9.13) (`exercise_8_6_g`), and when
  `ρ(B) < 1` the price of the whole endowment stream is `y₀ Σ_t (Bᵗ 1)_i = y₀ ((I − B)⁻¹ 1)_i`
  (`exercise_8_6_d`). For the numbers of Exercise 8.6, `ρ(B) < 1` (`exercise_8_6_d_numbers`).
* Exercise 8.20 (log utility, `λ = 1` or `1 + ζ`): the risk-free rate depends on the history only
  through `s_t`, `R(s) = 1/(β Σ_j P_{sj}/λ_j)` (`exercise_8_20_e`), and for the numbers of part (f)
  `R(1) = 20/19`, `R(2) = 2040/1919` (`exercise_8_20_f`).
* Exercise 8.25: (a) `Q_h = Q Q_{h−1}` (`exercise_8_25_a`); (b) one row of `Q` and of `Q²` give
  the other row (`exercise_8_25_b`); (c) the formula `ls_growthQ`; (d) `Q` does not identify `β`
  even when `γ` is known: rescaling `β` and the growth rates leaves `Q` unchanged
  (`exercise_8_25_d`, with an explicit instance `exercise_8_25_d_instance`); but `Q` does
  identify `P` when it is invertible (`exercise_8_25_P_identified`).

Correction. In Exercise 8.25(d) only `β` (with the levels `λ_j`) is unidentified; the transition
matrix `P` is identified from `Q` whenever `Q` is invertible.
-/

namespace LS.CompleteMarkets

open Finset Matrix Real

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, Exercise 8.4(b), p. 306: the one-period Arrow prices of the Markov growth economy,
`Q(j|i) = β P_{ij} λ_j^{−γ}`. -/
noncomputable def ls_growthQ (β γ : ℝ) (P : Matrix S S ℝ) (lam : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ β * P i j * lam j ^ (-γ)

omit [Fintype S] [DecidableEq S] in
/-- LS, Exercise 8.4(b), p. 306: the consumer's Euler equation. With `u'(c) = c^{−γ}` and
consumption equal to the endowment, the price of a claim on next period's state `j` is
`β P_{ij} u'(λ_j y)/u'(y) = Q(j|i)` for every level `y > 0`. -/
theorem exercise_8_4_b {β γ : ℝ} {P : Matrix S S ℝ} {lam : S → ℝ} (hlam : ∀ j, 0 < lam j)
    {y : ℝ} (hy : 0 < y) (i j : S) :
    β * P i j * (lam j * y) ^ (-γ) / y ^ (-γ) = ls_growthQ β γ P lam i j := by
  have : 0 < y ^ (-γ) := rpow_pos_of_pos hy _
  rw [mul_rpow (hlam j).le hy.le, ls_growthQ, of_apply]
  field_simp

omit [Fintype S] [DecidableEq S] in
/-- LS, Exercise 8.6(b)–(c), p. 308: along a path `s₀, s₁, …` the time-0 price of the history
`(s₁, …, s_t)` is `βᵗ π_t (y_t/y_0)^{−γ} = βᵗ (Π P_{s_k s_{k+1}}) (Π λ_{s_{k+1}})^{−γ}`, the product
of the one-period Arrow prices along the path. -/
theorem exercise_8_6_b {β γ : ℝ} {P : Matrix S S ℝ} {lam : S → ℝ} (hlam : ∀ j, 0 < lam j)
    (ω : ℕ → S) (t : ℕ) :
    β ^ t * (∏ k ∈ range t, P (ω k) (ω (k + 1))) * (∏ k ∈ range t, lam (ω (k + 1))) ^ (-γ) =
      ∏ k ∈ range t, ls_growthQ β γ P lam (ω k) (ω (k + 1)) := by
  rw [← Real.finsetProd_rpow _ _ (fun k _ ↦ (hlam _).le)]
  simp only [ls_growthQ, of_apply, prod_mul_distrib, prod_const, card_range]

/-- LS, Exercise 8.4(d)–(g), p. 306, and Exercise 8.6(e), (i), p. 309: the price at state `i` of a
claim to one unit at date `j` contingent on `s_j = k` is `(Q^j)_{ik}`; the risk-free claim is the
sum of the contingent claims, `p_j(i) = Σ_k (Q^j)_{ik}`, with `p₀ = 1`, `(Q⁰)_{ik} = 1_{i = k}`,
and `p_{j+1}(i) = Σ_{i'} Q(i'|i) p_j(i')`. -/
theorem exercise_8_4_g (Q : Matrix S S ℝ) (j : ℕ) (i k : S) :
    ls_riskfreePrice Q j i = ∑ k', (Q ^ j) i k' ∧ (Q ^ 0) i k = (if i = k then (1 : ℝ) else 0) ∧
      ls_riskfreePrice Q 0 i = 1 ∧
      ls_riskfreePrice Q (j + 1) i = ∑ i', Q i i' * ls_riskfreePrice Q j i' :=
  ⟨rfl, by simp [one_apply], (ls_riskfreePrice_succ Q j i).2, (ls_riskfreePrice_succ Q j i).1⟩

/-- LS, Exercise 8.4(g), p. 307, with two states: the price of the `j`-period risk-free bond is
the sum of the prices of the claims contingent on `λ_j = λ̄₁` and on `λ_j = λ̄₂`. -/
theorem exercise_8_4_g_two (Q : Matrix (Fin 2) (Fin 2) ℝ) (j : ℕ) (i : Fin 2) :
    ls_riskfreePrice Q j i = (Q ^ j) i 0 + (Q ^ j) i 1 := by
  simp [ls_riskfreePrice, Fin.sum_univ_two]

omit [DecidableEq S] in
/-- LS, Exercise 8.6(g), p. 309: with `B_{ij} = β P_{ij} λ_j^{1−γ}`, if `v = 1 + B v`, the natural
debt limit `Ā(y, i) = y v_i` (the value of the endowment from today on) satisfies the recursion
(8.9.13) of the growth economy, `Ā(y, i) = y + Σ_j Q(j|i) Ā(λ_j y, j)`. -/
theorem exercise_8_6_g {β γ : ℝ} {P : Matrix S S ℝ} {lam : S → ℝ} (hlam : ∀ j, 0 < lam j)
    {v : S → ℝ} (hv : ∀ i, v i = 1 + ∑ j, β * P i j * lam j ^ (1 - γ) * v j) (y : ℝ) (i : S) :
    y * v i = y + ∑ j, ls_growthQ β γ P lam i j * (lam j * y * v j) := by
  rw [hv i, mul_add, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have : lam j ^ (1 - γ) = lam j ^ (-γ) * lam j := by
    rw [show (1 - γ) = -γ + 1 by ring, rpow_add_one (hlam j).ne']
  simp only [ls_growthQ, of_apply, this]
  ring

/-- LS, Exercise 8.6(g): the vector `v = (I − B)⁻¹ 1` solves `v = 1 + B v` when `I − B` is
invertible. -/
theorem ls_ex86_v_fixed {B : Matrix S S ℝ} (hB : IsUnit (1 - B)) (i : S) :
    ((1 - B)⁻¹ *ᵥ fun _ ↦ 1) i = 1 + ∑ j, B i j * ((1 - B)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) j := by
  have h : (1 - B) *ᵥ ((1 - B)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB), one_mulVec]
  have hi := congrFun h i
  rw [sub_mulVec, one_mulVec, Pi.sub_apply] at hi
  simp only [mulVec, dotProduct] at hi ⊢
  linarith

open SargentStachurski.OperatorsFixedPoints in
/-- LS, Exercise 8.6(d), p. 308: the time-0 price of a claim on the whole endowment stream. The
date-`t` endowment claim at state `i` is worth `y₀ (Bᵗ 1)_i`; if `ρ(B) < 1` the series converges
and the price is `y₀ ((I − B)⁻¹ 1)_i`. -/
theorem exercise_8_6_d {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} (hB : specRad B < 1)
    (y0 : ℝ) (i : Fin n) :
    HasSum (fun t : ℕ ↦ y0 * ((B ^ t) *ᵥ fun _ ↦ 1) i) (y0 * (((1 - B)⁻¹) *ᵥ fun _ ↦ 1) i) := by
  have hs := summable_pow B hB
  rw [(neumann_series B hB).2]
  have hcl : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ y0 * (M *ᵥ fun _ ↦ (1 : ℝ)) i := by
    refine continuous_const.mul ?_
    simp only [mulVec, dotProduct, mul_one]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp (continuous_apply i)
  have hlin : ∀ M N : Matrix (Fin n) (Fin n) ℝ, y0 * ((M + N) *ᵥ fun _ ↦ (1 : ℝ)) i =
      y0 * (M *ᵥ fun _ ↦ 1) i + y0 * (N *ᵥ fun _ ↦ 1) i := fun M N ↦ by
    rw [add_mulVec, Pi.add_apply, mul_add]
  let L : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
    { toFun := fun M ↦ y0 * (M *ᵥ fun _ ↦ (1 : ℝ)) i
      map_zero' := by simp
      map_add' := hlin }
  exact hs.hasSum.map L hcl

open SargentStachurski.OperatorsFixedPoints in
/-- LS, Exercise 8.6(d), p. 308, with the book's numbers (`β = .95`, `γ = 2`,
`P = [.8 .2; .1 .9]`, `λ̄ = (.97, 1.03)`): `B_{ij} = β P_{ij}/λ̄_j` is nonnegative with row sums
below one, so `ρ(B) < 1` and the price of the endowment stream is finite. -/
theorem exercise_8_6_d_numbers :
    specRad !![(95 / 100 : ℝ) * (8 / 10) / (97 / 100), 95 / 100 * (2 / 10) / (103 / 100);
      95 / 100 * (1 / 10) / (97 / 100), 95 / 100 * (9 / 10) / (103 / 100)] < 1 := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![(95 / 100 : ℝ) * (8 / 10) / (97 / 100),
    95 / 100 * (2 / 10) / (103 / 100); 95 / 100 * (1 / 10) / (97 / 100),
    95 / 100 * (9 / 10) / (103 / 100)]
  have hrow : ∀ i, ∑ j, |B i j| ≤ 97 / 100 := by
    intro i; fin_cases i <;> simp [B, Fin.sum_univ_two] <;> norm_num
  exact ((specRad_le_norm B).trans (norm_le_of_rowsum_abs_le B (by norm_num) hrow)).trans_lt
    (by norm_num)

omit [Fintype S] [DecidableEq S] in
/-- LS, Exercise 8.20(c)–(e), pp. 322–323: with logarithmic utility the Arrow price is
`Q(j|s) = β P_{sj}/λ_j`, and the risk-free gross rate `R(s) = 1/Σ_j Q(j|s)` depends on the
history `sᵗ` only through `s_t`. -/
theorem exercise_8_20_e [Fintype S] {β : ℝ} {P : Matrix S S ℝ} {lam : S → ℝ} (s : S) :
    (∑ j, ls_growthQ β 1 P lam s j)⁻¹ = (β * ∑ j, P s j / lam j)⁻¹ := by
  simp only [ls_growthQ, of_apply, rpow_neg_one, mul_sum, div_eq_mul_inv, mul_assoc]

/-- LS, Exercise 8.20(f), p. 323: with `β = .95`, `ζ = .02` and `P = [1 0; .5 .5]`,
`R(1) = 1/β = 20/19` and `R(2) = 1/(β(.5 + .5/1.02)) = 2040/1919`. -/
theorem exercise_8_20_f :
    ((95 / 100 : ℝ) * (1 / 1 + 0 / (102 / 100)))⁻¹ = 20 / 19 ∧
      ((95 / 100 : ℝ) * ((5 / 10) / 1 + (5 / 10) / (102 / 100)))⁻¹ = 2040 / 1919 := by
  constructor <;> norm_num

/-- LS, Exercise 8.25(a), p. 326: `Q_h = Q Q_{h−1}` for `h ≥ 1`, i.e. (8.10.3) in matrix form. -/
theorem exercise_8_25_a (Q : Matrix S S ℝ) (h : ℕ) : Q ^ (h + 1) = Q * Q ^ h := pow_succ' Q h

/-- LS, Exercise 8.25(b), p. 327 (and Exercise 8.24(b)): with two states, row `0` of `Q` and of
`Q²` determine row `1` of `Q` when `Q(1|0) ≠ 0`:
`Q(k|1) = (Q²(k|0) − Q(0|0) Q(k|0))/Q(1|0)`. -/
theorem exercise_8_25_b (Q : Matrix (Fin 2) (Fin 2) ℝ) (h01 : Q 0 1 ≠ 0) (k : Fin 2) :
    Q 1 k = ((Q * Q) 0 k - Q 0 0 * Q 0 k) / Q 0 1 := by
  rw [mul_apply, Fin.sum_univ_two]
  field_simp
  ring

omit [Fintype S] [DecidableEq S] in
/-- LS, Exercise 8.25(d), p. 327: knowing `Q` (and `γ`) does not identify `β`. For any
`β' > 0`, the economy with discount factor `β'` and growth rates `λ'_j = λ_j (β'/β)^{1/γ}` has the
same Arrow prices. -/
theorem exercise_8_25_d {β β' γ : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (hγ : γ ≠ 0)
    (P : Matrix S S ℝ) {lam : S → ℝ} (hlam : ∀ j, 0 < lam j) :
    ls_growthQ β' γ P (fun j ↦ lam j * (β' / β) ^ γ⁻¹) = ls_growthQ β γ P lam := by
  ext i j
  have hr : 0 < β' / β := div_pos hβ' hβ
  simp only [ls_growthQ, of_apply]
  rw [mul_rpow (hlam j).le (rpow_nonneg hr.le _), ← rpow_mul hr.le,
    show γ⁻¹ * -γ = -1 by field_simp, rpow_neg_one]
  field_simp

/-- LS, Exercise 8.25(d), an explicit instance: with `γ = 1`, any `P`, the economies
`(β, λ) = (1/2, (1, 1))` and `(1/4, (1/2, 1/2))` have the same Arrow prices, with different `β`. -/
theorem exercise_8_25_d_instance (P : Matrix (Fin 2) (Fin 2) ℝ) :
    ls_growthQ (1 / 2) 1 P (fun _ ↦ 1) = ls_growthQ (1 / 4) 1 P (fun _ ↦ 1 / 2) ∧
      (1 / 2 : ℝ) ≠ 1 / 4 := by
  refine ⟨?_, by norm_num⟩
  ext i j
  simp only [ls_growthQ, of_apply, rpow_neg_one]
  norm_num
  ring

/-- LS, Exercise 8.25(d), what is identified: if two growth economies (any `β, β' > 0`, any
`γ, γ'`, positive growth rates, stochastic `P, P'`) have the same invertible Arrow-price matrix,
then `P = P'`. -/
theorem exercise_8_25_P_identified {β β' γ γ' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    {P P' : Matrix S S ℝ} {lam lam' : S → ℝ} (hlam : ∀ j, 0 < lam j) (hlam' : ∀ j, 0 < lam' j)
    (hP : ∀ i, ∑ j, P i j = 1) (hP' : ∀ i, ∑ j, P' i j = 1)
    (hQ : ls_growthQ β γ P lam = ls_growthQ β' γ' P' lam')
    (hinv : IsUnit (ls_growthQ β γ P lam)) : P = P' := by
  set Q := ls_growthQ β γ P lam
  set x : S → ℝ := fun j ↦ lam j ^ γ / β
  set x' : S → ℝ := fun j ↦ lam' j ^ γ' / β'
  have key : ∀ (b g : ℝ) (R : Matrix S S ℝ) (l : S → ℝ), 0 < b → (∀ j, 0 < l j) →
      ∀ i j, ls_growthQ b g R l i j * (l j ^ g / b) = R i j := by
    intro b g R l hb hl i j
    simp only [ls_growthQ, of_apply]
    rw [rpow_neg (hl j).le]
    have := rpow_pos_of_pos (hl j) g
    field_simp
  have hx : Q *ᵥ x = fun _ ↦ 1 := by
    funext i; simp only [mulVec, dotProduct, Q, x, key β γ P lam hβ hlam, hP]
  have hx' : Q *ᵥ x' = fun _ ↦ 1 := by
    funext i; simp only [mulVec, dotProduct, Q, x', hQ, key β' γ' P' lam' hβ' hlam', hP']
  have hinj := (mulVec_injective_iff_isUnit (A := Q)).mpr hinv
  have hxx : x = x' := hinj (hx.trans hx'.symm)
  ext i j
  rw [← key β γ P lam hβ hlam i j, ← key β' γ' P' lam' hβ' hlam' i j, ← hQ]
  exact congrArg (Q i j * ·) (congrFun hxx j)

end LS.CompleteMarkets
