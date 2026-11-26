/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Exercises4

/-!
# Exercises 8.24, 8.26 and 8.28: recovering probabilities from prices

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.24, 8.26, 8.28, pp. 325–330.

A representative consumer with CRRA utility and consumption `c(s)` that is a function of the
Markov state: the Arrow prices are `Q_{ij} = β P_{ij} (c_j/c_i)^{−γ}` (`ls_recoveryQ`).

Exercise 8.24:
* (a)–(b) as Exercise 8.25(a)–(b) (`exercise_8_25_a`, `exercise_8_25_b`);
* (c) `Q_{ij} = β P_{ij} (c_i/c_j)^γ`, and `e_i = c_i^γ` is a positive eigenvector, `Q e = β e`
  (`exercise_8_24_c`);
* (d) `β` is the Perron root of `Q`: `ρ(Q) = β` (`exercise_8_24_d_perron`), because
  `Q = D⁻¹(βP)D` with `D = diag(c^{−γ})` is similar to `βP`, whose rows sum to `β`; so `Q` alone
  determines `β`, and then (two states) `P_{ii} = Q_{ii}/β`, `P_{ij} = 1 − P_{ii}`: two economies
  with the same `Q` have the same `β` and `P`, whatever their `γ` and consumption levels
  (`exercise_8_24_d`).

Exercise 8.26:
* (a) the stochastic discount factor `m(i, j) = β (c_j/c_i)^{−γ}` prices every Arrow security,
  `Q_{ij} = P_{ij} m(i, j)`, and is the unique such factor on transitions of positive probability
  (`exercise_8_26_a`);
* (b) `p_{t,t+h}(i) = Σ_k (Q^h)_{ik}` with `p_{h+1} = Q p_h` (`exercise_8_4_g`);
* (c) the friend is wrong: if `c(1) = c(2)`, every stochastic `P` gives `p_{t,t+h} = β^h`
  (`exercise_8_26_c`), so bond prices cannot reveal `P₁₁, P₂₂` (`exercise_8_26_c_counterexample`:
  `P = I` and `P = [1/2 1/2; 1/2 1/2]`).

Exercise 8.28 (`P = [λ 1−λ; 1−δ δ]`, endowments `ȳ₁, ȳ₂`):
* (b)–(c) closed forms of `Q⁽¹⁾` (`ls_recoveryQ`) and `Q⁽²⁾ = (Q⁽¹⁾)²`
  (`exercise_8_28_c`);
* (d) the four prices `Q⁽¹⁾(1, ·)`, `Q⁽²⁾(1, ·)` observed at `s_t = s̄₁` determine `λ, δ, β`: two
  parameter vectors with the same four observations have the same `λ, δ, β`
  (`exercise_8_28_d`). The observations are one-period and two-period Arrow prices; `γ` and
  `ȳ₁, ȳ₂` are not separately identified (only `(ȳ₂/ȳ₁)^{−γ}` is).
-/

namespace LS.CompleteMarkets

open Finset Matrix Real SargentStachurski.OperatorsFixedPoints

/-- The Arrow prices of a representative-consumer economy with consumption `c(s)`:
`Q_{ij} = β P_{ij} c_j^{−γ}/c_i^{−γ}`. -/
noncomputable def ls_recoveryQ {S : Type*} (β γ : ℝ) (P : Matrix S S ℝ) (c : S → ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦ β * P i j * c j ^ (-γ) / c i ^ (-γ)

/-- LS, Exercise 8.24(c), p. 326: `Q_{ij} = β P_{ij} (c_i/c_j)^γ`, and `e_i = c_i^γ` is a
positive eigenvector of `Q` with eigenvalue `β`. -/
theorem exercise_8_24_c {S : Type*} [Fintype S] {β γ : ℝ} {P : Matrix S S ℝ}
    (hP1 : ∀ i, ∑ j, P i j = 1) {c : S → ℝ} (hc : ∀ i, 0 < c i) :
    (∀ i j, ls_recoveryQ β γ P c i j = β * P i j * (c i / c j) ^ γ) ∧
      ls_recoveryQ β γ P c *ᵥ (fun i ↦ c i ^ γ) = β • fun i ↦ c i ^ γ := by
  constructor
  · intro i j
    simp only [ls_recoveryQ, of_apply]
    rw [div_rpow (hc i).le (hc j).le, rpow_neg (hc j).le, rpow_neg (hc i).le]
    have := rpow_pos_of_pos (hc i) γ; have := rpow_pos_of_pos (hc j) γ
    field_simp
  · funext i
    simp only [mulVec, dotProduct, ls_recoveryQ, of_apply, Pi.smul_apply, smul_eq_mul]
    have h : ∀ j, β * P i j * c j ^ (-γ) / c i ^ (-γ) * c j ^ γ = β * c i ^ γ * P i j := by
      intro j
      rw [rpow_neg (hc j).le, rpow_neg (hc i).le]
      have := rpow_pos_of_pos (hc i) γ; have := rpow_pos_of_pos (hc j) γ
      field_simp
    simp only [h, ← mul_sum, hP1, mul_one]

/-- LS, Exercise 8.24(d), p. 326: `β` is the Perron root of the Arrow-price matrix,
`ρ(Q) = β`. `Q = D⁻¹ (βP) D` with `D = diag(c^{−γ})` is similar to `βP`, a nonnegative matrix whose
rows sum to `β`. -/
theorem exercise_8_24_d_perron {n : ℕ} [NeZero n] {β γ : ℝ} (hβ : 0 ≤ β)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) : specRad (ls_recoveryQ β γ P c) = β := by
  set d : Fin n → ℝ := fun i ↦ c i ^ (-γ)
  have hd : ∀ i, 0 < d i := fun i ↦ rpow_pos_of_pos (hc i) _
  have hQ : ls_recoveryQ β γ P c = diagonal (fun i ↦ (d i)⁻¹) * (β • P) * diagonal d := by
    ext i j
    simp only [ls_recoveryQ, of_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply,
      smul_eq_mul, d]
    have := (hd i).ne'
    field_simp
  have hmul : ∀ A B : Matrix (Fin n) (Fin n) ℝ, complexify (A * B) = complexify A * complexify B :=
    fun A B ↦ map_mul (Complex.ofRealHom.mapMatrix (m := Fin n)) A B
  have hone : complexify (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    map_one (Complex.ofRealHom.mapMatrix (m := Fin n))
  have hDD : diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'
  have hDD' : diagonal (fun i ↦ (d i)⁻¹) * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hd i).ne'
  let U : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨complexify (diagonal d), complexify (diagonal fun i ↦ (d i)⁻¹),
      by rw [← hmul, hDD, hone], by rw [← hmul, hDD', hone]⟩
  have hconj : complexify (ls_recoveryQ β γ P c) =
      (↑(U⁻¹) : Matrix (Fin n) (Fin n) ℂ) * complexify (β • P) *
        (↑U : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hQ, hmul, hmul]; rfl
  have hrad : specRad (ls_recoveryQ β γ P c) = specRad (β • P) := by
    unfold specRad
    rw [hconj, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      spectrum.units_conjugate']
  rw [hrad]
  exact specRad_eq_of_rowsum_eq (β • P) (fun i j ↦ mul_nonneg hβ (hP0 i j)) hβ
    (fun i ↦ by simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, hP1, mul_one])

/-- LS, Exercise 8.24(d), p. 326: with two states, the Arrow-price matrix determines `β` and
`P`, even without knowing `γ` or the consumption levels: two economies with the same `Q` have
the same `β` and the same `P`. -/
theorem exercise_8_24_d {β β' γ γ' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    {P P' : Matrix (Fin 2) (Fin 2) ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (hP0' : ∀ i j, 0 ≤ P' i j) (hP1' : ∀ i, ∑ j, P' i j = 1) {c c' : Fin 2 → ℝ}
    (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i)
    (hQ : ls_recoveryQ β γ P c = ls_recoveryQ β' γ' P' c') : β = β' ∧ P = P' := by
  have hb : β = β' := by
    rw [← exercise_8_24_d_perron hβ.le hP0 hP1 hc (γ := γ), hQ,
      exercise_8_24_d_perron hβ'.le hP0' hP1' hc']
  refine ⟨hb, ?_⟩
  subst hb
  have hdiag : ∀ i, P i i = P' i i := by
    intro i
    have h := congrFun (congrFun hQ i) i
    simp only [ls_recoveryQ, of_apply] at h
    have h1 := rpow_pos_of_pos (hc i) (-γ)
    have h2 := rpow_pos_of_pos (hc' i) (-γ')
    rw [mul_div_assoc, mul_div_assoc, div_self h1.ne', div_self h2.ne', mul_one, mul_one] at h
    exact mul_left_cancel₀ hβ.ne' h
  have hrow : ∀ i, P i 0 + P i 1 = P' i 0 + P' i 1 := fun i ↦ by
    have := hP1 i; have := hP1' i; simp only [Fin.sum_univ_two] at *; linarith
  ext i j
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · have := hrow 0; have := hdiag 0; simp only [Fin.zero_eta, Fin.mk_one]; linarith
  · have := hrow 1; have := hdiag 1; simp only [Fin.zero_eta, Fin.mk_one]; linarith
  · exact hdiag 1

/-- LS, Exercise 8.26(a), p. 327: the stochastic discount factor `m(i, j) = β (c_j/c_i)^{−γ}`
prices the Arrow securities, `Q_{ij} = P_{ij} m(i, j)`, and any `m'` with `Q_{ij} = P_{ij} m'(i, j)`
agrees with `m` on transitions of positive probability. -/
theorem exercise_8_26_a {S : Type*} {β γ : ℝ} {P : Matrix S S ℝ} {c : S → ℝ}
    (hc : ∀ i, 0 < c i) :
    (∀ i j, ls_recoveryQ β γ P c i j = P i j * (β * (c j / c i) ^ (-γ))) ∧
      ∀ m' : S → S → ℝ, (∀ i j, ls_recoveryQ β γ P c i j = P i j * m' i j) →
        ∀ i j, 0 < P i j → m' i j = β * (c j / c i) ^ (-γ) := by
  have key : ∀ i j, ls_recoveryQ β γ P c i j = P i j * (β * (c j / c i) ^ (-γ)) := by
    intro i j
    simp only [ls_recoveryQ, of_apply]
    rw [div_rpow (hc j).le (hc i).le]
    ring
  refine ⟨key, fun m' hm' i j hP ↦ ?_⟩
  have := (hm' i j).symm.trans (key i j)
  exact mul_left_cancel₀ hP.ne' this

/-- LS, Exercise 8.26(c), p. 327: if consumption is the same in every state, the price of an
`h`-period risk-free bond is `β^h` for every stochastic matrix `P`. -/
theorem exercise_8_26_c {S : Type*} [Fintype S] [DecidableEq S] {β γ : ℝ} {P : Matrix S S ℝ}
    (hP1 : ∀ i, ∑ j, P i j = 1) {c0 : ℝ} (hc0 : 0 < c0) (h : ℕ) (i : S) :
    ls_riskfreePrice (ls_recoveryQ β γ P fun _ ↦ c0) h i = β ^ h := by
  induction h generalizing i with
  | zero => exact (ls_riskfreePrice_succ _ 0 i).2
  | succ h ih =>
    rw [(ls_riskfreePrice_succ _ h i).1]
    have := rpow_pos_of_pos hc0 (-γ)
    have e : ∀ j, ls_recoveryQ β γ P (fun _ ↦ c0) i j *
        ls_riskfreePrice (ls_recoveryQ β γ P fun _ ↦ c0) h j = β ^ (h + 1) * P i j := by
      intro j
      rw [ih j]
      simp only [ls_recoveryQ, of_apply]
      field_simp
      ring
    rw [sum_congr rfl fun j _ ↦ e j, ← mul_sum, hP1, mul_one]

/-- LS, Exercise 8.26(c), p. 327: bond prices do not identify `P₁₁, P₂₂`. With constant
consumption, `P = I` and `P = [1/2 1/2; 1/2 1/2]` have different `P₁₁` and the same bond prices
`β^h` at every horizon and state. -/
theorem exercise_8_26_c_counterexample {β γ c0 : ℝ} (hc0 : 0 < c0) (h : ℕ) (i : Fin 2) :
    ls_riskfreePrice (ls_recoveryQ β γ (1 : Matrix (Fin 2) (Fin 2) ℝ) fun _ ↦ c0) h i =
        ls_riskfreePrice (ls_recoveryQ β γ (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] :
          Matrix (Fin 2) (Fin 2) ℝ) fun _ ↦ c0) h i ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ (!![1 / 2, 1 / 2; 1 / 2, 1 / 2] :
          Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  refine ⟨?_, by norm_num⟩
  rw [exercise_8_26_c (fun i ↦ ?_) hc0, exercise_8_26_c (fun i ↦ ?_) hc0]
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · simp [Matrix.one_apply]

/-- The transition matrix `[λ 1−λ; 1−δ δ]` of Exercises 8.27–8.28. -/
noncomputable def ls_ex828P (lam δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![lam, 1 - lam; 1 - δ, δ]

/-- LS, Exercise 8.28(b)–(c), pp. 329–330: with `r = (ȳ₂/ȳ₁)^{−γ}`, `Q⁽¹⁾ = β [λ (1−λ)r;
(1−δ)/r δ]` and `Q⁽²⁾ = (Q⁽¹⁾)²` has entries `β²(λ² + (1−λ)(1−δ))`, `β²(1−λ)(λ+δ) r`,
`β²(1−δ)(λ+δ)/r`, `β²(δ² + (1−λ)(1−δ))`. -/
theorem exercise_8_28_c {β γ lam δ : ℝ} {y : Fin 2 → ℝ} (hy : ∀ i, 0 < y i) :
    let r := y 1 ^ (-γ) / y 0 ^ (-γ)
    let Q := ls_recoveryQ β γ (ls_ex828P lam δ) y
    Q 0 0 = β * lam ∧ Q 0 1 = β * (1 - lam) * r ∧ Q 1 0 = β * (1 - δ) / r ∧ Q 1 1 = β * δ ∧
      (Q * Q) 0 0 = β ^ 2 * (lam ^ 2 + (1 - lam) * (1 - δ)) ∧
      (Q * Q) 0 1 = β ^ 2 * (1 - lam) * (lam + δ) * r ∧
      (Q * Q) 1 0 = β ^ 2 * (1 - δ) * (lam + δ) / r ∧
      (Q * Q) 1 1 = β ^ 2 * (δ ^ 2 + (1 - lam) * (1 - δ)) := by
  intro r Q
  have h0 := rpow_pos_of_pos (hy 0) (-γ)
  have h1 := rpow_pos_of_pos (hy 1) (-γ)
  have e00 : Q 0 0 = β * lam := by
    simp only [Q, ls_recoveryQ, ls_ex828P, of_apply]; simp; field_simp
  have e01 : Q 0 1 = β * (1 - lam) * r := by
    simp only [Q, ls_recoveryQ, ls_ex828P, of_apply, r]; simp; ring
  have e10 : Q 1 0 = β * (1 - δ) / r := by
    simp only [Q, ls_recoveryQ, ls_ex828P, of_apply, r]; simp; field_simp
  have e11 : Q 1 1 = β * δ := by
    simp only [Q, ls_recoveryQ, ls_ex828P, of_apply]; simp; field_simp
  have hr : r ≠ 0 := by simp only [r]; positivity
  refine ⟨e00, e01, e10, e11, ?_, ?_, ?_, ?_⟩
  · simp only [mul_apply, Fin.sum_univ_two, e00, e01, e10]; field_simp
  · simp only [mul_apply, Fin.sum_univ_two, e00, e01, e11]; field_simp
  · simp only [mul_apply, Fin.sum_univ_two, e00, e10, e11]; field_simp
  · simp only [mul_apply, Fin.sum_univ_two, e01, e10, e11]; field_simp; ring

/-- LS, Exercise 8.28(d), p. 330: the inverse problem. If two parameter vectors
`(λ, δ, β, γ, ȳ)` and `(λ', δ', β', γ', ȳ')` (with `λ, λ' < 1`, all in `(0, 1)`) give the same
observations `Q⁽¹⁾(1, 1), Q⁽¹⁾(1, 2), Q⁽²⁾(1, 1), Q⁽²⁾(1, 2)` at `s_t = s̄₁`, then `λ = λ'`,
`δ = δ'` and `β = β'`: row 1 of `Q⁽¹⁾` and `Q⁽²⁾` gives row 2 of `Q⁽¹⁾` (`exercise_8_25_b`),
and `Q⁽¹⁾` gives `β` (its Perron root) and `P` (`exercise_8_24_d`). -/
theorem exercise_8_28_d {β β' γ γ' lam lam' δ δ' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hl0' : 0 ≤ lam') (hl1' : lam' ≤ 1) (hd0' : 0 ≤ δ') (hd1' : δ' ≤ 1)
    {y y' : Fin 2 → ℝ} (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i)
    (h00 : ls_recoveryQ β γ (ls_ex828P lam δ) y 0 0 = ls_recoveryQ β' γ' (ls_ex828P lam' δ') y' 0 0)
    (h01 : ls_recoveryQ β γ (ls_ex828P lam δ) y 0 1 = ls_recoveryQ β' γ' (ls_ex828P lam' δ') y' 0 1)
    (h200 : (ls_recoveryQ β γ (ls_ex828P lam δ) y * ls_recoveryQ β γ (ls_ex828P lam δ) y) 0 0 =
      (ls_recoveryQ β' γ' (ls_ex828P lam' δ') y' * ls_recoveryQ β' γ' (ls_ex828P lam' δ') y') 0 0)
    (h201 : (ls_recoveryQ β γ (ls_ex828P lam δ) y * ls_recoveryQ β γ (ls_ex828P lam δ) y) 0 1 =
      (ls_recoveryQ β' γ' (ls_ex828P lam' δ') y' * ls_recoveryQ β' γ' (ls_ex828P lam' δ') y') 0 1) :
    lam = lam' ∧ δ = δ' ∧ β = β' := by
  have key : ∀ Q Q' : Matrix (Fin 2) (Fin 2) ℝ, Q 0 1 ≠ 0 → Q 0 0 = Q' 0 0 → Q 0 1 = Q' 0 1 →
      (Q * Q) 0 0 = (Q' * Q') 0 0 → (Q * Q) 0 1 = (Q' * Q') 0 1 → Q = Q' := by
    intro Q Q' hQ e00 e01 e200 e201
    have hQ' : Q' 0 1 ≠ 0 := e01 ▸ hQ
    have r0 : Q 1 0 = Q' 1 0 := by
      rw [exercise_8_25_b Q hQ 0, exercise_8_25_b Q' hQ' 0, e200, e00, e01]
    have r1 : Q 1 1 = Q' 1 1 := by
      rw [exercise_8_25_b Q hQ 1, exercise_8_25_b Q' hQ' 1, e201, e00, e01]
    ext i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact e01
    · exact r0
    · exact r1
  have hQ01 : ls_recoveryQ β γ (ls_ex828P lam δ) y 0 1 ≠ 0 := by
    rw [(exercise_8_28_c (β := β) (γ := γ) (lam := lam) (δ := δ) hy).2.1]
    have := rpow_pos_of_pos (hy 0) (-γ); have := rpow_pos_of_pos (hy 1) (-γ)
    have : 0 < 1 - lam := by linarith
    positivity
  have hQQ := key _ _ hQ01 h00 h01 h200 h201
  have hP0 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → ∀ i j, 0 ≤ ls_ex828P a b i j := by
    intro a b ha ha1 hb hb1 i j
    fin_cases i <;> fin_cases j <;> simp [ls_ex828P] <;> linarith
  have hP1 : ∀ a b : ℝ, ∀ i, ∑ j, ls_ex828P a b i j = 1 := by
    intro a b i
    fin_cases i <;> simp [ls_ex828P, Fin.sum_univ_two]
  obtain ⟨hb, hP⟩ := exercise_8_24_d hβ hβ' (hP0 lam δ hl0 hl1.le hd0 hd1) (hP1 lam δ)
    (hP0 lam' δ' hl0' hl1' hd0' hd1') (hP1 lam' δ') hy hy' hQQ
  refine ⟨?_, ?_, hb⟩
  · simpa [ls_ex828P] using congrFun (congrFun hP 0) 0
  · simpa [ls_ex828P] using congrFun (congrFun hP 1) 1

end LS.CompleteMarkets
