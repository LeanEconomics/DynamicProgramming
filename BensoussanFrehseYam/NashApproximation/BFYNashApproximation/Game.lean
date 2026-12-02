/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import BFYLinearQuadratic.NPlayer

/-!
# The `N`-player game: empirical measures, Nash and ε-Nash (5.1)–(5.2)

Bensoussan, Frehse and Yam (2013), Section 5.1, pp. 31–32, at level (a).

Player `i` sees the others through the empirical measure
`m⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} δ_{xʲ}` of (5.1)–(5.2). We define it as a measure on any measurable
state space (`na_empOthers`), prove it is a probability measure for `N ≥ 2`
(`na_empOthers_isProb`) and that integrating against it averages over the others
(`na_integral_empOthers`). On a finite state space its mass function is the vector of the others'
frequencies (`na_emp`, `na_empOthers_singleton`), a probability vector (`na_emp_nonneg`,
`na_emp_sum`). The aggregate interactions `g(x, μ) = φ(x, ∫K dμ)` proposed on p. 39 evaluate at
the empirical measure to `φ(x, (N − 1)⁻¹ Σ_{j ≠ i} K(xʲ))` (`na_aggregate`); the linear–quadratic
drift of Chapter 6 is of this form with `K(y) = y` (`na_lq_aggregate`, from
`BFYLinearQuadratic.eq_6_61`).

Nash and ε-Nash equilibria among a class `C` of individual strategies, for costs that players
minimise, are `na_IsNash` and `na_IsEpsNash`; a `0`-Nash equilibrium is a Nash equilibrium
(`na_isEpsNash_zero_iff`) and ε-Nash is monotone in ε (`na_IsEpsNash.mono`).
-/

namespace BFY.NashApproximation

open MeasureTheory

variable {E : Type*} [MeasurableSpace E] {N : ℕ}

/-- BFY, (5.1), p. 31 [level (a)]: the empirical measure of the other players,
`m⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} δ_{xʲ}`. -/
noncomputable def na_empOthers (x : Fin N → E) (i : Fin N) : Measure E :=
  ((N : ℝ) - 1)⁻¹.toNNReal • ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)

/-- BFY, (5.1), p. 31 [level (a)]: for `N ≥ 2` the empirical measure of the others is a
probability ("which is a probability on `ℝⁿ`"). -/
theorem na_empOthers_isProb (hN : 2 ≤ N) (x : Fin N → E) (i : Fin N) :
    IsProbabilityMeasure (na_empOthers x i) := by
  constructor
  have hc : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hk : ((N : ℝ) - 1) = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk0 : (N - 1 : ℕ) ≠ 0 := by omega
  simp only [na_empOthers, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, Finset.sum_const, hc, nsmul_eq_mul, mul_one, hk]
  rw [ENNReal.smul_def, smul_eq_mul]
  change ENNReal.ofReal _ * _ = 1
  have hk1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  rw [ENNReal.ofReal_inv_of_pos hk1, ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hk0) (ENNReal.natCast_ne_top _)

/-- BFY, (5.1)–(5.2), pp. 31–32 [level (a)]: integrating against the empirical measure of the
others averages over them: `∫ φ dm⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} φ(xʲ)`. -/
theorem na_integral_empOthers [MeasurableSingletonClass E] (hN : 2 ≤ N) (x : Fin N → E)
    (i : Fin N) (φ : E → ℝ) :
    ∫ y, φ y ∂(na_empOthers x i) = ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, φ (x j) := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  rw [na_empOthers, integral_smul_nnreal_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, NNReal.smul_def, Real.coe_toNNReal _ hN1, smul_eq_mul]
  · exact fun j _ => integrable_dirac enorm_lt_top

/-- BFY, (5.1), p. 31 [level (a)]: **the aggregate interaction of p. 39 at the empirical
measure.** If `g(x, μ) = φ(x, ∫K dμ)`, then `g(xⁱ, m⁻ⁱ) = φ(xⁱ, (N − 1)⁻¹ Σ_{j ≠ i} K(xʲ))`. -/
theorem na_aggregate [MeasurableSingletonClass E] {X : Type*} (hN : 2 ≤ N) (φ : X → ℝ → ℝ)
    (K : E → ℝ) (x : Fin N → E) (i : Fin N) (z : X) :
    φ z (∫ y, K y ∂(na_empOthers x i)) =
      φ z (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, K (x j)) := by
  rw [na_integral_empOthers hN]

/-- BFY, (5.1), p. 31, with (6.59), p. 57 [level (a)]: **the linear–quadratic game has an
aggregate interaction.** The first moment of the empirical measure of the others (in `ℝⁿ`, as in
`BFYLinearQuadratic.eq_6_61`) is the mean of the others, so the drift `Axⁱ + Bvⁱ + Ā m̄⁻ⁱ` is
`g(xⁱ, ∫ y dm⁻ⁱ, vⁱ)` with `K(y) = y`. -/
theorem na_lq_aggregate {ι κ : Type*} [Fintype ι] [Fintype κ] (hN : 2 ≤ N)
    (A Abar : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (x : Fin N → ι → ℝ) (v : Fin N → κ → ℝ)
    (i : Fin N) :
    BFY.LinearQuadratic.lq_np_drift A Abar B x v i =
      BFY.LinearQuadratic.lq_g A Abar B (x i)
        (∫ y, y ∂(((N : ℝ) - 1)⁻¹.toNNReal • ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)))
        (v i) := by
  have h := BFY.LinearQuadratic.eq_6_61 hN A Abar 0 0 0 0 0 0 B 0 x v i
  rw [h.1, h.2.1]

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- BFY, (5.1), p. 31 [level (a)]: on a finite state space, the empirical frequencies of the
others, `m⁻ⁱ(s) = (N − 1)⁻¹ #{j ≠ i : xʲ = s}`. -/
noncomputable def na_emp (x : Fin N → S) (i : Fin N) (s : S) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, if x j = s then 1 else 0

omit [Fintype S] in
/-- BFY, (5.1), p. 31 [level (a)]: on a finite state space the empirical measure of the others
has mass function `na_emp`. -/
theorem na_empOthers_singleton [MeasurableSpace S] [MeasurableSingletonClass S] (hN : 2 ≤ N)
    (x : Fin N → S) (i : Fin N) (s : S) :
    (na_empOthers x i {s}).toReal = na_emp x i s := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  have hfin : ∀ j ∈ Finset.univ.erase i, Measure.dirac (x j) {s} ≠ ⊤ := fun j _ =>
    measure_ne_top _ _
  simp only [na_empOthers, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Real.coe_toNNReal _ hN1, na_emp]
  rw [ENNReal.toReal_sum hfin]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.dirac_apply' _ (measurableSet_singleton s)]
  by_cases h : x j = s
  · simp [h]
  · simp [h]

omit [Fintype S] in
/-- BFY, (5.1), p. 31 [level (a)]: the frequencies of the others are nonnegative. -/
theorem na_emp_nonneg (hN : 2 ≤ N) (x : Fin N → S) (i : Fin N) (s : S) : 0 ≤ na_emp x i s := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine mul_nonneg (inv_nonneg.2 (by linarith)) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs <;> norm_num

/-- BFY, (5.1), p. 31 [level (a)]: the frequencies of the others sum to one for `N ≥ 2`. -/
theorem na_emp_sum (hN : 2 ≤ N) (x : Fin N → S) (i : Fin N) : ∑ s, na_emp x i s = 1 := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp only [na_emp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, hc, nsmul_eq_mul,
    mul_one]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact inv_mul_cancel₀ (by linarith)

variable {A : Type*}

/-- BFY, §5.1–5.3, pp. 31–35 [level (a)]: a **Nash equilibrium among the strategies in `C`**:
no player `i` lowers his or her cost `J a i` by a unilateral deviation `b ∈ C`. -/
def na_IsNash (J : (Fin N → A) → Fin N → ℝ) (C : Set A) (a : Fin N → A) : Prop :=
  ∀ i, ∀ b ∈ C, J a i ≤ J (Function.update a i b) i

/-- BFY, §5.4, p. 42 [level (a)]: an **ε-Nash equilibrium among the strategies in `C`**: no
unilateral deviation in `C` lowers a player's cost by more than `ε`. -/
def na_IsEpsNash (J : (Fin N → A) → Fin N → ℝ) (C : Set A) (ε : ℝ) (a : Fin N → A) : Prop :=
  ∀ i, ∀ b ∈ C, J a i ≤ J (Function.update a i b) i + ε

/-- BFY, §5.4, p. 42 [level (a)]: a `0`-Nash equilibrium is a Nash equilibrium. -/
theorem na_isEpsNash_zero_iff (J : (Fin N → A) → Fin N → ℝ) (C : Set A) (a : Fin N → A) :
    na_IsEpsNash J C 0 a ↔ na_IsNash J C a := by
  simp only [na_IsEpsNash, na_IsNash, add_zero]

/-- BFY, §5.4, p. 42 [level (a)]: ε-Nash is monotone in ε. -/
theorem na_IsEpsNash.mono {J : (Fin N → A) → Fin N → ℝ} {C : Set A} {ε ε' : ℝ}
    {a : Fin N → A} (h : na_IsEpsNash J C ε a) (hε : ε ≤ ε') : na_IsEpsNash J C ε' a :=
  fun i b hb => (h i b hb).trans (by linarith)

end BFY.NashApproximation
