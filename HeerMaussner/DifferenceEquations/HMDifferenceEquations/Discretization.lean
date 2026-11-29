/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MarkovDynamics.Tauchen
import AKMMComputationalTools.Rouwenhorst
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Markov-chain approximations of the AR(1) process: Tauchen and Rouwenhorst

HM, §16.4.2, Algorithms 16.4.1 and 16.4.2, pp. 864–866, for `Y_{t+1} = ρY_t + ε_t`,
`ε ~ N(0, σ²)`, `|ρ| < 1`, `σ_Y = σ/√(1 − ρ²)` (16.16). Grid points are indexed `0, …, n − 1`.

**Tauchen (Algorithm 16.4.1).** `hmTauchen` instantiates Sargent–Stachurski's Tauchen chain
(`SargentStachurski.MarkovDynamics.Tauchen`) with the book's grid `y₁ = −λσ_Y`,
`step = −2y₁/(n − 1)` and `F(x) = Φ(x/σ)`, `Φ` the standard normal distribution function.
* The grid runs from `−λσ_Y` to `λσ_Y` and is symmetric (`algorithm_16_4_1_grid`).
* The transition probabilities are Step 2's formulas (`algorithm_16_4_1_first`,
  `algorithm_16_4_1_mid`), with `p_in = 1 − Σ_{j<n} p_ij` (`algorithm_16_4_1_last`).
* `P` is a Markov matrix (`algorithm_16_4_1_markov`) and, for `ρ ≥ 0`, monotone
  (`algorithm_16_4_1_monotone`).

**Rouwenhorst (Algorithm 16.4.2).** `hmRouwenhorst p q` is Step 2's recursion with general
`p, q`; for `p = q` it is AKMM's corrected recursion (`hmRouwenhorst_eq`). With `n + 1` states,
`p = (1 + ρ)/2` and the grid on `√n[−σ_Y, σ_Y]` (the text before the algorithm):
* rows are distributions, the invariant law is binomial with mean `0` and variance `σ_Y²`, the
  conditional mean is `ρyᵢ`, the first autocovariance is `ρσ_Y²` (`algorithm_16_4_2_matches`,
  for every `ρ ∈ (−1, 1)`, extending AKMM's `ρ ≥ 0`), and the conditional variance is `σ²` in
  every state (`algorithm_16_4_2_cond_var`): Kopecky and Suen's claim that the method matches
  the conditional and unconditional mean and variance.
* **Correction.** Step 1 prints `y₁ = −σ/√(1 − ρ²) = −σ_Y`, dropping the factor `√(n − 1)`. On
  that grid the stationary variance is `σ_Y²/(n − 1)` (`n − 1 = 2, 4, 8` give half, a quarter,
  an eighth of `σ_Y²`), not `σ_Y²` (`algorithm_16_4_2_printed_grid_var`,
  `algorithm_16_4_2_printed_grid_wrong`).
-/

namespace HM.DifferenceEquations

open Finset Polynomial ProbabilityTheory
open scoped NNReal

/-! ### Tauchen -/

/-- The standard normal distribution function `Φ`. -/
noncomputable def stdNormalCdf : ℝ → ℝ := cdf (gaussianReal 0 1)

/-- HM, (16.16), p. 864: the unconditional standard deviation `σ_Y = σ/√(1 − ρ²)`. -/
noncomputable def sigmaY (ρ σ : ℝ) : ℝ := σ / Real.sqrt (1 - ρ ^ 2)

theorem sigmaY_pos {ρ σ : ℝ} (hρ : |ρ| < 1) (hσ : 0 < σ) : 0 < sigmaY ρ σ := by
  have : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  exact div_pos hσ (Real.sqrt_pos.2 this)

/-- HM, Algorithm 16.4.1, Step 1: the step `−2y₁/(n − 1)` with `y₁ = −λσ_Y`. -/
noncomputable def tauchenStep (ρ σ lam : ℝ) (n : ℕ) : ℝ := 2 * (lam * sigmaY ρ σ) / ((n : ℝ) - 1)

/-- HM, Algorithm 16.4.1: the Tauchen chain with `n` grid points, as a Sargent–Stachurski
`Tauchen` structure (grid `y₁ + j·step`, `F(x) = Φ(x/σ)`). -/
noncomputable def hmTauchen (ρ σ lam : ℝ) (n : ℕ) (hn : 2 ≤ n) (hρ : |ρ| < 1) (hσ : 0 < σ)
    (hlam : 0 < lam) : SargentStachurski.MarkovDynamics.Tauchen where
  n := n
  two_le_n := hn
  ρ := ρ
  x₁ := -(lam * sigmaY ρ σ)
  s := tauchenStep ρ σ lam n
  s_pos := by
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (by have := sigmaY_pos hρ hσ; positivity) (by linarith)
  F := fun x => stdNormalCdf (x / σ)
  F_mono := fun _ _ h => monotone_cdf _ (div_le_div_of_nonneg_right h hσ.le)
  F_nonneg := fun _ => cdf_nonneg _ _
  F_le_one := fun _ => cdf_le_one _ _

variable {ρ σ lam : ℝ} {n : ℕ} {hn : 2 ≤ n} {hρ : |ρ| < 1} {hσ : 0 < σ} {hlam : 0 < lam}

/-- HM, Algorithm 16.4.1, Step 1, and p. 864: the grid runs from `y₁ = −λσ_Y` to the upper end
point `λσ_Y` (the book writes `y_m`) and is symmetric about zero. -/
theorem algorithm_16_4_1_grid :
    (hmTauchen ρ σ lam n hn hρ hσ hlam).x 0 = -(lam * sigmaY ρ σ) ∧
      (hmTauchen ρ σ lam n hn hρ hσ hlam).x (n - 1) = lam * sigmaY ρ σ ∧
      ∀ j ≤ n - 1, (hmTauchen ρ σ lam n hn hρ hσ hlam).x j +
        (hmTauchen ρ σ lam n hn hρ hσ hlam).x (n - 1 - j) = 0 := by
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  simp only [SargentStachurski.MarkovDynamics.Tauchen.x, hmTauchen, tauchenStep]
  refine ⟨by simp, ?_, fun j hj => ?_⟩
  · rw [h1]
    field_simp
    ring
  · rw [Nat.cast_sub hj, h1]
    field_simp
    ring

/-- HM, Algorithm 16.4.1, Step 2: `p_{i1} = Φ((y₁ − ρyᵢ)/σ + step/(2σ))`. -/
theorem algorithm_16_4_1_first (i : ℕ) :
    (hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i 0 =
      stdNormalCdf (((hmTauchen ρ σ lam n hn hρ hσ hlam).x 0 -
        ρ * (hmTauchen ρ σ lam n hn hρ hσ hlam).x i) / σ +
          tauchenStep ρ σ lam n / (2 * σ)) := by
  rw [SargentStachurski.MarkovDynamics.Tauchen.Pnat_zero]
  simp only [hmTauchen]
  congr 1
  field_simp

/-- HM, Algorithm 16.4.1, Step 2: for `j = 2, …, n − 1`,
`p_ij = Φ((y_j − ρyᵢ)/σ + step/(2σ)) − Φ((y_j − ρyᵢ)/σ − step/(2σ))`. -/
theorem algorithm_16_4_1_mid (i j : ℕ) (hj0 : j ≠ 0) (hjn : j ≠ n - 1) :
    (hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i j =
      stdNormalCdf (((hmTauchen ρ σ lam n hn hρ hσ hlam).x j -
        ρ * (hmTauchen ρ σ lam n hn hρ hσ hlam).x i) / σ + tauchenStep ρ σ lam n / (2 * σ)) -
      stdNormalCdf (((hmTauchen ρ σ lam n hn hρ hσ hlam).x j -
        ρ * (hmTauchen ρ σ lam n hn hρ hσ hlam).x i) / σ - tauchenStep ρ σ lam n / (2 * σ)) := by
  rw [SargentStachurski.MarkovDynamics.Tauchen.Pnat_mid _ i j hj0 hjn]
  simp only [hmTauchen]
  congr 2 <;> field_simp

/-- HM, Algorithm 16.4.1, Step 2: `p_in = 1 − Σ_{j=1}^{n−1} p_ij`. -/
theorem algorithm_16_4_1_last (i : ℕ) :
    (hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i (n - 1) =
      1 - ∑ j ∈ range (n - 1), (hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i j := by
  have h := (hmTauchen ρ σ lam n hn hρ hσ hlam).sum_Pnat i
  have hn' : (hmTauchen ρ σ lam n hn hρ hσ hlam).n = n - 1 + 1 := by
    simp only [hmTauchen]; omega
  rw [hn', sum_range_succ] at h
  have : (hmTauchen ρ σ lam n hn hρ hσ hlam).n - 1 = n - 1 := by simp [hmTauchen]
  linarith

/-- HM, Algorithm 16.4.1: the Tauchen matrix is a Markov matrix. -/
theorem algorithm_16_4_1_markov :
    SargentStachurski.MarkovDynamics.IsMarkov (hmTauchen ρ σ lam n hn hρ hσ hlam).P :=
  (hmTauchen ρ σ lam n hn hρ hσ hlam).isMarkov_P

/-- For `ρ ≥ 0` the Tauchen matrix is monotone (a higher state gives a stochastically higher
next state). -/
theorem algorithm_16_4_1_monotone (hρ0 : 0 ≤ ρ) :
    SargentStachurski.MarkovDynamics.MonotoneIncreasing
      (hmTauchen ρ σ lam n hn hρ hσ hlam).P :=
  (hmTauchen ρ σ lam n hn hρ hσ hlam).monotoneIncreasing_P hρ0

/-! ### Rouwenhorst -/

/-- HM, Algorithm 16.4.2, Step 2: the recursion
`P_s = p[P_{s−1} 0; 0′ 0] + (1 − p)[0 P_{s−1}; 0 0′]`
`+ q[0 0′; 0 P_{s−1}] + (1 − q)[0′ 0; P_{s−1} 0]`
with all but the first and last rows halved, started from the `1 × 1` matrix `[1]` (one step
gives `P₂ = [p 1 − p; 1 − q q]`). `hmRouwenhorst p q n` has `n + 1` states. -/
noncomputable def hmRouwenhorst (p q : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun i j => if i = 0 ∧ j = 0 then 1 else 0
  | n + 1 => fun i j =>
      if n + 1 < i then 0 else
      (p * hmRouwenhorst p q n i j
        + (1 - p) * (if j = 0 then 0 else hmRouwenhorst p q n i (j - 1))
        + (1 - q) * (if i = 0 then 0 else hmRouwenhorst p q n (i - 1) j)
        + q * (if i = 0 ∨ j = 0 then 0 else hmRouwenhorst p q n (i - 1) (j - 1)))
      / (if i = 0 ∨ i = n + 1 then 1 else 2)

/-- HM, Algorithm 16.4.2, Step 2: `P₂ = [p 1 − p; 1 − q q]`. -/
theorem algorithm_16_4_2_P2 (p q : ℝ) :
    hmRouwenhorst p q 1 0 0 = p ∧ hmRouwenhorst p q 1 0 1 = 1 - p ∧
      hmRouwenhorst p q 1 1 0 = 1 - q ∧ hmRouwenhorst p q 1 1 1 = q := by
  simp [hmRouwenhorst]

/-- With `p = q` (the book's choice) the recursion is AKMM's (corrected) Rouwenhorst recursion. -/
theorem hmRouwenhorst_eq (p : ℝ) (n : ℕ) :
    hmRouwenhorst p p n = AKMM.ComputationalTools.rouwenhorst p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i j
    simp only [hmRouwenhorst, AKMM.ComputationalTools.rouwenhorst, ih]

/-- HM, p. 865 and Algorithm 16.4.2, Step 1 (corrected): `n + 1` evenly spaced points on
`√n[−σ_Y, σ_Y]`, `y_j = y₁ + j·step`, `y₁ = −√n σ_Y`, `step = −2y₁/n`. -/
noncomputable def rwGridHM (ρ σ : ℝ) (n j : ℕ) : ℝ :=
  -(Real.sqrt n * sigmaY ρ σ) + j * (2 * (Real.sqrt n * sigmaY ρ σ) / n)

/-- The book's grid is AKMM's grid `ψ(j − n/2)` with `ψ = 2√n σ_Y/n`. -/
theorem rwGridHM_eq (ρ σ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    rwGridHM ρ σ n j = AKMM.ComputationalTools.rwGrid (2 * Real.sqrt n * sigmaY ρ σ / n) n j := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold rwGridHM AKMM.ComputationalTools.rwGrid
  field_simp
  ring

/-- HM, p. 865 (Kopecky–Suen): **the Rouwenhorst chain matches the AR(1)**, for every
`ρ ∈ (−1, 1)`: with `p = (1 + ρ)/2` and `n + 1 ≥ 2` states on `√n[−σ_Y, σ_Y]`, the rows are
distributions, the binomial law is invariant with mean `0` and variance `σ_Y²`, the conditional
mean is `ρyᵢ`, and the first-order autocovariance is `ρσ_Y²`. -/
theorem algorithm_16_4_2_matches (hρ : |ρ| < 1) (σ : ℝ) {n : ℕ} (hn : 0 < n) :
    let p := (1 + ρ) / 2
    (∀ i j, 0 ≤ hmRouwenhorst p p n i j) ∧
    (∀ i ≤ n, ∑ j ∈ range (n + 1), hmRouwenhorst p p n i j = 1) ∧
    rwGridHM ρ σ n 0 = -(Real.sqrt n * sigmaY ρ σ) ∧
    rwGridHM ρ σ n n = Real.sqrt n * sigmaY ρ σ ∧
    (∀ j, ∑ i ∈ range (n + 1), (n.choose i : ℝ) / 2 ^ n * hmRouwenhorst p p n i j =
      (n.choose j : ℝ) / 2 ^ n) ∧
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) / 2 ^ n * rwGridHM ρ σ n j = 0 ∧
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) / 2 ^ n * rwGridHM ρ σ n j ^ 2 = sigmaY ρ σ ^ 2 ∧
    (∀ i ≤ n, ∑ j ∈ range (n + 1), hmRouwenhorst p p n i j * rwGridHM ρ σ n j =
      ρ * rwGridHM ρ σ n i) ∧
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) / 2 ^ n * rwGridHM ρ σ n i *
        ∑ j ∈ range (n + 1), hmRouwenhorst p p n i j * rwGridHM ρ σ n j =
      ρ * sigmaY ρ σ ^ 2 := by
  intro p
  obtain ⟨hl, hu⟩ := abs_lt.1 hρ
  have hp0 : 0 ≤ p := by simp only [p]; linarith
  have hp1 : p ≤ 1 := by simp only [p]; linarith
  have hρp : 2 * p - 1 = ρ := by simp only [p]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set ψ := 2 * Real.sqrt n * sigmaY ρ σ / n
  have hvar : ψ ^ 2 * n / 4 = sigmaY ρ σ ^ 2 := by
    simp only [ψ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le]
    field_simp
    ring
  have hg : ∀ j, rwGridHM ρ σ n j = AKMM.ComputationalTools.rwGrid ψ n j :=
    rwGridHM_eq ρ σ hn
  simp only [hg, hmRouwenhorst_eq]
  obtain ⟨he0, he1⟩ := AKMM.ComputationalTools.rwGrid_ends hn (Real.sqrt n) (sigmaY ρ σ)
  refine ⟨AKMM.ComputationalTools.rouwenhorst_nonneg hp0 hp1 n,
    fun i hi => AKMM.ComputationalTools.rouwenhorst_row_sum p hi, ?_, ?_,
    AKMM.ComputationalTools.rouwenhorst_invariant p n,
    AKMM.ComputationalTools.rouwenhorst_stationary_mean ψ n, ?_, fun i hi => ?_, ?_⟩
  · exact he0
  · exact he1
  · rw [AKMM.ComputationalTools.rouwenhorst_stationary_var, hvar]
  · rw [AKMM.ComputationalTools.rouwenhorst_cond_mean p ψ hi, hρp]
  · rw [AKMM.ComputationalTools.rouwenhorst_stationary_autocov, hvar, hρp]

/-! ### The conditional variance of the Rouwenhorst chain -/

/-- Moments at `1` of a power of a linear polynomial `A` with `A(1) = 1`: `(Aᵃ)(1) = 1`,
`(Aᵃ)′(1) = ac` and `(Aᵃ)″(1) = a(a − 1)c²`, `c = A′(1)`. -/
theorem rw_pow_moments (A : ℝ[X]) (hA1 : A.eval 1 = 1) (hA2 : derivative (derivative A) = 0)
    (a : ℕ) : (A ^ a).eval 1 = 1 ∧
      (derivative (A ^ a)).eval 1 = a * (derivative A).eval 1 ∧
      (derivative (derivative (A ^ a))).eval 1 = a * (a - 1) * (derivative A).eval 1 ^ 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [pow_succ]
    simp only [derivative_mul, derivative_add, eval_add, eval_mul, h0, h1, h2, hA1, hA2,
      eval_zero]
    push_cast
    refine ⟨by ring, by ring, by ring⟩

/-- `Σⱼ Q_j j² = Q′(1) + Q″(1)` for a polynomial of degree at most `n`. -/
theorem rw_sum_coeff_mul_sq {Q : ℝ[X]} {n : ℕ} (hQ : Q.natDegree ≤ n) :
    ∑ j ∈ range (n + 1), Q.coeff j * (j : ℝ) ^ 2 =
      (derivative Q).eval 1 + (derivative (derivative Q)).eval 1 := by
  set R := X * derivative Q
  have hR : R.natDegree ≤ n + 1 := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_derivative_le Q
    have hX : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  have hcoeff : ∀ j, R.coeff j = Q.coeff j * j := fun j => by
    cases j with
    | zero => simp [R]
    | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have h := AKMM.ComputationalTools.rw_sum_coeff_mul_index hR
  rw [sum_range_succ, hcoeff, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul,
    add_zero] at h
  simp only [hcoeff] at h
  have hD : (derivative R).eval 1 =
      (derivative Q).eval 1 + (derivative (derivative Q)).eval 1 := by
    simp [R, derivative_mul]
  rw [← hD, ← h]
  refine sum_congr rfl fun j _ => by ring

/-- HM, p. 865 (Kopecky–Suen): **the conditional variance of the Rouwenhorst chain is `σ²` in
every state**: `Σⱼ πᵢⱼ(yⱼ − ρyᵢ)² = (1 − ρ²)σ_Y² = σ²`. -/
theorem algorithm_16_4_2_cond_var (hρ : |ρ| < 1) (σ : ℝ) {n : ℕ} (hn : 0 < n) {i : ℕ}
    (hi : i ≤ n) :
    ∑ j ∈ range (n + 1), hmRouwenhorst ((1 + ρ) / 2) ((1 + ρ) / 2) n i j *
      (rwGridHM ρ σ n j - ρ * rwGridHM ρ σ n i) ^ 2 = σ ^ 2 := by
  set p := (1 + ρ) / 2
  have hρp : 2 * p - 1 = ρ := by simp only [p]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  set ψ := 2 * Real.sqrt n * sigmaY ρ σ / n
  have hvar : ψ ^ 2 * n / 4 = sigmaY ρ σ ^ 2 := by
    simp only [ψ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le]
    field_simp
    ring
  have hsY : sigmaY ρ σ ^ 2 * (1 - ρ ^ 2) = σ ^ 2 := by
    simp only [sigmaY]
    rw [div_pow, Real.sq_sqrt h1ρ.le]
    field_simp
  simp only [rwGridHM_eq ρ σ hn, hmRouwenhorst_eq, AKMM.ComputationalTools.rwGrid]
  -- the row moments of the index
  set a : ℝ := ((n - i : ℕ) : ℝ)
  have hab : a + i = n := by simp only [a]; push_cast [hi]; ring
  have hQ := AKMM.ComputationalTools.rwRow_natDegree_le p hi
  have hrow : ∀ j ∈ range (n + 1), AKMM.ComputationalTools.rouwenhorst p n i j =
      (AKMM.ComputationalTools.rwRow p n i).coeff j :=
    fun j _ => AKMM.ComputationalTools.rouwenhorst_eq_coeff p n hi j
  have hS0 := AKMM.ComputationalTools.rouwenhorst_row_sum p hi
  have hS1 := AKMM.ComputationalTools.rouwenhorst_cond_mean_index p hi
  have hS2 : ∑ j ∈ range (n + 1), AKMM.ComputationalTools.rouwenhorst p n i j * (j : ℝ) ^ 2 =
      a * (1 - p) + i * p + (a * (a - 1) * (1 - p) ^ 2 + 2 * (a * (1 - p)) * (i * p) +
        i * (i - 1) * p ^ 2) := by
    rw [sum_congr rfl fun j hj => by rw [hrow j hj], rw_sum_coeff_mul_sq hQ]
    have hL1 : (AKMM.ComputationalTools.rwLow p).eval 1 = 1 := by
      simp [AKMM.ComputationalTools.rwLow]
    have hH1 : (AKMM.ComputationalTools.rwHigh p).eval 1 = 1 := by
      simp [AKMM.ComputationalTools.rwHigh]
    have hL2 : derivative (derivative (AKMM.ComputationalTools.rwLow p)) = 0 := by
      simp [AKMM.ComputationalTools.rwLow]
    have hH2 : derivative (derivative (AKMM.ComputationalTools.rwHigh p)) = 0 := by
      simp [AKMM.ComputationalTools.rwHigh]
    have hLd : (derivative (AKMM.ComputationalTools.rwLow p)).eval 1 = 1 - p := by
      simp [AKMM.ComputationalTools.rwLow]
    have hHd : (derivative (AKMM.ComputationalTools.rwHigh p)).eval 1 = p := by
      simp [AKMM.ComputationalTools.rwHigh]
    obtain ⟨l0, l1, l2⟩ := rw_pow_moments _ hL1 hL2 (n - i)
    obtain ⟨h0, h1, h2⟩ := rw_pow_moments _ hH1 hH2 i
    rw [hLd] at l1 l2
    rw [hHd] at h1 h2
    simp only [AKMM.ComputationalTools.rwRow, derivative_mul, derivative_add, eval_add, eval_mul,
      l0, l1, l2, h0, h1, h2, a]
    ring
  have hS1' : ∑ j ∈ range (n + 1), AKMM.ComputationalTools.rouwenhorst p n i j * (j : ℝ) =
      a * (1 - p) + i * p := hS1
  -- expand the square
  have hexp : ∀ j ∈ range (n + 1), AKMM.ComputationalTools.rouwenhorst p n i j *
      (ψ * ((j : ℝ) - n / 2) - ρ * (ψ * ((i : ℝ) - n / 2))) ^ 2 =
      ψ ^ 2 * (AKMM.ComputationalTools.rouwenhorst p n i j * (j : ℝ) ^ 2) -
        2 * ψ ^ 2 * (n / 2 + ρ * ((i : ℝ) - n / 2)) *
          (AKMM.ComputationalTools.rouwenhorst p n i j * j) +
        ψ ^ 2 * (n / 2 + ρ * ((i : ℝ) - n / 2)) ^ 2 *
          AKMM.ComputationalTools.rouwenhorst p n i j := fun j _ => by ring
  rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    hS2, hS1', hS0]
  have hi' : (i : ℝ) = n - a := by linarith
  rw [← hsY, ← hvar, hi', ← hρp]
  ring

/-- HM, Algorithm 16.4.2, Step 1 **as printed**: `y₁ = −σ_Y`, `step = −2y₁/n` (`n + 1` states).
-/
noncomputable def rwGridPrinted (ρ σ : ℝ) (n j : ℕ) : ℝ :=
  -sigmaY ρ σ + j * (2 * sigmaY ρ σ / n)

/-- HM, Algorithm 16.4.2, Step 1 as printed: the stationary variance on the printed grid is
`σ_Y²/n` (`n + 1` states). -/
theorem algorithm_16_4_2_printed_grid_var (ρ σ : ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) / 2 ^ n * rwGridPrinted ρ σ n j ^ 2 =
      sigmaY ρ σ ^ 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hg : ∀ j, rwGridPrinted ρ σ n j =
      AKMM.ComputationalTools.rwGrid (2 * sigmaY ρ σ / n) n j := fun j => by
    unfold rwGridPrinted AKMM.ComputationalTools.rwGrid
    field_simp
    ring
  simp only [hg]
  rw [AKMM.ComputationalTools.rouwenhorst_stationary_var]
  field_simp
  ring

/-- HM, Algorithm 16.4.2, **correction**: with three or more states (`n ≥ 2`) the printed grid
gives the chain a stationary variance different from `σ_Y²`, for every `σ > 0`. -/
theorem algorithm_16_4_2_printed_grid_wrong (hρ : |ρ| < 1) (hσ : 0 < σ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) / 2 ^ n * rwGridPrinted ρ σ n j ^ 2 <
      sigmaY ρ σ ^ 2 := by
  rw [algorithm_16_4_2_printed_grid_var ρ σ (by omega)]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := pow_pos (sigmaY_pos hρ hσ) 2
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end HM.DifferenceEquations
