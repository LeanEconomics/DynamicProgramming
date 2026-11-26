/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MarkovProcesses.ChainStationary
import MarkovDynamics.GeometricSums

/-!
# Finite Markov chains

Ljungqvist and Sargent (LS), §2.2–§2.2.6 and §2.2.9, pp. 29–35 and 40.

A time-invariant Markov chain on a finite state space `S` (the book's unit vectors `eᵢ`) is a
transition matrix `P` and an initial distribution `ψ₀` (the book's `π₀`; the letter `π` is not
used as an identifier here).

* **Assumption M** (`chain_AssumptionM`): `P` is a stochastic matrix and `ψ₀` a distribution, in
  the sense of Sargent–Stachurski's `IsMarkov`/`IsDistribution` (nonnegativity is part of the
  book's "for these interpretations to be valid"); `chain_isMarkov_iff_rowStochastic` matches it
  with Mathlib's `rowStochastic`.
* Two-step and `k`-step probabilities (p. 30): `chain_two_step`, `chain_pow_succ`.
* Unconditional distributions `ψₜ = ψ₀Pᵗ` (`chain_dist`), the law of motion (2.2.2)
  (`eq_2_2_2`), each `ψₜ` a distribution (`chain_dist_isDistribution`).
* Stationary distributions (2.2.3)–(2.2.4): `chain_IsStationary`, `eq_2_2_4`; their existence
  for every finite chain and the unit eigenvalue (`chain_exists_stationary`,
  `chain_unit_eigenvalue`).
* Examples 1–2 of §2.2.1 (`chain_example1_stationary`, `chain_example2_stationary`): in Example 1
  the stationary distributions are exactly those with `ψ₂ = 0`; Example 2 has the unique
  stationary distribution `(0, 9/14, 5/14)`, printed as `(0, .6429, .3571)`
  (`chain_example2_printed`).
* Definition 2.2.1 (`chain_IsAsympStationary`) and Theorems 2.2.1–2.2.2 (`theorem_2_2_1`,
  `theorem_2_2_2`), from Miao's Theorem 3.1.3 (`Miao.MarkovProcesses.theorem_3_1_3`).
* Forecasting (§2.2.3–§2.2.5): (2.2.5)–(2.2.10) (`eq_2_2_5` … `eq_2_2_10`), the law of iterated
  expectations (`chain_iterated_expectations`, `chain_uncond_mean`) and the resolvent
  (`chain_resolvent`, from Sargent–Stachurski's Lemma 3.2.1).
* §2.2.6: `n` linearly independent one-step forecasts determine `P = Jh⁻¹` (`chain_P_of_forecasts`,
  `chain_forecasts_determine`).
* §2.2.9: the likelihood (2.2.15) (`chain_lik`, `eq_2_2_15`), its multinomial form
  (`chain_lik_multinomial`), and the total probability of the paths ending in `j`, which is
  `ψ₀Pᵀ` (`chain_lik_marginal`), so that the likelihoods of all paths sum to one
  (`chain_lik_sum`).

**Departures.** Theorems 2.2.1–2.2.2 need a nonempty state space: with no states there is no
distribution at all (`chain_no_distribution_of_isEmpty`), while the hypothesis `Pⁿ ≫ 0` holds
vacuously.
-/

namespace LS.TimeSeries

open Matrix Filter Topology
open SargentStachurski.MarkovDynamics

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Assumption M and `k`-step probabilities -/

/-- **Assumption M** (LS, p. 30): `P` is a stochastic matrix (nonnegative, rows summing to one,
(2.2.1)) and the initial distribution `ψ₀` is a probability vector. -/
def chain_AssumptionM (P : Matrix S S ℝ) (ψ0 : S → ℝ) : Prop :=
  IsMarkov P ∧ IsDistribution ψ0

/-- LS, p. 30: a stochastic matrix in the sense of (2.2.1) is a row-stochastic matrix. -/
theorem chain_isMarkov_iff_rowStochastic (P : Matrix S S ℝ) :
    IsMarkov P ↔ P ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun h => ⟨h.nonneg, h.rowsum⟩, fun h => ⟨h.1, h.2⟩⟩

/-- LS, p. 30: `Prob(x_{t+2} = e_j | x_t = e_i) = Σ_h P_ih P_hj = P⁽²⁾_ij`. -/
theorem chain_two_step (P : Matrix S S ℝ) (i j : S) :
    ∑ h, P i h * P h j = (P ^ 2) i j := by
  rw [sq, mul_apply]

/-- LS, p. 30: iterating, `P⁽ᵏ⁺¹⁾_ij = Σ_h P⁽ᵏ⁾_ih P_hj`, so `Prob(x_{t+k} = e_j | x_t = e_i)` is
the `(i, j)` entry of `Pᵏ`. -/
theorem chain_pow_succ (P : Matrix S S ℝ) (k : ℕ) (i j : S) :
    (P ^ (k + 1)) i j = ∑ h, (P ^ k) i h * P h j := by
  rw [pow_succ, mul_apply]

/-! ### Unconditional distributions and stationarity -/

/-- LS, p. 31: the unconditional distribution `ψₜ' = ψ₀'Pᵗ` of `x_t`. -/
def chain_dist (P : Matrix S S ℝ) (ψ0 : S → ℝ) (t : ℕ) : S → ℝ := ψ0 ᵥ* P ^ t

/-- LS, (2.2.2), p. 31: `ψ_{t+1}' = ψₜ'P`. -/
theorem eq_2_2_2 (P : Matrix S S ℝ) (ψ0 : S → ℝ) (t : ℕ) :
    chain_dist P ψ0 (t + 1) = chain_dist P ψ0 t ᵥ* P := by
  simp only [chain_dist, pow_succ, vecMul_vecMul]

/-- LS, p. 31: under Assumption M every `ψₜ = ψ₀Pᵗ` is a probability vector. -/
theorem chain_dist_isDistribution {P : Matrix S S ℝ} {ψ0 : S → ℝ}
    (h : chain_AssumptionM P ψ0) (t : ℕ) : IsDistribution (chain_dist P ψ0 t) := by
  have hPt := h.1.pow t
  refine ⟨fun j => ?_, ?_⟩
  · simp only [chain_dist, vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h.2.nonneg i) (hPt.nonneg i j)
  · simp only [chain_dist, vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hPt.rowsum, mul_one]
    exact h.2.sum_eq_one

/-- LS, (2.2.3), p. 31: `ψ` is a **stationary** (invariant) distribution: a distribution with
`ψ' = ψ'P`. -/
def chain_IsStationary (P : Matrix S S ℝ) (ψ : S → ℝ) : Prop :=
  IsDistribution ψ ∧ ψ ᵥ* P = ψ

/-- LS, (2.2.3)–(2.2.4), p. 31: `ψ' = ψ'P` iff `(I − P')ψ = 0`, i.e. `ψ` is an eigenvector of
`P'` with unit eigenvalue. -/
theorem eq_2_2_4 (P : Matrix S S ℝ) (ψ : S → ℝ) :
    ψ ᵥ* P = ψ ↔ (1 - Pᵀ) *ᵥ ψ = 0 := by
  rw [sub_mulVec, one_mulVec, mulVec_transpose, sub_eq_zero, eq_comm]

omit [DecidableEq S] in
/-- The stationary distributions of LS are those of Miao (Definition 3.1.5). -/
theorem chain_isStationary_iff_mc (P : Matrix S S ℝ) (ψ : S → ℝ) :
    chain_IsStationary P ψ ↔ Miao.MarkovProcesses.mc_IsStationary P ψ :=
  ⟨fun h => ⟨h.1.nonneg, h.1.sum_eq_one, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

omit [DecidableEq S] in
/-- LS, p. 31: every (finite, nonempty) stochastic matrix has at least one stationary
distribution (Miao's existence theorem, p. 97). -/
theorem chain_exists_stationary [Nonempty S] {P : Matrix S S ℝ} (hP : IsMarkov P) :
    ∃ ψ, chain_IsStationary P ψ := by
  classical
  obtain ⟨ψ, hψ, -⟩ := Miao.MarkovProcesses.mc_exists_stationary
    ((chain_isMarkov_iff_rowStochastic P).1 hP) (Classical.arbitrary S)
  exact ⟨ψ, (chain_isStationary_iff_mc P ψ).2 hψ⟩

omit [DecidableEq S] in
/-- LS, p. 31: a stochastic matrix has the unit eigenvalue, with right eigenvector `1`, and every
stationary distribution is a unit eigenvector of `P'`. -/
theorem chain_unit_eigenvalue {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ : S → ℝ}
    (hψ : chain_IsStationary P ψ) : P *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧ Pᵀ *ᵥ ψ = ψ := by
  refine ⟨?_, by rw [mulVec_transpose]; exact hψ.2⟩
  funext i
  simp only [mulVec, dotProduct, mul_one]
  exact hP.rowsum i

/-! ### Examples 1–2 of §2.2.1 -/

/-- The transition matrix of Example 1 (LS, p. 32). -/
noncomputable def chain_P1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1 / 5, 1 / 2, 3 / 10; 0, 0, 1]

/-- **Example 1** (LS, p. 32): states 1 and 3 are absorbing, and a distribution is stationary
iff it puts zero probability on state 2. -/
theorem chain_example1_stationary (ψ : Fin 3 → ℝ) :
    chain_IsStationary chain_P1 ψ ↔ IsDistribution ψ ∧ ψ 1 = 0 := by
  constructor
  · rintro ⟨hd, he⟩
    refine ⟨hd, ?_⟩
    have := congrFun he 1
    simp [chain_P1, vecMul, dotProduct, Fin.sum_univ_three] at this
    linarith
  · rintro ⟨hd, h1⟩
    refine ⟨hd, ?_⟩
    funext j
    fin_cases j <;> simp [chain_P1, vecMul, dotProduct, Fin.sum_univ_three, h1]

/-- **Example 1** (LS, p. 32): `[1 0 0]` and `[0 0 1]` are two distinct stationary distributions
(the unit eigenvalue of `P'` is repeated). -/
theorem chain_example1_two :
    chain_IsStationary chain_P1 ![1, 0, 0] ∧ chain_IsStationary chain_P1 ![0, 0, 1] ∧
      (![1, 0, 0] : Fin 3 → ℝ) ≠ ![0, 0, 1] := by
  refine ⟨(chain_example1_stationary _).2 ⟨⟨fun i => ?_, ?_⟩, rfl⟩,
    (chain_example1_stationary _).2 ⟨⟨fun i => ?_, ?_⟩, rfl⟩, fun h => ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
  · have := congrFun h 0
    simp at this

/-- The transition matrix of Example 2 (LS, p. 32). -/
noncomputable def chain_P2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![7 / 10, 3 / 10, 0; 0, 1 / 2, 1 / 2; 0, 9 / 10, 1 / 10]

/-- **Example 2** (LS, p. 32): the unique stationary distribution is `[0 9/14 5/14]`. -/
theorem chain_example2_stationary (ψ : Fin 3 → ℝ) :
    chain_IsStationary chain_P2 ψ ↔ ψ = ![0, 9 / 14, 5 / 14] := by
  constructor
  · rintro ⟨hd, he⟩
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have hs := hd.sum_eq_one
    simp [chain_P2, vecMul, dotProduct, Fin.sum_univ_three] at h0 h1
    simp only [Fin.sum_univ_three] at hs
    funext j
    fin_cases j <;> simp <;> linarith
  · rintro rfl
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · funext j
      fin_cases j <;> simp [chain_P2, vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- **Example 2** (LS, p. 32): states 2 and 3 form an absorbing subset (no transition leaves
them), and the printed `[0 .6429 .3571]` is `[0 9/14 5/14]` rounded to four decimals. -/
theorem chain_example2_printed :
    (∀ i : Fin 3, i ≠ 0 → chain_P2 i 0 = 0) ∧ |(9 / 14 : ℝ) - 0.6429| < 0.0001 ∧
      |(5 / 14 : ℝ) - 0.3571| < 0.0001 := by
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · fin_cases i
    · exact absurd rfl hi
    · simp [chain_P2]
    · simp [chain_P2]
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-! ### Asymptotic stationarity: Definition 2.2.1, Theorems 2.2.1–2.2.2 -/

/-- **Definition 2.2.1** (LS, pp. 32–33): `ψ∞` is the unique stationary distribution and
`ψ₀'Pᵗ = (P')ᵗψ₀ → ψ∞` for every initial distribution `ψ₀`: the chain is asymptotically
stationary with a unique invariant distribution. -/
def chain_IsAsympStationary (P : Matrix S S ℝ) (ψinf : S → ℝ) : Prop :=
  chain_IsStationary P ψinf ∧ (∀ ψ, chain_IsStationary P ψ → ψ = ψinf) ∧
    ∀ ψ0, IsDistribution ψ0 → Tendsto (fun t => ψ0 ᵥ* P ^ t) atTop (𝓝 ψinf)

/-- **Theorem 2.2.2** (LS, p. 33): if `Pⁿ ≫ 0` for some `n ≥ 1`, then `P` has a unique stationary
distribution and the chain is asymptotically stationary. -/
theorem theorem_2_2_2 [Nonempty S] {P : Matrix S S ℝ} (hP : IsMarkov P)
    (hn : ∃ n, 1 ≤ n ∧ ∀ i j, 0 < (P ^ n) i j) : ∃ ψ, chain_IsAsympStationary P ψ := by
  obtain ⟨n, hn1, hpos⟩ := hn
  obtain ⟨μ, hμ, -, hlim, huniq⟩ := Miao.MarkovProcesses.theorem_3_1_3
    ((chain_isMarkov_iff_rowStochastic P).1 hP) ⟨n, hn1, hpos⟩
  refine ⟨μ, (chain_isStationary_iff_mc P μ).2 hμ,
    fun ψ hψ => huniq ψ ((chain_isStationary_iff_mc P ψ).1 hψ), fun ψ0 hψ0 => ?_⟩
  rw [tendsto_pi_nhds]
  intro j
  have hsum : Tendsto (fun t => ∑ i, ψ0 i * (P ^ t) i j) atTop (𝓝 (∑ i, ψ0 i * μ j)) :=
    tendsto_finsetSum _ fun i _ => (hlim i j).const_mul _
  rw [← Finset.sum_mul, hψ0.sum_eq_one, one_mul] at hsum
  simpa only [vecMul, dotProduct] using hsum

/-- **Theorem 2.2.1** (LS, p. 33): if `P_ij > 0` for all `i, j`, then `P` has a unique stationary
distribution and the chain is asymptotically stationary. -/
theorem theorem_2_2_1 [Nonempty S] {P : Matrix S S ℝ} (hP : IsMarkov P)
    (hpos : ∀ i j, 0 < P i j) : ∃ ψ, chain_IsAsympStationary P ψ :=
  theorem_2_2_2 hP ⟨1, le_rfl, fun i j => by simpa using hpos i j⟩

omit [DecidableEq S] in
/-- Correction to Theorems 2.2.1–2.2.2 (LS, p. 33): on an empty state space there is no
distribution, although `Pⁿ ≫ 0` holds vacuously; the theorems need `S` nonempty. -/
theorem chain_no_distribution_of_isEmpty [IsEmpty S] (ψ : S → ℝ) : ¬ IsDistribution ψ := by
  intro h
  have := h.sum_eq_one
  simp at this

/-! ### Forecasting: (2.2.5)–(2.2.10) -/

/-- LS, (2.2.5), p. 33: `E[x_{t+1} | x_t = eᵢ] = Σⱼ P_ij eⱼ = P'eᵢ`, the transpose of row `i`. -/
theorem eq_2_2_5 (P : Matrix S S ℝ) (i : S) :
    ∑ j, P i j • (Pi.single j 1 : S → ℝ) = Pᵀ *ᵥ Pi.single i 1 ∧
      Pᵀ *ᵥ (Pi.single i 1 : S → ℝ) = fun j => P i j := by
  have h2 : Pᵀ *ᵥ (Pi.single i 1 : S → ℝ) = fun j => P i j := by
    funext j
    simp [mulVec_single]
  refine ⟨?_, h2⟩
  rw [h2]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- LS, (2.2.6), p. 33: the disturbance `v_{t+1} = x_{t+1} − P'x_t` has conditional mean zero:
`Σⱼ P_ij (eⱼ − P'eᵢ) = 0` when the rows of `P` sum to one. -/
theorem eq_2_2_6 {P : Matrix S S ℝ} (hP : IsMarkov P) (i : S) :
    ∑ j, P i j • ((Pi.single j 1 : S → ℝ) - Pᵀ *ᵥ Pi.single i 1) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, (eq_2_2_5 P i).1, ← Finset.sum_smul,
    hP.rowsum i, one_smul, sub_self]

/-- LS, (2.2.7), p. 33: with `y_t = ȳ'x_t`, `y_t = ȳᵢ` when `x_t = eᵢ`, and
`ȳ'P'x = x'Pȳ`; so `E[y_{t+1} | x_t] = x_t'Pȳ`. -/
theorem eq_2_2_7 (P : Matrix S S ℝ) (y x : S → ℝ) (i : S) :
    y ⬝ᵥ (Pi.single i 1 : S → ℝ) = y i ∧ y ⬝ᵥ (Pᵀ *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by
  refine ⟨by simp, ?_⟩
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

omit [DecidableEq S] in
/-- LS, (2.2.8), p. 34: `E(y_{t+1} | x_t = eᵢ) = Σⱼ P_ij ȳⱼ = (Pȳ)ᵢ`. -/
theorem eq_2_2_8 (P : Matrix S S ℝ) (y : S → ℝ) (i : S) :
    ∑ j, P i j * y j = (P *ᵥ y) i := rfl

/-- LS, (2.2.9), p. 34: `E(y_{t+2} | x_t = eᵢ) = Σₖ P⁽²⁾_ik ȳₖ = (P²ȳ)ᵢ`. -/
theorem eq_2_2_9 (P : Matrix S S ℝ) (y : S → ℝ) (i : S) :
    ∑ k, (P ^ 2) i k * y k = (P ^ 2 *ᵥ y) i := rfl

/-- LS, p. 34 (the law of iterated expectations): `E[E(y_{t+2} | x_{t+1}) | x_t = eᵢ] =
Σⱼ P_ij Σₖ P_jk ȳₖ = (P²ȳ)ᵢ = E(y_{t+2} | x_t = eᵢ)`. -/
theorem chain_iterated_expectations (P : Matrix S S ℝ) (y : S → ℝ) (i : S) :
    ∑ j, P i j * ∑ k, P j k * y k = (P ^ 2 *ᵥ y) i := by
  rw [sq, ← mulVec_mulVec]
  rfl

/-- LS, p. 34: `Ey_t = (ψ₀'Pᵗ)ȳ`, and `Ey₁ = ψ₁'ȳ = ψ₀'(Pȳ) = E[E(y₁ | x₀)]`. -/
theorem chain_uncond_mean (P : Matrix S S ℝ) (ψ0 y : S → ℝ) (t : ℕ) :
    chain_dist P ψ0 t ⬝ᵥ y = ψ0 ⬝ᵥ (P ^ t *ᵥ y) ∧
      chain_dist P ψ0 1 ⬝ᵥ y = ∑ i, ψ0 i * ∑ j, P i j * y j := by
  refine ⟨by rw [chain_dist, dotProduct_mulVec], ?_⟩
  rw [chain_dist, pow_one, ← dotProduct_mulVec]
  rfl

/-- LS, (2.2.10), p. 35: `E[y_{t+k} | x_t = eᵢ] = Σⱼ P⁽ᵏ⁾_ij ȳⱼ = (Pᵏȳ)ᵢ`; stacked over `i`,
`E[y_{t+k} | x_t] = Pᵏȳ`. -/
theorem eq_2_2_10 (P : Matrix S S ℝ) (y : S → ℝ) (k : ℕ) :
    (fun i => ∑ j, (P ^ k) i j * y j) = P ^ k *ᵥ y := rfl

/-- LS, p. 35 (the resolvent): for `β ∈ [0, 1)`, `I − βP` is invertible and
`Σₖ βᵏ E[y_{t+k} | x_t = eᵢ] = [(I − βP)⁻¹ȳ]ᵢ`. -/
theorem chain_resolvent {P : Matrix S S ℝ} (hP : IsMarkov P) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (y : S → ℝ) (i : S) :
    IsUnit (1 - β • P) ∧ HasSum (fun k : ℕ => β ^ k * (P ^ k *ᵥ y) i) (((1 - β • P)⁻¹ *ᵥ y) i) := by
  obtain ⟨hu, hv⟩ := hP.lifetimeValue_eq_inv hβ0 hβ1 y
  refine ⟨hu, ?_⟩
  have hs := hP.summable_smul_pow_mulVec hβ0 hβ1 y
  have h1 := (Pi.hasSum.1 hs.hasSum) i
  have he : (∑' t : ℕ, (β • P) ^ t *ᵥ y) i = ((1 - β • P)⁻¹ *ᵥ y) i := by
    rw [← hv]; rfl
  rw [he] at h1
  refine h1.congr_fun fun k => ?_
  simp [smul_pow, smul_mulVec]

/-! ### §2.2.6: one-step forecasts determine `P` -/

/-- LS, p. 35: if the `n` vectors `h₁, …, hₙ` are linearly independent (`h` invertible) and the
one-step forecasts are `Ph = J`, then `P = Jh⁻¹`. -/
theorem chain_P_of_forecasts {P J h : Matrix S S ℝ} (hh : IsUnit h.det) (hJ : P * h = J) :
    P = J * h⁻¹ := by
  rw [← hJ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hh, Matrix.mul_one]

/-- LS, p. 35: two transition matrices with the same one-step forecasts of `n` linearly
independent functions are equal. -/
theorem chain_forecasts_determine {P P' h : Matrix S S ℝ} (hh : IsUnit h.det)
    (heq : P * h = P' * h) : P = P' := by
  rw [chain_P_of_forecasts hh heq]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hh, Matrix.mul_one]

/-! ### §2.2.9: the likelihood -/

/-- LS, (2.2.15), p. 40: the likelihood `L = P_{i_{T−1}i_T} ⋯ P_{i₀i₁} ψ_{0,i₀}` of the path
`(x₀, …, x_T) = (e_{i₀}, …, e_{i_T})`. -/
def chain_lik (P : Matrix S S ℝ) (ψ0 : S → ℝ) {T : ℕ} (x : Fin (T + 1) → S) : ℝ :=
  ψ0 (x 0) * ∏ t : Fin T, P (x t.castSucc) (x t.succ)

omit [Fintype S] [DecidableEq S] in
/-- LS, (2.2.15), p. 40, recursively: the likelihood of `(x₀, …, x_{T+1})` is that of
`(x₀, …, x_T)` times the transition probability `P_{i_T i_{T+1}}`. -/
theorem eq_2_2_15 (P : Matrix S S ℝ) (ψ0 : S → ℝ) {T : ℕ} (x : Fin (T + 2) → S) :
    chain_lik P ψ0 x =
      chain_lik P ψ0 (Fin.init x) * P (x (Fin.last T).castSucc) (x (Fin.last _)) := by
  simp only [chain_lik, Fin.prod_univ_castSucc, Fin.init, Fin.castSucc_zero, Fin.succ_last,
    mul_assoc]
  rfl

/-- The number `n_ij` of one-period transitions from state `i` to state `j` in a sample path. -/
def chain_count {T : ℕ} (x : Fin (T + 1) → S) (i j : S) : ℕ :=
  (Finset.univ.filter fun t : Fin T => x t.castSucc = i ∧ x t.succ = j).card

/-- LS, p. 40: the likelihood in multinomial form, `L = ψ_{0,i₀} Πᵢ Πⱼ P_ij^{n_ij}`. -/
theorem chain_lik_multinomial (P : Matrix S S ℝ) (ψ0 : S → ℝ) {T : ℕ} (x : Fin (T + 1) → S) :
    chain_lik P ψ0 x = ψ0 (x 0) * ∏ i, ∏ j, P i j ^ chain_count x i j := by
  unfold chain_lik
  congr 1
  set g : Fin T → S × S := fun t => (x t.castSucc, x t.succ) with hg
  have h1 := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := g) (fun t _ => Finset.mem_univ _) (fun t => P (g t).1 (g t).2)
  rw [← h1, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => P i j), Finset.prod_const, chain_count]
  · congr 1
    congr 1
    ext t
    simp [hg, Prod.ext_iff]
  · intro t ht
    simp only [Finset.mem_filter] at ht
    rw [ht.2]

/-- LS, p. 40 (first use of (2.2.15)): the total probability of the paths of length `T` that end
in state `j` is the unconditional probability `(ψ₀'Pᵀ)ⱼ` of `x_T = e_j`. -/
theorem chain_lik_marginal (P : Matrix S S ℝ) (ψ0 : S → ℝ) (T : ℕ) (j : S) :
    ∑ x : Fin (T + 1) → S, (if x (Fin.last T) = j then chain_lik P ψ0 x else 0) =
      chain_dist P ψ0 T j := by
  induction T generalizing j with
  | zero =>
    simp only [chain_lik, Finset.univ_eq_empty, Finset.prod_empty, mul_one, chain_dist,
      pow_zero, vecMul_one]
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [Finset.sum_ite_eq']
  | succ T ih =>
    rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ (y : Fin (T + 1) → S) (k : S),
        (if (Fin.snocEquiv (fun _ => S) (k, y)) (Fin.last (T + 1)) = j then
          chain_lik P ψ0 ((Fin.snocEquiv fun _ => S) (k, y)) else 0) =
        if k = j then chain_lik P ψ0 y * P (y (Fin.last T)) k else 0 := by
      intro y k
      rw [eq_2_2_15]
      simp [Fin.snocEquiv, Fin.init_snoc]
    simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsplit : ∀ y : Fin (T + 1) → S, chain_lik P ψ0 y * P (y (Fin.last T)) j =
        ∑ h, (if y (Fin.last T) = h then chain_lik P ψ0 y else 0) * P h j := by
      intro y
      rw [Finset.sum_eq_single (y (Fin.last T))]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    simp only [hsplit]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ih]
    rw [eq_2_2_2]
    rfl

omit [DecidableEq S] in
/-- LS, p. 40: the likelihood is a probability distribution on the paths of length `T`: under
Assumption M the likelihoods of all paths sum to one. -/
theorem chain_lik_sum {P : Matrix S S ℝ} {ψ0 : S → ℝ} (h : chain_AssumptionM P ψ0) (T : ℕ) :
    ∑ x : Fin (T + 1) → S, chain_lik P ψ0 x = 1 := by
  classical
  have hm := fun j => chain_lik_marginal P ψ0 T j
  have hsum : ∑ j, ∑ x : Fin (T + 1) → S,
      (if x (Fin.last T) = j then chain_lik P ψ0 x else 0) = ∑ x : Fin (T + 1) → S,
        chain_lik P ψ0 x := by
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  rw [← hsum, Finset.sum_congr rfl fun j _ => hm j]
  exact (chain_dist_isDistribution h T).sum_eq_one

end LS.TimeSeries
