import MarkovProcesses.ChainStationary
import MarkovDynamics.GeometricSums
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment
import ErgodicTheory.StationaryMarkov
import PartialInformation.KFFilter
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import AKMMRealBusinessCycles.Spectral
import Mathlib.Analysis.Convex.Jensen
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Invariant functions and ergodicity of finite chains

Ljungqvist and Sargent (LS), §2.2.7, pp. 36–39.

Let `(P, ψ)` be a stationary chain (`ψ` the book's `π`).

* **Definition 2.2.2** (`erg_IsInvariantFn`): `y_t = ȳ'x_t` is invariant if `y_{t+1} = y_t` on
  every transition that has positive probability under `(P, ψ)` (`ψᵢ > 0`, `P_ij > 0`); then
  `y_t = y₀` along every positive-probability path of any length (`erg_invariantFn_pow`).
* **Theorem 2.2.4** (`theorem_2_2_4`): if `E[y_{t+1} | x_t] = y_t`, i.e. `Pȳ = ȳ` (2.2.12), then
  `y` is invariant. The book's computation `E(y_{t+1} − y_t)² = 0` is `erg_sq_dev_eq` and
  `erg_sq_dev_zero`; only `(Pȳ)ᵢ = ȳᵢ` on the support of `ψ` is needed
  (`theorem_2_2_4_support`), and conversely an invariant function has `(Pȳ)ᵢ = ȳᵢ` there
  (`erg_invariantFn_iff`). (2.2.13) is `eq_2_2_13`.
* **Definition 2.2.3** (`erg_IsErgodic`): the only invariant functions are constant on the
  support of `ψ`.
* **Remarks** (p. 38): the set of stationary distributions is convex
  (`erg_stationary_convex`) and every stationary distribution is a convex combination of the
  stationary distributions of the recurrent classes (`erg_stationary_decomposition`, Miao, p. 97);
  `ψ` is ergodic iff it is an extreme point of that convex set (`erg_ergodic_iff_extreme`).
* The tools: a set from which no transition leaves receives no mass from outside under a
  stationary distribution (`erg_closed_mass`); the support of an invariant measure is closed
  (`erg_support_closed`).
* **Examples 1–3** (p. 39): the swap chain (`erg_swap_stationary`, `erg_swap_invariant`,
  `erg_swap_ergodic`), the identity chain (`erg_identity_stationary`,
  `erg_identity_all_invariant`, `erg_identity_ergodic_iff`) and the three-state chain
  (`erg_ex3_stationary`, `erg_ex3_invariant`, `erg_ex3_ergodic_iff`).

**Departures.** Example 2 lists the invariant functions of the identity chain as `[0 α₁]'` and
`[α₂ 0]'`; in fact every vector is invariant for `P = I` (`erg_identity_all_invariant`); those
two families are the ones that are non-constant across the two states. The first Remark says each
basis distribution is "associated with a distinct unit eigenvalue"; they all belong to the same
(repeated) eigenvalue `1`.
-/

namespace LS.TimeSeries

open Matrix
open SargentStachurski.MarkovDynamics

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Invariant functions -/

/-- **Definition 2.2.2** (LS, p. 36): `y_t = ȳ'x_t` is **invariant** under `(P, ψ)`: `y_{t+1} = y_t`
for every transition `x_t = eᵢ → x_{t+1} = eⱼ` of positive probability (`ψᵢ > 0`, `P_ij > 0`). -/
def erg_IsInvariantFn (P : Matrix S S ℝ) (ψ y : S → ℝ) : Prop :=
  ∀ i j, 0 < ψ i → 0 < P i j → y j = y i

/-- LS, p. 36: an invariant function stays at `y₀` along every positive-probability path:
`ψᵢ > 0`, `P⁽ᵗ⁾_ij > 0` imply `ȳⱼ = ȳᵢ`. -/
theorem erg_invariantFn_pow {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ y : S → ℝ}
    (hψ : chain_IsStationary P ψ) (hy : erg_IsInvariantFn P ψ y) (t : ℕ) :
    ∀ i j, 0 < ψ i → 0 < (P ^ t) i j → y j = y i := by
  have hst := (chain_isStationary_iff_mc P ψ).1 hψ
  have hrs := (chain_isMarkov_iff_rowStochastic P).1 hP
  induction t with
  | zero =>
    intro i j _ hij
    by_contra hne
    have : j ≠ i := fun h => hne (h ▸ rfl)
    simp [one_apply, Ne.symm this] at hij
  | succ t ih =>
    intro i j hi hij
    rw [chain_pow_succ] at hij
    obtain ⟨h, -, hh⟩ : ∃ h ∈ Finset.univ, (0 : ℝ) < (P ^ t) i h * P h j := by
      have := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (g := fun h => (P ^ t) i h * P h j) (by simpa using hij)
      simpa using this
    have hPt : 0 < (P ^ t) i h := pos_of_mul_pos_left hh (hP.nonneg h j)
    have hPhj : 0 < P h j := pos_of_mul_pos_right hh ((hP.pow t).nonneg i h)
    have hψh : 0 < ψ h := lt_of_lt_of_le (mul_pos hi hPt) (hst.le_apply hrs t i h)
    rw [hy h j hψh hPhj, ih i h hi hPt]

/-- LS, p. 36: conversely, invariance along one-step transitions is the case `t = 1`. -/
theorem erg_invariantFn_of_pow {P : Matrix S S ℝ} {ψ y : S → ℝ}
    (h : ∀ t, ∀ i j, 0 < ψ i → 0 < (P ^ t) i j → y j = y i) : erg_IsInvariantFn P ψ y :=
  fun i j hi hij => h 1 i j hi (by simpa using hij)

omit [DecidableEq S] in
/-- LS, (2.2.13), p. 38: (2.2.12) in matrix form, `Pȳ = ȳ` iff `(P − I)ȳ = 0`: `ȳ` is a right
eigenvector of `P` with unit eigenvalue. -/
theorem eq_2_2_13 [DecidableEq S] (P : Matrix S S ℝ) (y : S → ℝ) :
    P *ᵥ y = y ↔ (P - 1) *ᵥ y = 0 := by
  rw [sub_mulVec, one_mulVec, sub_eq_zero]

omit [DecidableEq S] in
/-- LS, proof of Theorem 2.2.4, p. 37: expanding `E(y_{t+1} − y_t)²` under `(P, ψ)`,
`Σᵢ ψᵢ Σⱼ P_ij (ȳⱼ − ȳᵢ)² = Σⱼ (ψ'P)ⱼ ȳⱼ² − 2 Σᵢ ψᵢ ȳᵢ (Pȳ)ᵢ + Σᵢ ψᵢ ȳᵢ²`. -/
theorem erg_sq_dev_eq {P : Matrix S S ℝ} (hP : IsMarkov P) (ψ y : S → ℝ) :
    ∑ i, ψ i * ∑ j, P i j * (y j - y i) ^ 2 =
      ∑ j, (ψ ᵥ* P) j * y j ^ 2 - 2 * ∑ i, ψ i * y i * (P *ᵥ y) i + ∑ i, ψ i * y i ^ 2 := by
  have key : ∀ i, ψ i * ∑ j, P i j * (y j - y i) ^ 2 =
      ∑ j, ψ i * P i j * y j ^ 2 - 2 * (ψ i * y i * (P *ᵥ y) i) + ψ i * y i ^ 2 := by
    intro i
    have h1 : ∑ j, P i j * (y j - y i) ^ 2 =
        ∑ j, P i j * y j ^ 2 - 2 * y i * ∑ j, P i j * y j + y i ^ 2 * ∑ j, P i j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, ψ i * P i j * y j ^ 2 = ψ i * ∑ j, P i j * y j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hP.rowsum i, h2]
    simp only [mulVec, dotProduct]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_comm]
  simp only [vecMul, dotProduct, Finset.sum_mul]

omit [DecidableEq S] in
/-- LS, proof of Theorem 2.2.4, p. 37: if `ψ` is stationary and `(Pȳ)ᵢ = ȳᵢ` wherever `ψᵢ > 0`,
then `E(y_{t+1} − y_t)² = 0`. -/
theorem erg_sq_dev_zero {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ y : S → ℝ}
    (hψ : chain_IsStationary P ψ) (hy : ∀ i, 0 < ψ i → (P *ᵥ y) i = y i) :
    ∑ i, ψ i * ∑ j, P i j * (y j - y i) ^ 2 = 0 := by
  rw [erg_sq_dev_eq hP, hψ.2]
  have hmid : ∑ i, ψ i * y i * (P *ᵥ y) i = ∑ i, ψ i * y i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hψ.1.nonneg i).lt_or_eq with h | h
    · rw [hy i h]; ring
    · rw [← h]; ring
  rw [hmid]
  ring

omit [DecidableEq S] in
/-- LS, Theorem 2.2.4 in the form its proof gives (p. 37): if `(P, ψ)` is stationary and
`(Pȳ)ᵢ = ȳᵢ` for every state of positive probability, then `y` is invariant. -/
theorem theorem_2_2_4_support {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ y : S → ℝ}
    (hψ : chain_IsStationary P ψ) (hy : ∀ i, 0 < ψ i → (P *ᵥ y) i = y i) :
    erg_IsInvariantFn P ψ y := by
  intro i j hi hij
  have h0 := erg_sq_dev_zero hP hψ hy
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ ψ i * ∑ j, P i j * (y j - y i) ^ 2 := fun i _ =>
    mul_nonneg (hψ.1.nonneg i) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hP.nonneg i j) (sq_nonneg _))
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0 i (Finset.mem_univ i)
  have hs : ∑ j, P i j * (y j - y i) ^ 2 = 0 := (mul_eq_zero.1 hi0).resolve_left hi.ne'
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hP.nonneg i j) (sq_nonneg (y j - y i))).1 hs j (Finset.mem_univ j)
  have := (mul_eq_zero.1 hj).resolve_left hij.ne'
  nlinarith [sq_nonneg (y j - y i)]

omit [DecidableEq S] in
/-- **Theorem 2.2.4** (LS, p. 37): if `(P, ψ)` is a stationary Markov chain and
`E[y_{t+1} | x_t] = y_t` (2.2.12), i.e. `Pȳ = ȳ`, then `y_t = ȳ'x_t` is invariant: a martingale
that is a function of a finite stationary Markov state is constant. -/
theorem theorem_2_2_4 {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ y : S → ℝ}
    (hψ : chain_IsStationary P ψ) (hy : P *ᵥ y = y) : erg_IsInvariantFn P ψ y :=
  theorem_2_2_4_support hP hψ fun i _ => congrFun hy i

omit [DecidableEq S] in
/-- LS, p. 38: under a stationary `ψ`, invariant functions are exactly the right unit
eigenvectors of `P` on the support of `ψ`. -/
theorem erg_invariantFn_iff {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ y : S → ℝ}
    (hψ : chain_IsStationary P ψ) :
    erg_IsInvariantFn P ψ y ↔ ∀ i, 0 < ψ i → (P *ᵥ y) i = y i := by
  classical
  refine ⟨fun hy i hi => ?_, theorem_2_2_4_support hP hψ⟩
  have : ∀ j, P i j * y j = P i j * y i := fun j => by
    rcases (hP.nonneg i j).lt_or_eq with h | h
    · rw [hy i j hi h]
    · rw [← h]; ring
  simp only [mulVec, dotProduct, this, ← Finset.sum_mul, hP.rowsum i, one_mul]

/-! ### Ergodicity -/

/-- **Definition 2.2.3** (LS, p. 38): the stationary chain `(P, ψ)` is **ergodic** if the only
invariant functions are constant with probability one under `ψ`: `ȳᵢ = ȳⱼ` whenever
`ψᵢ, ψⱼ > 0`. -/
def erg_IsErgodic (P : Matrix S S ℝ) (ψ : S → ℝ) : Prop :=
  ∀ y, erg_IsInvariantFn P ψ y → ∀ i j, 0 < ψ i → 0 < ψ j → y i = y j

omit [DecidableEq S] in
/-- A set `A` that no transition leaves receives no probability flow from outside under a
stationary distribution: `ψᵢP_ij = 0` for `i ∉ A`, `j ∈ A`. -/
theorem erg_closed_mass {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ : S → ℝ}
    (hψ : chain_IsStationary P ψ) (A : Finset S) (hA : ∀ i ∈ A, ∀ j ∉ A, P i j = 0) :
    ∀ i ∉ A, ∀ j ∈ A, ψ i * P i j = 0 := by
  classical
  have hrow : ∀ i ∈ A, ∑ j ∈ A, P i j = 1 := by
    intro i hi
    rw [← hP.rowsum i, ← Finset.sum_add_sum_compl A]
    have : ∑ j ∈ Aᶜ, P i j = 0 := Finset.sum_eq_zero fun j hj =>
      hA i hi j (Finset.mem_compl.1 hj)
    rw [this, add_zero]
  have hmass : ∑ j ∈ A, ψ j = ∑ i, ψ i * ∑ j ∈ A, P i j := by
    conv_lhs => rw [← hψ.2]
    simp only [vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_comm
  rw [← Finset.sum_add_sum_compl A] at hmass
  have hin : ∑ i ∈ A, ψ i * ∑ j ∈ A, P i j = ∑ i ∈ A, ψ i :=
    Finset.sum_congr rfl fun i hi => by rw [hrow i hi, mul_one]
  rw [hin] at hmass
  have hout : ∑ i ∈ Aᶜ, ψ i * ∑ j ∈ A, P i j = 0 := by linarith
  intro i hi j hj
  have hnn : ∀ i ∈ Aᶜ, 0 ≤ ψ i * ∑ j ∈ A, P i j := fun i _ =>
    mul_nonneg (hψ.1.nonneg i) (Finset.sum_nonneg fun j _ => hP.nonneg i j)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hout i (Finset.mem_compl.2 hi)
  rcases mul_eq_zero.1 h1 with h | h
  · rw [h, zero_mul]
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hP.nonneg i j).1 h j hj
    rw [this, mul_zero]

omit [DecidableEq S] in
/-- The support `{ν > 0}` of a nonnegative invariant measure `ν = ν'P` is closed: no transition
leaves it. -/
theorem erg_support_closed {P : Matrix S S ℝ} (hP : IsMarkov P) {ν : S → ℝ}
    (hν0 : ∀ i, 0 ≤ ν i) (hν : ν ᵥ* P = ν) (i j : S) (hi : 0 < ν i) (hj : ¬ 0 < ν j) :
    P i j = 0 := by
  have hj0 : ν j = 0 := le_antisymm (not_lt.1 hj) (hν0 j)
  have hle : ν i * P i j ≤ ν j := by
    calc ν i * P i j ≤ (ν ᵥ* P) j := by
          simp only [vecMul, dotProduct]
          exact Finset.single_le_sum (f := fun l => ν l * P l j)
            (fun l _ => mul_nonneg (hν0 l) (hP.nonneg l j)) (Finset.mem_univ i)
      _ = ν j := by rw [hν]
  rw [hj0] at hle
  have : ν i * P i j = 0 := le_antisymm hle (mul_nonneg hi.le (hP.nonneg i j))
  exact (mul_eq_zero.1 this).resolve_left hi.ne'

/-- The indicator of a closed set is invariant under every stationary distribution. -/
theorem erg_indicator_invariant {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ : S → ℝ}
    (hψ : chain_IsStationary P ψ) (A : Finset S) (hA : ∀ i ∈ A, ∀ j ∉ A, P i j = 0) :
    erg_IsInvariantFn P ψ fun i => if i ∈ A then 1 else 0 := by
  intro i j hi hij
  by_cases hiA : i ∈ A
  · have hjA : j ∈ A := by
      by_contra hjA
      exact hij.ne' (hA i hiA j hjA)
    simp [hiA, hjA]
  · have hjA : j ∉ A := by
      intro hjA
      exact (mul_pos hi hij).ne' (erg_closed_mass hP hψ A hA i hiA j hjA)
    simp [hiA, hjA]

omit [DecidableEq S] in
/-- An ergodic stationary distribution dominates no other stationary distribution: if `cφ ≤ ψ`
for some `c > 0` and both are stationary, then `φ = ψ`. -/
theorem erg_eq_of_le {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ φ : S → ℝ}
    (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) (hφ : chain_IsStationary P φ)
    {c : ℝ} (hc : 0 < c) (hle : ∀ i, c * φ i ≤ ψ i) : φ = ψ := by
  classical
  set B : Finset S := Finset.univ.filter fun i => 0 < φ i with hB
  obtain ⟨i₁, hi₁⟩ := Miao.MarkovProcesses.mc_exists_pos_of_sum_eq_one hφ.1.sum_eq_one
  have hBne : B.Nonempty := ⟨i₁, by simp [hB, hi₁]⟩
  obtain ⟨i₀, hi₀B, hmin⟩ := B.exists_min_image (fun i => ψ i / φ i) hBne
  have hφi₀ : 0 < φ i₀ := by simpa [hB] using hi₀B
  have hψpos : ∀ i, 0 < φ i → 0 < ψ i := fun i h => lt_of_lt_of_le (mul_pos hc h) (hle i)
  set m := ψ i₀ / φ i₀ with hm
  have hmpos : 0 < m := div_pos (hψpos i₀ hφi₀) hφi₀
  set ν : S → ℝ := fun i => ψ i - m * φ i with hν
  have hν0 : ∀ i, 0 ≤ ν i := by
    intro i
    rcases (hφ.1.nonneg i).lt_or_eq with h | h
    · have hmi : m ≤ ψ i / φ i := hmin i (by simp [hB, h])
      rw [le_div_iff₀ h] at hmi
      simp only [hν]; linarith
    · simp only [hν, ← h, mul_zero, sub_zero]; exact hψ.1.nonneg i
  have hνP : ν ᵥ* P = ν := by
    have : ν = ψ - m • φ := by funext i; simp [hν]
    rw [this, sub_vecMul, smul_vecMul, hψ.2, hφ.2]
  have hνi₀ : ν i₀ = 0 := by simp only [hν, hm]; field_simp; ring
  -- the support of `ν` is closed, so its indicator is invariant, hence constant on `supp ψ`
  set C : Finset S := Finset.univ.filter fun i => 0 < ν i with hC
  have hCcl : ∀ i ∈ C, ∀ j ∉ C, P i j = 0 := fun i hi j hj =>
    erg_support_closed hP hν0 hνP i j (by simpa [hC] using hi) (by simpa [hC] using hj)
  have hinv := erg_indicator_invariant hP hψ C hCcl
  have hνzero : ∀ i, ν i = 0 := by
    intro i
    by_contra hne
    have hνi : 0 < ν i := lt_of_le_of_ne (hν0 i) (Ne.symm hne)
    have hψi : 0 < ψ i := by
      have : m * φ i ≥ 0 := mul_nonneg hmpos.le (hφ.1.nonneg i)
      simp only [hν] at hνi; linarith
    have := herg _ hinv i i₀ hψi (hψpos i₀ hφi₀)
    have hi0C : i₀ ∉ C := by simp [hC, hνi₀]
    have hiC : i ∈ C := by simp [hC, hνi]
    simp [hiC, hi0C] at this
  have hψeq : ψ = m • φ := by
    funext i
    have := hνzero i
    simp only [hν] at this
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  have hm1 : m = 1 := by
    have h1 := hψ.1.sum_eq_one
    rw [hψeq] at h1
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hφ.1.sum_eq_one, mul_one] at h1
    exact h1
  rw [hψeq, hm1, one_smul]

omit [DecidableEq S] in
/-- If `ψ` is stationary and `y` invariant, the restriction of `ψ` to a level set of `y` is
again an invariant measure. -/
theorem erg_restrict_invariant {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ y : S → ℝ}
    (hψ : chain_IsStationary P ψ) (hy : erg_IsInvariantFn P ψ y) (c : ℝ) :
    (fun i => if y i = c then ψ i else 0) ᵥ* P = fun i => if y i = c then ψ i else 0 := by
  classical
  have hflow : ∀ i j, (y i = c ↔ ¬ y j = c) → ψ i * P i j = 0 := by
    intro i j hij
    rcases (hψ.1.nonneg i).lt_or_eq with hi | hi
    · rcases (hP.nonneg i j).lt_or_eq with hp | hp
      · have := hy i j hi hp
        rw [this] at hij
        exact absurd hij (by tauto)
      · rw [← hp, mul_zero]
    · rw [← hi, zero_mul]
  funext j
  simp only [vecMul, dotProduct]
  have hs : ∀ i, (if y i = c then ψ i else 0) * P i j =
      if y j = c then ψ i * P i j else 0 := by
    intro i
    by_cases hi : y i = c <;> by_cases hj : y j = c
    · simp [hi, hj]
    · simp only [hi, hj, ite_true, ite_false]; exact hflow i j (by tauto)
    · simp only [hi, hj, ite_true, ite_false, zero_mul]
      exact (hflow i j (by tauto)).symm
    · simp [hi, hj]
  simp only [hs]
  by_cases hj : y j = c
  · simp only [hj, ite_true]
    have := congrFun hψ.2 j
    simpa [vecMul, dotProduct] using this
  · simp [hj]

omit [DecidableEq S] in
/-- **Remark** (LS, p. 38): a stationary distribution `ψ` makes `(P, ψ)` ergodic iff `ψ` is an
extreme point of the convex set of stationary distributions. -/
theorem erg_ergodic_iff_extreme {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ : S → ℝ}
    (hψ : chain_IsStationary P ψ) :
    erg_IsErgodic P ψ ↔ ψ ∈ Set.extremePoints ℝ {φ | chain_IsStationary P φ} := by
  constructor
  · intro herg
    refine mem_extremePoints.2 ⟨hψ, fun x₁ h₁ x₂ h₂ hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
    have hle₁ : ∀ i, a * x₁ i ≤ ψ i := fun i => by
      rw [← hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [h₂.1.nonneg i]
    have hle₂ : ∀ i, b * x₂ i ≤ ψ i := fun i => by
      rw [← hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [h₁.1.nonneg i]
    exact ⟨erg_eq_of_le hP hψ herg h₁ ha hle₁, erg_eq_of_le hP hψ herg h₂ hb hle₂⟩
  · intro hext y hy i j hi hj
    by_contra hne
    classical
    set c := y i with hc
    set ψA : S → ℝ := fun k => if y k = c then ψ k else 0 with hψA
    set ψB : S → ℝ := fun k => if y k = c then 0 else ψ k with hψB
    have hsplit : ψ = ψA + ψB := by
      funext k; simp only [hψA, hψB, Pi.add_apply]; split_ifs <;> simp
    have hAP : ψA ᵥ* P = ψA := erg_restrict_invariant hP hψ hy c
    have hBP : ψB ᵥ* P = ψB := by
      have : ψB = ψ - ψA := by rw [hsplit]; abel
      rw [this, sub_vecMul, hψ.2, hAP]
    set a := ∑ k, ψA k with ha
    set b := ∑ k, ψB k with hb
    have hA0 : ∀ k, 0 ≤ ψA k := fun k => by
      simp only [hψA]; split_ifs <;> simp [hψ.1.nonneg k]
    have hB0 : ∀ k, 0 ≤ ψB k := fun k => by
      simp only [hψB]; split_ifs <;> simp [hψ.1.nonneg k]
    have hapos : 0 < a := lt_of_lt_of_le (by simpa [hψA, hc] using hi)
      (Finset.single_le_sum (fun k _ => hA0 k) (Finset.mem_univ i))
    have hjc : ¬ y j = c := fun h => hne (by rw [h])
    have hbpos : 0 < b := lt_of_lt_of_le (by simpa [hψB, hjc] using hj)
      (Finset.single_le_sum (fun k _ => hB0 k) (Finset.mem_univ j))
    have hab : a + b = 1 := by
      rw [ha, hb, ← Finset.sum_add_distrib, ← hψ.1.sum_eq_one, hsplit]; rfl
    have hstA : chain_IsStationary P (a⁻¹ • ψA) := by
      refine ⟨⟨fun k => mul_nonneg (inv_nonneg.2 hapos.le) (hA0 k), ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← ha]
        exact inv_mul_cancel₀ hapos.ne'
      · rw [smul_vecMul, hAP]
    have hstB : chain_IsStationary P (b⁻¹ • ψB) := by
      refine ⟨⟨fun k => mul_nonneg (inv_nonneg.2 hbpos.le) (hB0 k), ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hb]
        exact inv_mul_cancel₀ hbpos.ne'
      · rw [smul_vecMul, hBP]
    have hseg : ψ ∈ openSegment ℝ (a⁻¹ • ψA) (b⁻¹ • ψB) := by
      refine ⟨a, b, hapos, hbpos, hab, ?_⟩
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hapos.ne', mul_inv_cancel₀ hbpos.ne', one_smul,
        one_smul, ← hsplit]
    have := (mem_extremePoints.1 hext).2 _ hstA _ hstB hseg
    have hj' := congrFun this.1 j
    simp only [Pi.smul_apply, smul_eq_mul, hψA, hjc, ite_false, mul_zero] at hj'
    exact hj.ne hj'

/-! ### The Remarks: convexity and decomposition -/

omit [DecidableEq S] in
/-- **Remark** (LS, p. 38, and Exercise 2.10): the set of stationary distributions is convex. -/
theorem erg_stationary_convex {P : Matrix S S ℝ} {ψ₁ ψ₂ : S → ℝ}
    (h₁ : chain_IsStationary P ψ₁) (h₂ : chain_IsStationary P ψ₂) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : chain_IsStationary P (α • ψ₁ + (1 - α) • ψ₂) :=
  (chain_isStationary_iff_mc P _).2 (Miao.MarkovProcesses.mc_IsStationary.convex
    ((chain_isStationary_iff_mc P _).1 h₁) ((chain_isStationary_iff_mc P _).1 h₂) hα0 hα1)

/-- **Remark** (LS, p. 38): every stationary distribution is a convex combination
`Σ b_C ψ̃⁽ᶜ⁾` of the "basis" stationary distributions `ψ̃⁽ᶜ⁾` (one for each recurrent class `C`,
supported by `C`; Miao, p. 97). -/
theorem erg_stationary_decomposition [Nonempty S] {P : Matrix S S ℝ} (hP : IsMarkov P)
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) :
    ∃ w : Finset S → ℝ, (∀ C ∈ Miao.MarkovProcesses.mc_recClasses P, 0 ≤ w C) ∧
      ∑ C ∈ Miao.MarkovProcesses.mc_recClasses P, w C = 1 ∧
      ψ = ∑ C ∈ Miao.MarkovProcesses.mc_recClasses P,
        w C • Miao.MarkovProcesses.mc_classDist P C :=
  Miao.MarkovProcesses.stationary_p97_decomposition ((chain_isMarkov_iff_rowStochastic P).1 hP)
    ((chain_isStationary_iff_mc P ψ).1 hψ)

/-! ### Examples 1–3 of p. 39 -/

/-- The swap chain `[[0, 1], [1, 0]]` of Example 1 (LS, p. 39). -/
def erg_swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem erg_swap_isMarkov : IsMarkov erg_swap :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [erg_swap],
    fun i => by fin_cases i <;> simp [erg_swap]⟩

/-- **Example 1** (LS, p. 39): the swap chain has the unique stationary distribution
`[.5 .5]`. -/
theorem erg_swap_stationary (ψ : Fin 2 → ℝ) :
    chain_IsStationary erg_swap ψ ↔ ψ = ![1 / 2, 1 / 2] := by
  constructor
  · rintro ⟨hd, he⟩
    have h0 := congrFun he 0
    have hs := hd.sum_eq_one
    simp [erg_swap, vecMul, dotProduct] at h0
    simp only [Fin.sum_univ_two] at hs
    funext j; fin_cases j <;> simp <;> linarith
  · rintro rfl
    refine ⟨⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩, ?_⟩
    funext j; fin_cases j <;> simp [erg_swap, vecMul, dotProduct]

/-- **Example 1** (LS, p. 39): the invariant functions `Pȳ = ȳ` of the swap chain are the
constants `[α α]'`. -/
theorem erg_swap_invariant (y : Fin 2 → ℝ) : erg_swap *ᵥ y = y ↔ y 0 = y 1 := by
  constructor
  · intro h
    have := congrFun h 0
    simp [erg_swap, mulVec, dotProduct] at this
    exact this.symm
  · intro h
    funext i; fin_cases i <;> simp [erg_swap, mulVec, dotProduct, h]

/-- **Example 1** (LS, p. 39): the swap chain with `[.5 .5]` is ergodic. -/
theorem erg_swap_ergodic : erg_IsErgodic erg_swap ![1 / 2, 1 / 2] := by
  intro y hy i j _ _
  have h01 : y 1 = y 0 := hy 0 1 (by norm_num) (by simp [erg_swap])
  fin_cases i <;> fin_cases j <;> simp [h01]

/-- **Example 2** (LS, p. 39): for the identity chain every distribution `γe₁ + (1 − γ)e₂`,
`γ ∈ [0, 1]`, is stationary. -/
theorem erg_identity_stationary {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    chain_IsStationary (1 : Matrix (Fin 2) (Fin 2) ℝ) ![γ, 1 - γ] :=
  ⟨⟨fun i => by fin_cases i <;> simp [h0, h1], by simp [Fin.sum_univ_two]⟩, by simp⟩

/-- **Example 2** (LS, p. 39): for the identity chain every vector `ȳ` satisfies `Pȳ = ȳ`. -/
theorem erg_identity_all_invariant (y : Fin 2 → ℝ) : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y = y :=
  one_mulVec y

/-- **Example 2** (LS, p. 39): the identity chain with `γe₁ + (1 − γ)e₂` is ergodic iff
`γ ∈ {0, 1}`. -/
theorem erg_identity_ergodic_iff {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    erg_IsErgodic (1 : Matrix (Fin 2) (Fin 2) ℝ) ![γ, 1 - γ] ↔ γ = 0 ∨ γ = 1 := by
  constructor
  · intro herg
    by_contra hne
    push Not at hne
    have hγ0 : 0 < γ := lt_of_le_of_ne h0 (Ne.symm hne.1)
    have hγ1 : 0 < 1 - γ := by have := lt_of_le_of_ne h1 hne.2; linarith
    have hy : erg_IsInvariantFn (1 : Matrix (Fin 2) (Fin 2) ℝ) ![γ, 1 - γ] ![1, 0] := by
      intro i j _ hij
      by_cases h : i = j
      · rw [h]
      · simp [one_apply, h] at hij
    have := herg _ hy 0 1 (by simpa using hγ0) (by simpa using hγ1)
    simp at this
  · rintro (rfl | rfl) y _ i j hi hj
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp_all

/-- The chain of Example 3 (LS, p. 39). -/
noncomputable def erg_P3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4 / 5, 1 / 5, 0; 1 / 10, 9 / 10, 0; 0, 0, 1]

/-- **Example 3** (LS, p. 39): the stationary distributions are
`γ[1/3 2/3 0]' + (1 − γ)[0 0 1]'`, `γ ∈ [0, 1]`. -/
theorem erg_ex3_stationary (ψ : Fin 3 → ℝ) :
    chain_IsStationary erg_P3 ψ ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ ψ = γ • ![1 / 3, 2 / 3, 0] + (1 - γ) • ![0, 0, 1] := by
  constructor
  · rintro ⟨hd, he⟩
    have h0 := congrFun he 0
    have hs := hd.sum_eq_one
    simp [erg_P3, vecMul, dotProduct, Fin.sum_univ_three] at h0
    simp only [Fin.sum_univ_three] at hs
    refine ⟨ψ 0 + ψ 1, by linarith [hd.nonneg 0, hd.nonneg 1], by linarith [hd.nonneg 2], ?_⟩
    funext j; fin_cases j <;> simp <;> linarith
  · rintro ⟨γ, h0, h1, rfl⟩
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp <;> nlinarith
    · simp [Fin.sum_univ_three]; ring
    · funext j; fin_cases j <;> simp [erg_P3, vecMul, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Example 3** (LS, p. 39): the invariant functions `Pȳ = ȳ` are
`α₁[1 1 0]' + α₂[0 0 1]'`, i.e. `ȳ₁ = ȳ₂`. -/
theorem erg_ex3_invariant (y : Fin 3 → ℝ) : erg_P3 *ᵥ y = y ↔ y 0 = y 1 := by
  constructor
  · intro h
    have := congrFun h 0
    simp [erg_P3, mulVec, dotProduct, Fin.sum_univ_three] at this
    linarith
  · intro h
    funext i; fin_cases i <;> simp [erg_P3, mulVec, dotProduct, Fin.sum_univ_three, h] <;> ring

/-- **Example 3** (LS, p. 39): the chain with `γ[1/3 2/3 0]' + (1 − γ)[0 0 1]'` is ergodic iff
`γ ∈ {0, 1}`. -/
theorem erg_ex3_ergodic_iff {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    erg_IsErgodic erg_P3 (γ • ![1 / 3, 2 / 3, 0] + (1 - γ) • ![0, 0, 1]) ↔ γ = 0 ∨ γ = 1 := by
  have hP : IsMarkov erg_P3 := ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [erg_P3],
    fun i => by fin_cases i <;> simp [erg_P3, Fin.sum_univ_three] <;> norm_num⟩
  have hst := (erg_ex3_stationary _).2 ⟨γ, h0, h1, rfl⟩
  constructor
  · intro herg
    by_contra hne
    push Not at hne
    have hγ0 : 0 < γ := lt_of_le_of_ne h0 (Ne.symm hne.1)
    have hγ1 : 0 < 1 - γ := by have := lt_of_le_of_ne h1 hne.2; linarith
    have hy := theorem_2_2_4 hP hst ((erg_ex3_invariant ![0, 0, 1]).2 rfl)
    have := herg _ hy 0 2 (by simp [hγ0]) (by simpa using hγ1)
    simp at this
  · rintro (rfl | rfl) y hy i j hi hj
    · fin_cases i <;> fin_cases j <;> simp_all
    · have h01 : y 1 = y 0 := hy 0 1 (by norm_num) (by norm_num [erg_P3])
      fin_cases i <;> fin_cases j <;> simp_all

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Laws of large numbers for Markov chains

Ljungqvist and Sargent (LS), §2.2.7 and §2.3, pp. 36–38 and 41–42.

The finite chain `(P, ψ)` is turned into a Markov kernel `lln_kernel P` and a measure
`lln_measure ψ` on the (discrete) state space, so that the path-space machinery of Miao's
Chapter 4 (`Miao.ErgodicTheory`: the path measure `P_ψ` on `S^ℕ`, the shift, Birkhoff's theorem)
applies.

* The bridge: `lln_isMarkovKernel`, `lln_isProbabilityMeasure`, `lln_isInvariant` (a stationary
  distribution of `P` is an invariant measure of the kernel), `lln_integral`, `lln_ae_pos`, and
  `lln_isErgodicMeasure`: an ergodic chain in the sense of Definition 2.2.3 has an ergodic
  invariant measure (invariant sets have probability zero or one), hence is an extreme point of
  the invariant distributions (`lln_extreme`).
* **Theorem 2.2.3** in corrected form (`theorem_2_2_3`): for a stationary chain,
  `(1/T) Σ_{t<T} y_t` converges with probability one to `E[y₀ | 𝓘]`, the conditional expectation
  given the shift-invariant σ-algebra.
* **Theorem 2.2.5** (`theorem_2_2_5`): for a stationary and ergodic chain, from every state of
  positive probability, `(1/T) Σ_{t=1}^T y_t → E[y₀] = Σᵢ ψᵢȳᵢ` with probability one.
* The example of p. 36 (`lln_identity_paths`): for `P = I` the chain stays where it starts, so the
  sample average converges to `10` from state 1 and to `0` from state 2.
* **Theorem 2.3.1** (`theorem_2_3_1`): the law of large numbers for a stationary ergodic Markov
  process on a general state space, for integrable `y`.

**Corrections.**
* Theorem 2.2.3 (p. 36) names the limit `E[y∞ | x₀]`, "the expectation of `y_s` for `s` very
  large, conditional on the initial state". For a periodic chain this does not exist: for the swap
  chain and `ȳ = (1, 0)`, `E[y_s | x₀ = e₁] = (Pˢȳ)₁` alternates between `1` and `0`
  (`lln_swap_not_tendsto`), although the sample average converges. The correct limit is the
  conditional expectation of `y₀` given the invariant σ-algebra (`theorem_2_2_3`).
* Theorem 2.3.1: ergodicity is taken in the sense of invariant sets (Miao's Definition 3.3.5,
  `IsErgodicMeasure`); for finite chains this follows from the book's Definition 2.2.3
  (`lln_isErgodicMeasure`). The limit holds almost surely for the stationary path measure.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open SargentStachurski.MarkovDynamics

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-! ### The kernel and the measures of a finite chain -/

/-- The measure `Σⱼ ψⱼ δⱼ` of a vector `ψ` (a distribution when `ψ` is one). -/
noncomputable def lln_measure (ψ : S → ℝ) : Measure S :=
  ∑ j, ENNReal.ofReal (ψ j) • Measure.dirac j

/-- The Markov kernel `i ↦ Σⱼ P_ij δⱼ` of the transition matrix `P`. -/
noncomputable def lln_kernel (P : Matrix S S ℝ) : Kernel S S where
  toFun i := lln_measure (P i)
  measurable' := Measurable.of_discrete

omit [DecidableEq S] in
theorem lln_measure_singleton (ψ : S → ℝ) (j : S) :
    lln_measure ψ {j} = ENNReal.ofReal (ψ j) := by
  classical
  simp only [lln_measure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j)]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Set.indicator, hb]
  · simp

omit [DecidableEq S] in
theorem lln_kernel_apply (P : Matrix S S ℝ) (i : S) : lln_kernel P i = lln_measure (P i) := rfl

omit [DecidableEq S] in
omit [DiscreteMeasurableSpace S] in
/-- A distribution gives a probability measure. -/
theorem lln_isProbabilityMeasure {ψ : S → ℝ} (hψ : IsDistribution ψ) :
    IsProbabilityMeasure (lln_measure ψ) := by
  constructor
  simp only [lln_measure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hψ.nonneg j, hψ.sum_eq_one, ENNReal.ofReal_one]

omit [DecidableEq S] in
/-- A stochastic matrix gives a Markov kernel. -/
theorem lln_isMarkovKernel {P : Matrix S S ℝ} (hP : IsMarkov P) : IsMarkovKernel (lln_kernel P) :=
  ⟨fun i => lln_isProbabilityMeasure ⟨hP.nonneg i, hP.rowsum i⟩⟩

omit [DecidableEq S] in
/-- Integrals against `lln_measure ψ` are the finite sums `Σᵢ ψᵢ f(i)`. -/
theorem lln_integral {ψ : S → ℝ} (hψ : IsDistribution ψ) (f : S → ℝ) :
    ∫ x, f x ∂lln_measure ψ = ∑ i, ψ i * f i := by
  have := lln_isProbabilityMeasure hψ
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, measureReal_def, lln_measure_singleton, ENNReal.toReal_ofReal (hψ.nonneg i)]

omit [DecidableEq S] in
/-- A property that holds almost surely under `lln_measure ψ` holds at every state of positive
probability. -/
theorem lln_ae_pos {ψ : S → ℝ} {p : S → Prop} (h : ∀ᵐ x ∂lln_measure ψ, p x) (i : S)
    (hi : 0 < ψ i) : p i := by
  by_contra hne
  rw [ae_iff] at h
  have hle : lln_measure ψ {i} ≤ lln_measure ψ {x | ¬ p x} :=
    measure_mono fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hne
  rw [h, lln_measure_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  exact absurd hle (not_le.2 hi)

omit [DecidableEq S] in
/-- A stationary distribution of `P` is an invariant measure of the kernel: `P ∘ₘ ψ = ψ`. -/
theorem lln_isInvariant {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ : S → ℝ}
    (hψ : chain_IsStationary P ψ) :
    Miao.ErgodicTheory.IsInvariant (lln_kernel P) (lln_measure ψ) := by
  unfold Miao.ErgodicTheory.IsInvariant
  rw [Measure.ext_iff_singleton]
  intro j
  rw [Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _), lintegral_fintype]
  simp only [lln_kernel_apply, lln_measure_singleton]
  have h : ∑ i, ENNReal.ofReal (P i j) * ENNReal.ofReal (ψ i) = ENNReal.ofReal ((ψ ᵥ* P) j) := by
    simp only [vecMul, dotProduct]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hψ.1.nonneg i) (hP.nonneg i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (hψ.1.nonneg i), mul_comm]
  rw [h, hψ.2]

omit [DecidableEq S] in
/-- An ergodic finite chain (Definition 2.2.3) has an ergodic invariant measure: every
`P`-invariant set has probability `0` or `1`. -/
theorem lln_isErgodicMeasure {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ : S → ℝ}
    (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) :
    Miao.ErgodicTheory.IsErgodicMeasure (lln_kernel P) (lln_measure ψ) := by
  classical
  classical
  intro A ⟨hAm, hA⟩
  have hprob := lln_isProbabilityMeasure hψ.1
  set A' : Finset S := Finset.univ.filter fun i => i ∈ A with hA'
  have hcl : ∀ i ∈ A', ∀ j ∉ A', P i j = 0 := by
    intro i hi j hj
    have hiA : i ∈ A := by simpa [hA'] using hi
    have hjA : j ∉ A := by simpa [hA'] using hj
    have := lln_isProbabilityMeasure (ψ := P i) ⟨hP.nonneg i, hP.rowsum i⟩
    have hc : lln_measure (P i) Aᶜ = 0 :=
      (prob_compl_eq_zero_iff hAm).2 (by simpa [lln_kernel_apply] using hA i hiA)
    have hle : lln_measure (P i) {j} ≤ lln_measure (P i) Aᶜ :=
      measure_mono fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hjA
    rw [hc, lln_measure_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact le_antisymm hle (hP.nonneg i j)
  have hinv := erg_indicator_invariant hP hψ A' hcl
  by_cases hex : ∃ i ∈ A, 0 < ψ i
  · obtain ⟨i, hiA, hi⟩ := hex
    right
    refine (prob_compl_eq_zero_iff hAm).1 ?_
    have hnull : ∀ j ∈ Aᶜ, ψ j ≤ 0 := by
      intro j hj
      by_contra hpos
      have := herg _ hinv i j hi (not_le.1 hpos)
      have hiA' : i ∈ A' := by simp [hA', hiA]
      have hjA' : j ∉ A' := by simpa [hA'] using hj
      simp [hiA', hjA'] at this
    rw [lln_measure]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ Aᶜ
    · rw [ENNReal.ofReal_eq_zero.2 (hnull j hj), zero_mul]
    · rw [Measure.dirac_apply' _ hAm.compl, Set.indicator_of_notMem hj, mul_zero]
  · left
    push Not at hex
    rw [lln_measure]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ A
    · rw [ENNReal.ofReal_eq_zero.2 (hex j hj), zero_mul]
    · rw [Measure.dirac_apply' _ hAm, Set.indicator_of_notMem hj, mul_zero]

omit [DecidableEq S] in
/-- An ergodic finite chain gives an extreme point of the invariant distributions of the kernel
(Miao, Theorem 4.3.1). -/
theorem lln_extreme {P : Matrix S S ℝ} (hP : IsMarkov P) [IsMarkovKernel (lln_kernel P)]
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) :
    lln_measure ψ ∈ Set.extremePoints ENNReal
      (Miao.ErgodicTheory.invariantDistributions (lln_kernel P)) := by
  classical
  have := lln_isProbabilityMeasure hψ.1
  exact (Miao.ErgodicTheory.theorem_4_3_1 (lln_kernel P) (lln_isInvariant hP hψ)).1
    ((Miao.ErgodicTheory.theorem_4_3_1_iff_isErgodicMeasure (lln_kernel P)
      (lln_isInvariant hP hψ)).2 (lln_isErgodicMeasure hP hψ herg))

/-! ### Theorems 2.2.3 and 2.2.5 -/

omit [DecidableEq S] in
/-- **Theorem 2.2.3** (LS, p. 36), corrected: for a stationary chain `(P, ψ)`, with probability
one, `(1/T) Σ_{t<T} y_t` converges to `E[y₀ | 𝓘]`, the conditional expectation of `y₀ = ȳ'x₀`
given the σ-algebra `𝓘` of shift-invariant events of the path space. -/
theorem theorem_2_2_3 {P : Matrix S S ℝ} (hP : IsMarkov P) [IsMarkovKernel (lln_kernel P)]
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) (y : S → ℝ) :
    ∀ᵐ ω ∂Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ),
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, y (ω t)) atTop
        (𝓝 ((Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ))[
          fun ω => y (ω 0) | MeasurableSpace.invariants (Miao.ErgodicTheory.shift 1)] ω)) := by
  have := lln_isProbabilityMeasure hψ.1
  have := Miao.ErgodicTheory.isProbabilityMeasure_pathMeasure (lln_kernel P) (lln_measure ψ)
  have hmp : MeasurePreserving (Miao.ErgodicTheory.shift (X := S) 1)
      (Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ))
      (Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ)) :=
    ⟨Miao.ErgodicTheory.measurable_shift 1, (lln_isInvariant hP hψ).map_shift 1⟩
  have hfm : Measurable fun ω : ℕ → S => y (ω 0) :=
    (Measurable.of_discrete (f := y)).comp (measurable_pi_apply 0)
  have hfi : Integrable (fun ω : ℕ → S => y (ω 0))
      (Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ)) := by
    obtain ⟨C, hC⟩ : ∃ C, ∀ i, |y i| ≤ C :=
      ⟨∑ i, |y i|, fun i => Finset.single_le_sum (f := fun i => |y i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)⟩
    exact Integrable.of_bound hfm.aestronglyMeasurable C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  filter_upwards [Miao.ErgodicTheory.theorem_4_1_1 hmp hfm hfi] with ω hω
  refine hω.congr fun T => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Miao.ErgodicTheory.iterate_shift_one, Miao.ErgodicTheory.shift_apply, add_zero]

omit [DecidableEq S] in
/-- **Theorem 2.2.5** (LS, p. 38): for a stationary and ergodic chain `(P, ψ)` and every initial
state `x₀ = eᵢ` of positive probability, `(1/T) Σ_{t=1}^T y_t → E[y₀] = Σⱼ ψⱼȳⱼ` with probability
one. -/
theorem theorem_2_2_5 {P : Matrix S S ℝ} (hP : IsMarkov P) [IsMarkovKernel (lln_kernel P)]
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) (y : S → ℝ) (i : S)
    (hi : 0 < ψ i) :
    ∀ᵐ ω ∂Miao.ErgodicTheory.pathKernel (lln_kernel P) i,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, y (ω (t + 1))) atTop
        (𝓝 (∑ j, ψ j * y j)) := by
  classical
  have := lln_isProbabilityMeasure hψ.1
  obtain ⟨C, hC⟩ : ∃ C, ∀ i, |y i| ≤ C :=
    ⟨∑ i, |y i|, fun i => Finset.single_le_sum (f := fun i => |y i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)⟩
  have h := Miao.ErgodicTheory.theorem_4_3_2 (lln_kernel P) (lln_isInvariant hP hψ)
    (lln_extreme hP hψ herg) (Measurable.of_discrete (f := y)) hC
  rw [lln_integral hψ.1] at h
  exact lln_ae_pos h i hi

/-- The example of p. 36: for `P = I` with `ȳ = [10 0]'`, starting from state 1 the sample
average converges to `10`, and starting from state 2 to `0`, with probability one. -/
theorem lln_identity_paths [IsMarkovKernel (lln_kernel (1 : Matrix (Fin 2) (Fin 2) ℝ))] :
    (∀ᵐ ω ∂Miao.ErgodicTheory.pathKernel (lln_kernel (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ![(10 : ℝ), 0] (ω (t + 1)))
        atTop (𝓝 10)) ∧
    (∀ᵐ ω ∂Miao.ErgodicTheory.pathKernel (lln_kernel (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ![(10 : ℝ), 0] (ω (t + 1)))
        atTop (𝓝 0)) := by
  have hP : IsMarkov (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨fun i j => by by_cases h : i = j <;> simp [one_apply, h],
      fun i => by fin_cases i <;> simp [one_apply]⟩
  constructor
  · have h := theorem_2_2_5 hP (erg_identity_stationary zero_le_one le_rfl)
      ((erg_identity_ergodic_iff zero_le_one le_rfl).2 (Or.inr rfl)) ![10, 0] 0 (by simp)
    simpa [Fin.sum_univ_two] using h
  · have h := theorem_2_2_5 hP (erg_identity_stationary le_rfl zero_le_one)
      ((erg_identity_ergodic_iff le_rfl zero_le_one).2 (Or.inl rfl)) ![10, 0] 1 (by simp)
    simpa [Fin.sum_univ_two] using h

/-- Correction to Theorem 2.2.3 (LS, p. 36): for the swap chain and `ȳ = [1 0]'`, the
conditional expectation `E[y_s | x₀ = e₁] = (Pˢȳ)₁` alternates between `1` and `0`, so the
printed limit `E[y∞ | x₀]` does not exist. -/
theorem lln_swap_not_tendsto :
    ¬ ∃ L, Tendsto (fun s : ℕ => (erg_swap ^ s *ᵥ ![(1 : ℝ), 0]) 0) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hsq : erg_swap ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [erg_swap, sq, mul_apply, Fin.sum_univ_two]
  have hev : ∀ n, (erg_swap ^ (2 * n) *ᵥ ![(1 : ℝ), 0]) 0 = 1 := fun n => by
    rw [pow_mul, hsq, one_pow, one_mulVec]; simp
  have hodd : ∀ n, (erg_swap ^ (2 * n + 1) *ᵥ ![(1 : ℝ), 0]) 0 = 0 := fun n => by
    rw [pow_succ, pow_mul, hsq, one_pow, Matrix.one_mul]
    simp [erg_swap, mulVec, dotProduct]
  have hm1 : StrictMono fun n : ℕ => 2 * n := fun a b h => by simp only; omega
  have hm2 : StrictMono fun n : ℕ => 2 * n + 1 := fun a b h => by simp only; omega
  have h1 : Tendsto (fun n : ℕ => (erg_swap ^ (2 * n) *ᵥ ![(1 : ℝ), 0]) 0) atTop (𝓝 L) :=
    hL.comp hm1.tendsto_atTop
  have h2 : Tendsto (fun n : ℕ => (erg_swap ^ (2 * n + 1) *ᵥ ![(1 : ℝ), 0]) 0) atTop (𝓝 L) :=
    hL.comp hm2.tendsto_atTop
  simp only [hev] at h1
  simp only [hodd] at h2
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) h2
  linarith

/-! ### Theorem 2.3.1 -/

/-- **Theorem 2.3.1** (LS, p. 42): let `(P, μ)` be a stationary and ergodic Markov process on a
measurable state space and `y` a measurable function with `E|y| < ∞`. Then
`(1/T) Σ_{t<T} y(s_t) → Ey = ∫ y dμ` with probability one under the stationary path measure. -/
theorem theorem_2_3_1 {X : Type*} [MeasurableSpace X] (P : Kernel X X) [IsMarkovKernel P]
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Miao.ErgodicTheory.IsInvariant P μ)
    (herg : Miao.ErgodicTheory.IsErgodicMeasure P μ) {f : X → ℝ} (hf : Measurable f)
    (hfi : Integrable f μ) :
    ∀ᵐ ω ∂Miao.ErgodicTheory.pathMeasure P μ,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (ω t)) atTop
        (𝓝 (∫ x, f x ∂μ)) := by
  have := Miao.ErgodicTheory.isProbabilityMeasure_pathMeasure P μ
  have herg' := (Miao.ErgodicTheory.theorem_4_3_1_iff_isErgodicMeasure P hμ).2 herg
  have hmp : MeasurePreserving (Miao.ErgodicTheory.shift (X := X) 1)
      (Miao.ErgodicTheory.pathMeasure P μ) (Miao.ErgodicTheory.pathMeasure P μ) :=
    ⟨Miao.ErgodicTheory.measurable_shift 1, hμ.map_shift 1⟩
  have hFm : Measurable fun ω : ℕ → X => f (ω 0) := hf.comp (measurable_pi_apply 0)
  have hmap := Miao.ErgodicTheory.pathMeasure_map_zero P μ
  have hFi : Integrable (fun ω : ℕ → X => f (ω 0)) (Miao.ErgodicTheory.pathMeasure P μ) := by
    have := (integrable_map_measure (f := fun ω : ℕ → X => ω 0) (g := f)
      (by rw [hmap]; exact hf.aestronglyMeasurable) (measurable_pi_apply 0).aemeasurable).1
      (by rw [hmap]; exact hfi)
    exact this
  have hsm : AEStronglyMeasurable f
      (Measure.map (fun ω : ℕ → X => ω 0) (Miao.ErgodicTheory.pathMeasure P μ)) := by
    rw [hmap]; exact hf.aestronglyMeasurable
  have hE : ∫ ω, f (ω 0) ∂Miao.ErgodicTheory.pathMeasure P μ = ∫ x, f x ∂μ := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hsm, hmap]
  have h1 := Miao.ErgodicTheory.theorem_4_1_1_ergodic hmp herg' hFm hFi
  rw [hE] at h1
  filter_upwards [h1] with ω hω
  refine hω.congr fun T => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Miao.ErgodicTheory.iterate_shift_one, Miao.ErgodicTheory.shift_apply, add_zero]

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stochastic linear difference equations

Ljungqvist and Sargent (LS), §2.4–§2.4.4, pp. 42–49.

The state `x_{t+1} = Ax_t + Cw_{t+1}` (2.4.1) is Miao's model `var_Model` (copied into
`Miao.PartialInformation`): `x₀` square integrable and `ℱ₀`-measurable, and `w` a martingale
difference sequence with `E_tw_{t+1}w'_{t+1} = I`, i.e. **Assumption A2** (2.4.2). Moments are
`var_mean` (`Ex`) and `var_mom` (`EXY'`).

* Examples 1–3 (pp. 44): the second-order autoregression with a constant (`lss_example1`), the
  ARMA(1, 1) (`lss_example2`) and the fourth-order VAR in companion form (2.4.5)
  (`lss_example3`), as pathwise equivalences.
* Assumptions A1–A3: shocks independent of the past with mean `0` and identity covariance (the
  part of A1 that is used) satisfy A2 (`lss_A1_implies_A2`), and A2 implies the white noise A3
  (`lss_A2_implies_A3`).
* Definition 2.4.2 (`lss_IsStable`); the special form (2.4.6) (`lss_blockA`): its powers
  (`lss_block_pow`), the unit eigenvectors `(µ₁, 0)` (`lss_block_unit_eigvec`), `x_{1,t} = x_{1,0}`
  (`lss_block_first_const`) and `µ_t → (µ_{1,0}, 0)` (`lss_block_mean_tendsto`).
* First and second moments: (2.4.7) (`eq_2_4_7`), (2.4.8) (`eq_2_4_8`), the centred recursion
  (2.4.9) (`eq_2_4_9`), `Σ_{t+1} = AΣ_tA' + CC'` (`lss_cov_rec`), the Lyapunov equation (2.4.10)
  under Condition A1 (`eq_2_4_10`), the autocovariances (2.4.11) (`eq_2_4_11`) and their images
  (2.4.12) (`eq_2_4_12`); the table of §2.4.2: `E(x_t − E₀x_t)(x_t − E₀x_t)' =
  Σ_{h<t}AʰCC'A'ʰ` (`lss_table_cond_cov`).
* Impulse responses (§2.4.3): (2.4.14) (`eq_2_4_14`), (2.4.15) (`eq_2_4_15`), (2.4.16)
  (`eq_2_4_16`) and `hⱼ = AʲC` (`lss_impulse_response`).
* Prediction (§2.4.4): `E_tx_{t+j} = Aʲx_t` (2.4.17) (`eq_2_4_17`); the Neumann series for a
  stable matrix (`lss_neumann`) and the discounted forecast (2.4.18)
  `Σⱼ βʲGAʲx = G(I − βA)⁻¹x` (`eq_2_4_18`).

**Departures.** The book's Assumption A1 (i.i.d. Gaussian shocks) is used only through
independence of `w_{t+1}` from the past, mean zero and `Ew_{t+1}w'_{t+1} = I`, which is what
`lss_A1_implies_A2` assumes. That A3 does not imply A2 is Miao's `whiteNoise_not_mds`. The
moments are proved for Assumption A2 (Miao's model), not for the weaker A3. In the discounted
forecast (2.4.18) the conditional expectation is applied term by term to (2.4.17).
-/

namespace LS.TimeSeries

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Miao.PartialInformation

/-! ### Examples 1–3 (p. 44) -/

/-- **Example 1** (LS, p. 44): `z_{t+1} = α + ρ₁z_t + ρ₂z_{t−1} + w_{t+1}` in the form (2.4.3)
with state `[z_t z_{t−1} 1]'` (here `z_t` is `z (t + 1)`). -/
theorem lss_example1 (α ρ₁ ρ₂ : ℝ) (z w : ℕ → ℝ) :
    (∀ t, ![z (t + 2), z (t + 1), 1] =
      !![ρ₁, ρ₂, α; 1, 0, 0; 0, 0, 1] *ᵥ ![z (t + 1), z t, 1] + w (t + 1) • ![1, 0, 0]) ↔
      ∀ t, z (t + 2) = α + ρ₁ * z (t + 1) + ρ₂ * z t + w (t + 1) := by
  constructor
  · intro h t
    have := congrFun (h t) 0
    simp at this
    linarith
  · intro h t
    funext i
    fin_cases i <;> simp [h t]
    all_goals ring

/-- **Example 2** (LS, p. 44): `z_{t+1} = ρz_t + w_{t+1} + γw_t` in the form (2.4.3) with state
`[z_t w_t]'` and observation `z_t = [1 0]x_t`. -/
theorem lss_example2 (ρ γ : ℝ) (z w : ℕ → ℝ) :
    (∀ t, ![z (t + 1), w (t + 1)] = !![ρ, γ; 0, 0] *ᵥ ![z t, w t] + w (t + 1) • ![1, 1]) ↔
      ∀ t, z (t + 1) = ρ * z t + w (t + 1) + γ * w t := by
  constructor
  · intro h t
    have := congrFun (h t) 0
    simp at this
    linarith
  · intro h t
    funext i
    fin_cases i <;> simp [h t]
    all_goals ring

/-- The companion matrix of (2.4.5) for the fourth-order vector autoregression (2.4.4): block row
`0` is `[A₁ A₂ A₃ A₄]`, block row `a + 1` is the identity in block column `a`. -/
def lss_companion {n : Type*} [DecidableEq n] (A : Fin 4 → Matrix n n ℝ) :
    Matrix (Fin 4 × n) (Fin 4 × n) ℝ :=
  fun p q => if p.1 = 0 then A q.1 p.2 q.2 else if q.1.val + 1 = p.1.val ∧ p.2 = q.2 then 1 else 0

/-- **Example 3** (LS, p. 44): the VAR (2.4.4) `z_{t+1} = Σ_{j=1}^4 Aⱼz_{t+1−j} + C_yw_{t+1}` is
the first-order system (2.4.5) with state `[z_t z_{t−1} z_{t−2} z_{t−3}]'` (here `z_t` is
`z (t + 3)`). -/
theorem lss_example3 {n : Type*} [Fintype n] [DecidableEq n] (A : Fin 4 → Matrix n n ℝ)
    (z : ℕ → n → ℝ) (e : ℕ → n → ℝ) :
    (∀ t, (fun p : Fin 4 × n => z (t + 4 - p.1.val) p.2) =
      lss_companion A *ᵥ (fun p : Fin 4 × n => z (t + 3 - p.1.val) p.2) +
        fun p => if p.1 = 0 then e (t + 1) p.2 else 0) ↔
      ∀ t, z (t + 4) = ∑ j : Fin 4, A j *ᵥ z (t + 3 - j.val) + e (t + 1) := by
  have hrow : ∀ (t : ℕ) (a : Fin 4) (i : n), (lss_companion A *ᵥ
      (fun p : Fin 4 × n => z (t + 3 - p.1.val) p.2)) (a, i) =
      if a = 0 then (∑ j : Fin 4, A j *ᵥ z (t + 3 - j.val)) i
      else z (t + 3 - (a.val - 1)) i := by
    intro t a i
    simp only [mulVec, dotProduct, lss_companion, Fintype.sum_prod_type]
    by_cases ha : a = 0
    · simp only [ha, ite_true, Finset.sum_apply]
      rfl
    · simp only [ha, ite_false]
      rw [Finset.sum_eq_single ⟨a.val - 1, by omega⟩]
      · rw [Finset.sum_eq_single i]
        · have : (a.val - 1) + 1 = a.val := by have := Fin.pos_iff_ne_zero.2 ha; omega
          simp [this]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ¬ (b.val + 1 = a.val) := by
          intro h; apply hb; ext; simp; omega
        simp [this]
      · simp
  constructor
  · intro h t
    funext i
    have := congrFun (h t) (0, i)
    rw [Pi.add_apply, hrow] at this
    simpa using this
  · intro h t
    funext p
    obtain ⟨a, i⟩ := p
    rw [Pi.add_apply, hrow]
    by_cases ha : a = 0
    · subst ha
      simp [h t, Pi.add_apply]
    · simp only [ha, ite_false, add_zero]
      congr 1
      have := a.isLt
      have := Fin.pos_iff_ne_zero.2 ha
      omega

/-! ### Assumptions A1–A3 -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] in
/-- LS, p. 43: Assumption A1 implies Assumption A2. If each `w_{t+1}` is independent of the
information `ℱ_t`, has mean zero and `Ew_{t+1}w'_{t+1} = I` (as an i.i.d. `N(0, I)` sequence
does), then `E[w_{t+1} | ℱ_t] = 0` and `E[w_{t+1}w'_{t+1} | ℱ_t] = I` (2.4.2). -/
theorem lss_A1_implies_A2 [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {w : ℕ → Ω → k → ℝ}
    (hmem : ∀ t i, MemLp (fun ω => w t ω i) 2 μ) (hmeas : ∀ t i, Measurable[ℱ t] fun ω => w t ω i)
    (hind : ∀ t, Indep (MeasurableSpace.comap (w (t + 1)) MeasurableSpace.pi) (ℱ t) μ)
    (hmean : ∀ t i, ∫ ω, w (t + 1) ω i ∂μ = 0)
    (hvar : ∀ t i j, ∫ ω, w (t + 1) ω i * w (t + 1) ω j ∂μ = if i = j then 1 else 0) :
    var_ShockMDS μ ℱ w := by
  have hcoord : ∀ t i, Measurable[MeasurableSpace.comap (w (t + 1)) MeasurableSpace.pi]
      fun ω => w (t + 1) ω i := fun t i =>
    (measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl)
  have hle : ∀ t, MeasurableSpace.comap (w (t + 1)) MeasurableSpace.pi ≤ m0 := fun t =>
    (measurable_pi_iff.2 fun i => (hmeas (t + 1) i).mono (ℱ.le (t + 1)) le_rfl).comap_le
  refine ⟨hmem, hmeas, fun t i => ?_, fun t i j => ?_⟩
  · have h := condExp_indep_eq (hle t) (ℱ.le t) (hcoord t i).stronglyMeasurable (hind t)
    refine h.trans (Eventually.of_forall fun ω => ?_)
    simp [hmean t i]
  · have h := condExp_indep_eq (hle t) (ℱ.le t)
      ((hcoord t i).mul (hcoord t j)).stronglyMeasurable (hind t)
    refine h.trans (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    exact hvar t i j

omit [Fintype k] in
/-- LS, p. 43: Assumption A2 implies Assumption A3: the shocks are a white noise with
`Ew_{t+1} = 0`, `Ew_{t+1}w'_{s+1} = 0` (`s ≠ t`) and `Ew_{t+1}w'_{t+1} = I`. -/
theorem lss_A2_implies_A3 {ℱ : Filtration ℕ m0} [IsProbabilityMeasure μ] {w : ℕ → Ω → k → ℝ}
    (hw : var_ShockMDS μ ℱ w) : var_IsWhiteNoise μ (fun t => w (t + 1)) 1 :=
  mds_whiteNoise hw

/-! ### Definition 2.4.2 and the special form (2.4.6) -/

/-- **Definition 2.4.2** (LS, p. 45): a real square matrix is **stable** if all its eigenvalues
are strictly less than one in modulus. -/
def lss_IsStable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop :=
  IsStableMatrix (A.map Complex.ofRealHom)

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The transition matrix `[[1, 0], [0, Ã]]` of (2.4.6) (LS, p. 45), the first block being the
constant. -/
def lss_blockA (At : Matrix m m ℝ) : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ :=
  Matrix.fromBlocks 1 0 0 At

/-- LS, (2.4.6), p. 45: `Aᵗ = [[1, 0], [0, Ãᵗ]]`. -/
theorem lss_block_pow (At : Matrix m m ℝ) (t : ℕ) :
    lss_blockA At ^ t = Matrix.fromBlocks 1 0 0 (At ^ t) := by
  induction t with
  | zero => simp [lss_blockA, Matrix.fromBlocks_one]
  | succ t ih => rw [pow_succ, ih, lss_blockA, Matrix.fromBlocks_multiply]; simp [pow_succ]

/-- LS, p. 45: for stable `Ã`, `(A − I)µ = 0` iff `µ₂ = 0`: the unit eigenvectors of `A` are
`(µ₁, 0)` with `µ₁` arbitrary. -/
theorem lss_block_unit_eigvec {At : Matrix m m ℝ} (hA : lss_IsStable At)
    (v : Unit ⊕ m → ℝ) : (lss_blockA At - 1) *ᵥ v = 0 ↔ ∀ i, v (Sum.inr i) = 0 := by
  have hfix : ∀ u : m → ℝ, At *ᵥ u = u → u = 0 := by
    intro u hu
    have hpow : ∀ t, At ^ t *ᵥ u = u := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ← mulVec_mulVec, hu, ih]
    have h := tendsto_of_isStableMatrix At hA u
    simp only [hpow] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  rw [sub_mulVec, one_mulVec, sub_eq_zero]
  constructor
  · intro h i
    have h2 : At *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr := by
      funext j
      have := congrFun h (Sum.inr j)
      simpa [lss_blockA, Matrix.fromBlocks_mulVec] using this
    exact congrFun (hfix _ h2) i
  · intro h
    funext p
    rcases p with u | i
    · simp [lss_blockA, mulVec, dotProduct, h]
    · simp [lss_blockA, mulVec, dotProduct, h]

omit [DecidableEq k] in
omit [DecidableEq m] in
/-- LS, p. 45: the first equation of (2.4.6) gives `x_{1,t+1} = x_{1,t}`, hence
`x_{1,t} = x_{1,0}` for all `t`. -/
theorem lss_block_first_const {At : Matrix m m ℝ} {Ct : Matrix m k ℝ} {x : ℕ → Unit ⊕ m → ℝ}
    {w : ℕ → k → ℝ}
    (hx : ∀ t, x (t + 1) = lss_blockA At *ᵥ x t + Matrix.fromRows 0 Ct *ᵥ w (t + 1)) (t : ℕ) :
    x t (Sum.inl ()) = x 0 (Sum.inl ()) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hx t]
    simp [lss_blockA, Matrix.fromBlocks_mulVec, ih]

/-- LS, p. 46 (and footnote 6), under Condition A2: the means `µ_t = Aᵗµ₀` converge to the unit
eigenvector `(µ_{1,0}, 0)`. -/
theorem lss_block_mean_tendsto {At : Matrix m m ℝ} (hA : lss_IsStable At)
    (μ0 : Unit ⊕ m → ℝ) :
    Tendsto (fun t => lss_blockA At ^ t *ᵥ μ0) atTop
      (𝓝 (Sum.elim (fun u => μ0 (Sum.inl u)) 0)) := by
  have h := tendsto_of_isStableMatrix At hA (μ0 ∘ Sum.inr)
  rw [tendsto_pi_nhds]
  rintro (u | i)
  · simp [lss_block_pow, mulVec, dotProduct]
  · have hi := (continuous_apply i).tendsto _ |>.comp h
    simpa [lss_block_pow, mulVec, dotProduct, Function.comp_def] using hi

/-! ### First and second moments -/

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ℱ : Filtration ℕ m0} {A : Matrix n n ℝ} {C : Matrix n k ℝ} {x : ℕ → Ω → n → ℝ}
  {w : ℕ → Ω → k → ℝ}

omit [DecidableEq n] in
/-- LS, (2.4.7), p. 46: taking expectations of (2.4.1), `µ_{t+1} = Aµ_t`. -/
theorem eq_2_4_7 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (t : ℕ) :
    var_mean μ (x (t + 1)) = A *ᵥ var_mean μ (x t) :=
  var_mean_rec h t

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- LS, (2.4.8), p. 46: a stationary mean, `µ_{t+1} = µ_t = µ` with `µ_{t+1} = Aµ_t`, satisfies
`(I − A)µ = 0`. -/
theorem eq_2_4_8 [DecidableEq n] {μv : n → ℝ} (hμ : A *ᵥ μv = μv) : (1 - A) *ᵥ μv = 0 := by
  rw [sub_mulVec, one_mulVec, hμ, sub_self]

/-- The centred state `x_t − µ_t`. -/
noncomputable def lss_centred (μ : Measure Ω) (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → n → ℝ :=
  fun ω => x t ω - var_mean μ (x t)

omit [DecidableEq n] in
/-- LS, (2.4.9), p. 46: `x_{t+1} − µ_{t+1} = A(x_t − µ_t) + Cw_{t+1}`; the centred state is again
a solution of (2.4.1) with the same shocks. -/
theorem eq_2_4_9 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) :
    var_Model n μ ℱ A C (lss_centred μ x) w := by
  refine ⟨fun t ω => ?_, fun i => ?_, fun i => ?_, h.shock⟩
  · simp only [lss_centred, h.eq21 t ω, var_mean_rec h t, mulVec_sub]
    abel
  · exact (h.z0_memLp i).sub (memLp_const _)
  · exact (h.z0_meas i).sub measurable_const

/-- The covariance matrix `Σ_t = E(x_t − µ_t)(x_t − µ_t)'`. -/
noncomputable def lss_cov (μ : Measure Ω) (x : ℕ → Ω → n → ℝ) (t : ℕ) : Matrix n n ℝ :=
  var_mom μ (lss_centred μ x t) (lss_centred μ x t)

omit [DecidableEq n] in
/-- LS, p. 46: the covariance matrices obey `Σ_{t+1} = AΣ_tA' + CC'`. -/
theorem lss_cov_rec [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (t : ℕ) :
    lss_cov μ x (t + 1) = A * lss_cov μ x t * Aᵀ + C * Cᵀ :=
  var_mom_rec (eq_2_4_9 h) t

/-- LS, (2.4.10), p. 47, under Condition A1 (`A` stable): the discrete Lyapunov equation
`Σ∞ = AΣ∞A' + CC'` has exactly one solution, `Σⱼ AʲCC'A'ʲ`, and `Σ_t → Σ∞` from any initial
covariance. -/
theorem eq_2_4_10 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (hA : lss_IsStable A) :
    var_lyapMap A (C * Cᵀ) (var_lyapSol A (C * Cᵀ)) = var_lyapSol A (C * Cᵀ) ∧
      (∀ S, A * S * Aᵀ + C * Cᵀ = S → S = var_lyapSol A (C * Cᵀ)) ∧
      ∀ i j, Tendsto (fun t => lss_cov μ x t i j) atTop (𝓝 (var_lyapSol A (C * Cᵀ) i j)) :=
  ⟨lyap_fixed A hA _, fun S hS => lyap_unique A hA _ S hS,
    var_mom_tendsto (eq_2_4_9 h) hA⟩

/-- LS, (2.4.11), p. 47: the autocovariances `Σ_{t+j,t} = E(x_{t+j} − µ_{t+j})(x_t − µ_t)' =
AʲΣ_t`. -/
theorem eq_2_4_11 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (t j : ℕ) :
    var_mom μ (lss_centred μ x (t + j)) (lss_centred μ x t) = A ^ j * lss_cov μ x t :=
  var_autocov (eq_2_4_9 h) t j

/-- LS, (2.4.12), p. 47: for `y_t = Gx_t`,
`E(y_{t+j} − µ_{y,t+j})(y_t − µ_{y,t})' = GΣ_{t+j,t}G' = GAʲΣ_tG'`. -/
theorem eq_2_4_12 [IsProbabilityMeasure μ] {p : Type*} (h : var_Model n μ ℱ A C x w)
    (G : Matrix p n ℝ) (t j : ℕ) :
    var_mom μ (kf_app G (lss_centred μ x (t + j))) (kf_app G (lss_centred μ x t)) =
      G * (A ^ j * lss_cov μ x t) * Gᵀ := by
  classical
  have hc := eq_2_4_9 h
  rw [kf_mom_app_left (fun i => hc.z_memLp _ i) (kf_L2_app (fun i => hc.z_memLp _ i) G),
    kf_mom_app_right (fun i => hc.z_memLp _ i) (fun i => hc.z_memLp _ i), eq_2_4_11 h]
  simp only [Matrix.mul_assoc]

/-- LS, the table of §2.4.2, p. 48: when `x₀` is known (`Σ₀ = 0`),
`E(x_t − E₀x_t)(x_t − E₀x_t)' = Σ_{h<t} AʰCC'A'ʰ`. -/
theorem lss_table_cond_cov [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w)
    (h0 : lss_cov μ x 0 = 0) (t : ℕ) :
    lss_cov μ x t = ∑ j ∈ Finset.range t, A ^ j * (C * Cᵀ) * (A ^ j)ᵀ := by
  have := var_mom_iterate (eq_2_4_9 h) t
  rw [lss_cov, this]
  change (var_lyapMap A (C * Cᵀ))^[t] (lss_cov μ x 0) = _
  rw [h0, var_lyap_iterate]
  simp

/-! ### Impulse responses (§2.4.3) -/

omit [DecidableEq n] [DecidableEq k] in
/-- LS, (2.4.14), p. 48: iterating (2.4.1), `x_t = Aᵗx₀ + Σ_{j<t} AʲCw_{t−j}`. -/
theorem eq_2_4_14 [DecidableEq n] {x : ℕ → n → ℝ} {e : ℕ → k → ℝ}
    (hrec : ∀ t, x (t + 1) = A *ᵥ x t + C *ᵥ e (t + 1)) (t : ℕ) :
    x t = (A ^ t) *ᵥ x 0 + ∑ j ∈ Finset.range t, (A ^ j * C) *ᵥ e (t - j) := by
  simpa using var_ma_shift hrec 0 t

omit [DecidableEq k] in
/-- LS, (2.4.15), p. 48: `y_t = GAᵗx₀ + G Σ_{j<t} AʲCw_{t−j}`. -/
theorem eq_2_4_15 {p : Type*} {x : ℕ → n → ℝ} {e : ℕ → k → ℝ}
    (hrec : ∀ t, x (t + 1) = A *ᵥ x t + C *ᵥ e (t + 1)) (G : Matrix p n ℝ) (t : ℕ) :
    G *ᵥ x t = G *ᵥ ((A ^ t) *ᵥ x 0) + G *ᵥ ∑ j ∈ Finset.range t, (A ^ j * C) *ᵥ e (t - j) := by
  rw [eq_2_4_14 hrec t, mulVec_add]

/-- LS, (2.4.16), p. 49: when `x₀` is known, the `t`-step conditional covariance of `y_t = Gx_t`
is `G[Σ_{h<t} AʰCC'A'ʰ]G'`. -/
theorem eq_2_4_16 [IsProbabilityMeasure μ] {p : Type*} (h : var_Model n μ ℱ A C x w)
    (h0 : lss_cov μ x 0 = 0) (G : Matrix p n ℝ) (t : ℕ) :
    var_mom μ (kf_app G (lss_centred μ x t)) (kf_app G (lss_centred μ x t)) =
      G * (∑ j ∈ Finset.range t, A ^ j * (C * Cᵀ) * (A ^ j)ᵀ) * Gᵀ := by
  classical
  have := eq_2_4_12 h G t 0
  rw [pow_zero, Matrix.one_mul, lss_table_cond_cov h h0] at this
  simpa using this

omit [DecidableEq k] in
/-- LS, p. 48–49: the impulse response function. A shock `v` to `w_{s+1}` changes `x_{s+1+j}` by
`hⱼv = AʲCv` and leaves `x` unchanged before `s + 1`. -/
theorem lss_impulse_response {x x' : ℕ → n → ℝ} {e e' : ℕ → k → ℝ}
    (hrec : ∀ t, x (t + 1) = A *ᵥ x t + C *ᵥ e (t + 1))
    (hrec' : ∀ t, x' (t + 1) = A *ᵥ x' t + C *ᵥ e' (t + 1)) (h0 : x' 0 = x 0) (s : ℕ)
    (v : k → ℝ) (he : ∀ t, e' t = if t = s + 1 then e t + v else e t) :
    (∀ t ≤ s, x' t = x t) ∧ ∀ j, x' (s + 1 + j) - x (s + 1 + j) = (A ^ j * C) *ᵥ v :=
  var_impulse_response hrec hrec' h0 s v he

/-! ### Prediction (§2.4.4) -/

/-- LS, (2.4.17), p. 49: `E_tx_{t+j} = Aʲx_t`, where `E_t` conditions on `ℱ_t ⊇ σ(x_t, …, x₀)`. -/
theorem eq_2_4_17 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (t j : ℕ) (i : n) :
    μ[fun ω => x (t + j) ω i | ℱ t] =ᵐ[μ] fun ω => (A ^ j *ᵥ x t ω) i := by
  induction j generalizing i with
  | zero =>
    simp only [add_zero, pow_zero, one_mulVec]
    exact (condExp_of_stronglyMeasurable (ℱ.le t) (h.z_meas t i).stronglyMeasurable
      ((h.z_memLp t i).integrable one_le_two)).eventuallyEq
  | succ j ih =>
    have hrec : (fun ω => x (t + (j + 1)) ω i) =
        ∑ c, (fun ω => A i c * x (t + j) ω c) + ∑ l, fun ω => C i l * w (t + j + 1) ω l := by
      funext ω
      rw [← Nat.add_assoc, h.eq21]
      simp [mulVec, dotProduct, Finset.sum_apply]
    rw [hrec]
    have hx : ∀ c, Integrable (fun ω => A i c * x (t + j) ω c) μ := fun c =>
      ((h.z_memLp (t + j) c).integrable one_le_two).const_mul _
    have hw : ∀ l, Integrable (fun ω => C i l * w (t + j + 1) ω l) μ := fun l =>
      ((h.shock.memLp (t + j + 1) l).integrable one_le_two).const_mul _
    refine (condExp_add (integrable_finsetSum' _ fun c _ => hx c)
      (integrable_finsetSum' _ fun l _ => hw l) _).trans ?_
    have h1 := condExp_finsetSum (s := Finset.univ) (fun c _ => hx c) (ℱ t)
    have h2 := condExp_finsetSum (s := Finset.univ) (fun l _ => hw l) (ℱ t)
    have hc : ∀ c, μ[fun ω => A i c * x (t + j) ω c | ℱ t] =ᵐ[μ]
        fun ω => A i c * (A ^ j *ᵥ x t ω) c := fun c => by
      have := condExp_smul (μ := μ) (A i c) (fun ω => x (t + j) ω c) (ℱ t)
      have e : (A i c • fun ω => x (t + j) ω c) = fun ω => A i c * x (t + j) ω c := by
        funext ω; simp
      rw [e] at this
      refine this.trans ?_
      filter_upwards [ih c] with ω hω
      simp only [Pi.smul_apply, smul_eq_mul, hω]
    have hl : ∀ l, μ[fun ω => C i l * w (t + j + 1) ω l | ℱ t] =ᵐ[μ] 0 := fun l => by
      have := condExp_smul (μ := μ) (C i l) (fun ω => w (t + j + 1) ω l) (ℱ t)
      have e : (C i l • fun ω => w (t + j + 1) ω l) = fun ω => C i l * w (t + j + 1) ω l := by
        funext ω; simp
      rw [e] at this
      refine this.trans ?_
      have htower := condExp_condExp_of_le (μ := μ) (f := fun ω => w (t + j + 1) ω l)
        (ℱ.mono (Nat.le_add_right t j)) (ℱ.le (t + j))
      have hz : μ[μ[fun ω => w (t + j + 1) ω l | ℱ (t + j)] | ℱ t] =ᵐ[μ] 0 := by
        refine (condExp_congr_ae (h.shock.mds (t + j) l)).trans ?_
        rw [condExp_zero]
      filter_upwards [htower.symm.trans hz] with ω hω
      simp [hω]
    have hsum1 : (∑ c, μ[fun ω => A i c * x (t + j) ω c | ℱ t]) =ᵐ[μ]
        ∑ c, fun ω => A i c * (A ^ j *ᵥ x t ω) c := by
      have := fun c => hc c
      filter_upwards [Filter.eventually_all.2 this] with ω hω
      simp only [Finset.sum_apply, hω]
    have hsum2 : (∑ l, μ[fun ω => C i l * w (t + j + 1) ω l | ℱ t]) =ᵐ[μ] 0 := by
      filter_upwards [Filter.eventually_all.2 hl] with ω hω
      simp only [Finset.sum_apply, hω, Pi.zero_apply, Finset.sum_const_zero]
    filter_upwards [h1, h2, hsum1, hsum2] with ω e1 e2 e3 e4
    rw [Pi.add_apply, e1, e2, e3, e4]
    simp only [Finset.sum_apply, Pi.zero_apply, add_zero]
    rw [pow_succ', ← mulVec_mulVec]
    rfl

omit [DecidableEq k] in
/-- The Neumann series of a stable matrix: `I − M` is invertible and `Σⱼ Mʲv = (I − M)⁻¹v`. -/
theorem lss_neumann {M : Matrix n n ℝ} (hM : lss_IsStable M) (v : n → ℝ) :
    IsUnit (1 - M) ∧ HasSum (fun j : ℕ => M ^ j *ᵥ v) ((1 - M)⁻¹ *ᵥ v) := by
  obtain ⟨K, a, ha0, ha1, hK, hd⟩ := hasGeomDecay_of_isStableMatrix M hM
  have hsum : Summable fun j : ℕ => M ^ j *ᵥ v :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one ha0 ha1).mul_left (K * ‖v‖))
      fun j => by
        refine (hd j v).trans (le_of_eq ?_)
        ring
  have hunit : IsUnit (1 - M) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u u' huu
    have hd0 : M *ᵥ (u - u') = u - u' := by
      have : (1 - M) *ᵥ (u - u') = 0 := by rw [mulVec_sub, huu, sub_self]
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
      exact this.symm
    have hpow : ∀ t, M ^ t *ᵥ (u - u') = u - u' := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ← mulVec_mulVec, hd0, ih]
    have h := tendsto_of_isStableMatrix M hM (u - u')
    simp only [hpow] at h
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h)
  refine ⟨hunit, ?_⟩
  have hfix : (1 - M) *ᵥ ∑' j : ℕ, M ^ j *ᵥ v = v := by
    let L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - M))
    have hL : ∀ u, L u = (1 - M) *ᵥ u := fun u => rfl
    rw [← hL, L.map_tsum hsum]
    simp only [hL, sub_mulVec, one_mulVec]
    have hs' : Summable fun j : ℕ => M ^ (j + 1) *ᵥ v := (summable_nat_add_iff 1).2 hsum
    have hterm : ∀ j : ℕ, M ^ j *ᵥ v - M *ᵥ (M ^ j *ᵥ v) = M ^ j *ᵥ v - M ^ (j + 1) *ᵥ v :=
      fun j => by rw [mulVec_mulVec, ← pow_succ']
    simp only [hterm]
    rw [hsum.tsum_sub hs', hsum.tsum_eq_zero_add]
    simp
  have hinv : ∑' j : ℕ, M ^ j *ᵥ v = (1 - M)⁻¹ *ᵥ v := by
    calc ∑' j : ℕ, M ^ j *ᵥ v = (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ ∑' j : ℕ, M ^ j *ᵥ v) := by
          rw [mulVec_mulVec,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit), one_mulVec]
      _ = (1 - M)⁻¹ *ᵥ v := by rw [hfix]
  rw [← hinv]
  exact hsum.hasSum

omit [DecidableEq k] in
/-- LS, (2.4.18), p. 49: if `βA` is stable, `Σⱼ βʲ GAʲx = G(I − βA)⁻¹x`; with (2.4.17),
`E_t Σⱼ βʲy_{t+j} = G(I − βA)⁻¹x_t`. -/
theorem eq_2_4_18 {p : Type*} {β : ℝ} (hβA : lss_IsStable (β • A))
    (G : Matrix p n ℝ) (v : n → ℝ) :
    HasSum (fun j : ℕ => β ^ j • (G *ᵥ (A ^ j *ᵥ v))) (G *ᵥ ((1 - β • A)⁻¹ *ᵥ v)) := by
  classical
  have h := (lss_neumann hβA v).2
  have hG := h.map (Matrix.mulVecLin G) (Matrix.mulVecLin G).continuous_of_finiteDimensional
  refine hG.congr_fun fun j => ?_
  simp [smul_pow, smul_mulVec]

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Geometric sums of quadratic forms, asset pricing and policy evaluation

Ljungqvist and Sargent (LS), §2.4.5, pp. 50–53.

The shock `w` is a square-integrable random vector with `Ew = 0` and `Eww' = I` (Assumption A3
at one date).

* The expectation of a quadratic form in `a + Cw` (`qs_mom_affine`, `qs_quad_expect`):
  `E(a + Cw)'ν(a + Cw) = a'νa + tr(νCC')`, the computation of footnote 8 (`qs_fn8`).
* The guess-and-verify step (2.4.19)–(2.4.20) (`eq_2_4_19_20`): if `ν = Y + βA'νA` and
  `σ = βσ + β tr(νCC')`, then `α(x) = x'νx + σ` satisfies `α(x) = x'Yx + βEα(Ax + Cw)`;
  `σ = β(1 − β)⁻¹ tr(νCC')` (`qs_sigma`), and the Lyapunov equation for `ν` has a unique solution
  when `√β A'` is stable (`qs_nu_unique`).
* Asset pricing (2.4.21) (`qs_asset_pricing`): `z_ty_t = x_t'(H'G)x_t`, and the risk premium `σ`
  vanishes when `C = 0` (`qs_risk_premium_zero`).
* Evaluation of a fixed rule (2.4.22)–(2.4.26) (`eq_2_4_23`, `eq_2_4_25`).
* The one-period deviation (2.4.27)–(2.4.29): completing the square (`qs_complete_square`),
  `u₀ = −F₁x₀` maximises (2.4.27) when `Q + βB'P₀B` is positive definite (`eq_2_4_28`).
* Howard's iteration (2.4.30) and the Riccati iteration (2.4.31) (`qs_howard_step`,
  `qs_riccati_step`): at a fixed point of (2.4.30) the rule is not improved by a one-period
  deviation (`qs_howard_no_deviation`) and `P` solves the algebraic Riccati equation
  (`qs_howard_fixed_riccati`), which is also the fixed-point equation of (2.4.31)
  (`qs_riccati_fixed`).

**Departures.** The book's `ν` solves the Lyapunov equation `ν = Y + βA'νA` "by one of several
algorithms"; existence and uniqueness are proved here when `√βA'` is stable. The claim of
footnote 10 that a rule with no profitable one-period deviation is optimal is Chapter 4's policy
improvement theorem and is not proved here.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory
open Miao.PartialInformation

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-! ### The expectation of a quadratic form -/

omit [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] in
/-- `u'(M'v) = (Mu)'v`. -/
theorem qs_dot_transpose {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) (u : q → ℝ)
    (v : p → ℝ) : u ⬝ᵥ (Mᵀ *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq n] in
omit [Fintype n] in
/-- The second moments of `a + Cw` for a white-noise vector `w` (`Ew = 0`, `Eww' = I`):
`E(a + Cw)(a + Cw)' = aa' + CC'`. -/
theorem qs_mom_affine [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) (a : n → ℝ) (C : Matrix n k ℝ) :
    var_mom μ (fun ω => a + C *ᵥ w ω) (fun ω => a + C *ᵥ w ω) = vecMulVec a a + C * Cᵀ := by
  have ha : kf_L2 μ (fun _ : Ω => a) := kf_L2_const a
  have hCw : kf_L2 μ (kf_app C w) := kf_L2_app hw C
  have e : (fun ω => a + C *ᵥ w ω) = (fun _ : Ω => a) + kf_app C w := rfl
  have hwa : var_mom μ (fun _ : Ω => a) w = 0 := by
    rw [kf_mom_const_left, hmean]
    ext i j; simp
  have haa : var_mom μ (fun _ : Ω => a) (fun _ => a) = vecMulVec a a := by
    rw [kf_mom_const_left, kf_mean_const]
    ext i j; simp [vecMulVec]
  rw [e, kf_mom_add_left ha hCw (kf_L2_add ha hCw), kf_mom_add_right ha hCw ha,
    kf_mom_add_right ha hCw hCw, kf_mom_app_left hw ha C, kf_mom_app_left hw hCw C,
    kf_mom_app_right hw hw C, kf_mom_app_right hw ha C, hvar, hwa,
    kf_mom_transpose (fun _ : Ω => a) w, hwa, haa]
  simp

omit [DecidableEq n] in
/-- LS, (2.4.19)–(2.4.20) and footnote 8, p. 50: `E(a + Cw)'ν(a + Cw) = a'νa + tr(νCC')` for a
white-noise vector `w`. -/
theorem qs_quad_expect [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) (a : n → ℝ) (C : Matrix n k ℝ)
    (ν : Matrix n n ℝ) :
    ∫ ω, (a + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (a + C *ᵥ w ω)) ∂μ = a ⬝ᵥ (ν *ᵥ a) + trace (ν * (C * Cᵀ)) := by
  have hz : kf_L2 μ (fun ω => a + C *ᵥ w ω) := kf_L2_add (kf_L2_const a) (kf_L2_app hw C)
  have hij : ∀ i j, Integrable (fun ω => (a + C *ᵥ w ω) i * (a + C *ᵥ w ω) j) μ :=
    fun i j => (hz i).integrable_mul (hz j)
  have hM := qs_mom_affine hw hmean hvar a C
  have hexp : (fun ω => (a + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (a + C *ᵥ w ω))) =
      fun ω => ∑ i, ∑ j, ν i j * ((a + C *ᵥ w ω) i * (a + C *ᵥ w ω) j) := by
    funext ω
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i, ∫ ω, ∑ j, ν i j * ((a + C *ᵥ w ω) i * (a + C *ᵥ w ω) j) ∂μ =
      ∑ j, ν i j * (vecMulVec a a + C * Cᵀ) i j := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hij i j).const_mul (ν i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← hM]
    rfl
  rw [hexp, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hij i j).const_mul (ν i j)]
  simp only [hi]
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, trace, diag, mul_apply,
    vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum, transpose_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq n] [DecidableEq k] in
/-- LS, footnote 8, p. 50: the quadratic form is a trace, `x'νx = tr(νxx')`; with `x = Cw` and
`trace AB = trace BA`, `E(w'C'νCw) = tr(νC(Eww')C')`. -/
theorem qs_fn8 (ν : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (ν *ᵥ x) = trace (ν * vecMulVec x x) := by
  simp only [trace, diag, mul_apply, dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### (2.4.19)–(2.4.20) -/

omit [DecidableEq n] in
/-- LS, (2.4.19)–(2.4.20), p. 50 (guess and verify): if `ν = Y + βA'νA` and
`σ = βσ + β tr(νCC')`, then `α(x) = x'νx + σ` satisfies `α(x) = x'Yx + βEα(Ax + Cw)`, the
recursion that defines `α_t = E_t Σⱼ βʲx'_{t+j}Yx_{t+j}`. -/
theorem eq_2_4_19_20 [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) {A Y ν : Matrix n n ℝ}
    {C : Matrix n k ℝ} {β σ : ℝ} (hν : ν = Y + β • (Aᵀ * ν * A))
    (hσ : σ = β * σ + β * trace (ν * (C * Cᵀ))) (x : n → ℝ) :
    x ⬝ᵥ (ν *ᵥ x) + σ = x ⬝ᵥ (Y *ᵥ x) +
      β * ∫ ω, ((A *ᵥ x + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (A *ᵥ x + C *ᵥ w ω)) + σ) ∂μ := by
  have hz : kf_L2 μ (fun ω => A *ᵥ x + C *ᵥ w ω) := kf_L2_add (kf_L2_const _) (kf_L2_app hw C)
  have hint : Integrable (fun ω => (A *ᵥ x + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (A *ᵥ x + C *ᵥ w ω))) μ := by
    have : (fun ω => (A *ᵥ x + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (A *ᵥ x + C *ᵥ w ω))) =
        fun ω => ∑ i, ∑ j, ν i j * ((A *ᵥ x + C *ᵥ w ω) i * (A *ᵥ x + C *ᵥ w ω) j) := by
      funext ω
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hz i).integrable_mul (hz j)).const_mul _
  rw [integral_add hint (integrable_const σ), qs_quad_expect hw hmean hvar, integral_const]
  simp only [probReal_univ, one_smul]
  have hq : (A *ᵥ x) ⬝ᵥ (ν *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * ν * A) *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, qs_dot_transpose]
  conv_lhs => rw [hν, hσ]
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hq, smul_eq_mul]
  ring

/-- LS, (2.4.20), p. 50: the second equation gives `σ = β(1 − β)⁻¹ tr(νCC')`. -/
theorem qs_sigma {β σ τ : ℝ} (hβ : β < 1) (hσ : σ = β * σ + β * τ) : σ = β / (1 - β) * τ := by
  have h1 : 1 - β ≠ 0 := by linarith
  field_simp
  linarith

omit [DecidableEq k] in
/-- LS, (2.4.20), p. 50: if `√β A'` is stable, the discrete Lyapunov equation `ν = Y + βA'νA`
has exactly one solution. -/
theorem qs_nu_unique {A Y : Matrix n n ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hA : lss_IsStable (Real.sqrt β • Aᵀ)) :
    ∃! ν : Matrix n n ℝ, ν = Y + β • (Aᵀ * ν * A) := by
  have key : ∀ ν : Matrix n n ℝ, var_lyapMap (Real.sqrt β • Aᵀ) Y ν = β • (Aᵀ * ν * A) + Y := by
    intro ν
    simp only [var_lyapMap, transpose_smul, transpose_transpose, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    rw [← sq, Real.sq_sqrt hβ]
  refine ⟨var_lyapSol (Real.sqrt β • Aᵀ) Y, ?_, fun ν hν => ?_⟩
  · change var_lyapSol _ Y = Y + β • (Aᵀ * var_lyapSol _ Y * A)
    have := lyap_fixed _ hA Y
    rw [key] at this
    rw [add_comm]; exact this.symm
  · exact lyap_unique _ hA Y ν (by rw [key, add_comm]; exact hν.symm)

/-! ### Asset pricing (§2.4.5.1) -/

omit [Fintype n] [DecidableEq n] in
/-- LS, (2.4.21), p. 51: with payout `y_t = Gx_t` and discount factor `z_t = Hx_t`,
`z_ty_t = x_t'(H'G)x_t`, so the price is (2.4.19) with `Y = H'G`. -/
theorem qs_asset_pricing [Fintype n] (h g x : n → ℝ) :
    (h ⬝ᵥ x) * (g ⬝ᵥ x) = x ⬝ᵥ (vecMulVec h g *ᵥ x) := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype n] [DecidableEq n] [DecidableEq k] in
/-- LS, p. 51: the term `σ` (a risk premium) is zero when `C = 0`. -/
theorem qs_risk_premium_zero [Fintype n] {ν : Matrix n n ℝ} {β σ : ℝ} (hβ : β < 1)
    (hσ : σ = β * σ + β * trace (ν * ((0 : Matrix n k ℝ) * (0 : Matrix n k ℝ)ᵀ))) : σ = 0 := by
  simp only [Matrix.zero_mul, trace_zero, mul_zero, add_zero] at hσ
  have : (1 - β) * σ = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (by linarith)

/-! ### Evaluation of a decision rule (§2.4.5.2) -/

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- LS, (2.4.22)–(2.4.23), p. 51: under `u_t = −F₀x_t`, `x_{t+1} = A°x_t + Cw_{t+1}` with
`A° = A − BF₀`, and the period payoff is `x'(R + F₀'QF₀)x`. -/
theorem eq_2_4_23 (A : Matrix n n ℝ) (B : Matrix n m ℝ) (F0 : Matrix m n ℝ) (R : Matrix n n ℝ)
    (Q : Matrix m m ℝ) (x : n → ℝ) :
    A *ᵥ x + B *ᵥ (-(F0 *ᵥ x)) = (A - B * F0) *ᵥ x ∧
      x ⬝ᵥ (R *ᵥ x) + (-(F0 *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(F0 *ᵥ x))) =
        x ⬝ᵥ ((R + F0ᵀ * Q * F0) *ᵥ x) := by
  constructor
  · rw [mulVec_neg, sub_mulVec, ← mulVec_mulVec]; abel
  · rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, add_mulVec, dotProduct_add,
      ← mulVec_mulVec, ← mulVec_mulVec, qs_dot_transpose]

omit [DecidableEq n] [DecidableEq m] in
/-- LS, (2.4.24)–(2.4.26), p. 52: if `P₀ = R + F₀'QF₀ + β(A − BF₀)'P₀(A − BF₀)` (2.4.25) and
`σ = βσ + β tr(P₀CC')`, then `v(x) = −x'P₀x − σ` satisfies
`v(x) = −(x'Rx + u'Qu) + βEv(Ax + Bu + Cw)` with `u = −F₀x`: `v` is the value of following
`u_t = −F₀x_t` forever. -/
theorem eq_2_4_25 [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) {A R P0 : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {F0 : Matrix m n ℝ} {C : Matrix n k ℝ} {β σ : ℝ}
    (hP : P0 = R + F0ᵀ * Q * F0 + β • ((A - B * F0)ᵀ * P0 * (A - B * F0)))
    (hσ : σ = β * σ + β * trace (P0 * (C * Cᵀ))) (x : n → ℝ) :
    -(x ⬝ᵥ (P0 *ᵥ x)) - σ =
      -(x ⬝ᵥ (R *ᵥ x) + (-(F0 *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(F0 *ᵥ x)))) + β * ∫ ω,
        (-((A *ᵥ x + B *ᵥ (-(F0 *ᵥ x)) + C *ᵥ w ω) ⬝ᵥ
          (P0 *ᵥ (A *ᵥ x + B *ᵥ (-(F0 *ᵥ x)) + C *ᵥ w ω))) - σ) ∂μ := by
  have h := eq_2_4_19_20 hw hmean hvar (A := A - B * F0) (Y := R + F0ᵀ * Q * F0) (ν := P0)
    (C := C) (β := β) (σ := σ) hP hσ x
  obtain ⟨h1, h2⟩ := eq_2_4_23 A B F0 R Q x
  rw [h1, h2]
  have hint : Integrable (fun ω => ((A - B * F0) *ᵥ x + C *ᵥ w ω) ⬝ᵥ
      (P0 *ᵥ ((A - B * F0) *ᵥ x + C *ᵥ w ω)) + σ) μ := by
    by_contra hni
    rw [integral_undef hni, mul_zero, add_zero] at h
    have hz : kf_L2 μ (fun ω => (A - B * F0) *ᵥ x + C *ᵥ w ω) :=
      kf_L2_add (kf_L2_const _) (kf_L2_app hw C)
    apply hni
    have : (fun ω => ((A - B * F0) *ᵥ x + C *ᵥ w ω) ⬝ᵥ
        (P0 *ᵥ ((A - B * F0) *ᵥ x + C *ᵥ w ω)) + σ) =
        fun ω => (∑ i, ∑ j, P0 i j * (((A - B * F0) *ᵥ x + C *ᵥ w ω) i *
          ((A - B * F0) *ᵥ x + C *ᵥ w ω) j)) + σ := by
      funext ω
      simp only [dotProduct, mulVec, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hz i).integrable_mul (hz j)).const_mul _).add (integrable_const σ)
  have hneg : (fun ω => -(((A - B * F0) *ᵥ x + C *ᵥ w ω) ⬝ᵥ
      (P0 *ᵥ ((A - B * F0) *ᵥ x + C *ᵥ w ω))) - σ) =
      fun ω => -((((A - B * F0) *ᵥ x + C *ᵥ w ω) ⬝ᵥ
        (P0 *ᵥ ((A - B * F0) *ᵥ x + C *ᵥ w ω))) + σ) := by
    funext ω; ring
  rw [hneg, integral_neg]
  linarith

/-! ### The one-period deviation (2.4.27)–(2.4.29) -/

omit [DecidableEq m] in
/-- Completing the square: for symmetric invertible `M`, `f(u) = u'Mu + 2u'b` satisfies
`f(u) − f(−M⁻¹b) = (u + M⁻¹b)'M(u + M⁻¹b)`. -/
theorem qs_complete_square [DecidableEq m] {M : Matrix m m ℝ} (hMs : Mᵀ = M)
    (hM : IsUnit M.det) (b u : m → ℝ) :
    u ⬝ᵥ (M *ᵥ u) + 2 * (u ⬝ᵥ b) -
        ((-(M⁻¹ *ᵥ b)) ⬝ᵥ (M *ᵥ (-(M⁻¹ *ᵥ b))) + 2 * ((-(M⁻¹ *ᵥ b)) ⬝ᵥ b)) =
      (u + M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (u + M⁻¹ *ᵥ b)) := by
  have hMs' : M *ᵥ (M⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, one_mulVec]
  have hsym : ∀ v z : m → ℝ, v ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ (M *ᵥ v) := by
    intro v z
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
  set s := M⁻¹ *ᵥ b
  have e1 : u ⬝ᵥ (M *ᵥ s) = u ⬝ᵥ b := by rw [hMs']
  have e2 : s ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ b := by rw [← hsym, e1]
  have e3 : s ⬝ᵥ (M *ᵥ s) = s ⬝ᵥ b := by rw [hMs']
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, e1, e2, e3, mulVec_neg,
    dotProduct_neg, neg_dotProduct, neg_neg, neg_dotProduct, hMs', dotProduct_comm s b]
  ring

omit [DecidableEq n] in
/-- LS, (2.4.27)–(2.4.29), p. 52: if `P₀` and `Q` are symmetric and `M = Q + βB'P₀B` is positive
definite, then `u₀ = −F₁x₀` with `F₁ = β(Q + βB'P₀B)⁻¹B'P₀A` minimises
`u'Qu + β(Ax₀ + Bu)'P₀(Ax₀ + Bu)`, i.e. maximises the criterion (2.4.27), whose remaining terms
`x₀'Rx₀ + β tr(P₀CC') + βσ` do not depend on `u`. -/
theorem eq_2_4_28 {A P0 : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {β : ℝ}
    (hP0 : P0ᵀ = P0) (hQ : Qᵀ = Q) (hM : (Q + β • (Bᵀ * P0 * B)).PosDef)
    (x0 : n → ℝ) (v : m → ℝ) :
    let F1 := β • ((Q + β • (Bᵀ * P0 * B))⁻¹ * Bᵀ * P0 * A)
    (-(F1 *ᵥ x0)) ⬝ᵥ (Q *ᵥ (-(F1 *ᵥ x0))) +
        β * ((A *ᵥ x0 + B *ᵥ (-(F1 *ᵥ x0))) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0 + B *ᵥ (-(F1 *ᵥ x0))))) ≤
      v ⬝ᵥ (Q *ᵥ v) + β * ((A *ᵥ x0 + B *ᵥ v) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0 + B *ᵥ v))) := by
  intro F1
  set M := Q + β • (Bᵀ * P0 * B) with hMdef
  set b := β • (Bᵀ *ᵥ (P0 *ᵥ (A *ᵥ x0))) with hb
  have hMs : Mᵀ = M := by
    simp only [hMdef, transpose_add, transpose_smul, transpose_mul, transpose_transpose, hQ,
      hP0, Matrix.mul_assoc]
  have hdet : IsUnit M.det := hM.isUnit.map Matrix.detMonoidHom
  have hF1 : F1 *ᵥ x0 = M⁻¹ *ᵥ b := by
    simp only [F1, hb, hMdef, smul_mulVec, mulVec_smul, ← mulVec_mulVec]
  -- the objective as `f(u) + const`
  have hobj : ∀ u : m → ℝ, u ⬝ᵥ (Q *ᵥ u) + β * ((A *ᵥ x0 + B *ᵥ u) ⬝ᵥ
      (P0 *ᵥ (A *ᵥ x0 + B *ᵥ u))) = u ⬝ᵥ (M *ᵥ u) + 2 * (u ⬝ᵥ b) +
        β * ((A *ᵥ x0) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0))) := by
    intro u
    have hs : (A *ᵥ x0) ⬝ᵥ (P0 *ᵥ (B *ᵥ u)) = (B *ᵥ u) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP0, dotProduct_comm]
    have hBu : (B *ᵥ u) ⬝ᵥ (P0 *ᵥ (B *ᵥ u)) = u ⬝ᵥ ((Bᵀ * P0 * B) *ᵥ u) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, qs_dot_transpose]
    have hBu2 : (B *ᵥ u) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0)) = u ⬝ᵥ (Bᵀ *ᵥ (P0 *ᵥ (A *ᵥ x0))) := by
      rw [qs_dot_transpose]
    simp only [hMdef, hb, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, mulVec_add,
      add_dotProduct, hs, hBu, hBu2, smul_eq_mul]
    ring
  rw [hobj, hobj, hF1]
  have hsq := qs_complete_square hMs hdet b v
  have hpos : 0 ≤ (v + M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (v + M⁻¹ *ᵥ b)) :=
    hM.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-! ### Howard's iteration (2.4.30) and the Riccati iteration (2.4.31) -/

/-- One step of Howard's iteration (2.4.30) (LS, p. 52): the new rule
`F' = β(Q + βB'PB)⁻¹B'PA`. -/
noncomputable def qs_howard_step (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (β : ℝ) (P : Matrix n n ℝ) : Matrix m n ℝ :=
  β • ((Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A)

/-- The Riccati iteration (2.4.31) (LS, p. 53): `P_{j+1} = R + F_j'QF_j +
β(A − BF_j)'P_j(A − BF_j)` with `F_j = β(Q + βB'P_jB)⁻¹B'P_jA`. -/
noncomputable def qs_riccati_step (A R : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (β : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  R + (qs_howard_step A B Q β P)ᵀ * Q * qs_howard_step A B Q β P +
    β • ((A - B * qs_howard_step A B Q β P)ᵀ * P * (A - B * qs_howard_step A B Q β P))

omit [DecidableEq n] in
/-- LS, p. 53: at a fixed point of Howard's iteration (2.4.30), `F = β(Q + βB'PB)⁻¹B'PA`: there
is no value-increasing one-period deviation from `u_t = −Fx_t` (by (2.4.28), the best
one-period deviation is `F₁ = F`). -/
theorem qs_howard_no_deviation {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {β : ℝ} {P : Matrix n n ℝ} {F : Matrix m n ℝ} (hF : F = qs_howard_step A B Q β P) :
    β • ((Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A) = F :=
  hF.symm

omit [DecidableEq n] in
omit [DecidableEq m] in
/-- LS, (2.4.30)–(2.4.31), p. 53: if `(Q + βB'PB)F = βB'PA`, then
`R + F'QF + β(A − BF)'P(A − BF) = R + βA'PA − βA'PBF`. -/
theorem qs_lyap_at_gain {A R P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {β : ℝ} {F : Matrix m n ℝ} (hF : (Q + β • (Bᵀ * P * B)) * F = β • (Bᵀ * P * A)) :
    R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F)) =
      R + β • (Aᵀ * P * A) - β • (Aᵀ * P * B * F) := by
  have h2 : Fᵀ * ((Q + β • (Bᵀ * P * B)) * F) = Fᵀ * (β • (Bᵀ * P * A)) := by rw [hF]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at h2
  simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
    Matrix.mul_assoc] at h2 ⊢
  have e : Fᵀ * (Q * F) = β • (Fᵀ * (Bᵀ * (P * A))) - β • (Fᵀ * (Bᵀ * (P * (B * F)))) := by
    rw [← h2]; abel
  rw [e]
  abel

omit [DecidableEq n] in
/-- LS, p. 53: at a fixed point `(P, F)` of Howard's iteration (2.4.30), with `Q + βB'PB`
invertible, `P` solves the algebraic Riccati equation
`P = R + βA'PA − β²A'PB(Q + βB'PB)⁻¹B'PA`. -/
theorem qs_howard_fixed_riccati {A R P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {β : ℝ} {F : Matrix m n ℝ} (hinv : IsUnit (Q + β • (Bᵀ * P * B)).det)
    (hF : F = qs_howard_step A B Q β P)
    (hP : P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F))) :
    P = R + β • (Aᵀ * P * A) -
      β ^ 2 • (Aᵀ * P * B * (Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A) := by
  have hMF : (Q + β • (Bᵀ * P * B)) * F = β • (Bᵀ * P * A) := by
    rw [hF, qs_howard_step, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.one_mul]
  rw [qs_lyap_at_gain hMF] at hP
  conv_lhs => rw [hP]
  rw [hF, qs_howard_step]
  simp only [Matrix.mul_smul, smul_smul, Matrix.mul_assoc, sq]

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Population regression

Ljungqvist and Sargent (LS), §2.5, pp. 53–55.

`X : Ω → κ → ℝ` (the regressors, a `p`-vector) and `Y : Ω → ι → ℝ` are square-integrable random
vectors; second moments are `var_mom` (`EXY'`), as in the rest of the chapter. The regression is
without a constant, as in the book (`βX` estimates `Y`).

* The mean-squared-error matrix `E(Y − βX)(Y − βX)' = Σ_yy − βΣ_xy − Σ_yxβ' + βΣ_xxβ'`
  (`reg_mse`), and completing the square (`reg_complete_square`):
  `= (Σ_yy − Σ_yxΣ_xx⁻¹Σ_xy) + (β − β*)Σ_xx(β − β*)'` with `β* = Σ_yxΣ_xx⁻¹`.
* (2.5.1)–(2.5.3) and (2.5.5)–(2.5.6): `β* = (EYX')(EXX')⁻¹` minimises the mean squared error of
  every component of `Y` (`eq_2_5_3`), uniquely (`reg_unique`); the normal equations (2.5.2),
  i.e. the orthogonality `Eε X' = 0` of the residual `ε = Y − β*X` of (2.5.4) (`eq_2_5_2`,
  `eq_2_5_4`).
* Footnote 12: `EXX'` is positive semidefinite, so the second-order conditions hold
  (`reg_fn12`).

**Departures.** `EXX'` is assumed invertible (the book divides by it). Footnote 12 writes
`EX'X`; the moment matrix is `EXX'`.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory
open Miao.PartialInformation

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq κ] in
/-- LS, (2.5.1), p. 53: the mean-squared-error matrix of the estimator `βX`,
`E(Y − βX)(Y − βX)' = EYY' − β EXY' − EYX' β' + β EXX' β'`. -/
theorem reg_mse {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (β : Matrix ι κ ℝ) :
    var_mom μ (Y - kf_app β X) (Y - kf_app β X) =
      var_mom μ Y Y - β * var_mom μ X Y - var_mom μ Y X * βᵀ + β * var_mom μ X X * βᵀ := by
  have hbX := kf_L2_app hX β
  rw [kf_mom_sub_left hY hbX (kf_L2_sub hY hbX), kf_mom_sub_right hY hbX hY,
    kf_mom_sub_right hY hbX hbX, kf_mom_app_left hX hY, kf_mom_app_left hX hbX,
    kf_mom_app_right hX hY, kf_mom_app_right hX hX]
  simp only [Matrix.mul_assoc]
  abel

omit [Fintype ι] in
/-- Completing the square (proof of (2.5.3)): with `Σ_xx` symmetric and invertible,
`Σ_xy = Σ_yx'` and `β* = Σ_yxΣ_xx⁻¹`,
`Σ_yy − βΣ_xy − Σ_yxβ' + βΣ_xxβ' = (Σ_yy − β*Σ_xy) + (β − β*)Σ_xx(β − β*)'`. -/
theorem reg_complete_square {Sxx : Matrix κ κ ℝ} {Sxy : Matrix κ ι ℝ} {Syx : Matrix ι κ ℝ}
    (Syy : Matrix ι ι ℝ) (hsym : Sxxᵀ = Sxx) (hxy : Sxy = Syxᵀ) (hinv : IsUnit Sxx.det)
    (β : Matrix ι κ ℝ) :
    Syy - β * Sxy - Syx * βᵀ + β * Sxx * βᵀ =
      (Syy - Syx * Sxx⁻¹ * Sxy) + (β - Syx * Sxx⁻¹) * Sxx * (β - Syx * Sxx⁻¹)ᵀ := by
  have hti : (Sxx⁻¹)ᵀ = Sxx⁻¹ := by rw [transpose_nonsing_inv, hsym]
  have h1 : Sxx⁻¹ * Sxx = 1 := Matrix.nonsing_inv_mul _ hinv
  have h2 : Sxx * Sxx⁻¹ = 1 := Matrix.mul_nonsing_inv _ hinv
  simp only [transpose_sub, transpose_mul, hti, Matrix.sub_mul, Matrix.mul_sub, hxy]
  simp only [Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Sxx⁻¹ Sxx, h1, ← Matrix.mul_assoc Sxx Sxx⁻¹, h2, Matrix.one_mul]
  abel

omit [Fintype ι] [DecidableEq κ] in
omit [Fintype κ] in
/-- LS, footnote 12, p. 54: the moment matrix `EXX'` is positive semidefinite, so the
second-order conditions for (2.5.1) hold. -/
theorem reg_fn12 [Finite κ] {X : Ω → κ → ℝ} (hX : kf_L2 μ X) : (var_mom μ X X).PosSemidef := by
  classical
  exact kf_mom_self_psd hX

omit [Fintype ι] in
/-- LS, (2.5.2), (2.5.4), (2.5.6), pp. 54–55: with `β* = E(YX')[E(XX')]⁻¹`, the residual
`ε = Y − β*X` satisfies the least-squares normal equations `E(Y − β*X)X' = 0`. -/
theorem eq_2_5_2 {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (hinv : IsUnit (var_mom μ X X).det) :
    var_mom μ (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X) X = 0 := by
  rw [kf_mom_lin_sub hY hX hX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinv, Matrix.mul_one,
    sub_self]

omit [Fintype ι] in
/-- LS, (2.5.4), p. 54: the population regression equation `Y = β*X + ε` with `EεX' = 0`. -/
theorem eq_2_5_4 {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (hinv : IsUnit (var_mom μ X X).det) :
    ∃ ε : Ω → ι → ℝ, Y = kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X + ε ∧ var_mom μ ε X = 0 :=
  ⟨_, by abel, eq_2_5_2 hX hY hinv⟩

omit [Fintype ι] in
/-- LS, (2.5.1)–(2.5.3) and (2.5.5)–(2.5.6), pp. 53–55: `β* = E(YX')[E(XX')]⁻¹` minimises the
mean squared error `E(Y_i − (βX)_i)²` of every component of `Y`, over all `β`. -/
theorem eq_2_5_3 [Finite ι] {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (hinv : IsUnit (var_mom μ X X).det) (β : Matrix ι κ ℝ) (i : ι) :
    var_mom μ (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X)
        (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X) i i ≤
      var_mom μ (Y - kf_app β X) (Y - kf_app β X) i i := by
  classical
  have hsym : (var_mom μ X X)ᵀ = var_mom μ X X := by rw [← kf_mom_transpose]
  have hxy : var_mom μ X Y = (var_mom μ Y X)ᵀ := kf_mom_transpose Y X
  rw [reg_mse hX hY, reg_mse hX hY,
    reg_complete_square _ hsym hxy hinv (var_mom μ Y X * (var_mom μ X X)⁻¹),
    reg_complete_square _ hsym hxy hinv β]
  simp only [sub_self, Matrix.zero_mul, Matrix.add_apply, Matrix.zero_apply, add_zero]
  have hpsd := (reg_fn12 hX).mul_mul_conjTranspose_same (β - var_mom μ Y X * (var_mom μ X X)⁻¹)
  have := hpsd.diag_nonneg (i := i)
  simp only [conjTranspose_eq_transpose_of_trivial] at this
  linarith

omit [Fintype ι] in
/-- LS, p. 54: the minimiser of (2.5.1) is unique when `EXX'` is invertible: a `β` with the same
mean squared error as `β*` in every component equals `β*`. -/
theorem reg_unique {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (hinv : IsUnit (var_mom μ X X).det) (β : Matrix ι κ ℝ)
    (hβ : ∀ i, var_mom μ (Y - kf_app β X) (Y - kf_app β X) i i =
      var_mom μ (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X)
        (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X) i i) :
    β = var_mom μ Y X * (var_mom μ X X)⁻¹ := by
  have hsym : (var_mom μ X X)ᵀ = var_mom μ X X := by rw [← kf_mom_transpose]
  have hxy : var_mom μ X Y = (var_mom μ Y X)ᵀ := kf_mom_transpose Y X
  set D := β - var_mom μ Y X * (var_mom μ X X)⁻¹ with hD
  have hzero : ∀ i, (D * var_mom μ X X * Dᵀ) i i = 0 := by
    intro i
    have h := hβ i
    rw [reg_mse hX hY, reg_mse hX hY, reg_complete_square _ hsym hxy hinv β,
      reg_complete_square _ hsym hxy hinv (var_mom μ Y X * (var_mom μ X X)⁻¹)] at h
    simp only [sub_self, Matrix.zero_mul, Matrix.add_apply, Matrix.zero_apply, add_zero] at h
    linarith
  have hrow : ∀ i, var_mom μ X X *ᵥ (fun j => D i j) = 0 := by
    intro i
    refine ((reg_fn12 hX).dotProduct_mulVec_zero_iff).1 ?_
    have hq : (D * var_mom μ X X * Dᵀ) i i =
        (fun j => D i j) ⬝ᵥ (var_mom μ X X *ᵥ fun j => D i j) := by
      simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [star_trivial, ← hq]
    exact hzero i
  have hD0 : D = 0 := by
    ext i j
    have h := congrFun (hrow i) j
    have hinj := (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hinv))
    have := hinj (a₁ := fun j => D i j) (a₂ := 0) (by rw [hrow i, mulVec_zero])
    exact congrFun this j
  rw [hD] at hD0
  exact sub_eq_zero.1 hD0

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gaussian likelihoods and Bayes' law

Ljungqvist and Sargent (LS), footnote 4 (p. 42), §2.6 (pp. 55–56) and §2.8 (pp. 61–62).

* The multivariate normal density of footnote 4 (`lik_gaussDensity`), positive when `det Σ > 0`
  (`lik_gaussDensity_pos`), and its logarithm (`lik_log_gaussDensity`):
  `log f(z) = −.5n log(2π) − .5 log det Σ − .5(z − µ)'Σ⁻¹(z − µ)`.
* (2.6.3) (`eq_2_6_3`): the conditional log density of `x_{t+1}` given `x_t` in (2.4.1) with
  Gaussian shocks; (2.8.3) (`eq_2_8_3`): the conditional log density of `y_t` given `y^{t−1}`
  from the Kalman filter's `Gx̂_t, Ω_t`.
* The factorisations (2.6.1)–(2.6.2) and (2.8.2): a likelihood built recursively from positive
  conditional densities (`lik_joint`) satisfies `f_{T+1} = f(·|·) f_T` (`eq_2_6_2`) and its log
  is the sum of the conditional log densities (`lik_log_joint`).
* Bayes' law (p. 62): the posterior `f(y|θ)p̃(θ)/∫f(y|θ)p̃(θ)dθ` is a probability density
  (`lik_posterior_integral`, `lik_posterior_nonneg`), and its discrete form used in
  Exercise 2.3 (`lik_posterior_discrete`).
-/

namespace LS.TimeSeries

open Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- LS, footnote 4, p. 42: the density of `N(µ, Σ)` on `ℝⁿ`,
`f(z) = (2π)^{−.5n} |Σ|^{−.5} exp(−.5(z − µ)'Σ⁻¹(z − µ))`. -/
noncomputable def lik_gaussDensity (m : n → ℝ) (S : Matrix n n ℝ) (z : n → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 / 2 : ℝ) * Fintype.card n) * S.det ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2) * ((z - m) ⬝ᵥ (S⁻¹ *ᵥ (z - m))))

/-- The normal density is positive when `det Σ > 0`. -/
theorem lik_gaussDensity_pos (m : n → ℝ) {S : Matrix n n ℝ} (hS : 0 < S.det) (z : n → ℝ) :
    0 < lik_gaussDensity m S z := by
  unfold lik_gaussDensity
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  positivity

/-- LS, footnote 4 and (2.6.3), p. 56: the log of the normal density,
`log f(z) = −.5n log(2π) − .5 log det Σ − .5(z − µ)'Σ⁻¹(z − µ)`. -/
theorem lik_log_gaussDensity (m : n → ℝ) {S : Matrix n n ℝ} (hS : 0 < S.det) (z : n → ℝ) :
    Real.log (lik_gaussDensity m S z) = -(1 / 2) * Fintype.card n * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log S.det - (1 / 2) * ((z - m) ⬝ᵥ (S⁻¹ *ᵥ (z - m))) := by
  unfold lik_gaussDensity
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h2, Real.log_rpow hS, Real.log_exp]
  ring

/-- LS, (2.6.3), p. 56: with Gaussian shocks the conditional distribution of `x_{t+1}` given
`x_t` is `N(Ax_t, CC')`, so (when `det CC' > 0`)
`log f(x_{t+1} | x_t) = −.5n log(2π) − .5 log det(CC') − .5e'(CC')⁻¹e`,
`e = x_{t+1} − Ax_t`. -/
theorem eq_2_6_3 {k : Type*} [Fintype k] (A : Matrix n n ℝ) (C : Matrix n k ℝ)
    (hC : 0 < (C * Cᵀ).det) (x x' : n → ℝ) :
    Real.log (lik_gaussDensity (A *ᵥ x) (C * Cᵀ) x') =
      -(1 / 2) * Fintype.card n * Real.log (2 * Real.pi) - (1 / 2) * Real.log (C * Cᵀ).det -
        (1 / 2) * ((x' - A *ᵥ x) ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ (x' - A *ᵥ x))) :=
  lik_log_gaussDensity _ hC x'

omit [DecidableEq n] in
/-- LS, (2.8.3), p. 61: `y_t | y^{t−1} ∼ N(Gx̂_t, Ω_t)`, so with the innovation
`a_t = y_t − Gx̂_t`, `log f(y_t | y^{t−1}) = −.5m log(2π) − .5 log det Ω_t − .5a_t'Ω_t⁻¹a_t`. -/
theorem eq_2_8_3 {m : Type*} [Fintype m] [DecidableEq m] (G : Matrix m n ℝ) (xhat : n → ℝ)
    {Om : Matrix m m ℝ} (hOm : 0 < Om.det) (y : m → ℝ) :
    Real.log (lik_gaussDensity (G *ᵥ xhat) Om y) =
      -(1 / 2) * Fintype.card m * Real.log (2 * Real.pi) - (1 / 2) * Real.log Om.det -
        (1 / 2) * ((y - G *ᵥ xhat) ⬝ᵥ (Om⁻¹ *ᵥ (y - G *ᵥ xhat))) :=
  lik_log_gaussDensity _ hOm y

/-! ### The factorisations (2.6.1)–(2.6.2) and (2.8.2) -/

/-- LS, (2.6.1)–(2.6.2) and (2.8.2): the likelihood of `(x₀, …, x_T)` built from the initial
density `f(x₀)` and the conditional densities `f(x_{t+1} | x_t, …)` (here `c t`). -/
def lik_joint (f0 : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ := f0 * ∏ t ∈ Finset.range T, c t

/-- LS, (2.6.2), p. 56: the recursive form
`f(x_{T+1}, …, x₀) = f(x_{T+1} | x_T, …) f(x_T, …, x₀)`. -/
theorem eq_2_6_2 (f0 : ℝ) (c : ℕ → ℝ) (T : ℕ) :
    lik_joint f0 c (T + 1) = c T * lik_joint f0 c T := by
  simp only [lik_joint, Finset.prod_range_succ]
  ring

/-- LS, (2.6.2) and (2.8.2)–(2.8.3), pp. 56 and 61: with positive densities, the log likelihood is
the sum of the conditional log densities, `log f = log f(x₀) + Σ_t log f(x_{t+1} | ·)`. -/
theorem lik_log_joint {f0 : ℝ} {c : ℕ → ℝ} (h0 : 0 < f0) (hc : ∀ t, 0 < c t) (T : ℕ) :
    Real.log (lik_joint f0 c T) = Real.log f0 + ∑ t ∈ Finset.range T, Real.log (c t) := by
  rw [lik_joint, Real.log_mul h0.ne' (Finset.prod_ne_zero_iff.2 fun t _ => (hc t).ne'),
    Real.log_prod fun t _ => (hc t).ne']

/-! ### Bayes' law (p. 62) -/

/-- LS, p. 62 (Bayes' law): if `0 < ∫ f(y|θ)p̃(θ)dθ`, the posterior
`p̃(θ|y) = f(y|θ)p̃(θ)/∫f(y|θ)p̃(θ)dθ` integrates to one. -/
theorem lik_posterior_integral {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (g : Θ → ℝ)
    (hpos : 0 < ∫ θ, g θ ∂ν) : ∫ θ, g θ / ∫ θ', g θ' ∂ν ∂ν = 1 := by
  rw [integral_div]
  exact div_self hpos.ne'

/-- LS, p. 62: the posterior is nonnegative when the likelihood and the prior are. -/
theorem lik_posterior_nonneg {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) {f p : Θ → ℝ}
    (hf : ∀ θ, 0 ≤ f θ) (hp : ∀ θ, 0 ≤ p θ) (θ : Θ) :
    0 ≤ f θ * p θ / ∫ θ', f θ' * p θ' ∂ν :=
  div_nonneg (mul_nonneg (hf θ) (hp θ)) (integral_nonneg fun θ' => mul_nonneg (hf θ') (hp θ'))

/-- LS, p. 62, and Exercise 2.3(d): Bayes' law over finitely many models,
`Prob(Mᵢ | data) = Prob(data | Mᵢ)Prob(Mᵢ) / Σⱼ Prob(data | Mⱼ)Prob(Mⱼ)`, is a probability
distribution when the marginal probability of the data is positive. -/
theorem lik_posterior_discrete {M : Type*} [Fintype M] (L p : M → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hp : ∀ i, 0 ≤ p i) (hpos : 0 < ∑ j, L j * p j) :
    (∀ i, 0 ≤ L i * p i / ∑ j, L j * p j) ∧ ∑ i, L i * p i / ∑ j, L j * p j = 1 := by
  refine ⟨fun i => div_nonneg (mul_nonneg (hL i) (hp i)) hpos.le, ?_⟩
  rw [← Finset.sum_div]
  exact div_self hpos.ne'

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Kalman filter

Ljungqvist and Sargent (LS), §2.7–§2.8, pp. 57–62.

The state-space system (2.7.1)–(2.7.2) is `x_{t+1} = Ax_t + Cw_{t+1}`, `y_t = Gx_t + v_t`, with
`v_t = Dṽ_t` so that `Ev_tv_t' = R = DD'`. Random vectors are square integrable on a probability
space and moments are `var_mom` (`EXY'`), as in Miao's Chapter 10 (`Miao.PartialInformation`).

* One step by regression (§2.7, pp. 58–59): `L₀` from the least-squares orthogonality conditions
  (2.7.6)–(2.7.7) (`eq_2_7_7`, `kal_regression`), the innovation moments
  `Ea₀a₀' = GΣ₀G' + R`, `E(x₀ − x̂₀)a₀' = Σ₀G'` (`kal_innov_moments`), `K₀ = AL₀` (2.7.10)
  (`eq_2_7_10`), the error recursion (2.7.11) (`eq_2_7_11`) and the covariance (2.7.12)
  (`eq_2_7_12`).
* The Kalman filter (2.7.13)–(2.7.14) (`kal_gain`, `kal_joseph`, `kal_Sigma`), the Riccati form
  (2.7.15) (`eq_2_7_15`), and the optimality of the gain: for every gain `K'`, the covariance of
  (2.7.14d) exceeds that at the Kalman gain by `(K' − K)Ω(K' − K)'` (`kal_joseph_complete`,
  `kal_gain_optimal`).
* The covariances stay symmetric positive semidefinite and `Ω_t = GΣ_tG' + R` positive definite
  when `R` is (`kal_Sigma_posSemidef`, `kal_Om_posDef`).
* The bridge to Miao's filter (`kal_sys`: the shocks `(w_t, ṽ_t)` are stacked, with
  `C̃ = [C 0]`, `D̃ = [0 D]`, so `C̃D̃' = 0`): `Σ_t` is Miao's predicted covariance
  (`kal_Sigma_eq_Spred`); hence (2.7.14c) and (2.8.1) (`eq_2_8_1`), the Gram–Schmidt property
  that the innovations are serially uncorrelated (`kal_innov_orth`, §2.7.0.1), and
  `Ea_ta_t' = GΣ_tG' + R` (`kal_innov_cov`), and the distribution of `y₀` (2.7.4)
  (`eq_2_7_4`).

**Departures.** The filter is the linear-projection (second-moment) version, as in Miao: no
Gaussianity is used; `x̂_t` is the best linear predictor (Miao's `eq_10_12`), which equals the
conditional mean in the Gaussian case. `R = DD'` is written through a square root `D`.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory
open Miao.PartialInformation

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### The filter and its covariance algebra -/

/-- LS, (2.7.14b), p. 59: the Kalman gain `K = AΣG'(GΣG' + R)⁻¹`. -/
noncomputable def kal_gain (A : Matrix n n ℝ) (G : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix n m ℝ :=
  A * P * Gᵀ * (G * P * Gᵀ + R)⁻¹

/-- LS, (2.7.14d), p. 59: `CC' + KRK' + (A − KG)Σ(A − KG)'` for a gain `K`. -/
def kal_joseph {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (K : Matrix n m ℝ) : Matrix n n ℝ :=
  C * Cᵀ + K * R * Kᵀ + (A - K * G) * P * (A - K * G)ᵀ

/-- LS, (2.7.14), p. 59: the covariances `Σ_t` of the Kalman filter from `Σ₀`. -/
noncomputable def kal_Sigma {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) (R : Matrix m m ℝ) (S0 : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => S0
  | t + 1 => kal_joseph A C G R (kal_Sigma A C G R S0 t) (kal_gain A G R (kal_Sigma A C G R S0 t))

omit [DecidableEq n] in
omit [Fintype n] in
/-- LS, (2.7.7), p. 58: the orthogonality conditions `Σ₀G' = L₀(GΣ₀G' + R)` hold iff
`L₀ = Σ₀G'(GΣ₀G' + R)⁻¹`. -/
theorem eq_2_7_7 {Om : Matrix m m ℝ} (hOm : IsUnit Om.det) (M L : Matrix n m ℝ) :
    M = L * Om ↔ L = M * Om⁻¹ := by
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hOm, Matrix.mul_one]
  · rintro rfl
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hOm, Matrix.mul_one]

omit [DecidableEq n] in
/-- LS, (2.7.10), p. 58: `K₀ = AL₀ = AΣ₀G'(GΣ₀G' + R)⁻¹`. -/
theorem eq_2_7_10 (A : Matrix n n ℝ) (G : Matrix m n ℝ) (R P : Matrix _ _ ℝ) :
    kal_gain A G R P = A * (P * Gᵀ * (G * P * Gᵀ + R)⁻¹) := by
  simp only [kal_gain, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq m] in
/-- LS, (2.7.11), p. 59: with `x₁ = Ax₀ + Cw₁`, `y₀ = Gx₀ + v₀` and `x̂₁ = Ax̂₀ + K₀(y₀ − Gx̂₀)`,
`x₁ − x̂₁ = A(x₀ − x̂₀) + Cw₁ − K₀(y₀ − Gx̂₀) = (A − K₀G)(x₀ − x̂₀) + Cw₁ − K₀v₀`. -/
theorem eq_2_7_11 {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) (K : Matrix n m ℝ) (x0 xh0 : n → ℝ) (w1 : p → ℝ) (v0 : m → ℝ) :
    (A *ᵥ x0 + C *ᵥ w1) - (A *ᵥ xh0 + K *ᵥ ((G *ᵥ x0 + v0) - G *ᵥ xh0)) =
      (A - K * G) *ᵥ (x0 - xh0) + C *ᵥ w1 - K *ᵥ v0 := by
  simp only [sub_mulVec, mulVec_sub, mulVec_add, ← mulVec_mulVec]
  abel

omit [DecidableEq n] [DecidableEq m] in
omit [Fintype m] in
/-- LS, p. 58 and (2.7.12)–(2.7.13), the moments of one step. Let `e = x₀ − x̂₀`, `w = w₁` and
`v = v₀` be square integrable and mutually uncorrelated with `Eee' = Σ₀`, `Eww' = I`,
`Evv' = R`. The innovation `a = Ge + v` has `Eaa' = GΣ₀G' + R` and `Eea' = Σ₀G'`. -/
theorem kal_innov_moments {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {e : Ω → n → ℝ} {v : Ω → m → ℝ} (he : kf_L2 μ e) (hv : kf_L2 μ v) (G : Matrix m n ℝ)
    {S R : Matrix _ _ ℝ} (hee : var_mom μ e e = S) (hvv : var_mom μ v v = R)
    (hev : var_mom μ e v = 0) :
    var_mom μ (kf_app G e + v) (kf_app G e + v) = G * S * Gᵀ + R ∧
      var_mom μ e (kf_app G e + v) = S * Gᵀ := by
  have hGe := kf_L2_app he G
  have hve : var_mom μ v e = 0 := by rw [kf_mom_transpose, hev, transpose_zero]
  constructor
  · rw [kf_mom_add_left hGe hv (kf_L2_add hGe hv), kf_mom_add_right hGe hv hGe,
      kf_mom_add_right hGe hv hv, kf_mom_app_left he hGe, kf_mom_app_right he he,
      kf_mom_app_left he hv, kf_mom_app_right he hv, hee, hvv, hev, hve]
    simp [Matrix.mul_assoc]
  · rw [kf_mom_add_right hGe hv he, kf_mom_app_right he he, hee, hev, add_zero]

omit [DecidableEq n] in
/-- LS, (2.7.6)–(2.7.7), p. 58: regressing `x₀ − x̂₀` on the innovation `a₀ = y₀ − Gx̂₀`: the
residual `η = (x₀ − x̂₀) − L₀a₀` is orthogonal to `a₀` iff `L₀ = Σ₀G'(GΣ₀G' + R)⁻¹`. -/
theorem kal_regression {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {e : Ω → n → ℝ} {v : Ω → m → ℝ} (he : kf_L2 μ e) (hv : kf_L2 μ v) (G : Matrix m n ℝ)
    {S R : Matrix _ _ ℝ} (hee : var_mom μ e e = S) (hvv : var_mom μ v v = R)
    (hev : var_mom μ e v = 0) (hOm : IsUnit (G * S * Gᵀ + R).det) (L : Matrix n m ℝ) :
    var_mom μ (e - kf_app L (kf_app G e + v)) (kf_app G e + v) = 0 ↔
      L = S * Gᵀ * (G * S * Gᵀ + R)⁻¹ := by
  have ha : kf_L2 μ (kf_app G e + v) := kf_L2_add (kf_L2_app he G) hv
  obtain ⟨haa, hea⟩ := kal_innov_moments he hv G hee hvv hev
  rw [kf_mom_lin_sub he ha ha, haa, hea, sub_eq_zero]
  exact eq_2_7_7 hOm _ L

omit [DecidableEq n] [DecidableEq m] in
/-- LS, (2.7.12), p. 59: if `e = x₀ − x̂₀`, `w₁` and `v₀` are square integrable and mutually
uncorrelated with `Eee' = Σ₀`, `Ew₁w₁' = I`, `Ev₀v₀' = R`, then the error (2.7.11) has covariance
`(A − KG)Σ₀(A − KG)' + CC' + KRK'`, for any gain `K`. -/
theorem eq_2_7_12 {p : Type*} [Fintype p] [DecidableEq p] {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω}
    {e : Ω → n → ℝ} {w : Ω → p → ℝ} {v : Ω → m → ℝ} (he : kf_L2 μ e) (hw : kf_L2 μ w)
    (hv : kf_L2 μ v) {S R : Matrix _ _ ℝ} (hee : var_mom μ e e = S) (hww : var_mom μ w w = 1)
    (hvv : var_mom μ v v = R) (hew : var_mom μ e w = 0) (hev : var_mom μ e v = 0)
    (hwv : var_mom μ w v = 0) (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    (K : Matrix n m ℝ) :
    var_mom μ (kf_app (A - K * G) e + kf_app C w - kf_app K v)
        (kf_app (A - K * G) e + kf_app C w - kf_app K v) = kal_joseph A C G R S K := by
  have h1 := kf_L2_app he (A - K * G)
  have h2 := kf_L2_app hw C
  have h3 := kf_L2_app hv K
  have hwe : var_mom μ w e = 0 := by rw [kf_mom_transpose, hew, transpose_zero]
  have hve : var_mom μ v e = 0 := by rw [kf_mom_transpose, hev, transpose_zero]
  have hvw : var_mom μ v w = 0 := by rw [kf_mom_transpose, hwv, transpose_zero]
  have h12 := kf_L2_add h1 h2
  have hz := kf_L2_sub h12 h3
  rw [kf_mom_sub_left h12 h3 hz, kf_mom_add_left h1 h2 hz, kf_mom_sub_right h12 h3 h1,
    kf_mom_sub_right h12 h3 h2, kf_mom_sub_right h12 h3 h3, kf_mom_add_right h1 h2 h1,
    kf_mom_add_right h1 h2 h2, kf_mom_add_right h1 h2 h3, kf_mom_app_left he h1,
    kf_mom_app_left he h2, kf_mom_app_left he h3, kf_mom_app_left hw h1, kf_mom_app_left hw h2,
    kf_mom_app_left hw h3, kf_mom_app_left hv h1, kf_mom_app_left hv h2, kf_mom_app_left hv h3,
    kf_mom_app_right he he, kf_mom_app_right hw he, kf_mom_app_right hv he,
    kf_mom_app_right he hw, kf_mom_app_right hw hw, kf_mom_app_right hv hw,
    kf_mom_app_right he hv, kf_mom_app_right hw hv, kf_mom_app_right hv hv, hee, hww, hvv, hew,
    hev, hwv, hwe, hve, hvw]
  simp only [kal_joseph, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, sub_zero,
    Matrix.one_mul, Matrix.mul_assoc, zero_sub, sub_neg_eq_add]
  abel

omit [DecidableEq n] in
/-- Completing the square in (2.7.14d): with `Ω = GΣG' + R` and `K* = AΣG'Ω⁻¹` (`Σ`, `R`
symmetric, `Ω` invertible), for every gain `K`,
`CC' + KRK' + (A − KG)Σ(A − KG)' = AΣA' + CC' − K*ΩK*' + (K − K*)Ω(K − K*)'`. -/
theorem kal_joseph_complete {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {R P : Matrix _ _ ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hOm : IsUnit (G * P * Gᵀ + R).det) (K : Matrix n m ℝ) :
    kal_joseph A C G R P K = A * P * Aᵀ + C * Cᵀ -
      kal_gain A G R P * (G * P * Gᵀ + R) * (kal_gain A G R P)ᵀ +
      (K - kal_gain A G R P) * (G * P * Gᵀ + R) * (K - kal_gain A G R P)ᵀ := by
  set Om := G * P * Gᵀ + R with hOmdef
  have hOms : Omᵀ = Om := by
    simp only [hOmdef, transpose_add, transpose_mul, transpose_transpose, hP, hR,
      Matrix.mul_assoc]
  have hKOm : kal_gain A G R P * Om = A * P * Gᵀ := by
    rw [kal_gain, ← hOmdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hOm, Matrix.mul_one]
  have hOmK : Om * (kal_gain A G R P)ᵀ = G * P * Aᵀ := by
    have := congrArg Matrix.transpose hKOm
    rw [transpose_mul, hOms] at this
    rw [this]
    simp only [transpose_mul, transpose_transpose, hP, Matrix.mul_assoc]
  set Ks := kal_gain A G R P
  have e1 : (K - Ks) * Om * (K - Ks)ᵀ =
      K * Om * Kᵀ - K * (Om * Ksᵀ) - Ks * Om * Kᵀ + Ks * Om * Ksᵀ := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [e1, hOmK, hKOm]
  simp only [kal_joseph, hOmdef, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

omit [DecidableEq n] in
/-- LS, (2.7.15), p. 59: at the Kalman gain (2.7.14b), (2.7.14d) becomes the matrix Riccati
difference equation `Σ_{t+1} = AΣ_tA' + CC' − AΣ_tG'(GΣ_tG' + R)⁻¹GΣ_tA'`. -/
theorem eq_2_7_15 {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {R P : Matrix _ _ ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hOm : IsUnit (G * P * Gᵀ + R).det) :
    kal_joseph A C G R P (kal_gain A G R P) =
      A * P * Aᵀ + C * Cᵀ - A * P * Gᵀ * (G * P * Gᵀ + R)⁻¹ * G * P * Aᵀ := by
  rw [kal_joseph_complete hP hR hOm]
  simp only [sub_self, Matrix.zero_mul, transpose_zero, Matrix.mul_zero, add_zero]
  have hinvT : ((G * (P * Gᵀ) + R)⁻¹)ᵀ = (G * (P * Gᵀ) + R)⁻¹ := by
    rw [transpose_nonsing_inv]
    simp only [transpose_add, transpose_mul, transpose_transpose, hP, hR, Matrix.mul_assoc]
  have hdet' : IsUnit (G * (P * Gᵀ) + R).det := by rwa [← Matrix.mul_assoc]
  congr 1
  simp only [kal_gain, transpose_mul, transpose_transpose, hP, Matrix.mul_assoc]
  rw [hinvT, ← Matrix.mul_assoc (G * (P * Gᵀ) + R) (G * (P * Gᵀ) + R)⁻¹,
    Matrix.mul_nonsing_inv _ hdet', Matrix.one_mul]

omit [DecidableEq n] in
/-- LS, p. 59: the Kalman gain minimises the covariance (2.7.14d) in the positive semidefinite
order: `(CC' + K'RK' + (A − K'G)Σ(A − K'G)') − (CC' + KRK' + (A − KG)Σ(A − KG)')` is positive
semidefinite for every gain `K'` when `Ω = GΣG' + R` is. -/
theorem kal_gain_optimal {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {R P : Matrix _ _ ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hOm : IsUnit (G * P * Gᵀ + R).det) (hpsd : (G * P * Gᵀ + R).PosSemidef)
    (K : Matrix n m ℝ) :
    (kal_joseph A C G R P K - kal_joseph A C G R P (kal_gain A G R P)).PosSemidef := by
  rw [kal_joseph_complete hP hR hOm K, kal_joseph_complete hP hR hOm (kal_gain A G R P)]
  simp only [sub_self, Matrix.zero_mul, transpose_zero, Matrix.mul_zero, add_zero,
    add_sub_cancel_left]
  have := hpsd.mul_mul_conjTranspose_same (K - kal_gain A G R P)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

omit [DecidableEq n] [DecidableEq m] in
/-- The covariance (2.7.14d) is symmetric positive semidefinite when `Σ` and `R` are. -/
theorem kal_joseph_posSemidef {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) {R P : Matrix _ _ ℝ} (hP : P.PosSemidef) (hR : R.PosSemidef)
    (K : Matrix n m ℝ) : (kal_joseph A C G R P K).PosSemidef := by
  have h1 := Matrix.posSemidef_self_mul_conjTranspose C
  have h2 := hR.mul_mul_conjTranspose_same K
  have h3 := hP.mul_mul_conjTranspose_same (A - K * G)
  rw [conjTranspose_eq_transpose_of_trivial] at h1 h2 h3
  exact (h1.add h2).add h3

omit [DecidableEq n] in
/-- LS, p. 59: the covariances `Σ_t` of the filter are positive semidefinite when `Σ₀` and `R`
are. -/
theorem kal_Sigma_posSemidef {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) {R S0 : Matrix _ _ ℝ} (hS0 : S0.PosSemidef) (hR : R.PosSemidef) (t : ℕ) :
    (kal_Sigma A C G R S0 t).PosSemidef := by
  induction t with
  | zero => exact hS0
  | succ t ih => exact kal_joseph_posSemidef A C G ih hR _

omit [DecidableEq n] in
/-- LS, p. 60: `Ω_t = GΣ_tG' + R = Ea_ta_t'` is positive definite (hence invertible) when `R`
is positive definite and `Σ₀` positive semidefinite. -/
theorem kal_Om_posDef {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) {R S0 : Matrix _ _ ℝ} (hS0 : S0.PosSemidef) (hR : R.PosDef) (t : ℕ) :
    (G * kal_Sigma A C G R S0 t * Gᵀ + R).PosDef := by
  have h := (kal_Sigma_posSemidef A C G hS0 hR.posSemidef t).mul_mul_conjTranspose_same G
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact Matrix.PosDef.posSemidef_add h hR

/-! ### The bridge to Miao's Kalman filter -/

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- The LS system (2.7.1)–(2.7.3) as Miao's `KFSystem`, with stacked shocks
`ε_t = (w_t, ṽ_t)`, `C̃ = [C 0]`, `D̃ = [0 D]` (so `v_t = Dṽ_t`), no controls. -/
def kal_sys (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) (S0 : Matrix n n ℝ) : KFSystem n Empty m (p ⊕ q) where
  A _ := A
  B _ := 0
  C _ := Matrix.fromCols C 0
  G _ := G
  H _ := 0
  D _ := Matrix.fromCols 0 D
  xbar0 := xh0
  S0 := S0

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [DecidableEq p] [DecidableEq q] in
/-- The cross products of the stacked loadings vanish: `C̃D̃' = 0` and `D̃C̃' = 0`. -/
theorem kal_cross_zero (C : Matrix n p ℝ) (D : Matrix m q ℝ) :
    Matrix.fromCols C (0 : Matrix n q ℝ) * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ = 0 ∧
      Matrix.fromCols (0 : Matrix m p ℝ) D * (Matrix.fromCols C (0 : Matrix n q ℝ))ᵀ = 0 := by
  constructor <;> simp [transpose_fromCols, fromCols_mul_fromRows]

omit [DecidableEq p] [DecidableEq q] in
/-- LS, (2.7.14)–(2.7.15) and Miao, p. 333: the covariances `Σ_t` of (2.7.14) are Miao's predicted
covariances `Σ_{t|t−1}` for the stacked system. -/
theorem kal_Sigma_eq_Spred (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    (D : Matrix m q ℝ) (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) (t : ℕ) :
    kal_Sigma A C G (D * Dᵀ) S0 t = (kal_sys A C G D xh0 S0).Spred t := by
  have hcl : ∀ t, (kal_sys A C G D xh0 S0).Cl t * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ = 0 ∧
      Matrix.fromCols (0 : Matrix m p ℝ) D * ((kal_sys A C G D xh0 S0).Cl t)ᵀ = 0 := by
    intro t
    cases t with
    | zero => simp [KFSystem.Cl]
    | succ t => exact kal_cross_zero C D
  have hDD : Matrix.fromCols (0 : Matrix m p ℝ) D * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ =
      D * Dᵀ := by simp [transpose_fromCols, fromCols_mul_fromRows]
  have hCC : Matrix.fromCols C (0 : Matrix n q ℝ) * (Matrix.fromCols C (0 : Matrix n q ℝ))ᵀ =
      C * Cᵀ := by simp [transpose_fromCols, fromCols_mul_fromRows]
  induction t with
  | zero => rfl
  | succ t ih =>
    have hP := kal_Sigma_posSemidef A C G hS0 hR.posSemidef t
    have hOm := kal_Om_posDef A C G hS0 hR t
    have hPs : (kal_Sigma A C G (D * Dᵀ) S0 t)ᵀ = kal_Sigma A C G (D * Dᵀ) S0 t := by
      have := hP.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hRs : (D * Dᵀ)ᵀ = D * Dᵀ := by rw [transpose_mul, transpose_transpose]
    have hdet : IsUnit (G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 hOm.isUnit
    change kal_joseph A C G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t)
      (kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t)) =
      A * kf_filtCov G (Matrix.fromCols 0 D) ((kal_sys A C G D xh0 S0).Cl t)
        ((kal_sys A C G D xh0 S0).Spred t) * Aᵀ +
        Matrix.fromCols C 0 * (Matrix.fromCols C 0)ᵀ
    rw [eq_2_7_15 hPs hRs hdet, ← ih, hCC]
    simp only [kf_filtCov, kf_gain, kf_Mx, kf_Om, (hcl t).1, (hcl t).2, hDD, add_zero,
      Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel

omit [DecidableEq p] [DecidableEq q] in
/-- Miao's gain at the stacked system: `A K_t^{Miao} = AΣ_tG'(GΣ_tG' + R)⁻¹`, the LS gain. -/
theorem kal_gain_eq (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef) (hR : (D * Dᵀ).PosDef) (t : ℕ) :
    A * (kal_sys A C G D xh0 S0).K t = kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t) ∧
      (kal_sys A C G D xh0 S0).Om t = G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ := by
  have hcl : (kal_sys A C G D xh0 S0).Cl t * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ = 0 ∧
      Matrix.fromCols (0 : Matrix m p ℝ) D * ((kal_sys A C G D xh0 S0).Cl t)ᵀ = 0 := by
    cases t with
    | zero => simp [KFSystem.Cl]
    | succ t => exact kal_cross_zero C D
  have hDD : Matrix.fromCols (0 : Matrix m p ℝ) D * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ =
      D * Dᵀ := by simp [transpose_fromCols, fromCols_mul_fromRows]
  have hOm : (kal_sys A C G D xh0 S0).Om t = G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ := by
    change kf_Om G (Matrix.fromCols 0 D) _ ((kal_sys A C G D xh0 S0).Spred t) = _
    rw [← kal_Sigma_eq_Spred A C G D xh0 hS0 hR t]
    have h1 : G * ((kal_sys A C G D xh0 S0).Cl t * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ) = 0 :=
      by rw [hcl.1, Matrix.mul_zero]
    have h2 : Matrix.fromCols (0 : Matrix m p ℝ) D * (((kal_sys A C G D xh0 S0).Cl t)ᵀ * Gᵀ) =
      0 := by rw [← Matrix.mul_assoc, hcl.2, Matrix.zero_mul]
    simp only [kf_Om, Matrix.mul_assoc, h1, h2, hDD, add_zero]
  refine ⟨?_, hOm⟩
  change A * kf_gain G (Matrix.fromCols (0 : Matrix m p ℝ) D) _
    ((kal_sys A C G D xh0 S0).Spred t) = _
  rw [kf_gain, ← kal_Sigma_eq_Spred A C G D xh0 hS0 hR t]
  have hOm' : kf_Om G (Matrix.fromCols (0 : Matrix m p ℝ) D) ((kal_sys A C G D xh0 S0).Cl t)
      (kal_Sigma A C G (D * Dᵀ) S0 t) = G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ := by
    conv_lhs => rw [kal_Sigma_eq_Spred A C G D xh0 hS0 hR t]
    exact hOm
  rw [hOm', kf_Mx, hcl.1, add_zero, kal_gain]
  simp only [Matrix.mul_assoc]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

omit [DecidableEq p] [DecidableEq q] in
/-- LS, (2.7.14a), (2.7.14c) and (2.8.1), pp. 59 and 61: the innovations representation
`x̂_{t+1} = Ax̂_t + K_ta_t`, `y_t = Gx̂_t + a_t`, with `a_t = y_t − Gx̂_t` and the LS gain
`K_t = AΣ_tG'(GΣ_tG' + R)⁻¹`. -/
theorem eq_2_8_1 (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef) (hR : (D * Dᵀ).PosDef)
    (y : ℕ → Ω → m → ℝ) (u : ℕ → Ω → Empty → ℝ) (t : ℕ) :
    (kal_sys A C G D xh0 S0).xpred y 0 u (t + 1) =
        kf_app A ((kal_sys A C G D xh0 S0).xpred y 0 u t) +
          kf_app (kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t))
            ((kal_sys A C G D xh0 S0).innov y 0 u t) ∧
      y t = kf_app G ((kal_sys A C G D xh0 S0).xpred y 0 u t) +
        (kal_sys A C G D xh0 S0).innov y 0 u t := by
  constructor
  · rw [KFSystem.kf_pred_recursive]
    change kf_app A _ + kf_app 0 (u t) + kf_app (A * (kal_sys A C G D xh0 S0).K t) _ = _
    rw [(kal_gain_eq A C G D xh0 hS0 hR t).1, kf_app_zero_mat, add_zero]
  · rw [KFSystem.innov, Pi.zero_apply, sub_zero]
    change y t = kf_app G _ + (y t - kf_app G _)
    abel

omit [DecidableEq n] [Fintype m] [DecidableEq m] [DecidableEq p] [DecidableEq q] in
/-- The LS model `x_{t+1} = Ax_t + Cw_{t+1}`, `y_t = Gx_t + Dṽ_t` with `ε_t = (w_t, ṽ_t)` is Miao's
system (10.1)–(10.2) for `kal_sys`. -/
theorem kal_model {A : Matrix n n ℝ} {C : Matrix n p ℝ} {G : Matrix m n ℝ} {D : Matrix m q ℝ}
    {xh0 : n → ℝ} {S0 : Matrix n n ℝ} {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ}
    {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr) :
    (∀ t, x (t + 1) = kf_app ((kal_sys A C G D xh0 S0).A t) (x t) +
      kf_app ((kal_sys A C G D xh0 S0).B t) (u t) +
        kf_app ((kal_sys A C G D xh0 S0).C t) (ε (t + 1))) ∧
    ∀ t, y t = kf_app ((kal_sys A C G D xh0 S0).G t) (x t) + (0 : ℕ → Ω → m → ℝ) t +
      kf_app ((kal_sys A C G D xh0 S0).D t) (ε t) := by
  classical
  constructor
  · intro t
    change _ = kf_app A (x t) + kf_app 0 (u t) + kf_app (Matrix.fromCols C 0) (ε (t + 1))
    rw [kf_app_zero_mat, add_zero, hx t]
    congr 1
    funext ω
    simp [kf_app, fromCols_mulVec]
  · intro t
    change _ = kf_app G (x t) + (0 : ℕ → Ω → m → ℝ) t + kf_app (Matrix.fromCols 0 D) (ε t)
    rw [Pi.zero_apply, add_zero, hy t]
    congr 1
    funext ω
    simp [kf_app, fromCols_mulVec]

/-- LS, §2.7.0.1, p. 60 (the Gram–Schmidt property): if `x₀` has mean `x̂₀` and covariance `Σ₀`,
the stacked shocks `ε_t = (w_t, ṽ_t)` are a white noise with identity covariance uncorrelated with
`x₀`, and `R = DD'` is positive definite, then the innovations `a_t = y_t − Gx̂_t` of the Kalman
filter are serially uncorrelated, `Ea_ta_s' = 0` for `s < t`, and `Ea_ta_t' = GΣ_tG' + R`. -/
theorem kal_innov_orth [IsProbabilityMeasure μ] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ} {S0 : Matrix n n ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) :
    (∀ s t, s < t → var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t)
        ((kal_sys A C G D xh0 S0).innov y 0 u s) = 0) ∧
      ∀ t, var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t)
        ((kal_sys A C G D xh0 S0).innov y 0 u t) =
          G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ := by
  obtain ⟨hx', hy'⟩ := kal_model (xh0 := xh0) (S0 := S0) u hx hy
  have hΩ : ∀ t, IsUnit ((kal_sys A C G D xh0 S0).Om t).det := fun t => by
    rw [(kal_gain_eq A C G D xh0 hS0 hR t).2]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (kal_Om_posDef A C G hS0 hR t).isUnit
  refine ⟨fun s t hst => KFSystem.kf_innov_orth _ μ hx' hy' hL0 hLε hm0 hmε hSx hεε h0ε hΩ s t
    hst, fun t => ?_⟩
  rw [(KFSystem.eq_10_8 _ μ hx' hy' hL0 hLε hm0 hmε hSx hεε h0ε hΩ t).1,
    (kal_gain_eq A C G D xh0 hS0 hR t).2]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- LS, (2.7.4), p. 57: `y₀` has mean `Gx̂₀` and covariance `GΣ₀G' + R`. -/
theorem eq_2_7_4 [Finite m] [IsProbabilityMeasure μ] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ} {S0 : Matrix n n ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) :
    kf_mean μ (y 0) = G *ᵥ xh0 ∧
      var_mom μ (y 0 - fun _ => G *ᵥ xh0) (y 0 - fun _ => G *ᵥ xh0) = G * S0 * Gᵀ + D * Dᵀ := by
  classical
  have := Fintype.ofFinite m
  have hv : kf_L2 μ (fun ω => ε 0 ω ∘ Sum.inr) := fun j => hLε 0 (Sum.inr j)
  have hvm : kf_mean μ (fun ω => ε 0 ω ∘ Sum.inr) = 0 := by
    funext j; exact congrFun (hmε 0) (Sum.inr j)
  constructor
  · rw [hy 0, kf_mean_add (kf_L2_app hL0 G) (kf_L2_app hv D), kf_mean_app hL0, kf_mean_app hv,
      hm0, hvm, mulVec_zero, add_zero]
  · have h := (kal_innov_orth u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR).2 0
    have he : (kal_sys A C G D xh0 S0).innov y 0 u 0 = y 0 - fun _ => G *ᵥ xh0 := by
      funext ω
      simp [KFSystem.innov, KFSystem.xpred, kal_sys, kf_app]
    rw [he] at h
    exact h

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Vector autoregressions and the Kalman filter

Ljungqvist and Sargent (LS), §2.9, pp. 62–64.

* (2.9.1) gives `x̂_{t+1} = (A − KG)x̂_t + Ky_t` (`ivar_closed_loop`), and, from any start,
  `x̂_{t+1} = Σ_{j≤t}(A − KG)ʲKy_{t−j} + (A − KG)^{t+1}x̂₀` (`ivar_finite_lag`).
* (2.9.2) (`eq_2_9_2`): for bounded two-sided sequences and stable `A − KG`,
  `x̂_{t+1} = Σⱼ(A − KG)ʲKy_{t−j}`; then (2.9.3) (`eq_2_9_3`), the vector autoregression
  `y_t = GΣⱼ(A − KG)ʲKy_{t−j−1} + a_t`.
* (2.9.4) (`eq_2_9_4`): for the Kalman filter of §2.7 from date `0`, the innovation `a_t` is
  orthogonal to every earlier observation, `Ea_ty_s' = 0` for `s < t` (and to the earlier
  forecasts `x̂_s`, `ivar_innov_xpred`).

**Departures.** The book conditions on the semi-infinite past; that Hilbert-space construction
(the Wold decomposition, fundamentalness) is beyond the text and deferred. What is proved: the
algebraic inversion (2.9.2)–(2.9.3) for bounded two-sided paths, and the orthogonality (2.9.4)
for the filter that starts at date `0`, which is the time-`t` Kalman filter of §2.7.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory Filter Topology
open Miao.PartialInformation

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- LS, p. 62: (2.9.1) gives `x̂_{t+1} = (A − KG)x̂_t + Ky_t`. -/
theorem ivar_closed_loop (A : Matrix n n ℝ) (K : Matrix n m ℝ) (G : Matrix m n ℝ)
    (xh xh' : n → ℝ) (y a : m → ℝ) (h1 : xh' = A *ᵥ xh + K *ᵥ a) (h2 : y = G *ᵥ xh + a) :
    xh' = (A - K * G) *ᵥ xh + K *ᵥ y := by
  rw [h1, h2, mulVec_add, sub_mulVec, ← mulVec_mulVec]
  abel

omit [DecidableEq m] in
/-- LS, p. 62: iterating `x̂_{t+1} = Mx̂_t + Ky_t` from date `0`,
`x̂_{t+1} = Σ_{j≤t} MʲKy_{t−j} + M^{t+1}x̂₀`. -/
theorem ivar_finite_lag (M : Matrix n n ℝ) (K : Matrix n m ℝ) {xh : ℕ → n → ℝ} {y : ℕ → m → ℝ}
    (h : ∀ t, xh (t + 1) = M *ᵥ xh t + K *ᵥ y t) (t : ℕ) :
    xh (t + 1) = ∑ j ∈ Finset.range (t + 1), (M ^ j * K) *ᵥ y (t - j) + M ^ (t + 1) *ᵥ xh 0 := by
  set e : ℕ → m → ℝ := fun r => y (r - 1) with he
  have hrec : ∀ s, xh (s + 1) = M *ᵥ xh s + K *ᵥ e (s + 1) := fun s => by
    simp [he, h s]
  have hma := var_ma_shift hrec 0 (t + 1)
  simp only [zero_add] at hma
  rw [hma, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  simp only [he]
  congr 1
  omega

omit [DecidableEq m] in
/-- The finite-lag form for two-sided sequences: `x̂_{t+1} = Σ_{j<N} MʲKy_{t−j} + Mᴺx̂_{t+1−N}`. -/
theorem ivar_lag_int (M : Matrix n n ℝ) (K : Matrix n m ℝ) {xh : ℤ → n → ℝ} {y : ℤ → m → ℝ}
    (h : ∀ t, xh (t + 1) = M *ᵥ xh t + K *ᵥ y t) (t : ℤ) (N : ℕ) :
    xh (t + 1) = ∑ j ∈ Finset.range N, (M ^ j * K) *ᵥ y (t - j) + M ^ N *ᵥ xh (t + 1 - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ]
    have hx : xh (t + 1 - (N : ℤ)) = M *ᵥ xh (t + 1 - ((N + 1 : ℕ) : ℤ)) +
        K *ᵥ y (t + 1 - ((N + 1 : ℕ) : ℤ)) := by
      rw [← h]; congr 1; push_cast; ring
    rw [hx, mulVec_add, mulVec_mulVec, ← pow_succ, mulVec_mulVec]
    have : t + 1 - ((N + 1 : ℕ) : ℤ) = t - N := by push_cast; ring
    rw [this]
    abel

omit [DecidableEq m] in
/-- LS, (2.9.2), p. 63: if `M = A − KG` is stable and `x̂`, `y` are bounded two-sided sequences
with `x̂_{t+1} = Mx̂_t + Ky_t`, then `x̂_{t+1} = Σⱼ MʲKy_{t−j}`. -/
theorem eq_2_9_2 {M : Matrix n n ℝ} (hM : lss_IsStable M) (K : Matrix n m ℝ) {xh : ℤ → n → ℝ}
    {y : ℤ → m → ℝ} (h : ∀ t, xh (t + 1) = M *ᵥ xh t + K *ᵥ y t) {Bx By : ℝ}
    (hBx : ∀ t, ‖xh t‖ ≤ Bx) (hBy : ∀ t, ‖y t‖ ≤ By) (t : ℤ) :
    HasSum (fun j : ℕ => (M ^ j * K) *ᵥ y (t - j)) (xh (t + 1)) := by
  obtain ⟨c, a, ha0, ha1, hc, hd⟩ := hasGeomDecay_of_isStableMatrix M hM
  set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin K) with hL
  have hKy : ∀ s, ‖K *ᵥ y s‖ ≤ ‖L‖ * By := fun s => by
    have := L.le_opNorm (y s)
    exact this.trans (mul_le_mul_of_nonneg_left (hBy s) (norm_nonneg _))
  have hterm : ∀ j : ℕ, ‖(M ^ j * K) *ᵥ y (t - j)‖ ≤ c * ‖L‖ * By * a ^ j := fun j => by
    rw [← mulVec_mulVec]
    refine (hd j _).trans ?_
    calc c * a ^ j * ‖K *ᵥ y (t - j)‖ ≤ c * a ^ j * (‖L‖ * By) :=
          mul_le_mul_of_nonneg_left (hKy _) (mul_nonneg hc (pow_nonneg ha0 j))
      _ = c * ‖L‖ * By * a ^ j := by ring
  have hsum : Summable fun j : ℕ => (M ^ j * K) *ᵥ y (t - j) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one ha0 ha1).mul_left _) hterm
  have htail : Tendsto (fun N : ℕ => M ^ N *ᵥ xh (t + 1 - N)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => c * Bx * a ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul (c * Bx)
    refine squeeze_zero_norm (fun N => ?_) hlim
    refine (hd N _).trans ?_
    calc c * a ^ N * ‖xh (t + 1 - N)‖ ≤ c * a ^ N * Bx :=
          mul_le_mul_of_nonneg_left (hBx _) (mul_nonneg hc (pow_nonneg ha0 N))
      _ = c * Bx * a ^ N := by ring
  have hpart := hsum.hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ => ∑ j ∈ Finset.range N, (M ^ j * K) *ᵥ y (t - j)) =
      fun N : ℕ => xh (t + 1) - M ^ N *ᵥ xh (t + 1 - (N : ℤ)) := by
    funext N
    rw [ivar_lag_int M K h t N]
    abel
  rw [heq] at hpart
  have hlim2 : Tendsto (fun N : ℕ => xh (t + 1) - M ^ N *ᵥ xh (t + 1 - N)) atTop
      (𝓝 (xh (t + 1))) := by simpa using tendsto_const_nhds.sub htail
  have hval := tendsto_nhds_unique hpart hlim2
  rw [← hval]
  exact hsum.hasSum

omit [DecidableEq m] in
/-- LS, (2.9.3), p. 63: the vector autoregression `y_t = GΣⱼ(A − KG)ʲKy_{t−j−1} + a_t`, for
bounded two-sided paths of the time-invariant innovations representation (2.9.1) with stable
`A − KG`. -/
theorem eq_2_9_3 {A : Matrix n n ℝ} {K : Matrix n m ℝ} {G : Matrix m n ℝ}
    (hM : lss_IsStable (A - K * G)) {xh : ℤ → n → ℝ} {y a : ℤ → m → ℝ}
    (h1 : ∀ t, xh (t + 1) = A *ᵥ xh t + K *ᵥ a t) (h2 : ∀ t, y t = G *ᵥ xh t + a t)
    {Bx By : ℝ} (hBx : ∀ t, ‖xh t‖ ≤ Bx) (hBy : ∀ t, ‖y t‖ ≤ By) (t : ℤ) :
    HasSum (fun j : ℕ => (G * ((A - K * G) ^ j * K)) *ᵥ y (t - 1 - j)) (y t - a t) := by
  have hcl : ∀ s, xh (s + 1) = (A - K * G) *ᵥ xh s + K *ᵥ y s := fun s =>
    ivar_closed_loop A K G _ _ _ _ (h1 s) (h2 s)
  have h := eq_2_9_2 hM K hcl hBx hBy (t - 1)
  rw [sub_add_cancel] at h
  have hG := h.map (Matrix.mulVecLin G) (Matrix.mulVecLin G).continuous_of_finiteDimensional
  have : y t - a t = G *ᵥ xh t := by rw [h2 t]; abel
  rw [this]
  refine hG.congr_fun fun j => ?_
  simp [mulVec_mulVec]

/-! ### (2.9.4): the innovations are orthogonal to the past -/

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- LS, p. 60 and (2.9.4): the innovation `a_t` is orthogonal to the earlier forecasts:
`Ea_tx̂_s' = 0` for `s ≤ t`. -/
theorem ivar_innov_xpred [IsProbabilityMeasure μ] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ} {S0 : Matrix n n ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) (t : ℕ) :
    ∀ s, s ≤ t → kf_L2 μ ((kal_sys A C G D xh0 S0).xpred y 0 u s) ∧
      var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t)
        ((kal_sys A C G D xh0 S0).xpred y 0 u s) = 0 := by
  classical
  obtain ⟨hx', hy'⟩ := kal_model (xh0 := xh0) (S0 := S0) u hx hy
  have hΩ : ∀ t, IsUnit ((kal_sys A C G D xh0 S0).Om t).det := fun t => by
    rw [(kal_gain_eq A C G D xh0 hS0 hR t).2]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (kal_Om_posDef A C G hS0 hR t).isUnit
  have hI := fun s => KFSystem.kf_innov_L2 _ μ hx' hy' hL0 hLε hm0 hmε hSx hεε h0ε hΩ s
  have horth := (kal_innov_orth u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR).1
  intro s hs
  induction s with
  | zero =>
    refine ⟨kf_L2_const xh0, ?_⟩
    change var_mom μ _ (fun _ => xh0) = 0
    rw [kf_mom_const_right, (hI t).2]
    ext i j; simp
  | succ s ih =>
    obtain ⟨hL, hm⟩ := ih (by omega)
    rw [(eq_2_8_1 A C G D xh0 hS0 hR y u s).1]
    have hLa := (hI s).1
    refine ⟨kf_L2_add (kf_L2_app hL A) (kf_L2_app hLa _), ?_⟩
    rw [kf_mom_add_right (kf_L2_app hL A) (kf_L2_app hLa _) (hI t).1,
      kf_mom_app_right hL (hI t).1, kf_mom_app_right hLa (hI t).1, hm, horth s t (by omega)]
    simp

/-- LS, (2.9.4), p. 63: `Ea_ty_s' = 0` for every `s < t`: the innovation `a_t` is orthogonal to
the observations `y_s` that precede it, which identifies the autoregression (2.9.3). -/
theorem eq_2_9_4 [IsProbabilityMeasure μ] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ} {S0 : Matrix n n ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) (s t : ℕ) (hst : s < t) :
    var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t) (y s) = 0 := by
  classical
  obtain ⟨hx', hy'⟩ := kal_model (xh0 := xh0) (S0 := S0) u hx hy
  have hΩ : ∀ t, IsUnit ((kal_sys A C G D xh0 S0).Om t).det := fun t => by
    rw [(kal_gain_eq A C G D xh0 hS0 hR t).2]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (kal_Om_posDef A C G hS0 hR t).isUnit
  have hI := fun s => KFSystem.kf_innov_L2 _ μ hx' hy' hL0 hLε hm0 hmε hSx hεε h0ε hΩ s
  obtain ⟨hL, hm⟩ := ivar_innov_xpred u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR t s hst.le
  rw [(eq_2_8_1 A C G D xh0 hS0 hR y u s).2,
    kf_mom_add_right (kf_L2_app hL G) (hI s).1 (hI t).1, kf_mom_app_right hL (hI t).1, hm,
    (kal_innov_orth u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR).1 s t hst]
  simp

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Muth's reverse engineering of adaptive expectations

Ljungqvist and Sargent (LS), §2.10.1, pp. 64–67.

Muth's model (2.10.2) has `A = 1`, `CC' = Q`, `G = 1`, `Ev² = R`, with `Q, R > 0`.

* (2.10.3)–(2.10.4) (`eq_2_10_3`, `eq_2_10_4`): `K_t = Σ_t/(Σ_t + R)` and
  `Σ_{t+1} = Σ_t + Q − Σ_t²/(Σ_t + R) = f(Σ_t)`, `f(Σ) = (Σ(R + Q) + QR)/(Σ + R)`.
* The map `f` (Figure 2.10.1): `f(0) = Q` (`muth_f_zero`); `f` is increasing
  (`muth_f_strictMonoOn`); its unique nonnegative fixed point is
  `Σ* = (Q + √(Q² + 4QR))/2` (`muth_fixed_iff`, `muth_fixed_pos`); the slope there is
  `R²/(Σ* + R)² < 1` (`muth_slope_lt_one`); iterations converge from every `Σ₀ ≥ 0`
  (`muth_converge`), geometrically (`muth_contract`). For `Q = R = 1`, `Σ* = (1 + √5)/2`
  (`muth_fig_2_10_1`).
* The steady-state gain `K = Σ*/(Σ* + R) ∈ (0, 1)` (`muth_K_mem`) depends only on `Q/R`
  (`muth_K_eq`) and is increasing in it (`muth_K_strictMono`).
* (2.10.5) (`eq_2_10_5`); the geometric distributed lag (`muth_distributed_lag`); (2.10.1a) and
  (2.10.1b) agree on bounded two-sided paths (`eq_2_10_1`); the forecast is the same at every
  horizon (2.10.6) (`eq_2_10_6`); and the first difference of `y` is the MA(1) (2.10.7)
  (`eq_2_10_7`).
-/

namespace LS.TimeSeries

open Filter Topology

/-- LS, (2.10.4), p. 65: the Riccati map `f(Σ) = (Σ(R + Q) + QR)/(Σ + R)` of Muth's model. -/
noncomputable def muth_f (Q R S : ℝ) : ℝ := (S * (R + Q) + Q * R) / (S + R)

/-- LS, (2.10.3), p. 65: with `A = 1`, `CC' = Q`, `G = 1`, the Kalman gain is `Σ/(Σ + R)` and the
Riccati equation (2.7.15) is `Σ_{t+1} = Σ_t + Q − Σ_t²/(Σ_t + R)`. -/
theorem eq_2_10_3 (Q R S : ℝ) :
    1 * S * 1 * (1 * S * 1 + R)⁻¹ = S / (S + R) ∧
      1 * S * 1 + Q - 1 * S * 1 * (1 * S * 1 + R)⁻¹ * 1 * S * 1 = S + Q - S ^ 2 / (S + R) := by
  constructor
  · simp [div_eq_mul_inv]
  · simp only [one_mul, mul_one]; ring

/-- LS, (2.10.4), p. 65: `Σ + Q − Σ²/(Σ + R) = (Σ(R + Q) + QR)/(Σ + R)`. -/
theorem eq_2_10_4 {R S : ℝ} (Q : ℝ) (h : S + R ≠ 0) : S + Q - S ^ 2 / (S + R) = muth_f Q R S := by
  unfold muth_f
  field_simp
  ring

/-- LS, p. 66: `f(0) = Q`. -/
theorem muth_f_zero (Q : ℝ) {R : ℝ} (hR : 0 < R) : muth_f Q R 0 = Q := by
  unfold muth_f
  field_simp
  ring

/-- `f(a) − f(b) = R²(a − b)/((a + R)(b + R))`. -/
theorem muth_f_sub (Q : ℝ) {R a b : ℝ} (ha : a + R ≠ 0) (hb : b + R ≠ 0) :
    muth_f Q R a - muth_f Q R b = R ^ 2 * (a - b) / ((a + R) * (b + R)) := by
  unfold muth_f
  field_simp
  ring

/-- LS, Figure 2.10.1: `f` is strictly increasing on `Σ ≥ 0`. -/
theorem muth_f_strictMonoOn (Q : ℝ) {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (muth_f Q R) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 < a + R := by have := Set.mem_Ici.1 ha; linarith
  have hb' : 0 < b + R := by have := Set.mem_Ici.1 hb; linarith
  have := muth_f_sub Q ha'.ne' hb'.ne'
  have hpos : 0 < R ^ 2 * (b - a) / ((b + R) * (a + R)) :=
    div_pos (mul_pos (by positivity) (by linarith)) (mul_pos hb' ha')
  have h2 := muth_f_sub Q hb'.ne' ha'.ne'
  linarith

/-- The fixed point `Σ* = (Q + √(Q² + 4QR))/2`. -/
noncomputable def muth_Sstar (Q R : ℝ) : ℝ := (Q + Real.sqrt (Q ^ 2 + 4 * Q * R)) / 2

/-- `Σ* > 0` when `Q > 0`. -/
theorem muth_Sstar_pos {Q : ℝ} (R : ℝ) (hQ : 0 < Q) : 0 < muth_Sstar Q R := by
  unfold muth_Sstar
  have := Real.sqrt_nonneg (Q ^ 2 + 4 * Q * R)
  linarith

/-- `Σ*² = QΣ* + QR`. -/
theorem muth_Sstar_sq {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    muth_Sstar Q R ^ 2 = Q * muth_Sstar Q R + Q * R := by
  unfold muth_Sstar
  have h := Real.sq_sqrt (show 0 ≤ Q ^ 2 + 4 * Q * R by positivity)
  nlinarith [h]

/-- LS, p. 65 (Figure 2.10.1): for `Σ ≥ 0`, `f(Σ) = Σ` iff `Σ = Σ* = (Q + √(Q² + 4QR))/2`. -/
theorem muth_fixed_iff {Q R S : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 ≤ S) :
    muth_f Q R S = S ↔ S = muth_Sstar Q R := by
  have hSR : S + R ≠ 0 := by linarith
  have hq : muth_f Q R S = S ↔ S ^ 2 = Q * S + Q * R := by
    unfold muth_f
    rw [div_eq_iff hSR]
    constructor <;> intro h <;> nlinarith
  rw [hq]
  have hs := muth_Sstar_sq hQ hR
  have hpos := muth_Sstar_pos R hQ
  constructor
  · intro h
    have hfac : (S - muth_Sstar Q R) * (S + muth_Sstar Q R - Q) = 0 := by nlinarith
    rcases mul_eq_zero.1 hfac with h1 | h1
    · linarith
    · -- `S = Q − Σ*` is negative, contradicting `S ≥ 0`, unless it equals `Σ*`
      have hlt : Q - muth_Sstar Q R < 0 := by
        have : Q * R > 0 := mul_pos hQ hR
        nlinarith
      linarith
  · rintro rfl; exact hs

/-- The fixed point is a fixed point. -/
theorem muth_fixed_pos {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    muth_f Q R (muth_Sstar Q R) = muth_Sstar Q R :=
  (muth_fixed_iff hQ hR (muth_Sstar_pos R hQ).le).2 rfl

/-- The derivative of `f`: `f'(Σ) = R²/(Σ + R)²`. -/
theorem muth_hasDerivAt (Q : ℝ) {R S : ℝ} (h : S + R ≠ 0) :
    HasDerivAt (muth_f Q R) (R ^ 2 / (S + R) ^ 2) S := by
  have h1 : HasDerivAt (fun S => S * (R + Q) + Q * R) (R + Q) S := by
    simpa using ((hasDerivAt_id S).mul_const (R + Q)).add_const (Q * R)
  have h2 : HasDerivAt (fun S => S + R) 1 S := by simpa using (hasDerivAt_id S).add_const R
  have h3 : HasDerivAt (muth_f Q R)
      (((R + Q) * (S + R) - (S * (R + Q) + Q * R) * 1) / (S + R) ^ 2) S := h1.div h2 h
  convert h3 using 1
  field_simp
  ring

/-- LS, p. 66: the slope of `f` at the fixed point is `R²/(Σ* + R)² < 1`, so the iterations
converge. -/
theorem muth_slope_lt_one {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    HasDerivAt (muth_f Q R) (R ^ 2 / (muth_Sstar Q R + R) ^ 2) (muth_Sstar Q R) ∧
      R ^ 2 / (muth_Sstar Q R + R) ^ 2 < 1 := by
  have hp := muth_Sstar_pos R hQ
  refine ⟨muth_hasDerivAt Q (by linarith), ?_⟩
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The contraction towards `Σ*`: for `Σ ≥ 0`, `|f(Σ) − Σ*| ≤ (R/(Σ* + R))|Σ − Σ*|`. -/
theorem muth_contract {Q R S : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 ≤ S) :
    |muth_f Q R S - muth_Sstar Q R| ≤ R / (muth_Sstar Q R + R) * |S - muth_Sstar Q R| := by
  have hp := muth_Sstar_pos R hQ
  have h1 : S + R ≠ 0 := by linarith
  have h2 : muth_Sstar Q R + R ≠ 0 := by linarith
  conv_lhs => rw [← muth_fixed_pos hQ hR]
  rw [muth_f_sub Q h1 h2, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2),
    abs_of_pos (by positivity : 0 < (S + R) * (muth_Sstar Q R + R))]
  rw [div_le_iff₀ (by positivity)]
  have hk : R / (muth_Sstar Q R + R) * |S - muth_Sstar Q R| * ((S + R) * (muth_Sstar Q R + R)) =
      R * (S + R) * |S - muth_Sstar Q R| := by field_simp
  rw [hk]
  have h3 : R ^ 2 ≤ R * (S + R) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (S - muth_Sstar Q R))]

/-- LS, p. 66: iterating `Σ_{t+1} = f(Σ_t)` from any `Σ₀ ≥ 0` converges to `Σ*`. -/
theorem muth_converge {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) {S0 : ℝ} (hS0 : 0 ≤ S0) :
    Tendsto (fun t => (muth_f Q R)^[t] S0) atTop (𝓝 (muth_Sstar Q R)) := by
  have hp := muth_Sstar_pos R hQ
  set c := R / (muth_Sstar Q R + R) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by rw [hc, div_lt_one (by linarith)]; linarith
  have hnn : ∀ t, 0 ≤ (muth_f Q R)^[t] S0 := by
    intro t
    induction t with
    | zero => exact hS0
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      unfold muth_f
      have : 0 < (muth_f Q R)^[t] S0 + R := by linarith
      positivity
  have hbound : ∀ t, |(muth_f Q R)^[t] S0 - muth_Sstar Q R| ≤ c ^ t * |S0 - muth_Sstar Q R| := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc |muth_f Q R ((muth_f Q R)^[t] S0) - muth_Sstar Q R| ≤
            c * |(muth_f Q R)^[t] S0 - muth_Sstar Q R| := muth_contract hQ hR (hnn t)
        _ ≤ c * (c ^ t * |S0 - muth_Sstar Q R|) := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ t * c * |S0 - muth_Sstar Q R| := by ring
  have hlim : Tendsto (fun t : ℕ => c ^ t * |S0 - muth_Sstar Q R|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const _
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun t => dist_nonneg) (fun t => by rw [Real.dist_eq]; exact hbound t) hlim

/-- LS, Figure 2.10.1 (`Q = R = 1`): the fixed point is `(1 + √5)/2`. -/
theorem muth_fig_2_10_1 : muth_Sstar 1 1 = (1 + Real.sqrt 5) / 2 := by
  unfold muth_Sstar; norm_num

/-- The steady-state gain `K = Σ*/(Σ* + R)`. -/
noncomputable def muth_K (Q R : ℝ) : ℝ := muth_Sstar Q R / (muth_Sstar Q R + R)

/-- LS, p. 66: `K = Σ*/(Σ* + R) ∈ (0, 1)`. -/
theorem muth_K_mem {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : 0 < muth_K Q R ∧ muth_K Q R < 1 := by
  have hp := muth_Sstar_pos R hQ
  unfold muth_K
  exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩

/-- The gain as a function of the signal-to-noise ratio `r = Q/R`. -/
noncomputable def muth_kappa (r : ℝ) : ℝ :=
  ((r + Real.sqrt (r ^ 2 + 4 * r)) / 2) / ((r + Real.sqrt (r ^ 2 + 4 * r)) / 2 + 1)

/-- LS, p. 66: `K` depends on `Q` and `R` only through `Q/R`: `K = κ(Q/R)`. -/
theorem muth_K_eq {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : muth_K Q R = muth_kappa (Q / R) := by
  have hsq : Real.sqrt (Q ^ 2 + 4 * Q * R) = R * Real.sqrt ((Q / R) ^ 2 + 4 * (Q / R)) := by
    rw [show (Q / R) ^ 2 + 4 * (Q / R) = (Q ^ 2 + 4 * Q * R) / R ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq hR.le]
    field_simp
  unfold muth_K muth_Sstar muth_kappa
  rw [hsq]
  have hp : 0 < Q / R + Real.sqrt ((Q / R) ^ 2 + 4 * (Q / R)) := by
    have := Real.sqrt_nonneg ((Q / R) ^ 2 + 4 * (Q / R)); have := div_pos hQ hR; linarith
  field_simp

/-- LS, p. 66: "`K ∈ [0, 1]` is an increasing function of `Q/R`". -/
theorem muth_K_strictMono : StrictMonoOn muth_kappa (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  set sa := (a + Real.sqrt (a ^ 2 + 4 * a)) / 2
  set sb := (b + Real.sqrt (b ^ 2 + 4 * b)) / 2
  have hsq : Real.sqrt (a ^ 2 + 4 * a) < Real.sqrt (b ^ 2 + 4 * b) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hs : sa < sb := by simp only [sa, sb]; linarith
  have hsa : 0 < sa := by
    simp only [sa]; have := Real.sqrt_nonneg (a ^ 2 + 4 * a); linarith
  have hsb : 0 < sb := by linarith
  change sa / (sa + 1) < sb / (sb + 1)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### The adaptive-expectations formula -/

/-- LS, (2.10.5), p. 66: `x̂_{t+1} = x̂_t + Ka_t`, `a_t = y_t − x̂_t`, is
`x̂_{t+1} = (1 − K)x̂_t + Ky_t`. -/
theorem eq_2_10_5 (K xh y : ℝ) : xh + K * (y - xh) = (1 - K) * xh + K * y := by ring

/-- LS, p. 66 (the distributed lag of Cagan and Friedman): iterating (2.10.5),
`x̂_{t+1} = KΣ_{j≤t}(1 − K)ʲy_{t−j} + (1 − K)^{t+1}x̂₀`. -/
theorem muth_distributed_lag (K : ℝ) {xh y : ℕ → ℝ}
    (h : ∀ t, xh (t + 1) = (1 - K) * xh t + K * y t) (t : ℕ) :
    xh (t + 1) = K * ∑ j ∈ Finset.range (t + 1), (1 - K) ^ j * y (t - j) +
      (1 - K) ^ (t + 1) * xh 0 := by
  induction t with
  | zero => rw [h 0]; simp; ring
  | succ t ih =>
    rw [h (t + 1), ih]
    have hs : ∑ j ∈ Finset.range (t + 1 + 1), (1 - K) ^ j * y (t + 1 - j) =
        (1 - K) * (∑ j ∈ Finset.range (t + 1), (1 - K) ^ j * y (t - j)) + y (t + 1) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show t + 1 - (j + 1) = t - j by omega]; ring
      · simp
    rw [hs]
    ring

/-- LS, (2.10.1), p. 64: for a bounded two-sided path `y` and `K ∈ (0, 1)`, the geometric
distributed lag `y*_{t+1} = KΣⱼ(1 − K)ʲy_{t−j}` (2.10.1a) satisfies the recursion
`y*_{t+1} = (1 − K)y*_t + Ky_t` (2.10.1b). -/
theorem eq_2_10_1 {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) {y : ℤ → ℝ} {B : ℝ}
    (hB : ∀ t, |y t| ≤ B) (t : ℤ) :
    K * ∑' j : ℕ, (1 - K) ^ j * y (t - j) =
      (1 - K) * (K * ∑' j : ℕ, (1 - K) ^ j * y (t - 1 - j)) + K * y t := by
  have hs : ∀ s : ℤ, Summable fun j : ℕ => (1 - K) ^ j * y (s - j) := fun s =>
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (r := 1 - K) (by linarith) (by linarith)).mul_right B)
      fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) j)]
        exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg (by linarith) j)
  rw [(hs t).tsum_eq_zero_add]
  have : ∀ j : ℕ, (1 - K) ^ (j + 1) * y (t - ↑(j + 1)) = (1 - K) * ((1 - K) ^ j * y (t - 1 - j)) :=
    fun j => by rw [show t - ↑(j + 1) = t - 1 - j by push_cast; ring]; ring
  simp only [this, tsum_mul_left]
  simp
  ring

/-- LS, (2.10.6), p. 66: in Muth's model `A = G = 1`, so `E[y_{t+j} | y^{t−1}] = GAʲx̂_t = x̂_t` for
every horizon `j`: the adaptive forecast is optimal at all horizons. -/
theorem eq_2_10_6 (xh : ℝ) (j : ℕ) : 1 * 1 ^ j * xh = xh := by simp

/-- LS, (2.10.7), p. 67: from the innovations representation `x̂_{t+1} = x̂_t + Ka_t`,
`y_t = x̂_t + a_t`, the first difference is the MA(1) `y_{t+1} − y_t = a_{t+1} + (K − 1)a_t`. -/
theorem eq_2_10_7 {K : ℝ} {xh y a : ℕ → ℝ} (h1 : ∀ t, xh (t + 1) = xh t + K * a t)
    (h2 : ∀ t, y t = xh t + a t) (t : ℕ) : y (t + 1) - y t = a (t + 1) + (K - 1) * a t := by
  rw [h2, h2, h1]; ring

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Jovanovic's signal extraction problem

Ljungqvist and Sargent (LS), §2.10.2, pp. 67–68.

`A = 1`, `C = 0`, `G = 1`, `R > 0`: the hidden state is a constant match parameter `θ`, observed
with noise. `m_t = E[θ | y^t]`, `Σ_{t+1} = E(θ − m_t)²`.

* (2.10.8) (`eq_2_10_8`): `K_t = Σ_t/(Σ_t + R)`, `Σ_{t+1} = Σ_tR/(Σ_t + R)`, from the Kalman
  formulas with `Q = 0`; and `m_t = (1 − K_t)m_{t−1} + K_ty_t`.
* (2.10.9) (`eq_2_10_9`): the precision is additive, `1/Σ_{t+1} = 1/Σ_t + 1/R`; hence
  `Σ_t = Σ₀R/(R + tΣ₀)` (`jov_closed`), the precision grows without bound and `Σ_t → 0`
  (`jov_tendsto_zero`): "the value of the match parameter is eventually learned". With `Q = 0`,
  `Σ = 0` is the only fixed point of `f` (`jov_fixed_zero`).
* Footnote 24: with zero initial precision, `Σ_t = R/t` and `K_t = 1/(t + 1)` (`jov_fn24`), and
  `m_t` is the sample mean (`jov_sample_mean`).
* p. 68: `E(m_{t+1} − m_t)² = K²_{t+1}(Σ_{t+1} + R) = Σ²_{t+1}/(Σ_{t+1} + R)`
  (`jov_increment_var`), and `g_{t+1}u_{t+1} = K_{t+1}a_{t+1}` with `g = (Σ²/(Σ + R))^{1/2}` and
  `u = a/(Σ + R)^{1/2}` (`jov_g`).

**Departures.** Footnote 24 prints "`Σ₁ = t/R`" for the solution of (2.10.9); it is the precision
`1/Σ_t = t/R`, i.e. `Σ_t = R/t`, as the footnote's own conclusion states. The text takes the
innovation variance `σ²_{a,t+1} = Σ_{t+1} + R` "from equation (5.6.5)"; it is (2.7.14)/(2.8.1)
of this chapter (`kal_innov_cov`).
-/

namespace LS.TimeSeries

open Filter Topology

/-- LS, (2.10.8), p. 67: with `A = 1`, `CC' = 0`, `G = 1`, the gain is `Σ_t/(Σ_t + R)`, the
Riccati equation is `Σ_{t+1} = Σ_tR/(Σ_t + R)` (Muth's map with `Q = 0`), and the update
`m_t = m_{t−1} + K_t(y_t − m_{t−1})` is `(1 − K_t)m_{t−1} + K_ty_t`. -/
theorem eq_2_10_8 {R S : ℝ} (h : S + R ≠ 0) (m y : ℝ) :
    S + 0 - S ^ 2 / (S + R) = S * R / (S + R) ∧ muth_f 0 R S = S * R / (S + R) ∧
      m + S / (S + R) * (y - m) = (1 - S / (S + R)) * m + S / (S + R) * y := by
  refine ⟨?_, ?_, by ring⟩
  · field_simp; ring
  · unfold muth_f; congr 1; ring

/-- LS, (2.10.9), p. 67: `1/Σ_{t+1} = 1/Σ_t + 1/R` for `Σ_t > 0`. -/
theorem eq_2_10_9 {R S : ℝ} (hR : 0 < R) (hS : 0 < S) : 1 / (S * R / (S + R)) = 1 / S + 1 / R := by
  field_simp
  ring

/-- The variances `Σ_t` of Jovanovic's filter: `Σ_{t+1} = Σ_tR/(Σ_t + R)`. -/
noncomputable def jov_Sigma (R S0 : ℝ) : ℕ → ℝ
  | 0 => S0
  | t + 1 => jov_Sigma R S0 t * R / (jov_Sigma R S0 t + R)

/-- LS, (2.10.9), p. 67, solved: `Σ_t = Σ₀R/(R + tΣ₀)`. -/
theorem jov_closed {R S0 : ℝ} (hR : 0 < R) (hS0 : 0 ≤ S0) (t : ℕ) :
    jov_Sigma R S0 t = S0 * R / (R + t * S0) := by
  induction t with
  | zero => simp [jov_Sigma]; field_simp
  | succ t ih =>
    rw [jov_Sigma, ih]
    have h1 : 0 < R + t * S0 := by positivity
    have h2 : 0 < R + (t + 1 : ℕ) * S0 := by positivity
    push_cast at h2 ⊢
    field_simp
    ring

/-- LS, p. 67: the precision `1/Σ_t = 1/Σ₀ + t/R` increases without bound and `Σ_t → 0`. -/
theorem jov_tendsto_zero {R S0 : ℝ} (hR : 0 < R) (hS0 : 0 < S0) :
    (∀ t : ℕ, 1 / jov_Sigma R S0 t = 1 / S0 + t / R) ∧
      Tendsto (jov_Sigma R S0) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [jov_closed hR hS0.le]
    field_simp
  · have h : jov_Sigma R S0 = fun t : ℕ => S0 * R / (R + t * S0) :=
      funext fun t => jov_closed hR hS0.le t
    rw [h]
    have hden : Tendsto (fun t : ℕ => R + (t : ℝ) * S0) atTop atTop :=
      tendsto_atTop_add_const_left _ R
        (tendsto_natCast_atTop_atTop.atTop_mul_const hS0)
    simpa [div_eq_mul_inv] using hden.inv_tendsto_atTop.const_mul (S0 * R)

/-- LS, p. 67 (Figure 2.10.1 with `Q = 0`): for `Σ ≥ 0`, `f(Σ) = Σ` iff `Σ = 0`. -/
theorem jov_fixed_zero {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S) : muth_f 0 R S = S ↔ S = 0 := by
  unfold muth_f
  have h : S + R ≠ 0 := by linarith
  rw [div_eq_iff h]
  constructor
  · intro hh; nlinarith
  · rintro rfl; ring

/-- LS, footnote 24, p. 67–68: with zero initial precision, `1/Σ_t = t/R`, i.e. `Σ_t = R/t` for
`t ≥ 1`, and then `K_t = Σ_t/(Σ_t + R) = 1/(t + 1)`. -/
theorem jov_fn24 {R : ℝ} (hR : 0 < R) (t : ℕ) (ht : 1 ≤ t) :
    (R / t) * R / (R / t + R) = R / (t + 1 : ℕ) ∧ (R / t) / (R / t + R) = 1 / (t + 1 : ℕ) := by
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast
  constructor <;> field_simp <;> ring

/-- LS, footnote 24, p. 68: with `K_t = 1/(t + 1)` and `m₀ = y₀`, the recursion (2.10.8a)
`m_t = [1 − (t + 1)⁻¹]m_{t−1} + (t + 1)⁻¹y_t` gives the sample mean
`m_t = (t + 1)⁻¹Σ_{s≤t} y_s`. -/
theorem jov_sample_mean {m y : ℕ → ℝ} (h0 : m 0 = y 0)
    (h : ∀ t, m (t + 1) = (1 - 1 / ((t + 1 : ℕ) + 1 : ℝ)) * m t + 1 / ((t + 1 : ℕ) + 1 : ℝ) *
      y (t + 1)) (t : ℕ) :
    m t = (1 / ((t : ℝ) + 1)) * ∑ s ∈ Finset.range (t + 1), y s := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [h t, ih, Finset.sum_range_succ _ (t + 1)]
    push_cast
    field_simp
    ring

/-- LS, p. 68: `E(m_{t+1} − m_t)² = K²_{t+1}σ²_{a,t+1}` with `σ²_{a,t+1} = Σ_{t+1} + R` equals
`Σ²_{t+1}/(Σ_{t+1} + R)`. -/
theorem jov_increment_var {R S : ℝ} (h : S + R ≠ 0) :
    (S / (S + R)) ^ 2 * (S + R) = S ^ 2 / (S + R) := by
  field_simp

/-- LS, p. 68: with `g = (Σ²/(Σ + R))^{1/2}` and the standardised innovation
`u = a/(Σ + R)^{1/2}`, `gu = Ka` (`Σ ≥ 0`, `R > 0`). -/
theorem jov_g {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S) (a : ℝ) :
    Real.sqrt (S ^ 2 / (S + R)) * (a / Real.sqrt (S + R)) = S / (S + R) * a := by
  have hSR : 0 < S + R := by linarith
  rw [Real.sqrt_div' _ hSR.le, Real.sqrt_sq hS]
  have hs : 0 < Real.sqrt (S + R) := Real.sqrt_pos.2 hSR
  field_simp
  rw [Real.sq_sqrt hSR.le]

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The spectrum

Ljungqvist and Sargent (LS), §2.11, pp. 68–72.

* (2.11.1) (`spec_density`): the spectral density matrix `S(ω) = Σ_τ C(τ)e^{−iωτ}` of a
  covariogram `C : ℤ → ℝ^{n×n}`; entrywise it is `2π` times AKMM's spectrum `specC`
  (`spec_density_apply`).
* The inversion formula (p. 69, beyond the text's proof; reusing AKMM, Appendix 14.A): for an
  absolutely summable covariogram, `C(τ) = (1/2π)∫_{−π}^{π} S(ω)e^{iωτ}dω` (`spec_inversion`),
  in particular `C(0) = (1/2π)∫S` (`spec_variance`); and `S(0) = Σ_τ C(τ)` (`spec_zero`).
* (2.11.2) (`eq_2_11_2`): for `x_{t+1} = Ax_t + Cw_{t+1}` with `A` stable and the stationary
  covariogram `C(τ) = A^τΣ∞`, `C(−τ) = Σ∞A'^τ` (`spec_cov`), the spectral density is
  `(I − Ae^{−iω})⁻¹CC'(I − A'e^{iω})⁻¹`. The proof sums the two Neumann series
  `Σ_k zᵏMᵏ = (I − zM)⁻¹` (`spec_neumann`) and uses the Lyapunov equation `Σ∞ = AΣ∞A' + CC'`.
* §2.11.1, corrections: for `(1 − .98L)y_t = (1 − .7L)w_t` (Figure 2.11.4) the impulse response
  after the first lag declines as `.98ʲ`, not `.99ʲ` (`spec_fig_2_11_4`); for `(1 − .8L⁴)y_t = w_t`
  (Figure 2.11.3) the spectrum `1/|1 − .8e^{−4iω}|²` peaks at `ω = 0` as well as at `π/2` and `π`
  (`spec_fig_2_11_3`).
* The squared gain of `1 ± L` (used in Exercise 2.15): `|1 + e^{−iω}|² = 2 + 2cos ω`,
  `|1 − e^{−iω}|² = 2 − 2cos ω` (`spec_normSq_one_add_exp`, `spec_normSq_one_sub_exp`).

**Departures.** (2.11.2) is proved for stable `A` (Condition A1); footnote 25's case of a unit
eigenvalue for the constant is not treated. The figures and their qualitative descriptions are
not formalised beyond the two corrections.
-/

namespace LS.TimeSeries

open Complex Matrix Filter Topology MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### (2.11.1) and the inversion formula -/

/-- LS, (2.11.1), p. 69: the spectral density matrix `S(ω) = Σ_τ C(τ)e^{−iωτ}`. -/
noncomputable def spec_density (Cv : ℤ → Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∑' τ : ℤ, (Cv τ i j : ℂ) * Complex.exp (((-(τ * ω) : ℝ) : ℂ) * I)

omit [Fintype n] [DecidableEq n] in
/-- Entrywise, `S(ω)` is `2π` times AKMM's spectrum `s(ω) = (1/2π)Σₖγₖe^{−ikω}`. -/
theorem spec_density_apply (Cv : ℤ → Matrix n n ℝ) (ω : ℝ) (i j : n) :
    spec_density Cv ω i j = (2 * Real.pi : ℂ) * AKMM.RealBusinessCycles.specC (fun τ => Cv τ i j) ω
    := by
  simp only [spec_density, of_apply, AKMM.RealBusinessCycles.specC]
  have : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [← mul_assoc, mul_one_div_cancel this, one_mul]

omit [Fintype n] [DecidableEq n] in
/-- LS, p. 69 (the Fourier inversion formula): if `Σ_τ |C_{ij}(τ)| < ∞`, then
`C_{ij}(τ) = (1/2π)∫_{−π}^{π} S_{ij}(ω)e^{iωτ}dω`. -/
theorem spec_inversion (Cv : ℤ → Matrix n n ℝ) (i j : n) (hs : Summable fun τ => |Cv τ i j|)
    (τ : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi,
        (1 / (2 * Real.pi) : ℂ) * spec_density Cv ω i j * Complex.exp ((((τ : ℝ) * ω : ℝ) : ℂ) * I)
      = Cv τ i j := by
  have h := AKMM.RealBusinessCycles.appx_inversion (fun τ => Cv τ i j) hs τ
  rw [← h]
  congr 1

omit [Fintype n] [DecidableEq n] in
/-- LS, p. 69: setting `τ = 0`, `C(0) = (1/2π)∫_{−π}^{π} S(ω)dω`: the spectral density
decomposes the covariance across frequencies. -/
theorem spec_variance (Cv : ℤ → Matrix n n ℝ) (i j : n) (hs : Summable fun τ => |Cv τ i j|) :
    ∫ ω in (-Real.pi)..Real.pi, (1 / (2 * Real.pi) : ℂ) * spec_density Cv ω i j = Cv 0 i j := by
  have := spec_inversion Cv i j hs 0
  simpa using this

omit [Fintype n] [DecidableEq n] in
/-- LS, p. 69: at `ω = 0`, `S(0) = Σ_τ C(τ)`. -/
theorem spec_zero (Cv : ℤ → Matrix n n ℝ) (i j : n) :
    spec_density Cv 0 i j = ∑' τ : ℤ, (Cv τ i j : ℂ) := by
  simp [spec_density]

/-! ### Neumann series -/

/-- Entries of the powers of a stable matrix decay geometrically: `|(Mᵏ)ᵢⱼ| ≤ caᵏ`. -/
theorem spec_entry_bound {M : Matrix n n ℝ} (hM : lss_IsStable M) :
    ∃ c a : ℝ, 0 ≤ c ∧ 0 ≤ a ∧ a < 1 ∧ ∀ k i j, |(M ^ k) i j| ≤ c * a ^ k := by
  obtain ⟨c, a, ha0, ha1, hc, hd⟩ := Miao.PartialInformation.hasGeomDecay_of_isStableMatrix M hM
  refine ⟨c, a, hc, ha0, ha1, fun k i j => ?_⟩
  have h1 := hd k (Pi.single j 1)
  have h2 : (M ^ k *ᵥ Pi.single j (1 : ℝ)) i = (M ^ k) i j := by simp [mulVec_single]
  have h3 : ‖(Pi.single j (1 : ℝ) : n → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2
    fun l => by by_cases h : l = j <;> simp [h]
  calc |(M ^ k) i j| = ‖(M ^ k *ᵥ Pi.single j (1 : ℝ)) i‖ := by rw [h2, Real.norm_eq_abs]
    _ ≤ ‖M ^ k *ᵥ Pi.single j (1 : ℝ)‖ := norm_le_pi_norm _ i
    _ ≤ c * a ^ k * ‖(Pi.single j (1 : ℝ) : n → ℝ)‖ := h1
    _ ≤ c * a ^ k := by
        have : 0 ≤ c * a ^ k := mul_nonneg hc (pow_nonneg ha0 k)
        nlinarith

/-- The Neumann series of the resolvent: if `|(Mᵏ)ᵢⱼ| ≤ caᵏ` with `a < 1` and `‖z‖ ≤ 1`, then
`T = Σₖ zᵏMᵏ` (entrywise) satisfies `(I − zM)T = I`. -/
theorem spec_neumann {M : Matrix n n ℝ} {c a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : ∀ k i j, |(M ^ k) i j| ≤ c * a ^ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∀ i j, Summable fun k : ℕ => z ^ k * ((M ^ k) i j : ℂ)) ∧
      (1 - z • M.map Complex.ofRealHom) *
        Matrix.of (fun i j => ∑' k : ℕ, z ^ k * ((M ^ k) i j : ℂ)) = 1 := by
  have hs : ∀ i j, Summable fun k : ℕ => z ^ k * ((M ^ k) i j : ℂ) := fun i j =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one ha0 ha1).mul_left c) fun k => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z‖ ^ k * |(M ^ k) i j| ≤ 1 * (c * a ^ k) :=
            mul_le_mul (pow_le_one₀ (norm_nonneg z) hz) (hb k i j) (abs_nonneg _) zero_le_one
        _ = c * a ^ k := one_mul _
  refine ⟨hs, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, of_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ l, (1 : Matrix n n ℂ) i l * ∑' k : ℕ, z ^ k * ((M ^ k) l j : ℂ) =
      ∑' k : ℕ, z ^ k * ((M ^ k) i j : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [one_apply, Ne.symm hb]
    · simp
  have h2 : ∑ l, z * (Complex.ofRealHom (M i l)) * ∑' k : ℕ, z ^ k * ((M ^ k) l j : ℂ) =
      ∑' k : ℕ, z ^ (k + 1) * ((M ^ (k + 1)) i j : ℂ) := by
    have e : ∀ l, z * (Complex.ofRealHom (M i l)) * ∑' k : ℕ, z ^ k * ((M ^ k) l j : ℂ) =
        ∑' k : ℕ, z ^ (k + 1) * ((M i l : ℂ) * ((M ^ k) l j : ℂ)) := fun l => by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      simp only [Complex.ofRealHom_eq_coe, pow_succ]
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, ← Summable.tsum_finsetSum]
    · refine tsum_congr fun k => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [pow_succ' M k, Matrix.mul_apply]
      push_cast
      rfl
    · intro l _
      refine ((hs l j).mul_left (z * (M i l : ℂ))).congr fun k => ?_
      ring
  rw [h1, h2, (hs i j).tsum_eq_zero_add]
  rw [add_sub_cancel_right]
  by_cases hij : i = j
  · subst hij; simp
  · simp [one_apply, hij]

/-! ### (2.11.2) -/

/-- The stationary covariogram of `x_{t+1} = Ax_t + Cw_{t+1}` (LS, (2.4.11), p. 47):
`C(τ) = A^τΣ∞` for `τ ≥ 0` and `C(τ) = Σ∞(A')^{−τ}` for `τ < 0`. -/
def spec_cov (A Sg : Matrix n n ℝ) (τ : ℤ) : Matrix n n ℝ :=
  if 0 ≤ τ then A ^ τ.toNat * Sg else Sg * Aᵀ ^ (-τ).toNat

/-- The algebra behind (2.11.2), part 1. -/
theorem spec_alg0 {X Y Sc : Matrix n n ℂ} (hX : IsUnit X.det) (hY : IsUnit Y.det) :
    X⁻¹ * (Sc * Y + X * Sc - X * Sc * Y) * Y⁻¹ = X⁻¹ * Sc + Sc * (Y⁻¹ - 1) := by
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hY, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hX]
  abel

/-- The algebra behind (2.11.2), part 2: with `zw = 1` and `Σ = AΣB + P`,
`(I − zA)⁻¹Σ + Σ((I − wB)⁻¹ − I) = (I − zA)⁻¹P(I − wB)⁻¹`. -/
theorem spec_alg {Sc Ac Bc P : Matrix n n ℂ} {z w : ℂ} (hzw : z * w = 1)
    (hS : Sc = Ac * Sc * Bc + P) (hX : IsUnit (1 - z • Ac).det) (hY : IsUnit (1 - w • Bc).det) :
    (1 - z • Ac)⁻¹ * Sc + Sc * ((1 - w • Bc)⁻¹ - 1) =
      (1 - z • Ac)⁻¹ * P * (1 - w • Bc)⁻¹ := by
  rw [← spec_alg0 hX hY]
  congr 2
  have hP : P = Sc - Ac * Sc * Bc := eq_sub_of_add_eq' hS.symm
  rw [hP]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, smul_sub, mul_comm w z, hzw, one_smul, Matrix.mul_assoc]
  abel

/-- The nonnegative lags of the spectral sum. -/
theorem spec_pos_hasSum (A Sg : Matrix n n ℝ) (ω : ℝ) (i j : n)
    (hsz : ∀ i l, Summable fun m : ℕ => Complex.exp (-(ω * I)) ^ m * ((A ^ m) i l : ℂ)) :
    HasSum (fun m : ℕ => ((spec_cov A Sg (m : ℤ)) i j : ℂ) *
        Complex.exp (((-((m : ℤ) * ω) : ℝ) : ℂ) * I))
      (∑ l, (∑' m : ℕ, Complex.exp (-(ω * I)) ^ m * ((A ^ m) i l : ℂ)) * (Sg l j : ℂ)) := by
  have e : ∀ m : ℕ, ((spec_cov A Sg (m : ℤ)) i j : ℂ) *
      Complex.exp (((-((m : ℤ) * ω) : ℝ) : ℂ) * I) =
      ∑ l, Complex.exp (-(ω * I)) ^ m * ((A ^ m) i l : ℂ) * (Sg l j : ℂ) := fun m => by
    have hexp : Complex.exp (((-((m : ℤ) * ω) : ℝ) : ℂ) * I) = Complex.exp (-(ω * I)) ^ m := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp only [spec_cov, Nat.cast_nonneg, ite_true, Int.toNat_natCast, mul_apply, hexp]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  exact hasSum_sum fun l _ => ((hsz i l).hasSum.mul_right _)

/-- The negative lags of the spectral sum. -/
theorem spec_neg_hasSum (A Sg : Matrix n n ℝ) (ω : ℝ) (i j : n)
    (hsw : ∀ l j, Summable fun m : ℕ => Complex.exp (ω * I) ^ m * (((Aᵀ) ^ m) l j : ℂ)) :
    HasSum (fun m : ℕ => ((spec_cov A Sg (-((m : ℤ) + 1))) i j : ℂ) *
        Complex.exp (((-((-((m : ℤ) + 1) : ℤ) * ω) : ℝ) : ℂ) * I))
      (∑ l, (Sg i l : ℂ) *
        ∑' m : ℕ, Complex.exp (ω * I) ^ (m + 1) * (((Aᵀ) ^ (m + 1)) l j : ℂ)) := by
  have e : ∀ m : ℕ, ((spec_cov A Sg (-((m : ℤ) + 1))) i j : ℂ) *
      Complex.exp (((-((-((m : ℤ) + 1) : ℤ) * ω) : ℝ) : ℂ) * I) =
      ∑ l, (Sg i l : ℂ) * (Complex.exp (ω * I) ^ (m + 1) * (((Aᵀ) ^ (m + 1)) l j : ℂ)) :=
        fun m => by
    have hexp : Complex.exp (((-((-((m : ℤ) + 1) : ℤ) * ω) : ℝ) : ℂ) * I) =
        Complex.exp (ω * I) ^ (m + 1) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hnn : ¬ (0 ≤ -((m : ℤ) + 1)) := by omega
    have htn : (-(-((m : ℤ) + 1))).toNat = m + 1 := by omega
    simp only [spec_cov, hnn, ite_false, htn, mul_apply, hexp]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  exact hasSum_sum fun l _ => (((summable_nat_add_iff 1).2 (hsw l j)).hasSum.mul_left _)

/-- The entries of `TΣ + Σ(T' − I)` with the two Neumann series `T`, `T'`. -/
theorem spec_match (A Sg : Matrix n n ℝ) (ω : ℝ)
    (hsw : ∀ l j, Summable fun m : ℕ => Complex.exp (ω * I) ^ m * (((Aᵀ) ^ m) l j : ℂ))
    (i j : n) :
    ((Matrix.of fun i j => ∑' m : ℕ, Complex.exp (-(ω * I)) ^ m * ((A ^ m) i j : ℂ)) *
        Sg.map Complex.ofRealHom + Sg.map Complex.ofRealHom *
          ((Matrix.of fun i j => ∑' m : ℕ, Complex.exp (ω * I) ^ m * (((Aᵀ) ^ m) i j : ℂ)) - 1))
        i j =
      ∑ l, (∑' m : ℕ, Complex.exp (-(ω * I)) ^ m * ((A ^ m) i l : ℂ)) * (Sg l j : ℂ) +
        ∑ l, (Sg i l : ℂ) *
          ∑' m : ℕ, Complex.exp (ω * I) ^ (m + 1) * (((Aᵀ) ^ (m + 1)) l j : ℂ) := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.sub_apply, of_apply, Matrix.map_apply, (hsw l j).tsum_eq_zero_add]
  congr 1
  by_cases hlj : l = j
  · subst hlj; simp
  · simp [one_apply, hlj]

/-- LS, (2.11.2), p. 69: for stable `A` and `Σ∞ = AΣ∞A' + CC'`, the spectral density of the
stationary distribution of (2.4.1) is `S(ω) = (I − Ae^{−iω})⁻¹CC'(I − A'e^{iω})⁻¹`. -/
theorem eq_2_11_2 {k : Type*} [Fintype k] {A : Matrix n n ℝ} (hA : lss_IsStable A)
    (C : Matrix n k ℝ) {Sg : Matrix n n ℝ} (hSg : Sg = A * Sg * Aᵀ + C * Cᵀ) (ω : ℝ) :
    spec_density (spec_cov A Sg) ω =
      (1 - Complex.exp (-(ω * I)) • A.map Complex.ofRealHom)⁻¹ *
        (C * Cᵀ).map Complex.ofRealHom *
          (1 - Complex.exp (ω * I) • Aᵀ.map Complex.ofRealHom)⁻¹ := by
  obtain ⟨c, a, -, ha0, ha1, hb⟩ := spec_entry_bound hA
  have hbT : ∀ k i j, |((Aᵀ) ^ k) i j| ≤ c * a ^ k := fun k i j => by
    rw [← transpose_pow, transpose_apply]; exact hb k j i
  have hzn : ‖Complex.exp (-(ω * I))‖ = 1 := by
    rw [show -(ω * I) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hwn : ‖Complex.exp (ω * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ω
  have hzw : Complex.exp (-(ω * I)) * Complex.exp (ω * I) = 1 := by
    rw [← Complex.exp_add]; simp
  obtain ⟨hsz, hTz⟩ := spec_neumann ha0 ha1 hb hzn.le
  obtain ⟨hsw, hTw⟩ := spec_neumann ha0 ha1 hbT hwn.le
  have hXu := Matrix.isUnit_det_of_right_inverse hTz
  have hYu := Matrix.isUnit_det_of_right_inverse hTw
  have hSc : Sg.map Complex.ofRealHom = A.map Complex.ofRealHom * Sg.map Complex.ofRealHom *
      Aᵀ.map Complex.ofRealHom + (C * Cᵀ).map Complex.ofRealHom := by
    conv_lhs => rw [hSg]
    rw [Matrix.map_add _ (fun a b => map_add Complex.ofRealHom a b), Matrix.map_mul,
      Matrix.map_mul]
  rw [← spec_alg hzw hSc hXu hYu, Matrix.inv_eq_right_inv hTz, Matrix.inv_eq_right_inv hTw]
  ext i j
  rw [spec_match A Sg ω hsw i j]
  simp only [spec_density, of_apply]
  exact (HasSum.of_nat_of_neg_add_one
    (f := fun τ : ℤ => ((spec_cov A Sg τ) i j : ℂ) * Complex.exp (((-(τ * ω) : ℝ) : ℂ) * I))
    (spec_pos_hasSum A Sg ω i j hsz) (spec_neg_hasSum A Sg ω i j hsw)).tsum_eq

/-! ### Examples of §2.11.1: two corrections -/

/-- The impulse response of `(1 − .98L)y_t = (1 − .7L)w_t`: `h₀ = 1`, `h₁ = .98 − .7`,
`h_{j+1} = .98hⱼ` for `j ≥ 1`. -/
noncomputable def spec_h : ℕ → ℝ
  | 0 => 1
  | 1 => 0.98 - 0.7
  | j + 2 => 0.98 * spec_h (j + 1)

/-- Correction to p. 72 (Figure 2.11.4): `spec_h` is the impulse response of
`(1 − .98L)y_t = (1 − .7L)w_t` (it solves `hⱼ − .98h_{j−1} = δ_{j0} − .7δ_{j1}`), and after the
first lag it declines as `.98ʲ`: `hⱼ = .28·.98^{j−1}`, so `h_{j+1}/hⱼ = .98 ≠ .99` (printed). -/
theorem spec_fig_2_11_4 :
    spec_h 0 = 1 ∧ spec_h 1 - 0.98 * spec_h 0 = -0.7 ∧
      (∀ j, spec_h (j + 2) - 0.98 * spec_h (j + 1) = 0) ∧
      (∀ j, spec_h (j + 1) = 0.28 * 0.98 ^ j) ∧ ∀ j, spec_h (j + 2) ≠ 0.99 * spec_h (j + 1) := by
  have hclosed : ∀ j, spec_h (j + 1) = 0.28 * 0.98 ^ j := by
    intro j
    induction j with
    | zero => simp [spec_h]; norm_num
    | succ j ih => rw [spec_h, ih, pow_succ]; ring
  refine ⟨rfl, by simp [spec_h], fun j => by simp [spec_h], hclosed, fun j => ?_⟩
  rw [hclosed, hclosed, pow_succ]
  intro h
  have hp : (0 : ℝ) < 0.98 ^ j := by positivity
  nlinarith

/-- `|1 − ae^{−4iω}|² = 1 + a² − 2a cos 4ω`. -/
theorem spec_normSq_ar4 (a ω : ℝ) :
    Complex.normSq (1 - a * Complex.exp (-(4 * ω * I))) = 1 + a ^ 2 - 2 * a * Real.cos (4 * ω) := by
  have e : Complex.exp (-(4 * ω * I)) = Real.cos (4 * ω) - Real.sin (4 * ω) * I := by
    rw [show -(4 * ω * I) = ((-(4 * ω) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [e, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  simp
  nlinarith [Real.sin_sq_add_cos_sq (4 * ω)]

/-- Correction to p. 72 (Figure 2.11.3): the spectrum `S(ω) = 1/|1 − .8e^{−4iω}|²` of
`(1 − .8L⁴)y_t = w_t` attains its maximum `25` at `ω = 0` as well as at `ω = π/2` and `ω = π`. -/
theorem spec_fig_2_11_3 :
    (∀ ω : ℝ, 1 / Complex.normSq (1 - 0.8 * Complex.exp (-(4 * ω * I))) ≤ 25) ∧
      1 / Complex.normSq (1 - 0.8 * Complex.exp (-(4 * (0 : ℝ) * I))) = 25 ∧
      1 / Complex.normSq (1 - 0.8 * Complex.exp (-(4 * (Real.pi / 2) * I))) = 25 ∧
      1 / Complex.normSq (1 - 0.8 * Complex.exp (-(4 * Real.pi * I))) = 25 := by
  have h8 : ((0.8 : ℝ) : ℂ) = (0.8 : ℂ) := by push_cast; rfl
  have hS : ∀ ω : ℝ, Complex.normSq (1 - 0.8 * Complex.exp (-(4 * ω * I))) =
      1 + 0.8 ^ 2 - 2 * 0.8 * Real.cos (4 * ω) := by
    intro ω; rw [← spec_normSq_ar4 0.8 ω, h8]
  refine ⟨fun ω => ?_, ?_, ?_, ?_⟩
  · rw [hS]
    have := Real.cos_le_one (4 * ω)
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  · have := hS 0; simp only [mul_zero, Real.cos_zero] at this
    rw [show (4 * (0 : ℝ) : ℂ) = 4 * ((0 : ℝ) : ℂ) by push_cast; ring] at *
    rw [this]; norm_num
  · rw [show (4 * (Real.pi / 2) : ℂ) = 4 * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, hS]
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]; norm_num
  · rw [show (4 * Real.pi : ℂ) = 4 * ((Real.pi : ℝ) : ℂ) by ring, hS]
    rw [show 4 * Real.pi = (2 : ℕ) * (2 * Real.pi) by push_cast; ring, Real.cos_nat_mul_two_pi]
    norm_num

/-- `|1 + e^{−iω}|² = 2 + 2cos ω` (the squared gain of a two-period moving sum). -/
theorem spec_normSq_one_add_exp (ω : ℝ) :
    Complex.normSq (1 + Complex.exp (-(ω * I))) = 2 + 2 * Real.cos ω := by
  rw [show -(ω * I) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.mul_im]
  simp only [Real.cos_neg, Real.sin_neg]
  nlinarith [Real.sin_sq_add_cos_sq ω]

/-- `|1 − e^{−iω}|² = 2 − 2cos ω` (the squared gain of the first difference). -/
theorem spec_normSq_one_sub_exp (ω : ℝ) :
    Complex.normSq (1 - Complex.exp (-(ω * I))) = 2 - 2 * Real.cos ω := by
  rw [show -(ω * I) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  simp only [Real.cos_neg, Real.sin_neg]
  nlinarith [Real.sin_sq_add_cos_sq ω]

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The LQ permanent income model

Ljungqvist and Sargent (LS), §2.12, pp. 72–82, proved locally.

The endowment is `z_{t+1} = A z_t + C w_{t+1}`, `y_t = U·z_t` (2.12.3); the budget constraint
is `c_t + b_t = β b_{t+1} + y_t` (2.12.2, with `R⁻¹ = β`). `M` is any left inverse of
`I − βA`, i.e. `M = (I − βA)⁻¹` (it exists when `βA` is stable, `pih_pv`).

* (2.12.7) (`pih_forward_finite`, `eq_2_12_7`): solving the budget constraint forward,
  `b_t = Σ_{j<T} βʲ(y_{t+j} − c_{t+j}) + β^T b_{t+T}`, and `b_t = Σⱼ βʲ(y_{t+j} − c_{t+j})`
  when `β^T b_{t+T} → 0`.
* (2.12.8)–(2.12.10) (`eq_2_12_8_iff_9`, `eq_2_12_10`): the equivalent forms of the
  consumption rule `c_t = (1 − β)(W_t − b_t)`, `W_t = E_tΣβʲy_{t+j}`.
* The perfect-foresight uniqueness behind (2.12.4) and (2.12.28) (`pih_unique_jump`): along a
  constant-consumption (Euler) path, `β^T b_T → 0` if and only if `c = (1 − β)(W_0 − b_0)`.
* The expected present values on p. 77 (`pih_pv`): `Σⱼ βʲAʲv = (I − βA)⁻¹v` for stable `βA`.
* (2.12.18) (`pih_z`, `pih_c`, `pih_b`): the decision rule. It satisfies the budget constraint
  (`pih_budget`), the consumption rule (2.12.9) (`eq_2_12_9`), the Euler equation (2.12.6)
  `E_t c_{t+1} = c_t` (`eq_2_12_6`), the random walk (2.12.18a) (`eq_2_12_18a`), the
  innovation formula (2.12.14)–(2.12.15) with `d(β) = Σβʲ U AʲC` (`eq_2_12_14`, `eq_2_12_15`),
  the debt equation (2.12.11) (`eq_2_12_11`), cointegration (2.12.19) (`eq_2_12_19`) and debt
  dynamics (2.12.20) (`eq_2_12_20`); the impulse response of `c` is a box (`pih_box`).
* §2.12.4 (`pih_var_linear`, `pih_var_tendsto`): the variance of `c_t` grows linearly in `t`.
* Examples 1 and 2 (`eq_2_12_21`, `eq_2_12_22`, `eq_2_12_23`, `eq_2_12_24`, `eq_2_12_25`).
* Footnote 30, corrected (`pih_fn30`, `pih_fn30_counterexample`): it is `u‴ > 0` (convex `u′`)
  that gives `E_t u′(c_{t+1}) ≥ u′(E_t c_{t+1})` and so `E_t c_{t+1} ≥ c_t`.

**Departures.** The conditional expectations `E_t` of the text are, for the linear state space,
the closed forms `E_t z_{t+j} = Aʲz_t` (2.4.17); the rule is verified along every shock path
and the Euler equation is the integral over `w_{t+1}`. The variance growth is the `(c, c)`
entry of the covariance recursion (2.4.11) for the state `(c_t, z_t)`. The invariant subspace
formula (2.12.28) is represented by the uniqueness theorem `pih_unique_jump`; its eigenvector
form is not formalised (and it is (5.5.11), not (5.5.12), that the text uses).
-/

namespace LS.TimeSeries

open Matrix Filter Topology MeasureTheory

/-! ### Solving the budget constraint forward -/

/-- LS, (2.12.7), p. 74 (finite horizon): the budget constraint `c_t + b_t = βb_{t+1} + y_t`
solved forward `T` periods. -/
theorem pih_forward_finite {β : ℝ} {b c y : ℕ → ℝ}
    (hbc : ∀ t, c t + b t = β * b (t + 1) + y t) (t T : ℕ) :
    b t = ∑ j ∈ Finset.range T, β ^ j * (y (t + j) - c (t + j)) + β ^ T * b (t + T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ih, Finset.sum_range_succ, show t + (T + 1) = t + T + 1 by ring, pow_succ]
    have := hbc (t + T)
    linear_combination (β ^ T) * this

/-- LS, (2.12.7), p. 74: if `β^T b_{t+T} → 0`, then `b_t = Σⱼ βʲ(y_{t+j} − c_{t+j})` (as the limit
of the partial sums). -/
theorem eq_2_12_7 {β : ℝ} {b c y : ℕ → ℝ} (hbc : ∀ t, c t + b t = β * b (t + 1) + y t) (t : ℕ)
    (hT : Tendsto (fun T => β ^ T * b (t + T)) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ j ∈ Finset.range T, β ^ j * (y (t + j) - c (t + j))) atTop
      (𝓝 (b t)) := by
  have h := (tendsto_const_nhds (x := b t)).sub hT
  rw [sub_zero] at h
  refine h.congr fun T => ?_
  rw [pih_forward_finite hbc t T]; ring

/-- LS, (2.12.8)–(2.12.9), p. 74: with `W = E_tΣβʲy_{t+j}`, `b = W − c/(1 − β)` if and only if
`c = (1 − β)(W − b)`. -/
theorem eq_2_12_8_iff_9 {β W b c : ℝ} (hβ : β < 1) :
    b = W - c / (1 - β) ↔ c = (1 - β) * (W - b) := by
  have h : (1 - β) ≠ 0 := by linarith
  constructor
  · intro e; rw [e]; field_simp; ring
  · intro e; rw [e]; field_simp; ring

/-- LS, (2.12.10), p. 74: with `β = 1/(1 + r)`, `1 − β = r/(1 + r)`, so (2.12.9) reads
`c = (r/(1 + r))(W − b)`. -/
theorem eq_2_12_10 {r W b : ℝ} (hr : 0 < r) :
    (1 - 1 / (1 + r)) * (W - b) = r / (1 + r) * (W - b) := by
  have : (1 + r) ≠ 0 := by linarith
  field_simp; ring

/-- LS, (2.12.4) and (2.12.28), pp. 73 and 81 (perfect-foresight form): along a path satisfying
the budget constraint with constant consumption `c` (the Euler equation (2.12.6) without
uncertainty) and endowment present value `W = Σⱼ βʲy_j`, the no-Ponzi limit `β^T b_T → 0`
holds if and only if `c = (1 − β)(W − b_0)`: the jump variable `c` is uniquely determined by
the state. -/
theorem pih_unique_jump {β c W : ℝ} {b y : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbc : ∀ t, c + b t = β * b (t + 1) + y t)
    (hW : Tendsto (fun T => ∑ j ∈ Finset.range T, β ^ j * y j) atTop (𝓝 W)) :
    Tendsto (fun T => β ^ T * b T) atTop (𝓝 0) ↔ c = (1 - β) * (W - b 0) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hgeo : Tendsto (fun T => β ^ T) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  have key : ∀ T, β ^ T * b T =
      b 0 - ∑ j ∈ Finset.range T, β ^ j * y j + c * (1 - β ^ T) / (1 - β) := by
    intro T
    have h := pih_forward_finite (c := fun _ => c) hbc 0 T
    simp only [zero_add] at h
    have hg : ∑ j ∈ Finset.range T, β ^ j * (y j - c) =
        ∑ j ∈ Finset.range T, β ^ j * y j - c * ∑ j ∈ Finset.range T, β ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hs : ∑ j ∈ Finset.range T, β ^ j = (1 - β ^ T) / (1 - β) := by
      have hb1 : β - 1 ≠ 0 := by linarith
      rw [geom_sum_eq (by linarith : β ≠ 1), div_eq_div_iff hb1 h1]; ring
    rw [hg, hs] at h
    field_simp at h ⊢
    linarith
  have hlim : Tendsto (fun T => β ^ T * b T) atTop (𝓝 (b 0 - W + c * (1 - 0) / (1 - β))) := by
    refine Tendsto.congr (fun T => (key T).symm) ?_
    exact ((tendsto_const_nhds.sub hW).add
      (((tendsto_const_nhds.sub hgeo).const_mul c).div_const _))
  constructor
  · intro h0
    have e := tendsto_nhds_unique hlim h0
    field_simp at e ⊢
    linarith
  · intro e
    convert hlim using 2
    rw [e]; field_simp; ring

/-! ### Expected present values and the decision rule (2.12.18) -/

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

omit [Fintype k] in
/-- LS, p. 77: `E_tΣⱼβʲz_{t+j} = Σⱼ βʲAʲz_t = (I − βA)⁻¹z_t` when `βA` is stable. -/
theorem pih_pv {β : ℝ} {A : Matrix n n ℝ} (hβA : lss_IsStable (β • A)) (v : n → ℝ) :
    HasSum (fun j : ℕ => β ^ j • (A ^ j *ᵥ v)) ((1 - β • A)⁻¹ *ᵥ v) := by
  refine (lss_neumann hβA v).2.congr_fun fun j => ?_
  rw [smul_pow, smul_mulVec]

omit [Fintype k] in
/-- LS, p. 77, dotted with the selection vector: `Σⱼ βʲ U·Aʲv = U·(I − βA)⁻¹v`. -/
theorem pih_pv_dot {β : ℝ} {A : Matrix n n ℝ} (hβA : lss_IsStable (β • A)) (U v : n → ℝ) :
    HasSum (fun j : ℕ => β ^ j * (U ⬝ᵥ (A ^ j *ᵥ v))) (U ⬝ᵥ ((1 - β • A)⁻¹ *ᵥ v)) := by
  have h := pih_pv hβA v
  have hs := hasSum_sum fun i (_ : i ∈ Finset.univ) => (Pi.hasSum.1 h i).mul_left (U i)
  refine hs.congr_fun fun j => ?_
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- LS, (2.12.18d) / (2.12.3a), p. 77: `z_{t+1} = Az_t + Cw_{t+1}`. -/
def pih_z (A : Matrix n n ℝ) (C : Matrix n k ℝ) (z0 : n → ℝ) (w : ℕ → k → ℝ) : ℕ → n → ℝ
  | 0 => z0
  | t + 1 => A *ᵥ pih_z A C z0 w t + C *ᵥ w (t + 1)

/-- LS, (2.12.18a), p. 77: `c_{t+1} = c_t + (1 − β)U(I − βA)⁻¹Cw_{t+1}` (with `M = (I − βA)⁻¹`). -/
def pih_c (β : ℝ) (U : n → ℝ) (M : Matrix n n ℝ) (C : Matrix n k ℝ) (c0 : ℝ) (w : ℕ → k → ℝ) :
    ℕ → ℝ
  | 0 => c0
  | t + 1 => pih_c β U M C c0 w t + (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ w (t + 1))))

/-- LS, (2.12.18b), p. 77: `b_t = U(I − βA)⁻¹z_t − c_t/(1 − β)`. -/
noncomputable def pih_b (β : ℝ) (U : n → ℝ) (M A : Matrix n n ℝ) (C : Matrix n k ℝ)
    (z0 : n → ℝ) (c0 : ℝ) (w : ℕ → k → ℝ) (t : ℕ) : ℝ :=
  U ⬝ᵥ (M *ᵥ pih_z A C z0 w t) - pih_c β U M C c0 w t / (1 - β)

variable {β : ℝ} {U : n → ℝ} {M A : Matrix n n ℝ} {C : Matrix n k ℝ} {z0 : n → ℝ} {c0 : ℝ}
  {w : ℕ → k → ℝ}

omit [DecidableEq n] in
/-- LS, (2.12.18a), p. 77: consumption is a random walk with innovation
`(1 − β)U(I − βA)⁻¹Cw_{t+1}`. -/
theorem eq_2_12_18a (t : ℕ) :
    pih_c β U M C c0 w (t + 1) - pih_c β U M C c0 w t =
      (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ w (t + 1)))) := by
  simp only [pih_c]; ring

omit [DecidableEq n] in
/-- LS, (2.12.9), p. 74, along the rule (2.12.18): `c_t = (1 − β)(U(I − βA)⁻¹z_t − b_t)`. -/
theorem eq_2_12_9 (hβ : β < 1) (t : ℕ) :
    pih_c β U M C c0 w t = (1 - β) * (U ⬝ᵥ (M *ᵥ pih_z A C z0 w t) - pih_b β U M A C z0 c0 w t)
    := by
  have : (1 - β) ≠ 0 := by linarith
  simp only [pih_b]; field_simp; ring

omit [DecidableEq n] in
/-- LS, (2.12.19), p. 78 (cointegration): `(1 − β)b_t + c_t = (1 − β)U(I − βA)⁻¹z_t`, a
stationary process when `z` is. -/
theorem eq_2_12_19 (hβ : β < 1) (t : ℕ) :
    (1 - β) * pih_b β U M A C z0 c0 w t + pih_c β U M C c0 w t =
      (1 - β) * (U ⬝ᵥ (M *ᵥ pih_z A C z0 w t)) := by
  rw [eq_2_12_9 (A := A) (z0 := z0) hβ t]; ring

/-- LS, (2.12.2), p. 73: the rule (2.12.18) satisfies the budget constraint
`c_t + b_t = βb_{t+1} + y_t`, `y_t = U·z_t`, whenever `M(I − βA) = I`. -/
theorem pih_budget (hβ : β < 1) (hM : M * (1 - β • A) = 1) (t : ℕ) :
    pih_c β U M C c0 w t + pih_b β U M A C z0 c0 w t =
      β * pih_b β U M A C z0 c0 w (t + 1) + U ⬝ᵥ pih_z A C z0 w t := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hM' : M = β • (M * A) + 1 := by
    rw [← hM, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]; abel
  have hz : U ⬝ᵥ (M *ᵥ pih_z A C z0 w t) =
      β * (U ⬝ᵥ (M *ᵥ (A *ᵥ pih_z A C z0 w t))) + U ⬝ᵥ pih_z A C z0 w t := by
    conv_lhs => rw [hM']
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [pih_b, pih_c, pih_z, Matrix.mulVec_add, dotProduct_add]
  rw [hz]
  field_simp
  ring

/-- LS, (2.12.20), p. 78 (debt dynamics): `b_{t+1} − b_t = U(I − βA)⁻¹(A − I)z_t`. -/
theorem eq_2_12_20 (hβ : β < 1) (t : ℕ) :
    pih_b β U M A C z0 c0 w (t + 1) - pih_b β U M A C z0 c0 w t =
      U ⬝ᵥ (M *ᵥ ((A - 1) *ᵥ pih_z A C z0 w t)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  simp only [pih_b, pih_c, pih_z, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, dotProduct_add, dotProduct_sub]
  field_simp
  ring

/-- LS, (2.12.11), p. 75: `b_{t+1} = b_t + (β⁻¹ − 1)W_t − β⁻¹y_t` with
`W_t = E_tΣβʲy_{t+j} = U(I − βA)⁻¹z_t`. -/
theorem eq_2_12_11 (hβ0 : 0 < β) (hβ : β < 1) (hM : M * (1 - β • A) = 1) (t : ℕ) :
    pih_b β U M A C z0 c0 w (t + 1) = pih_b β U M A C z0 c0 w t +
      (β⁻¹ - 1) * (U ⬝ᵥ (M *ᵥ pih_z A C z0 w t)) - β⁻¹ * (U ⬝ᵥ pih_z A C z0 w t) := by
  have hb := pih_budget (U := U) (C := C) (z0 := z0) (c0 := c0) (w := w) hβ hM t
  rw [eq_2_12_9 (A := A) (z0 := z0) hβ t] at hb
  have : β ≠ 0 := hβ0.ne'
  field_simp
  linear_combination (-1 : ℝ) * hb

/-- LS, (2.12.14), p. 76: `E_{t+1}z_{t+j+1} − E_tz_{t+j+1} = Aʲz_{t+1} − A^{j+1}z_t = AʲCw_{t+1}`,
hence `E_{t+1}y_{t+j+1} − E_ty_{t+j+1} = d_jw_{t+1}` with `d_j = U·AʲC`. -/
theorem eq_2_12_14 (t j : ℕ) :
    U ⬝ᵥ (A ^ j *ᵥ pih_z A C z0 w (t + 1)) - U ⬝ᵥ (A ^ (j + 1) *ᵥ pih_z A C z0 w t) =
      U ⬝ᵥ (A ^ j *ᵥ (C *ᵥ w (t + 1))) := by
  rw [pih_z, Matrix.mulVec_add, pow_succ, ← Matrix.mulVec_mulVec, dotProduct_add]; ring

/-- LS, (2.12.12) and (2.12.15), p. 76: with `d(β) = Σⱼ βʲd_j`, `d_j = U·AʲC`,
`c_{t+1} − c_t = (1 − β)Σⱼ βʲ(E_{t+1}y_{t+j+1} − E_ty_{t+j+1}) = (1 − β)d(β)w_{t+1}`. -/
theorem eq_2_12_15 (hβA : lss_IsStable (β • A)) (t : ℕ) :
    HasSum (fun j : ℕ => (1 - β) * (β ^ j * (U ⬝ᵥ (A ^ j *ᵥ pih_z A C z0 w (t + 1)) -
        U ⬝ᵥ (A ^ (j + 1) *ᵥ pih_z A C z0 w t))))
      (pih_c β U (1 - β • A)⁻¹ C c0 w (t + 1) - pih_c β U (1 - β • A)⁻¹ C c0 w t) := by
  rw [eq_2_12_18a]
  refine ((pih_pv_dot hβA U (C *ᵥ w (t + 1))).mul_left (1 - β)).congr_fun fun j => ?_
  rw [eq_2_12_14]

omit [DecidableEq n] in
/-- LS, p. 78, point (3): the impulse response of `c` is a box: for every `j ≥ 1`,
`c_{t+j} − c_t` responds to `w_{t+1}` by `(1 − β)d(β)` (with later shocks zero). -/
theorem pih_box (t j : ℕ) (hw : ∀ s, t + 1 < s → w s = 0) :
    pih_c β U M C c0 w (t + 1 + j) - pih_c β U M C c0 w t =
      (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ w (t + 1)))) := by
  induction j with
  | zero => rw [add_zero, eq_2_12_18a]
  | succ j ih =>
    rw [← add_assoc, pih_c, hw _ (by omega), Matrix.mulVec_zero, Matrix.mulVec_zero,
      dotProduct_zero, mul_zero, add_zero, ih]

omit [DecidableEq n] in
/-- LS, (2.12.6), p. 73: the rule satisfies the Euler equation `E_tc_{t+1} = c_t`: integrating
`c_{t+1}` over a mean-zero shock `w_{t+1} ∼ μ` gives `c_t`. -/
theorem eq_2_12_6 (μ : Measure (k → ℝ)) [IsProbabilityMeasure μ]
    (hint : ∀ i, Integrable (fun v : k → ℝ => v i) μ) (hmean : ∀ i, ∫ v, v i ∂μ = 0) (c : ℝ) :
    ∫ v, (c + (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ v)))) ∂μ = c := by
  have e : ∀ v : k → ℝ, (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ v))) =
      ∑ i, (1 - β) * ((U ᵥ* (M * C)) i * v i) := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct, Finset.mul_sum]
  simp_rw [e]
  rw [integral_add (integrable_const c)
      (integrable_finsetSum _ fun i _ => ((hint i).const_mul _).const_mul _),
    integral_const, integral_finsetSum _ fun i _ => ((hint i).const_mul _).const_mul _]
  simp [integral_const_mul, hmean]

/-! ### §2.12.4: the cross-section spreads out -/

/-- LS, §2.12.4, p. 80: the `(c, c)` entry of the covariance recursion (2.4.11) for the state
`(c_t, z_t)` is `v_{t+1} = v_t + g·g` with `g = (1 − β)U(I − βA)⁻¹C` (the `c` row of the
transition matrix is the unit vector of `c`); hence `Var c_t = Var c_0 + t(g·g)`. -/
theorem pih_var_linear {s : ℝ} {v : ℕ → ℝ} (hv : ∀ t, v (t + 1) = v t + s) (t : ℕ) :
    v t = v 0 + t * s := by
  induction t with
  | zero => simp
  | succ t ih => rw [hv, ih]; push_cast; ring

/-- LS, §2.12.4, p. 80: if `g ≠ 0`, the variance of `c_t` grows without bound. -/
theorem pih_var_tendsto {g : k → ℝ} (hg : g ≠ 0) {v : ℕ → ℝ}
    (hv : ∀ t, v (t + 1) = v t + g ⬝ᵥ g) : Tendsto v atTop atTop := by
  have hs : 0 < g ⬝ᵥ g := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
    have h1 : ∀ j ∈ Finset.univ, 0 ≤ g j * g j := fun j _ => mul_self_nonneg _
    have h2 : 0 < g i * g i := mul_self_pos.2 hi
    exact lt_of_lt_of_le h2 (Finset.single_le_sum h1 (Finset.mem_univ i))
  have e : v = fun t : ℕ => v 0 + t * (g ⬝ᵥ g) := funext (pih_var_linear hv)
  rw [e]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs)

/-! ### Two classic examples (§2.12.3) -/

/-- The inverse of `I − βA₁` for Example 1, `A₁ = diag(1, 0)`. -/
noncomputable def pih_M1 (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 / (1 - β), 0; 0, 1]

theorem pih_M1_inv {β : ℝ} (hβ : β < 1) :
    pih_M1 β * (1 - β • !![1, 0; 0, 0]) = 1 := by
  have : (1 - β) ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pih_M1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  field_simp

/-- LS, (2.12.21), p. 79 (Example 1, `y = z₁ + z₂`, `z₁` permanent, `z₂` transitory):
`c_{t+1} − c_t = σ₁w_{1,t+1} + (1 − β)σ₂w_{2,t+1}`. -/
theorem eq_2_12_21 (hβ : β < 1) (σ₁ σ₂ c0 : ℝ) (w : ℕ → Fin 2 → ℝ) (t : ℕ) :
    pih_c β ![1, 1] (pih_M1 β) !![σ₁, 0; 0, σ₂] c0 w (t + 1) -
      pih_c β ![1, 1] (pih_M1 β) !![σ₁, 0; 0, σ₂] c0 w t =
      σ₁ * w (t + 1) 0 + (1 - β) * (σ₂ * w (t + 1) 1) := by
  have : (1 - β) ≠ 0 := by linarith
  rw [eq_2_12_18a]
  simp [pih_M1, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  field_simp

/-- LS, (2.12.22), p. 79 (Example 1): `b_{t+1} − b_t = −z_{2t}`, and `z_{2t} = σ₂w_{2t}`. -/
theorem eq_2_12_22 (hβ : β < 1) (σ₁ σ₂ c0 : ℝ) (z0 : Fin 2 → ℝ) (w : ℕ → Fin 2 → ℝ) (t : ℕ) :
    pih_b β ![1, 1] (pih_M1 β) !![1, 0; 0, 0] !![σ₁, 0; 0, σ₂] z0 c0 w (t + 1) -
      pih_b β ![1, 1] (pih_M1 β) !![1, 0; 0, 0] !![σ₁, 0; 0, σ₂] z0 c0 w t =
      -pih_z !![1, 0; 0, 0] !![σ₁, 0; 0, σ₂] z0 w t 1 ∧
    pih_z !![1, 0; 0, 0] !![σ₁, 0; 0, σ₂] z0 w (t + 1) 1 = σ₂ * w (t + 1) 1 := by
  refine ⟨?_, ?_⟩
  · rw [eq_2_12_20 hβ]
    simp [pih_M1, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  · simp [pih_z, dotProduct, Fin.sum_univ_two]

/-- The inverse of `I − βA₂` for Example 2, `A₂ = [[1, −(1 − K)], [0, 0]]`. -/
noncomputable def pih_M2 (β K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / (1 - β), -(β * (1 - K)) / (1 - β); 0, 1]

theorem pih_M2_inv {β : ℝ} (hβ : β < 1) (K : ℝ) :
    pih_M2 β K * (1 - β • !![1, -(1 - K); 0, 0]) = 1 := by
  have : (1 - β) ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pih_M2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp
  ring

/-- LS, (2.12.23), p. 80 (Example 2, the innovations representation of §2.10.1):
`c_{t+1} − c_t = [1 − β(1 − K)]a_{t+1}`. -/
theorem eq_2_12_23 (hβ : β < 1) (K c0 : ℝ) (a : ℕ → Fin 1 → ℝ) (t : ℕ) :
    pih_c β ![1, 0] (pih_M2 β K) !![1; 1] c0 a (t + 1) -
      pih_c β ![1, 0] (pih_M2 β K) !![1; 1] c0 a t = (1 - β * (1 - K)) * a (t + 1) 0 := by
  have : (1 - β) ≠ 0 := by linarith
  rw [eq_2_12_18a]
  simp [pih_M2, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  field_simp; ring

/-- LS, (2.12.24), p. 80 (Example 2): `y_{t+1} − y_t = a_{t+1} − (1 − K)a_t`, with the state
`(y_t, a_t)`, `a_t` the second coordinate (`t ≥ 1`). -/
theorem eq_2_12_24 (K : ℝ) (z0 : Fin 2 → ℝ) (a : ℕ → Fin 1 → ℝ) (t : ℕ) :
    pih_z !![1, -(1 - K); 0, 0] !![1; 1] z0 a (t + 2) 0 -
      pih_z !![1, -(1 - K); 0, 0] !![1; 1] z0 a (t + 1) 0 =
      a (t + 2) 0 - (1 - K) * a (t + 1) 0 := by
  simp [pih_z, dotProduct, Fin.sum_univ_two]; ring

/-- LS, (2.12.25), p. 80 (Example 2): `b_{t+1} − b_t = (K − 1)a_t` (`t ≥ 1`). -/
theorem eq_2_12_25 (hβ : β < 1) (K c0 : ℝ) (z0 : Fin 2 → ℝ) (a : ℕ → Fin 1 → ℝ) (t : ℕ) :
    pih_b β ![1, 0] (pih_M2 β K) !![1, -(1 - K); 0, 0] !![1; 1] z0 c0 a (t + 2) -
      pih_b β ![1, 0] (pih_M2 β K) !![1, -(1 - K); 0, 0] !![1; 1] z0 c0 a (t + 1) =
      (K - 1) * a (t + 1) 0 := by
  have : (1 - β) ≠ 0 := by linarith
  rw [eq_2_12_20 hβ]
  simp [pih_M2, pih_z, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  field_simp; ring

/-! ### Footnote 30, corrected -/

/-- LS, footnote 30, p. 74, corrected: if `u′` is convex (`u‴ > 0`) and strictly decreasing
(`u″ < 0`), then the Euler equation `Σᵢ pᵢu′(cᵢ') = u′(c)` (finitely many states) implies
`E c' = Σᵢ pᵢcᵢ' ≥ c`: consumption is a submartingale. -/
theorem pih_fn30 {ι : Type*} {s : Finset ι} {p c' : ι → ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hanti : StrictAnti g) (hp0 : ∀ i ∈ s, 0 ≤ p i)
    (hp1 : ∑ i ∈ s, p i = 1) (heul : ∑ i ∈ s, p i * g (c' i) = g c) :
    c ≤ ∑ i ∈ s, p i * c' i := by
  have hJ := hg.map_sum_le hp0 hp1 fun i _ => Set.mem_univ (c' i)
  simp only [smul_eq_mul] at hJ
  rw [heul] at hJ
  by_contra h
  exact absurd (hanti (lt_of_not_ge h)) (not_lt.2 hJ)

/-- LS, footnote 30, p. 74: the printed direction is false: with `u′(c) = 10 − c²/2` (so
`u‴ = −1 < 0`) and `c' ∈ {0, 2}` equally likely, `E u′(c') = 9 < 9.5 = u′(E c')`. -/
theorem pih_fn30_counterexample :
    (1 / 2 : ℝ) * (10 - 0 ^ 2 / 2) + 1 / 2 * (10 - 2 ^ 2 / 2) <
      10 - ((1 / 2 : ℝ) * 0 + 1 / 2 * 2) ^ 2 / 2 := by norm_num

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear difference equations

Ljungqvist and Sargent (LS), Appendix 2.A, pp. 82–84.

* (2.A.1)–(2.A.2) (`de_lag`, `eq_2_A_2`): for `|λ| < 1` and bounded `u`, the distributed lag
  `y_t = Σⱼ λʲu_{t−j} + kλᵗ` solves `(1 − λL)y_t = u_t` for every `k`; the lag is bounded
  (`de_lag_bound`).
* (2.A.3)–(2.A.5) (`de_lead`, `eq_2_A_5`): for `|λ| > 1`, the distributed lead
  `y_t = −Σⱼ λ^{−(j+1)}u_{t+j+1} + kλᵗ` solves (2.A.1).
* p. 83: every solution differs from a particular one by `kλᵗ` (`de_homog`), and for `|λ| ≠ 1`
  the bounded solution is unique (`de_bounded_unique`), so `k = 0` picks it; the lag may diverge
  for `|λ| > 1` and the lead for `|λ| < 1` (`de_lag_diverges`, `de_lead_diverges`).
* (2.A.6)–(2.A.7) (`eq_2_A_7`, `de2_y`, `de2_solves`, `de2_bounded`): for
  `(1 − λ₁L)(1 − λ₂L)y_{t+1} = u_t` with `|λ₂| > 1`, every bounded solution satisfies
  `y_{t+1} = λ₁y_t − λ₂⁻¹Σⱼ λ₂^{−j}u_{t+j+1}` ("stable roots backward, unstable roots forward"),
  and conversely this recursion, started at any `y₀`, gives a solution that is bounded when
  `|λ₁| < 1`.

**Departures.** The first-order equation is stated on `ℤ` and needs `λ ≠ 0` for the
homogeneous term `kλᵗ` at negative `t`; the second-order equation is stated for `t ≥ 1` (on `ℕ`,
with the initial condition `y₀`).
-/

namespace LS.TimeSeries

open Filter Topology

/-- Geometric domination: `|r| < 1` and `|v_j| ≤ B` give a summable `Σ rʲv_j`. -/
theorem de_summable {r B : ℝ} (hr : |r| < 1) {v : ℕ → ℝ} (hv : ∀ j, |v j| ≤ B) :
    Summable fun j => r ^ j * v j := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_right B) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hv j) (by positivity)

/-- LS, (2.A.2), p. 82: the distributed lag `(1 − λL)⁻¹u_t = Σⱼ λʲu_{t−j}`. -/
noncomputable def de_lag (lam : ℝ) (u : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, lam ^ j * u (t - j)

/-- LS, (2.A.2), p. 82: for `|λ| < 1`, `λ ≠ 0` and bounded `u`, `y_t = Σⱼ λʲu_{t−j} + kλᵗ` solves
`(1 − λL)y_t = u_t` for every `k`. -/
theorem eq_2_A_2 {lam B : ℝ} (hl : |lam| < 1) (hl0 : lam ≠ 0) {u : ℤ → ℝ} (hu : ∀ t, |u t| ≤ B)
    (k : ℝ) (t : ℤ) :
    (de_lag lam u t + k * lam ^ t) - lam * (de_lag lam u (t - 1) + k * lam ^ (t - 1)) = u t := by
  have hs : Summable fun j : ℕ => lam ^ j * u (t - j) := de_summable hl fun j => hu _
  have e : de_lag lam u t = u t + lam * de_lag lam u (t - 1) := by
    unfold de_lag
    rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp
    · refine tsum_congr fun j => ?_
      rw [pow_succ]; push_cast; ring_nf
  rw [e, zpow_sub_one₀ hl0]
  field_simp
  ring

/-- The distributed lag is bounded by `B/(1 − |λ|)`. -/
theorem de_lag_bound {lam B : ℝ} (hl : |lam| < 1) {u : ℤ → ℝ} (hu : ∀ t, |u t| ≤ B) (t : ℤ) :
    |de_lag lam u t| ≤ B * (1 - |lam|)⁻¹ := by
  have hg := (hasSum_geometric_of_lt_one (abs_nonneg lam) hl).mul_left B
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hg fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hu _) (by positivity)

/-- LS, (2.A.5), p. 83: the distributed lead
`−λ⁻¹(1 − λ⁻¹L⁻¹)⁻¹u_{t+1} = −Σⱼ λ^{−(j+1)}u_{t+j+1}`. -/
noncomputable def de_lead (lam : ℝ) (u : ℤ → ℝ) (t : ℤ) : ℝ :=
  -∑' j : ℕ, lam⁻¹ ^ (j + 1) * u (t + j + 1)

/-- LS, (2.A.3)–(2.A.5), p. 83: for `|λ| > 1` and bounded `u`,
`y_t = −Σⱼ λ^{−(j+1)}u_{t+j+1} + kλᵗ` solves `(1 − λL)y_t = u_t` for every `k`. -/
theorem eq_2_A_5 {lam B : ℝ} (hl : 1 < |lam|) {u : ℤ → ℝ} (hu : ∀ t, |u t| ≤ B) (k : ℝ)
    (t : ℤ) :
    (de_lead lam u t + k * lam ^ t) - lam * (de_lead lam u (t - 1) + k * lam ^ (t - 1)) = u t
    := by
  have hl0 : lam ≠ 0 := by intro h; rw [h, abs_zero] at hl; linarith
  have hi : |lam⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl
  have hs : Summable fun j : ℕ => lam⁻¹ ^ j * u (t - 1 + j + 1) := de_summable hi fun j => hu _
  have e : de_lead lam u (t - 1) = lam⁻¹ * (de_lead lam u t - u t) := by
    unfold de_lead
    have h1 : ∑' j : ℕ, lam⁻¹ ^ (j + 1) * u (t - 1 + j + 1) =
        lam⁻¹ * ∑' j : ℕ, lam⁻¹ ^ j * u (t - 1 + j + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
    rw [h1, hs.tsum_eq_zero_add]
    have h2 : ∑' j : ℕ, lam⁻¹ ^ (j + 1) * u (t - 1 + ((j + 1 : ℕ) : ℤ) + 1) =
        ∑' j : ℕ, lam⁻¹ ^ (j + 1) * u (t + j + 1) :=
      tsum_congr fun j => by congr 2; push_cast; ring
    rw [h2]
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, add_zero, sub_add_cancel]
    ring
  rw [e, zpow_sub_one₀ hl0]
  field_simp
  ring

/-- LS, p. 83: the solutions of (2.A.1) differ by `kλᵗ`: if `d_t = λd_{t−1}` for all `t`, then
`d_t = d_0λᵗ`. -/
theorem de_homog {lam : ℝ} (hl0 : lam ≠ 0) {d : ℤ → ℝ} (hd : ∀ t, d t = lam * d (t - 1))
    (t : ℤ) : d t = d 0 * lam ^ t := by
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hd, add_sub_cancel_right, ih, zpow_add_one₀ hl0]; ring
  | pred i ih =>
    have h := hd (-(i : ℤ))
    rw [ih] at h
    rw [zpow_sub_one₀ hl0, ← mul_assoc, h]
    field_simp

/-- LS, p. 83: for `|λ| ≠ 1` the bounded solution of (2.A.1) is unique: a bounded solution of
the homogeneous equation `d_t = λd_{t−1}` is zero (so `k = 0` in (2.A.2) for `|λ| < 1` and in
(2.A.5) for `|λ| > 1`). -/
theorem de_bounded_unique {lam B : ℝ} (hl : |lam| ≠ 1) {d : ℤ → ℝ}
    (hd : ∀ t, d t = lam * d (t - 1)) (hB : ∀ t, |d t| ≤ B) : d = 0 := by
  by_cases hl0 : lam = 0
  · funext t; have := hd t; rw [hl0, zero_mul] at this; exact this
  have hh := de_homog hl0 hd
  have h0 : d 0 = 0 := by
    rcases lt_or_gt_of_ne hl with h | h
    · -- `|d 0| = |λ|ⁿ|d(−n)| ≤ |λ|ⁿB → 0`
      have hle : ∀ m : ℕ, |d 0| ≤ |lam| ^ m * B := by
        intro m
        have e : d 0 = lam ^ m * d (-(m : ℤ)) := by
          rw [hh (-(m : ℤ)), zpow_neg, zpow_natCast]; field_simp
        rw [e, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
      have ht : Tendsto (fun m : ℕ => |lam| ^ m * B) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam) h).mul_const B
      exact abs_nonpos_iff.1 (ge_of_tendsto' ht hle)
    · have hle : ∀ m : ℕ, |d 0| ≤ |lam|⁻¹ ^ m * B := by
        intro m
        have e : d 0 = lam⁻¹ ^ m * d m := by
          rw [hh m, zpow_natCast, inv_pow]; field_simp
        rw [e, abs_mul, abs_pow, abs_inv]
        exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
      have hi : |lam|⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
      have ht : Tendsto (fun m : ℕ => |lam|⁻¹ ^ m * B) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hi).mul_const B
      exact abs_nonpos_iff.1 (ge_of_tendsto' ht hle)
  funext t; rw [hh, h0, zero_mul]; rfl

/-- LS, p. 83: "when `|λ| > 1`, the distributed lag in `u` in (2.A.2) may diverge": `λ = 2`,
`u ≡ 1`. -/
theorem de_lag_diverges : ¬ Summable fun j : ℕ => (2 : ℝ) ^ j * 1 := by
  intro h
  simp only [mul_one] at h
  exact absurd (h.tendsto_atTop_zero) fun ht => by
    have := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 this
    have h1 := hN N le_rfl
    have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    linarith

/-- LS, p. 83: "the distributed lead in `u` in (2.A.5) need not converge when `|λ| < 1`":
`λ = 1/2`, `u ≡ 1`. -/
theorem de_lead_diverges : ¬ Summable fun j : ℕ => (1 / 2 : ℝ)⁻¹ ^ (j + 1) * 1 := by
  intro h
  have h' : Summable fun j : ℕ => (2 : ℝ) ^ j * 1 := by
    refine (h.mul_left (1 / 2)).congr fun j => ?_
    rw [pow_succ]; norm_num; ring
  exact de_lag_diverges h'

/-! ### The second-order equation -/

/-- LS, (2.A.7), p. 83: the feed-forward part `−λ₂⁻¹Σⱼ λ₂^{−j}u_{t+j+1}`. -/
noncomputable def de2_ff (l2 : ℝ) (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  -∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + j + 1)

/-- The feed-forward part satisfies `f_{t+1} − λ₂f_t = u_{t+1}`. -/
theorem de2_ff_rec {l2 B : ℝ} (hl : 1 < |l2|) {u : ℕ → ℝ} (hu : ∀ t, |u t| ≤ B) (t : ℕ) :
    de2_ff l2 u (t + 1) - l2 * de2_ff l2 u t = u (t + 1) := by
  have hl0 : l2 ≠ 0 := by intro h; rw [h, abs_zero] at hl; linarith
  have hi : |l2⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl
  have hs : Summable fun j : ℕ => l2⁻¹ ^ j * u (t + j + 1) := de_summable hi fun j => hu _
  have h1 : ∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + j + 1) =
      l2⁻¹ * ∑' j : ℕ, l2⁻¹ ^ j * u (t + j + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
  have h2 : ∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + (j + 1) + 1) =
      ∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + 1 + j + 1) :=
    tsum_congr fun j => by congr 3; ring
  unfold de2_ff
  rw [h1, hs.tsum_eq_zero_add, h2]
  simp only [pow_zero, one_mul, add_zero]
  field_simp
  ring

/-- LS, (2.A.6)–(2.A.7), p. 83: if `|λ₂| > 1`, `u` is bounded and `y` is a bounded solution of
`(1 − λ₁L)(1 − λ₂L)y_{t+1} = u_t` (`t ≥ 1`), then `y_{t+1} = λ₁y_t − λ₂⁻¹Σⱼ λ₂^{−j}u_{t+j+1}`
for every `t ≥ 0`. -/
theorem eq_2_A_7 {l1 l2 B By : ℝ} (hl : 1 < |l2|) {u y : ℕ → ℝ} (hu : ∀ t, |u t| ≤ B)
    (hy : ∀ t, |y t| ≤ By)
    (heq : ∀ t, y (t + 2) - (l1 + l2) * y (t + 1) + l1 * l2 * y t = u (t + 1)) (t : ℕ) :
    y (t + 1) = l1 * y t + de2_ff l2 u t := by
  have hl0 : l2 ≠ 0 := by intro h; rw [h, abs_zero] at hl; linarith
  have hi : |l2⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl
  set x : ℕ → ℝ := fun s => y (s + 1) - l1 * y s with hx
  have hxrec : ∀ s, x s = l2⁻¹ * (x (s + 1) - u (s + 1)) := by
    intro s; simp only [hx]; rw [← heq s]; field_simp; ring
  -- iterate forward `N` periods
  have hit : ∀ N s, x s = l2⁻¹ ^ N * x (s + N) -
      ∑ j ∈ Finset.range N, l2⁻¹ ^ (j + 1) * u (s + j + 1) := by
    intro N
    induction N with
    | zero => intro s; simp
    | succ N ih =>
      intro s
      rw [ih s, hxrec (s + N), Finset.sum_range_succ, ← add_assoc]
      ring
  have hxB : ∀ s, |x s| ≤ By + |l1| * By := by
    intro s
    calc |x s| ≤ |y (s + 1)| + |l1 * y s| := abs_sub _ _
      _ ≤ By + |l1| * By := by
        rw [abs_mul]; exact add_le_add (hy _) (mul_le_mul_of_nonneg_left (hy _) (abs_nonneg _))
  have hs : Summable fun j : ℕ => l2⁻¹ ^ (j + 1) * u (t + j + 1) := by
    have := (de_summable hi (v := fun j => u (t + j + 1)) fun j => hu _).mul_left l2⁻¹
    exact this.congr fun j => by ring
  have hlim1 : Tendsto (fun N => l2⁻¹ ^ N * x (t + N)) atTop (𝓝 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hi
    refine squeeze_zero_norm (fun N => ?_)
      (by have h := hg.mul_const (By + |l1| * By); rwa [zero_mul] at h)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (hxB _) (by positivity)
  have hlim : Tendsto (fun N => l2⁻¹ ^ N * x (t + N) -
      ∑ j ∈ Finset.range N, l2⁻¹ ^ (j + 1) * u (t + j + 1)) atTop
      (𝓝 (0 - ∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + j + 1))) :=
    hlim1.sub hs.hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun N => l2⁻¹ ^ N * x (t + N) -
      ∑ j ∈ Finset.range N, l2⁻¹ ^ (j + 1) * u (t + j + 1)) atTop (𝓝 (x t)) :=
    tendsto_const_nhds.congr fun N => hit N t
  have e := tendsto_nhds_unique hconst hlim
  simp only [hx, zero_sub] at e
  unfold de2_ff
  linarith

/-- LS, (2.A.7), p. 83: the recursion `y_{t+1} = λ₁y_t + f_t` from the initial condition `y₀`. -/
noncomputable def de2_y (l1 l2 y0 : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 => l1 * de2_y l1 l2 y0 u t + de2_ff l2 u t

/-- LS, (2.A.6)–(2.A.7), p. 83: the recursion (2.A.7) solves (2.A.6). -/
theorem de2_solves {l1 l2 B y0 : ℝ} (hl : 1 < |l2|) {u : ℕ → ℝ} (hu : ∀ t, |u t| ≤ B) (t : ℕ) :
    de2_y l1 l2 y0 u (t + 2) - (l1 + l2) * de2_y l1 l2 y0 u (t + 1) +
      l1 * l2 * de2_y l1 l2 y0 u t = u (t + 1) := by
  have h := de2_ff_rec hl hu t
  simp only [de2_y] at h ⊢
  linear_combination h

/-- LS, (2.A.6)–(2.A.7), p. 83: with `|λ₁| < 1` the solution (2.A.7) is bounded. -/
theorem de2_bounded {l1 l2 B y0 : ℝ} (hl1 : |l1| < 1) (hl : 1 < |l2|) {u : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ B) (t : ℕ) :
    |de2_y l1 l2 y0 u t| ≤ |y0| + B * (|l2|⁻¹ * (1 - |l2|⁻¹)⁻¹) * (1 - |l1|)⁻¹ := by
  have hi : |l2|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have hi0 : 0 ≤ |l2|⁻¹ := by positivity
  set F := B * (|l2|⁻¹ * (1 - |l2|⁻¹)⁻¹) with hF
  have hfB : ∀ s, |de2_ff l2 u s| ≤ F := by
    intro s
    have hg := ((hasSum_geometric_of_lt_one hi0 hi).mul_left |l2|⁻¹).mul_left B
    unfold de2_ff
    rw [abs_neg, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hg fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, pow_succ]
    nlinarith [hu (s + j + 1), pow_nonneg hi0 j, abs_nonneg (u (s + j + 1)),
      mul_nonneg (pow_nonneg hi0 j) hi0]
  have h1 : 0 < 1 - |l1| := by linarith
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hfB 0)
  induction t with
  | zero =>
    simp only [de2_y]
    have : 0 ≤ F * (1 - |l1|)⁻¹ := by positivity
    linarith
  | succ t ih =>
    simp only [de2_y]
    have key : |l1| * (|y0| + F * (1 - |l1|)⁻¹) + F ≤ |y0| + F * (1 - |l1|)⁻¹ := by
      have e : F * (1 - |l1|)⁻¹ = |l1| * (F * (1 - |l1|)⁻¹) + F := by field_simp; ring
      nlinarith [abs_nonneg l1, abs_nonneg y0]
    calc |l1 * de2_y l1 l2 y0 u t + de2_ff l2 u t|
        ≤ |l1| * |de2_y l1 l2 y0 u t| + |de2_ff l2 u t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |l1| * (|y0| + F * (1 - |l1|)⁻¹) + F :=
          add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg _)) (hfB t)
      _ ≤ _ := key

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 2.1–2.15

Ljungqvist and Sargent (LS), Chapter 2 exercises, pp. 85–93: the analytic parts.

* 2.1: the three path likelihoods by (2.2.15) (`exercise_2_1_a/b/c`).
* 2.2: `P = [[.8, .2], [.4, .6]]` is the unique matrix with the given conditional moments
  (`exercise_2_2_exists`, `exercise_2_2_unique`).
* 2.3: (a) `v = (I − βP)⁻¹u`, `V = Σᵢπ_{0,i}vᵢ` (`exercise_2_3_a`); (b) when `π₀` is stationary,
  `V = π₀·u/(1 − β)` (`exercise_2_3_b`), so the two processes give the same `V` for every
  utility, in particular for `γ = 2.5` and `γ = 4` (`exercise_2_3_b_indifferent`);
  (c)–(e) the likelihoods and posteriors (`exercise_2_3_c`, `exercise_2_3_d`, `exercise_2_3_e`).
* 2.4: (a) the first-order (companion) form (`exercise_2_4_a`); the printed `A` has a unit
  eigenvalue (`exercise_2_4_unit_root`, a correction), whose eigenvector is the mean (Hint 2,
  `exercise_2_4_mean`); (b) stationary variances `52/7`, `208/7` (cases i, ii) and `100/19`
  (case iii) as the unique Yule–Walker solutions (`exercise_2_4_b_i`, `exercise_2_4_b_iii`);
  case v is not stationary (`exercise_2_4_b_v`).
* 2.5: (a) `u(c) = −.5x'(G'G)x` with `G·x = c − 60`, so (2.4.19)–(2.4.20) (`eq_2_4_19_20`) give
  `V₀ = −.5(x₀'νx₀ + σ)` (`exercise_2_5_a`); the printed `A` has a unit eigenvalue
  (`exercise_2_5_unit_root`).
* 2.8: Cagan: the equilibria `p_t = w₀m_t + w₁m_{t−1} + c((1 + α)/α)ᵗ` (`exercise_2_8_a`); every
  equilibrium has this form (`exercise_2_8_b`), one for each `c` (`exercise_2_8_b_continuum`);
  `f ≡ 0` is one (`exercise_2_8_c`); the forward-solution identity and the role of (4)
  (`exercise_2_8_d`, `exercise_2_8_d_bubble`); `α = ρ = 1` (`exercise_2_8_e`).
* 2.9: (a) `f_t(x) = [(MAx)(PAx) + tr(M'P C_tC_t')]/(Mx)` (`exercise_2_9_a`).
* 2.10 (`exercise_2_10`); 2.11 (`exercise_2_11`); 2.12 (`exercise_2_12`).
* 2.13: (a) the transition law (`exercise_2_13_a`) and the eigenvalues `1/β`, `.8`, `.5` with
  the zeros `1.25`, `2` of `1 − 1.3z + .4z²` their reciprocals (`exercise_2_13_a_eig`).
* 2.14: the stationary distributions (`exercise_2_14_a`), ergodic iff `γ ∈ {0, 1}`
  (`exercise_2_14_b`), sample-mean limits `11/6` and `4` (`exercise_2_14_c`).
* 2.15: `S_y(ω) = (2 + 2cos ω)ⁿ(2 − 2cos ω)ᵐ` (`exercise_2_15`, `exercise_2_15_zeros`).

Not formalised: Exercises 2.6 and 2.7 (numerical and Matlab), the numerical parts 2.4(c)–(e),
2.4(b)iv, 2.5(b), 2.9(b) (an econometric procedure), 2.13(b)–(c) (Matlab), the plots of 2.15.
-/

namespace LS.TimeSeries

open Matrix Filter Topology MeasureTheory
open SargentStachurski.MarkovDynamics Miao.PartialInformation

/-! ### Exercise 2.1 -/

/-- The chain of Exercise 2.1. -/
noncomputable def ex1_P : Matrix (Fin 2) (Fin 2) ℝ := !![9 / 10, 1 / 10; 3 / 10, 7 / 10]

/-- LS, Exercise 2.1(a), p. 85: the history `1, 5, 1, 5, 1` has likelihood `.00045`. -/
theorem exercise_2_1_a :
    chain_lik ex1_P ![1 / 2, 1 / 2] (![0, 1, 0, 1, 0] : Fin 5 → Fin 2) = 9 / 20000 := by
  simp [chain_lik, ex1_P, Fin.prod_univ_succ]; norm_num

/-- LS, Exercise 2.1(b), p. 85: the history `1, 1, 1, 1, 1` has likelihood `.5 · .9⁴`. -/
theorem exercise_2_1_b :
    chain_lik ex1_P ![1 / 2, 1 / 2] (![0, 0, 0, 0, 0] : Fin 5 → Fin 2) = 6561 / 20000 := by
  simp [chain_lik, ex1_P, Fin.prod_univ_succ]; norm_num

/-- LS, Exercise 2.1(c), p. 85: the history `5, 5, 5, 5, 5` has likelihood `.5 · .7⁴`. -/
theorem exercise_2_1_c :
    chain_lik ex1_P ![1 / 2, 1 / 2] (![1, 1, 1, 1, 1] : Fin 5 → Fin 2) = 2401 / 20000 := by
  simp [chain_lik, ex1_P, Fin.prod_univ_succ]; norm_num

/-! ### Exercise 2.2 -/

/-- LS, Exercise 2.2, p. 85: `P = [[.8, .2], [.4, .6]]` is a transition matrix with
`E(y'|x) = Py = (1.8, 3.4)` and `E(y'²|x) = Py² = (5.8, 15.4)` for `y = (1, 5)`. -/
theorem exercise_2_2_exists :
    IsMarkov (!![4 / 5, 1 / 5; 2 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (!![4 / 5, 1 / 5; 2 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 5] = ![9 / 5, 17 / 5] ∧
    (!![4 / 5, 1 / 5; 2 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 25] = ![29 / 5, 77 / 5]
    := by
  refine ⟨⟨fun i j => ?_, fun i => ?_⟩, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- LS, Exercise 2.2, p. 85: the transition matrix is unique: the two conditional moments
determine every entry (no other matrix, stochastic or not, matches them). -/
theorem exercise_2_2_unique (P : Matrix (Fin 2) (Fin 2) ℝ) (h1 : P *ᵥ ![1, 5] = ![9 / 5, 17 / 5])
    (h2 : P *ᵥ ![1, 25] = ![29 / 5, 77 / 5]) : P = !![4 / 5, 1 / 5; 2 / 5, 3 / 5] := by
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have b0 := congrFun h2 0
  have b1 := congrFun h2 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-! ### Exercise 2.3 -/

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, Exercise 2.3(a), p. 85: `vᵢ = E[Σβᵗu(c_t)|x₀ = eᵢ] = Σₜβᵗ(Pᵗu)ᵢ = ((I − βP)⁻¹u)ᵢ` and
`V = Σₜβᵗ π₀'Pᵗu = Σᵢπ_{0,i}vᵢ`. -/
theorem exercise_2_3_a {P : Matrix S S ℝ} (hP : IsMarkov P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (u π0 : S → ℝ) :
    (∀ i, HasSum (fun t : ℕ => β ^ t * (P ^ t *ᵥ u) i) (((1 - β • P)⁻¹ *ᵥ u) i)) ∧
    HasSum (fun t : ℕ => β ^ t * ((π0 ᵥ* P ^ t) ⬝ᵥ u)) (∑ i, π0 i * ((1 - β • P)⁻¹ *ᵥ u) i) := by
  have hv := fun i => (chain_resolvent hP hβ0 hβ1 u i).2
  refine ⟨hv, ?_⟩
  refine (hasSum_sum fun i (_ : i ∈ Finset.univ) => (hv i).mul_left (π0 i)).congr_fun
    fun t => ?_
  rw [← dotProduct_mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- LS, Exercise 2.3(b), p. 85: if `π₀` is stationary, `V = π₀·u/(1 − β)`. -/
theorem exercise_2_3_b {P : Matrix S S ℝ} (hP : IsMarkov P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (u π0 : S → ℝ) (hπ : π0 ᵥ* P = π0) :
    ∑ i, π0 i * ((1 - β • P)⁻¹ *ᵥ u) i = (π0 ⬝ᵥ u) / (1 - β) := by
  have hpow : ∀ t : ℕ, π0 ᵥ* P ^ t = π0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, hπ]
  have h1 := (exercise_2_3_a hP hβ0 hβ1 u π0).2
  simp only [hpow] at h1
  have h2 := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (π0 ⬝ᵥ u)
  rw [h1.unique h2, div_eq_inv_mul]

/-- The second process of Exercise 2.3: i.i.d. draws, `P = [[.5, .5], [.5, .5]]`. -/
noncomputable def ex3_P2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 2

/-- LS, Exercise 2.3(b), p. 85: under both processes (`P = I` and `P = [[.5, .5], [.5, .5]]`,
`π₀ = (.5, .5)`), `V = (u(1) + u(5))/(2(1 − β))` for every utility vector `u`: the consumer is
indifferent, whatever `γ` (in particular `γ = 2.5` and `γ = 4`). -/
theorem exercise_2_3_b_indifferent {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : Fin 2 → ℝ) :
    ∑ i, ![1 / 2, 1 / 2] i * ((1 - β • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ u) i =
      (u 0 + u 1) / (2 * (1 - β)) ∧
    ∑ i, ![1 / 2, 1 / 2] i * ((1 - β • ex3_P2)⁻¹ *ᵥ u) i = (u 0 + u 1) / (2 * (1 - β)) := by
  have hb : (1 - β) ≠ 0 := by linarith
  have e : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ⬝ᵥ u / (1 - β) = (u 0 + u 1) / (2 * (1 - β)) := by
    simp [dotProduct, Fin.sum_univ_two]; field_simp
  refine ⟨?_, ?_⟩
  · rw [exercise_2_3_b ⟨fun i j => ?_, fun i => ?_⟩ hβ0 hβ1 u _ (by simp), e]
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · simp [Matrix.one_apply]
  · rw [exercise_2_3_b ⟨fun i j => ?_, fun i => ?_⟩ hβ0 hβ1 u _ ?_, e]
    · funext j; fin_cases j <;> norm_num [ex3_P2, vecMul, dotProduct, Fin.sum_univ_two]
    · norm_num [ex3_P2]
    · norm_num [ex3_P2, Fin.sum_univ_two]

/-- LS, Exercise 2.3(c)–(d), p. 86: the sample of ten 1's has likelihood `.5` under process 1
and `.5¹⁰` under process 2; with equal priors the posterior on process 1 is `512/513`. -/
theorem exercise_2_3_c :
    chain_lik (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 2] (fun _ : Fin 10 => (0 : Fin 2)) =
      1 / 2 ∧
    chain_lik ex3_P2 ![1 / 2, 1 / 2] (fun _ : Fin 10 => (0 : Fin 2)) = (1 / 2) ^ 10 := by
  refine ⟨?_, ?_⟩ <;> norm_num [chain_lik, ex3_P2]

/-- LS, Exercise 2.3(d), p. 86: the posterior `Prob(M₁|data) = 512/513`. -/
theorem exercise_2_3_d :
    (1 / 2 : ℝ) * (1 / 2) / ((1 / 2) * (1 / 2) + (1 / 2) ^ 10 * (1 / 2)) = 512 / 513 := by
  norm_num

/-- LS, Exercise 2.3(e), p. 86: the sample `1, 5, 5, 1, 5, 5, 1, 5, 1, 5` has likelihood `0`
under process 1 (it switches state) and `.5¹⁰` under process 2, so the posterior puts
probability one on process 2. -/
theorem exercise_2_3_e :
    chain_lik (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 2]
      (![0, 1, 1, 0, 1, 1, 0, 1, 0, 1] : Fin 10 → Fin 2) = 0 ∧
    chain_lik ex3_P2 ![1 / 2, 1 / 2] (![0, 1, 1, 0, 1, 1, 0, 1, 0, 1] : Fin 10 → Fin 2) =
      (1 / 2) ^ 10 := by
  refine ⟨?_, ?_⟩
  · simp only [chain_lik]
    rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [Matrix.one_apply]), mul_zero]
  · norm_num [chain_lik, ex3_P2]

/-! ### Exercises 2.4 and 2.5 -/

/-- LS, Exercises 2.4–2.5, pp. 86–88 (correction): a `5 × 5` matrix whose last row is the unit
row `(0, 0, 0, 0, 1)` has `det(A − I) = 0`, i.e. a unit eigenvalue, so the printed claim that
"all of its eigenvalues" are below unity in modulus is false; the constant's eigenvalue must be
excluded (Condition A2). -/
theorem ex4_last_row_unit (A : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ∀ j, A 4 j = if j = 4 then 1 else 0) :
    (A - 1).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero 4 fun j => ?_
  rw [Matrix.sub_apply, h, Matrix.one_apply]
  by_cases hj : (4 : Fin 5) = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

/-- The state transition matrix of Exercise 2.4, state `(y_t, y_{t−1}, y_{t−2}, y_{t−3}, 1)`. -/
noncomputable def ex4_A (ρ : Fin 4 → ℝ) (α : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ρ 0, ρ 1, ρ 2, ρ 3, α; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1]

/-- LS, Exercise 2.4(a), p. 86: `x_{t+1} = Ax_t + Cw_{t+1}` with
`x_t = (y_t, y_{t−1}, y_{t−2}, y_{t−3}, 1)` and `C = (c, 0, 0, 0, 0)`. -/
theorem exercise_2_4_a (ρ : Fin 4 → ℝ) (α c w y0 y1 y2 y3 : ℝ) :
    ex4_A ρ α *ᵥ ![y0, y1, y2, y3, 1] + w • ![c, 0, 0, 0, 0] =
      ![α + ρ 0 * y0 + ρ 1 * y1 + ρ 2 * y2 + ρ 3 * y3 + c * w, y0, y1, y2, 1] := by
  funext i
  fin_cases i <;> simp [ex4_A]
  ring

/-- LS, Exercise 2.4, p. 86 (correction): the printed `A` has a unit eigenvalue. -/
theorem exercise_2_4_unit_root (ρ : Fin 4 → ℝ) (α : ℝ) : (ex4_A ρ α - 1).det = 0 :=
  ex4_last_row_unit _ fun j => by fin_cases j <;> simp [ex4_A]

/-- LS, Exercise 2.4, Hint 2, p. 87: with `α = µ(1 − Σⱼρⱼ)`, the mean vector `(µ, µ, µ, µ, 1)` is
the eigenvector of the unit eigenvalue. -/
theorem exercise_2_4_mean (ρ : Fin 4 → ℝ) (μ : ℝ) :
    ex4_A ρ (μ * (1 - ∑ j, ρ j)) *ᵥ ![μ, μ, μ, μ, 1] = ![μ, μ, μ, μ, 1] := by
  funext i
  fin_cases i <;> simp [ex4_A, mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_four]
  ring

/-- LS, Exercise 2.4(b) i–ii, p. 87: for `ρ = (1.2, −.3, 0, 0)` the Yule–Walker equations
(the stationary Lyapunov equation) have the unique solution `γ₀ = 52c²/7`, `γ₁ = 48c²/7`,
`γ₂ = 6c²`: variance `52/7` for `c = 1` and `208/7` for `c = 2` (mean `µ = 10`). -/
theorem exercise_2_4_b_i {c g0 g1 g2 : ℝ} (h0 : g0 = 6 / 5 * g1 - 3 / 10 * g2 + c ^ 2)
    (h1 : g1 = 6 / 5 * g0 - 3 / 10 * g1) (h2 : g2 = 6 / 5 * g1 - 3 / 10 * g0) :
    g0 = 52 / 7 * c ^ 2 ∧ g1 = 48 / 7 * c ^ 2 ∧ g2 = 6 * c ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- LS, Exercise 2.4(b) iii, p. 87: for `ρ = (.9, 0, 0, 0)`, `c = 1`, the stationary variance is
`1/(1 − .81) = 100/19` (mean `µ = 5`). -/
theorem exercise_2_4_b_iii {g0 g1 : ℝ} (h0 : g0 = 9 / 10 * g1 + 1) (h1 : g1 = 9 / 10 * g0) :
    g0 = 100 / 19 := by linarith

/-- LS, Exercise 2.4(b) v, p. 87: for `ρ = (.8, .3, 0, 0)` (so `ρ₁ + ρ₂ = 1.1`) the
characteristic equation `λ² = .8λ + .3` has the root `λ = (4 + √46)/10 > 1`, an eigenvalue of
the companion matrix: no covariance-stationary initial condition exists. -/
theorem exercise_2_4_b_v :
    1 < (4 + Real.sqrt 46) / 10 ∧
    ((4 + Real.sqrt 46) / 10) ^ 2 = 4 / 5 * ((4 + Real.sqrt 46) / 10) + 3 / 10 ∧
    !![4 / 5, 3 / 10; 1, 0] *ᵥ ![(4 + Real.sqrt 46) / 10, 1] =
      ((4 + Real.sqrt 46) / 10) • ![(4 + Real.sqrt 46) / 10, 1] := by
  have hs : Real.sqrt 46 ^ 2 = 46 := Real.sq_sqrt (by norm_num)
  have h6 : 6 < Real.sqrt 46 := by
    rw [show (6 : ℝ) = Real.sqrt 36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq : ((4 + Real.sqrt 46) / 10) ^ 2 = 4 / 5 * ((4 + Real.sqrt 46) / 10) + 3 / 10 := by
    nlinarith [hs]
  refine ⟨by linarith, hq, ?_⟩
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · nlinarith [hq]

/-- LS, Exercise 2.5(a), p. 88: with state `x = (c_t, c_{t−1}, z_t, z_{t−1}, 1)` and
`G = (1, 0, 0, 0, −60)`, `G·x = c_t − 60` and `u(c_t) = −.5(c_t − 60)² = −.5x'(G'G)x`; hence
`V₀ = −.5(x₀'νx₀ + σ)` with `ν = G'G + .95A'νA`, `σ = .95(1 − .95)⁻¹tr(νCC')` by (2.4.19)–(2.4.20)
(`eq_2_4_19_20` with `Y = G'G`). -/
theorem exercise_2_5_a (c0 c1 z0 z1 : ℝ) :
    -(1 / 2) * (c0 - 60) ^ 2 =
      -(1 / 2) * (![c0, c1, z0, z1, 1] ⬝ᵥ (vecMulVec ![1, 0, 0, 0, -60] ![1, 0, 0, 0, -60] *ᵥ
        ![c0, c1, z0, z1, 1])) := by
  simp [dotProduct, mulVec, vecMulVec, Fin.sum_univ_five]; ring

/-- The transition matrix of Exercise 2.5. -/
noncomputable def ex5_A (ρ δ γ φ : Fin 2 → ℝ) (αc : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ρ 0, ρ 1, δ 0, δ 1, αc; 1, 0, 0, 0, 0; γ 0, γ 1, φ 0, φ 1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1]

/-- LS, Exercise 2.5, p. 88 (correction): the printed `A` has a unit eigenvalue. -/
theorem exercise_2_5_unit_root (ρ δ γ φ : Fin 2 → ℝ) (αc : ℝ) :
    (ex5_A ρ δ γ φ αc - 1).det = 0 :=
  ex4_last_row_unit _ fun j => by fin_cases j <;> simp [ex5_A]

/-! ### Exercise 2.8: Cagan -/

/-- LS, Exercise 2.8(a), p. 90: `p_t = w₀m_t + w₁m_{t−1} + c((1 + α)/α)ᵗ` with `λ = α/(1 + α)`,
`w₀ = 1/(1 − ρλ)`, `w₁ = −ρλ/(1 − ρλ)`; here `m (t + 1)` is `m_t` and `m t` is `m_{t−1}`. -/
noncomputable def ex8_p (α ρ c : ℝ) (m : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 / (1 - ρ * (α / (1 + α))) * m (t + 1) - ρ * (α / (1 + α)) / (1 - ρ * (α / (1 + α))) * m t +
    c * ((1 + α) / α) ^ t

/-- LS, Exercise 2.8(a), p. 90: for money `(1 − L)(1 − ρL)m_t = 0` and `ρα/(1 + α) ≠ 1`, every
`p_t = w₀m_t + w₁m_{t−1} + c((1 + α)/α)ᵗ` satisfies Cagan's equation
`m_t − p_t = −α(p_{t+1} − p_t)`. -/
theorem exercise_2_8_a {α ρ : ℝ} (hα : 0 < α) (h4 : ρ * (α / (1 + α)) ≠ 1) (c : ℝ)
    {m : ℕ → ℝ} (hm : ∀ t, m (t + 2) = (1 + ρ) * m (t + 1) - ρ * m t) (t : ℕ) :
    m (t + 1) - ex8_p α ρ c m t = -α * (ex8_p α ρ c m (t + 1) - ex8_p α ρ c m t) := by
  have h1 : (1 + α) ≠ 0 := by linarith
  have h2 : (1 - ρ * (α / (1 + α))) ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
  have h3 : (1 + α - ρ * α) ≠ 0 := by
    intro h; apply h2; field_simp; linarith
  simp only [ex8_p, pow_succ, show t + 1 + 1 = t + 2 by ring, hm t]
  field_simp
  ring

/-- LS, Exercise 2.8(b), p. 90: every equilibrium has the form of (a), with `c = p₀ − p*₀`. -/
theorem exercise_2_8_b {α ρ : ℝ} (hα : 0 < α) (h4 : ρ * (α / (1 + α)) ≠ 1) {m p : ℕ → ℝ}
    (hm : ∀ t, m (t + 2) = (1 + ρ) * m (t + 1) - ρ * m t)
    (hp : ∀ t, m (t + 1) - p t = -α * (p (t + 1) - p t)) (t : ℕ) :
    p t = ex8_p α ρ (p 0 - ex8_p α ρ 0 m 0) m t := by
  have hα0 : α ≠ 0 := hα.ne'
  have hf : ∀ s, p s - ex8_p α ρ 0 m s = (p 0 - ex8_p α ρ 0 m 0) * ((1 + α) / α) ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have e1 := hp s
      have e2 := exercise_2_8_a hα h4 0 hm s
      rw [pow_succ, ← mul_assoc, ← ih]
      field_simp
      linarith
  have := hf t
  simp only [ex8_p, zero_mul, add_zero] at this ⊢
  linarith

/-- LS, Exercise 2.8(b), p. 90: there is a continuum of equilibria, one for each real `c`. -/
theorem exercise_2_8_b_continuum (α ρ : ℝ) (m : ℕ → ℝ) {c c' : ℝ} (h : c ≠ c') :
    ex8_p α ρ c m 0 ≠ ex8_p α ρ c' m 0 := by
  simp only [ex8_p, pow_zero, mul_one]
  intro e; exact h (by linarith)

/-- LS, Exercise 2.8(c), p. 90: there is an equilibrium with `f_t = 0` for all `t`. -/
theorem exercise_2_8_c {α ρ : ℝ} (hα : 0 < α) (h4 : ρ * (α / (1 + α)) ≠ 1) {m : ℕ → ℝ}
    (hm : ∀ t, m (t + 2) = (1 + ρ) * m (t + 1) - ρ * m t) (t : ℕ) :
    m (t + 1) - ex8_p α ρ 0 m t = -α * (ex8_p α ρ 0 m (t + 1) - ex8_p α ρ 0 m t) :=
  exercise_2_8_a hα h4 0 hm t

/-- LS, Exercise 2.8(d), p. 90: every equilibrium satisfies the forward identity
`p_t = (1 + α)⁻¹Σ_{j<N} λʲm_{t+j} + λᴺp_{t+N}`, `λ = α/(1 + α)`: the forward (fundamental)
solution `w₀m_t + w₁m_{t−1}` is the limit when `λᴺp_{t+N} → 0`, which for the money process
needs `|ρλ| < 1`, condition (4) (which also makes `w₀`, `w₁` well defined). -/
theorem exercise_2_8_d {α : ℝ} (hα : 0 < α) {m p : ℕ → ℝ}
    (hp : ∀ t, m (t + 1) - p t = -α * (p (t + 1) - p t)) (t N : ℕ) :
    p t = (1 + α)⁻¹ * ∑ j ∈ Finset.range N, (α / (1 + α)) ^ j * m (t + 1 + j) +
      (α / (1 + α)) ^ N * p (t + N) := by
  have h1 : (1 + α) ≠ 0 := by linarith
  induction N with
  | zero => simp
  | succ N ih =>
    have e := hp (t + N)
    have key : p (t + N) = (1 + α)⁻¹ * m (t + N + 1) + α / (1 + α) * p (t + N + 1) := by
      field_simp; linarith
    rw [ih, Finset.sum_range_succ, pow_succ, show t + 1 + N = t + N + 1 by ring,
      show t + (N + 1) = t + N + 1 by ring, key]
    ring

/-- LS, Exercise 2.8(d), p. 90: the bubble term never vanishes in the forward identity:
`λᴺ · c((1 + α)/α)^{t+N} = c((1 + α)/α)ᵗ`, so `f ≡ 0` is the unique equilibrium satisfying the
forward (no-bubble) condition `λᴺp_{t+N} → 0` once the fundamental part satisfies it. -/
theorem exercise_2_8_d_bubble {α : ℝ} (hα : 0 < α) (c : ℝ) (t N : ℕ) :
    (α / (1 + α)) ^ N * (c * ((1 + α) / α) ^ (t + N)) = c * ((1 + α) / α) ^ t := by
  have h1 : (1 + α) ≠ 0 := by linarith
  have h2 : α ≠ 0 := hα.ne'
  have h3 : α / (1 + α) * ((1 + α) / α) = 1 := by field_simp
  calc (α / (1 + α)) ^ N * (c * ((1 + α) / α) ^ (t + N))
      = c * ((1 + α) / α) ^ t * (α / (1 + α) * ((1 + α) / α)) ^ N := by
        rw [pow_add, mul_pow]; ring
    _ = c * ((1 + α) / α) ^ t := by rw [h3, one_pow, mul_one]

/-- LS, Exercise 2.8(e), p. 90: for `α = ρ = 1`, the equilibria are
`p_t = 2m_t − m_{t−1} + c2ᵗ`, `c ∈ ℝ`. -/
theorem exercise_2_8_e (c : ℝ) (m : ℕ → ℝ) (t : ℕ) :
    ex8_p 1 1 c m t = 2 * m (t + 1) - m t + c * 2 ^ t := by
  simp only [ex8_p]; norm_num

/-! ### Exercise 2.9 -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [DecidableEq n] in
/-- `x'(MP')x = (M·x)(P·x)`. -/
theorem ex9_quad (M P x : n → ℝ) : x ⬝ᵥ (vecMulVec M P *ᵥ x) = (M ⬝ᵥ x) * (P ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq n] in
/-- LS, Exercise 2.9(a), p. 90: with `x' = Ax + C_tw'`, `E w' = 0`, `E w'w'' = I`, the price of
the payoff `P·x'` under the discount factor `m' = M·x'/M·x` is
`f_t(x) = E[m'p'|x] = [(M·Ax)(P·Ax) + tr(MP' C_tC_t')]/(M·x)`. -/
theorem exercise_2_9_a [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) (A : Matrix n n ℝ) (C : Matrix n k ℝ)
    (M P x : n → ℝ) :
    ∫ ω, (M ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) / (M ⬝ᵥ x) * (P ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) ∂μ =
      ((M ⬝ᵥ (A *ᵥ x)) * (P ⬝ᵥ (A *ᵥ x)) + trace (vecMulVec M P * (C * Cᵀ))) / (M ⬝ᵥ x) := by
  have h := qs_quad_expect hw hmean hvar (A *ᵥ x) C (vecMulVec M P)
  simp only [ex9_quad] at h
  have e : (fun ω => (M ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) / (M ⬝ᵥ x) * (P ⬝ᵥ (A *ᵥ x + C *ᵥ w ω))) =
      fun ω => (M ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) * (P ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) / (M ⬝ᵥ x) := by
    funext ω; ring
  rw [e, integral_div, h]

/-! ### Exercises 2.10–2.12 -/

omit [DecidableEq S] in
/-- LS, Exercise 2.10, p. 91: a convex combination of two stationary distributions is
stationary. -/
theorem exercise_2_10 {P : Matrix S S ℝ} {ψ₁ ψ₂ : S → ℝ} (h₁ : chain_IsStationary P ψ₁)
    (h₂ : chain_IsStationary P ψ₂) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    chain_IsStationary P (α • ψ₁ + (1 - α) • ψ₂) :=
  erg_stationary_convex h₁ h₂ hα0 hα1

/-- LS, Exercise 2.11, p. 91: for `P = [[1, 0, 0], [.2, .5, .3], [0, 0, 1]]` (Example 1),
`π₁ₜ = π₁₀ + .2(1 − .5ᵗ)/(1 − .5)π₂₀`, `π₂ₜ = .5ᵗπ₂₀`, `π₃ₜ = π₃₀ + .3(1 − .5ᵗ)/(1 − .5)π₂₀`. -/
theorem exercise_2_11 (π0 : Fin 3 → ℝ) (t : ℕ) :
    chain_dist chain_P1 π0 t =
      ![π0 0 + 1 / 5 * ((1 - (1 / 2) ^ t) / (1 - 1 / 2)) * π0 1, (1 / 2) ^ t * π0 1,
        π0 2 + 3 / 10 * ((1 - (1 / 2) ^ t) / (1 - 1 / 2)) * π0 1] := by
  induction t with
  | zero =>
    funext i; fin_cases i <;> simp [chain_dist]
  | succ t ih =>
    have e : chain_dist chain_P1 π0 (t + 1) = chain_dist chain_P1 π0 t ᵥ* chain_P1 := by
      simp only [chain_dist, pow_succ, vecMul_vecMul]
    rw [e, ih]
    funext i
    fin_cases i <;> simp [chain_P1, vecMul, dotProduct, Fin.sum_univ_three, pow_succ] <;> ring

/-- LS, Exercise 2.12, p. 91: column `j` of `(P')ᵗ` is the distribution at `t` from the initial
distribution concentrated on state `j`. -/
theorem exercise_2_12 (P : Matrix S S ℝ) (j : S) (t : ℕ) (i : S) :
    chain_dist P (Pi.single j 1) t i = ((Pᵀ) ^ t) i j := by
  simp [chain_dist, vecMul, dotProduct, Pi.single_apply, ← transpose_pow]

/-! ### Exercise 2.13 -/

/-- The transition matrix of Exercise 2.13(a), state `(1, b_t, y_t, y_{t−1})`. -/
noncomputable def ex13_A (β ρ1 ρ2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 30 / β, 1 / β, -1 / β, 0; (1 - ρ1 - ρ2) * 5, 0, ρ1, ρ2; 0, 0, 1, 0]

/-- LS, Exercise 2.13(a), p. 92: with `u_t = c_t − 30`, the budget constraint
`c_t + b_t = βb_{t+1} + y_t` and the income process give the law (2.4.22)
`x_{t+1} = Ax_t + Bu_t + Cw_{t+1}`, `B = (0, β⁻¹, 0, 0)`, `C = (0, 0, .05, 0)`. -/
theorem exercise_2_13_a {β ρ1 ρ2 b b' y y1 y' c w : ℝ} (hβ : β ≠ 0)
    (hbud : c + b = β * b' + y) (hy : y' = (1 - ρ1 - ρ2) * 5 + ρ1 * y + ρ2 * y1 + 1 / 20 * w) :
    ex13_A β ρ1 ρ2 *ᵥ ![1, b, y, y1] + (c - 30) • ![0, 1 / β, 0, 0] + w • ![0, 0, 1 / 20, 0] =
      ![1, b', y', y] := by
  funext i
  fin_cases i <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, ex13_A, one_div, mulVec_cons, one_smul,
      mulVec_empty, add_zero, smul_cons, smul_eq_mul, mul_zero, smul_empty, add_cons, vecHead,
      Fin.isValue, Pi.add_apply, Function.comp_apply, cons_val', cons_val_zero, cons_val_fin_one,
      Pi.smul_apply, vecTail, Fin.succ_zero_eq_one, cons_val_one, Fin.succ_one_eq_two, cons_val,
      Fin.reduceSucc, zero_add, mul_one, empty_add_empty, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
  · field_simp; linarith
  · rw [hy]; ring

/-- LS, Exercise 2.13(a), p. 92: `e₂` is an eigenvector of `A` for `1/β`; `.8` and `.5` are the
eigenvalues of the income block `[[1.3, −.4], [1, 0]]`; and the zeros `1.25`, `2` of
`1 − 1.3z + .4z²` are their reciprocals. -/
theorem exercise_2_13_a_eig (β : ℝ) :
    ex13_A β (13 / 10) (-(2 / 5)) *ᵥ ![0, 1, 0, 0] = (1 / β) • ![0, 1, 0, 0] ∧
    (∀ lam ∈ ({4 / 5, 1 / 2} : Set ℝ),
      !![13 / 10, -(2 / 5); 1, 0] *ᵥ ![lam, 1] = lam • ![lam, 1] ∧
      1 - 13 / 10 * lam⁻¹ + 2 / 5 * lam⁻¹ ^ 2 = 0) := by
  refine ⟨?_, ?_⟩
  · funext i; fin_cases i <;> simp [ex13_A, mulVec, dotProduct, Fin.sum_univ_four]
  · intro lam hl
    rcases hl with rfl | rfl
    · refine ⟨?_, by norm_num⟩
      funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨?_, by norm_num⟩
      funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Exercise 2.14 -/

/-- The chain of Exercise 2.14. -/
noncomputable def ex14_P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1 / 2, 0, 0; 1 / 10, 9 / 10, 0, 0; 0, 0, 9 / 10, 1 / 10; 0, 0, 0, 1]

/-- The stationary distribution `γ[1/6, 5/6, 0, 0] + (1 − γ)[0, 0, 0, 1]`. -/
noncomputable def ex14_ψ (γ : ℝ) : Fin 4 → ℝ := ![γ / 6, 5 * γ / 6, 0, 1 - γ]

/-- LS, Exercise 2.14(a), p. 93: the stationary distributions are exactly
`γ[1/6, 5/6, 0, 0] + (1 − γ)[0, 0, 0, 1]`, `γ ∈ [0, 1]`. -/
theorem exercise_2_14_a (ψ : Fin 4 → ℝ) :
    chain_IsStationary ex14_P ψ ↔ ∃ γ ∈ Set.Icc (0 : ℝ) 1, ψ = ex14_ψ γ := by
  constructor
  · rintro ⟨hd, he⟩
    have h0 := congrFun he 0
    have h2 := congrFun he 2
    have hs := hd.sum_eq_one
    have hn0 := hd.nonneg 0
    have hn3 := hd.nonneg 3
    simp only [vecMul, dotProduct, ex14_P, one_div, Fin.isValue, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, Fin.sum_univ_four, cons_val_one, cons_val, mul_zero,
      add_zero, zero_add] at h0 h2
    simp only [Fin.sum_univ_four] at hs
    refine ⟨6 * ψ 0, ⟨by linarith, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp [ex14_ψ] <;> linarith
  · rintro ⟨γ, ⟨hγ0, hγ1⟩, rfl⟩
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp [ex14_ψ] <;> linarith
    · simp [ex14_ψ, Fin.sum_univ_four]; ring
    · funext j
      fin_cases j <;> simp [ex14_ψ, ex14_P, vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- LS, Exercise 2.14(b), p. 93: the chain is ergodic under `ex14_ψ γ` (`γ ∈ [0, 1]`) iff
`γ = 0` or `γ = 1`. -/
theorem exercise_2_14_b {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    erg_IsErgodic ex14_P (ex14_ψ γ) ↔ γ = 0 ∨ γ = 1 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    have hpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hc.1)
    have hlt : γ < 1 := lt_of_le_of_ne hγ1 hc.2
    have hinv : erg_IsInvariantFn ex14_P (ex14_ψ γ) ![0, 0, 1, 1] := by
      intro i j hi hP
      fin_cases i <;> fin_cases j <;> simp [ex14_P, ex14_ψ] at hP hi ⊢
    have := h _ hinv 0 3 (by simp [ex14_ψ]; linarith) (by simp [ex14_ψ]; linarith)
    simp at this
  · rintro (rfl | rfl)
    · intro y _ i j hi hj
      fin_cases i <;> fin_cases j <;> simp [ex14_ψ] at hi hj ⊢
    · intro y hy i j hi hj
      have h01 : y 1 = y 0 := hy 0 1 (by simp [ex14_ψ]) (by simp [ex14_P])
      fin_cases i <;> fin_cases j <;> simp [ex14_ψ] at hi hj ⊢ <;> linarith

/-- LS, Exercise 2.14(c), p. 93: the possible limits of the sample mean of `y = (1, 2, 3, 4)·x`
are its means under the two ergodic stationary distributions, `11/6` and `4`
(`theorem_2_2_5`). -/
theorem exercise_2_14_c :
    ∑ j, ex14_ψ 1 j * ![1, 2, 3, 4] j = 11 / 6 ∧ ∑ j, ex14_ψ 0 j * ![1, 2, 3, 4] j = 4 := by
  refine ⟨?_, ?_⟩ <;> norm_num [ex14_ψ, Fin.sum_univ_four]

/-! ### Exercise 2.15 -/

/-- LS, Exercise 2.15, p. 93: for Slutsky's filter `h(L) = (1 + L)ⁿ(1 − L)ᵐ`,
`S_y(ω) = |h(e^{−iω})|² = (2 + 2cos ω)ⁿ(2 − 2cos ω)ᵐ`. -/
theorem exercise_2_15 (n m : ℕ) (ω : ℝ) :
    Complex.normSq ((1 + Complex.exp (-(ω * Complex.I))) ^ n *
      (1 - Complex.exp (-(ω * Complex.I))) ^ m) =
      (2 + 2 * Real.cos ω) ^ n * (2 - 2 * Real.cos ω) ^ m := by
  rw [map_mul, map_pow, map_pow, spec_normSq_one_add_exp, spec_normSq_one_sub_exp]

/-- LS, Exercise 2.15(e), p. 93: the spectrum vanishes at `ω = 0` when `m ≥ 1` and at `ω = π`
when `n ≥ 1`. -/
theorem exercise_2_15_zeros (n m : ℕ) :
    (m ≠ 0 → (2 + 2 * Real.cos 0) ^ n * (2 - 2 * Real.cos 0) ^ m = 0) ∧
    (n ≠ 0 → (2 + 2 * Real.cos Real.pi) ^ n * (2 - 2 * Real.cos Real.pi) ^ m = 0) := by
  refine ⟨fun hm => ?_, fun hn => ?_⟩
  · simp [Real.cos_zero, zero_pow hm]
  · simp [Real.cos_pi, zero_pow hn]

end LS.TimeSeries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 2.16–2.30

Ljungqvist and Sargent (LS), Chapter 2 exercises, pp. 93–104: the analytic parts.

* 2.16: `EI_{it} = πᵢ` (`exercise_2_16_a`) and the LLN for indicators (`exercise_2_16_b`).
* 2.17 (lake model): the unique stationary distribution (`exercise_2_17_a`), ergodic
  (`exercise_2_17_a_ergodic`); `u = 5/6` (`exercise_2_17_b`); the joint distribution `g_{ij}`
  (`exercise_2_17_c`); the method-of-moments identities (`exercise_2_17_e`); the maximum
  likelihood estimator (`exercise_2_17_f`), which coincides with method of moments
  (`exercise_2_17_g`).
* 2.18 (absorbing random walk): stationary distributions (`exercise_2_18_a`), ergodic iff
  degenerate (`exercise_2_18_b`), invariant functions (`exercise_2_18_b_invariant`),
  `E[y_{t+1}|x_t] = y_t` (`exercise_2_18_c`), absorption at 1 or 4 with probabilities
  `(4 − Ey₀)/3`, `(Ey₀ − 1)/3` (`exercise_2_18_e`).
* 2.19: `Σ_t = 100/(t + 1)`, `IQ_t` is the average of `100, y₀, …, y_{t−1}` (`exercise_2_19_a`,
  `exercise_2_19_a_IQ`), `Σ_t → 0` (`exercise_2_19_c`).
* 2.20: the steady state `Σ = (1 + √3)/2`, gain `(√3 − 1)/2` (`exercise_2_20_a`); `A − KG = 2 − √3`
  is stable (`exercise_2_20_b`); the infinite-order VAR (`exercise_2_20_c`, via `ex_lag_unique`).
* 2.21: impulse responses `I, GK, GAK, …` (`exercise_2_21`).
* 2.22: (a) uncorrelated and correlated examples (`exercise_2_22_a`); (b) the error recursion
  (`exercise_2_22_b_error`), the gain by completing the square (`exercise_2_22_b`) and the
  Riccati form (`exercise_2_22_b_riccati`).
* 2.23: `Q_t = E_{t−1}a/(2b)` (`exercise_2_23_a`), `E_{t−1}p_t = m_t/2` and the belief variance
  `Σ_t → 0` (`exercise_2_23_d`).
* 2.24: the stationary `(ẑ₀, Σ₀) = (0, 100/19)` (`exercise_2_24_d`) and the steady-state filter
  (`exercise_2_24_f`).
* 2.25: (a) is `eq_2_12_21`, `eq_2_12_23`, `eq_2_12_24`; the gains `K = (√5 − 1)/2` and
  `K = 2√2 − 2` for (b), (c) (`exercise_2_25_b`, `exercise_2_25_c`).
* 2.26: the information-form update (`exercise_2_26_a`), the precision after `2k` tests
  (`exercise_2_26_a_precision`) and its divergence in every direction (`exercise_2_26_c`).
* 2.27: the rules (`exercise_2_27_a`), cointegration (`exercise_2_27_b`), the closed loans
  economy (`exercise_2_27_d`), the corrected discount factors (`exercise_2_27_e`,
  `exercise_2_27_e_printed_false`), `E_tm = β` (`exercise_2_27_f`).
* 2.28: the state space (`exercise_2_28_b`), matching autocovariances with `var a = 4`
  (`exercise_2_28_c`), the AR(∞) (`exercise_2_28_d`), `ε_t` from future `y` (`exercise_2_28_f`).
* 2.29: (a), (b) `µ_t = Px_t` with `P = R + A'PA` (`exercise_2_29_a`, `exercise_2_29_b`), the
  forward iteration (`exercise_2_29_forward`), the printed (2) is false
  (`exercise_2_29_printed_false`), (d) (`exercise_2_29_d`).
* 2.30: (b) (`exercise_2_30_b`), (c) (`exercise_2_30_c`), (d)–(e) (`ex30_IsMPE`,
  `exercise_2_30_mpe_instance`), (g) (`exercise_2_30_g`), (f), (j): with `δ = 1` an MPE solves
  the Riccati equation of the time-0 optimum (`exercise_2_30_j`).

**Departures.** 2.17(d) (frequency limits of pairs) and (h) (asymptotic covariance), 2.18(e) in
its almost-sure form (proved for the distributions), 2.20's printed decimal, 2.23(b), (e),
2.24(a), (b), (e), 2.26(c) in the form `Σ_t → 0` (proved as divergence of the posterior
precision in every direction), 2.28(a), (e), 2.29(e), 2.30(h)–(i) are not formalised; see the
source map.
-/

namespace LS.TimeSeries

open Matrix Filter Topology MeasureTheory
open SargentStachurski.MarkovDynamics

/-! ### Bounded solutions of first-order equations (used in 2.20 and 2.28) -/

/-- For `|λ| < 1`, the bounded solution of `x_t = λx_{t−1} + u_t` is the distributed lag. -/
theorem ex_lag_unique {lam B Bx : ℝ} (hl : |lam| < 1) (hl0 : lam ≠ 0) {u x : ℤ → ℝ}
    (hu : ∀ t, |u t| ≤ B) (hx : ∀ t, |x t| ≤ Bx) (h : ∀ t, x t = lam * x (t - 1) + u t) :
    x = de_lag lam u := by
  have hd := de_bounded_unique (lam := lam) (d := fun t => x t - de_lag lam u t)
    (by intro h1; rw [h1] at hl; exact lt_irrefl _ hl) (B := Bx + B * (1 - |lam|)⁻¹)
    (fun t => by
      have e := eq_2_A_2 hl hl0 hu 0 t
      simp only [zero_mul, add_zero] at e
      rw [h t]; linarith)
    (fun t => (abs_sub _ _).trans (add_le_add (hx t) (de_lag_bound hl hu t)))
  funext t
  have := congrFun hd t
  simp only [Pi.zero_apply] at this
  linarith

/-- For `|λ| > 1`, the bounded solution of `x_t = λx_{t−1} + u_t` is the distributed lead. -/
theorem ex_lead_unique {lam B Bx : ℝ} (hl : 1 < |lam|) {u x : ℤ → ℝ}
    (hu : ∀ t, |u t| ≤ B) (hx : ∀ t, |x t| ≤ Bx) (h : ∀ t, x t = lam * x (t - 1) + u t) :
    x = de_lead lam u := by
  have hl0 : lam ≠ 0 := by intro h0; rw [h0, abs_zero] at hl; linarith
  have hi : |lam⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl
  have hlb : ∀ t, |de_lead lam u t| ≤ B * (1 - |lam⁻¹|)⁻¹ * |lam⁻¹| := by
    intro t
    have hg := ((hasSum_geometric_of_lt_one (abs_nonneg _) hi).mul_left B).mul_right |lam⁻¹|
    rw [de_lead, abs_neg, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hg fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ]
    have := hu (t + j + 1)
    have h0 : 0 ≤ |lam⁻¹| ^ j := by positivity
    nlinarith [abs_nonneg lam⁻¹, mul_nonneg h0 (abs_nonneg lam⁻¹)]
  have hd := de_bounded_unique (lam := lam) (d := fun t => x t - de_lead lam u t)
    (by intro h1; rw [h1] at hl; exact lt_irrefl _ hl)
    (B := Bx + B * (1 - |lam⁻¹|)⁻¹ * |lam⁻¹|)
    (fun t => by
      have e := eq_2_A_5 hl hu 0 t
      simp only [zero_mul, add_zero] at e
      rw [h t]; linarith)
    (fun t => (abs_sub _ _).trans (add_le_add (hx t) (hlb t)))
  funext t
  have := congrFun hd t
  simp only [Pi.zero_apply] at this
  linarith

/-! ### Exercise 2.16 -/

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, Exercise 2.16(a), p. 93: started from the stationary `π`, `EI_{it} = πᵢ` for all `t`. -/
theorem exercise_2_16_a {P : Matrix S S ℝ} {π : S → ℝ} (hπ : chain_IsStationary P π)
    (i : S) (t : ℕ) : chain_dist P π t i = π i := by
  have : chain_dist P π t = π := by
    induction t with
    | zero => simp [chain_dist]
    | succ t ih =>
      simp only [chain_dist] at ih ⊢
      rw [pow_succ, ← vecMul_vecMul, ih, hπ.2]
  rw [this]

/-- LS, Exercise 2.16(b), p. 94: for an ergodic stationary `π`, `T⁻¹Σ_t I_{it} → πᵢ` almost
surely (`theorem_2_2_5` with `y = eᵢ`). -/
theorem exercise_2_16_b [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (hP : IsMarkov P) [ProbabilityTheory.IsMarkovKernel (lln_kernel P)]
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) (i j : S)
    (hj : 0 < ψ j) :
    ∀ᵐ ω ∂Miao.ErgodicTheory.pathKernel (lln_kernel P) j,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (Pi.single i 1 : S → ℝ) (ω (t + 1)))
        atTop (𝓝 (ψ i)) := by
  have h := theorem_2_2_5 hP hψ herg (Pi.single i 1) j hj
  have e : ∑ l, ψ l * (Pi.single i 1 : S → ℝ) l = ψ i := by
    simp [Pi.single_apply]
  rw [e] at h
  exact h

/-! ### Exercise 2.17: the lake model -/

/-- The lake-model chain: state 0 unemployed, state 1 employed. -/
noncomputable def ex17_P (lam δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - lam, lam; δ, 1 - δ]

/-- LS, Exercise 2.17(a), p. 94: for `λ, δ ∈ (0, 1)` the unique stationary distribution is
`(δ/(λ + δ), λ/(λ + δ))`. -/
theorem exercise_2_17_a {lam δ : ℝ} (hl : 0 < lam) (hd : 0 < δ) (ψ : Fin 2 → ℝ) :
    chain_IsStationary (ex17_P lam δ) ψ ↔ ψ = ![δ / (lam + δ), lam / (lam + δ)] := by
  have hs : lam + δ ≠ 0 := by linarith
  constructor
  · rintro ⟨hdist, he⟩
    have h0 := congrFun he 0
    have h1 := hdist.sum_eq_one
    simp [ex17_P, vecMul, dotProduct, Fin.sum_univ_two] at h0
    simp only [Fin.sum_univ_two] at h1
    funext j
    fin_cases j <;> simp <;> field_simp <;> nlinarith
  · rintro rfl
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero,
        cons_val_one] <;> positivity
    · simp [Fin.sum_univ_two]; field_simp; ring
    · funext j
      fin_cases j <;> simp [ex17_P, vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- LS, Exercise 2.17(a), p. 94: the chain is ergodic under its stationary distribution. -/
theorem exercise_2_17_a_ergodic {lam δ : ℝ} (hl : 0 < lam) (hd : 0 < δ) :
    erg_IsErgodic (ex17_P lam δ) ![δ / (lam + δ), lam / (lam + δ)] := by
  intro y hy i j _ _
  have h01 : y 1 = y 0 := hy 0 1 (by simp only [cons_val_zero]; positivity) (by simp [ex17_P, hl])
  fin_cases i <;> fin_cases j <;> simp [h01]

/-- LS, Exercise 2.17(b), p. 94: for `λ = .05`, `δ = .25` the stationary distribution is
`(5/6, 1/6)`: an infinitely lived worker spends a fraction `5/6` of his life unemployed. -/
theorem exercise_2_17_b :
    (![1 / 4 / (1 / 20 + 1 / 4), 1 / 20 / (1 / 20 + 1 / 4)] : Fin 2 → ℝ) = ![5 / 6, 1 / 6] := by
  funext j; fin_cases j <;> norm_num

/-- LS, Exercise 2.17(c), p. 94: `g_{ij} = Prob(x_t = eᵢ, x_{t−1} = eⱼ) = πⱼP_{ji}`. -/
noncomputable def ex17_g (lam δ : ℝ) (i j : Fin 2) : ℝ :=
  ![δ / (lam + δ), lam / (lam + δ)] j * ex17_P lam δ j i

/-- LS, Exercise 2.17(c), p. 94: the joint distribution `g` sums to one and has the stationary
distribution as both marginals. -/
theorem exercise_2_17_c {lam δ : ℝ} (hl : 0 < lam) (hd : 0 < δ) :
    ∑ i, ∑ j, ex17_g lam δ i j = 1 ∧
    ∀ i, ∑ j, ex17_g lam δ i j = ![δ / (lam + δ), lam / (lam + δ)] i := by
  have hs : lam + δ ≠ 0 := by linarith
  have hst := ((exercise_2_17_a hl hd _).2 rfl).2
  refine ⟨?_, fun i => ?_⟩
  · simp [ex17_g, ex17_P, Fin.sum_univ_two]; field_simp; ring
  · have := congrFun hst i
    simp only [vecMul, dotProduct] at this
    rw [← this]; rfl

/-- LS, Exercise 2.17(e), p. 94: method of moments: `λ = g₁₀/(g₀₀ + g₁₀)` and
`δ = g₀₁/(g₀₁ + g₁₁)`. -/
theorem exercise_2_17_e {lam δ : ℝ} (hl : 0 < lam) (hd : 0 < δ) :
    ex17_g lam δ 1 0 / (ex17_g lam δ 0 0 + ex17_g lam δ 1 0) = lam ∧
    ex17_g lam δ 0 1 / (ex17_g lam δ 0 1 + ex17_g lam δ 1 1) = δ := by
  have hs : lam + δ ≠ 0 := by linarith
  refine ⟨?_, ?_⟩ <;> simp [ex17_g, ex17_P] <;> field_simp <;> ring

/-- LS, Exercise 2.17(f), p. 95: with `a` stays in unemployment and `b` exits, the likelihood
`(1 − λ)ᵃλᵇ` (by `chain_lik_multinomial`) is maximised at `λ̂ = b/(a + b)`; likewise `δ̂`. -/
theorem exercise_2_17_f {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1) :
    a * Real.log (1 - lam) + b * Real.log lam ≤
      a * Real.log (1 - b / (a + b)) + b * Real.log (b / (a + b)) := by
  have hab : 0 < a + b := by linarith
  have h1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
  rw [h1]
  have e1 := Real.log_le_sub_one_of_pos (x := (1 - lam) / (a / (a + b)))
    (div_pos (by linarith) (div_pos ha hab))
  have e2 := Real.log_le_sub_one_of_pos (x := lam / (b / (a + b))) (div_pos hl0 (div_pos hb hab))
  rw [Real.log_div (by linarith) (by positivity)] at e1
  rw [Real.log_div (by linarith) (by positivity)] at e2
  have k1 : a * ((1 - lam) / (a / (a + b)) - 1) + b * (lam / (b / (a + b)) - 1) = 0 := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left e1 ha.le, mul_le_mul_of_nonneg_left e2 hb.le]

/-- LS, Exercise 2.17(g), p. 95: the ML estimator `b/(a + b)` is the method-of-moments
estimator `ĝ₁₀/(ĝ₀₀ + ĝ₁₀)` evaluated at the sample frequencies `ĝ = counts/T`. -/
theorem exercise_2_17_g {a b T : ℝ} (hT : 0 < T) (hab : 0 < a + b) :
    (b / T) / (a / T + b / T) = b / (a + b) := by
  field_simp

/-! ### Exercise 2.18: an absorbing random walk -/

/-- The chain of Exercise 2.18. -/
noncomputable def ex18_P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 1 / 2, 0, 1 / 2, 0; 0, 1 / 2, 0, 1 / 2; 0, 0, 0, 1]

theorem ex18_isMarkov : IsMarkov ex18_P := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ex18_P]
  · fin_cases i <;> norm_num [ex18_P, Fin.sum_univ_four]

theorem ex18_step (ψ : Fin 4 → ℝ) :
    ψ ᵥ* ex18_P = ![ψ 0 + ψ 1 / 2, ψ 2 / 2, ψ 1 / 2, ψ 2 / 2 + ψ 3] := by
  funext j
  fin_cases j <;> simp [ex18_P, vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- LS, Exercise 2.18(a), p. 95: the stationary distributions are `[α, 0, 0, 1 − α]`. -/
theorem exercise_2_18_a (ψ : Fin 4 → ℝ) :
    chain_IsStationary ex18_P ψ ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, ψ = ![α, 0, 0, 1 - α] := by
  constructor
  · rintro ⟨hd, he⟩
    rw [ex18_step] at he
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    have hs := hd.sum_eq_one
    have hn0 := hd.nonneg 0
    have hn3 := hd.nonneg 3
    simp at h1 h2
    simp only [Fin.sum_univ_four] at hs
    refine ⟨ψ 0, ⟨hn0, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp <;> linarith
  · rintro ⟨α, ⟨h0, h1⟩, rfl⟩
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · rw [ex18_step]; funext j; fin_cases j <;> simp

/-- LS, Exercise 2.18(b), p. 95: the chain is ergodic under `[α, 0, 0, 1 − α]` iff `α ∈ {0, 1}`. -/
theorem exercise_2_18_b {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    erg_IsErgodic ex18_P ![α, 0, 0, 1 - α] ↔ α = 0 ∨ α = 1 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    have hpos : 0 < α := lt_of_le_of_ne h0 (Ne.symm hc.1)
    have hlt : α < 1 := lt_of_le_of_ne h1 hc.2
    have hinv : erg_IsInvariantFn ex18_P ![α, 0, 0, 1 - α] ![0, 0, 0, 1] := by
      intro i j hi hP
      fin_cases i <;> fin_cases j <;> simp [ex18_P] at hP hi ⊢
    have := h _ hinv 0 3 (by simp; linarith) (by simp; linarith)
    simp at this
  · rintro (rfl | rfl)
    · intro y _ i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
    · intro y _ i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

/-- LS, Exercise 2.18(b), p. 95: the invariant functions `Py = y` are the vectors with
`y₂ = (2y₁ + y₄)/3`, `y₃ = (y₁ + 2y₄)/3`: the span of `(1, 1, 1, 1)` and `(1, 2, 3, 4)`. -/
theorem exercise_2_18_b_invariant (y : Fin 4 → ℝ) :
    ex18_P *ᵥ y = y ↔ y 1 = (2 * y 0 + y 3) / 3 ∧ y 2 = (y 0 + 2 * y 3) / 3 := by
  constructor
  · intro h
    have a1 := congrFun h 1
    have a2 := congrFun h 2
    simp [ex18_P, mulVec, dotProduct, Fin.sum_univ_four] at a1 a2
    constructor <;> linarith
  · rintro ⟨a1, a2⟩
    funext i
    fin_cases i <;> simp [ex18_P, mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

/-- LS, Exercise 2.18(c)–(d), p. 95: `E[y_{t+1}|x_t] = Py = y`: `y = (1, 2, 3, 4)` satisfies
(2.2.12), so it is a (nonconstant) invariant function; Theorem 2.2.4 is not contradicted, since
every stationary distribution lives on the absorbing states, where `y` is constant. -/
theorem exercise_2_18_c : ex18_P *ᵥ ![1, 2, 3, 4] = ![1, 2, 3, 4] :=
  (exercise_2_18_b_invariant _).2 ⟨by norm_num, by norm_num⟩

/-- LS, Exercise 2.18(e), p. 95: from any initial distribution, the mass on the interior
states halves every period while `Ey_t = Ey₀`; hence `y_t` is absorbed at `4` with probability
`(Ey₀ − 1)/3` and at `1` with probability `(4 − Ey₀)/3`. -/
theorem exercise_2_18_e {ψ0 : Fin 4 → ℝ} (hψ : IsDistribution ψ0) :
    (∀ t, chain_dist ex18_P ψ0 t 1 + chain_dist ex18_P ψ0 t 2 = (1 / 2) ^ t * (ψ0 1 + ψ0 2)) ∧
    Tendsto (fun t => chain_dist ex18_P ψ0 t 3) atTop
      (𝓝 ((ψ0 ⬝ᵥ ![1, 2, 3, 4] - 1) / 3)) ∧
    Tendsto (fun t => chain_dist ex18_P ψ0 t 0) atTop
      (𝓝 ((4 - ψ0 ⬝ᵥ ![1, 2, 3, 4]) / 3)) := by
  set d := chain_dist ex18_P ψ0 with hd
  have hrec : ∀ t, d (t + 1) = d t ᵥ* ex18_P := fun t => by
    simp only [hd, chain_dist, pow_succ, vecMul_vecMul]
  have hdist : ∀ t, IsDistribution (d t) := chain_dist_isDistribution ⟨ex18_isMarkov, hψ⟩
  have hint : ∀ t, d t 1 + d t 2 = (1 / 2) ^ t * (ψ0 1 + ψ0 2) := by
    intro t
    induction t with
    | zero => simp [hd, chain_dist]
    | succ t ih =>
      rw [hrec, ex18_step, show (1 / 2 : ℝ) ^ (t + 1) * (ψ0 1 + ψ0 2) =
        1 / 2 * ((1 / 2) ^ t * (ψ0 1 + ψ0 2)) by ring, ← ih]
      simp
      ring
  have hmean : ∀ t, d t 1 + 2 * d t 2 + 3 * d t 3 + 1 = ψ0 ⬝ᵥ ![1, 2, 3, 4] := by
    intro t
    have hs := (hdist t).sum_eq_one
    simp only [Fin.sum_univ_four] at hs
    induction t with
    | zero =>
      simp [hd, chain_dist, dotProduct, Fin.sum_univ_four] at hs ⊢; linarith
    | succ t ih =>
      have hs' := (hdist t).sum_eq_one
      simp only [Fin.sum_univ_four] at hs'
      rw [← ih hs', hrec, ex18_step]; simp; linarith
  have hgeo : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t * (ψ0 1 + ψ0 2)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (ψ0 1 + ψ0 2)
    rwa [zero_mul] at this
  have h1 : Tendsto (fun t => d t 1) atTop (𝓝 0) :=
    squeeze_zero (fun t => (hdist t).nonneg 1)
      (fun t => by rw [← hint t]; linarith [(hdist t).nonneg 2]) hgeo
  have h2 : Tendsto (fun t => d t 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => (hdist t).nonneg 2)
      (fun t => by rw [← hint t]; linarith [(hdist t).nonneg 1]) hgeo
  have e3 : ∀ t, d t 3 = (ψ0 ⬝ᵥ ![1, 2, 3, 4] - 1 - d t 1 - 2 * d t 2) / 3 := fun t => by
    rw [← hmean t]; ring
  have h3 : Tendsto (fun t => d t 3) atTop (𝓝 ((ψ0 ⬝ᵥ ![1, 2, 3, 4] - 1) / 3)) := by
    have := (((tendsto_const_nhds (x := ψ0 ⬝ᵥ ![1, 2, 3, 4] - 1)).sub h1).sub
      (h2.const_mul 2)).div_const 3
    simp only [sub_zero, mul_zero] at this
    exact this.congr fun t => (e3 t).symm
  refine ⟨hint, h3, ?_⟩
  have e0 : ∀ t, d t 0 = 1 - d t 1 - d t 2 - d t 3 := fun t => by
    have hs := (hdist t).sum_eq_one
    simp only [Fin.sum_univ_four] at hs
    linarith
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2).sub h3
  refine (this.congr fun t => (e0 t).symm).trans (le_of_eq ?_)
  congr 1; ring

/-! ### Exercises 2.19 and 2.20 -/

/-- LS, Exercise 2.19(a), p. 95: with prior variance `100` and noise variance `100`,
`E(IQ_t − θ)² = Σ_t = 100/(t + 1)` and the Kalman gain is `Σ_t/(Σ_t + 100) = 1/(t + 2)`. -/
theorem exercise_2_19_a (t : ℕ) :
    jov_Sigma 100 100 t = 100 / (t + 1) ∧
    jov_Sigma 100 100 t / (jov_Sigma 100 100 t + 100) = 1 / (t + 2) := by
  have h : jov_Sigma 100 100 t = 100 / (t + 1) := by
    rw [jov_closed (by norm_num) (by norm_num)]; field_simp; ring
  refine ⟨h, ?_⟩
  rw [h]; field_simp; ring

/-- LS, Exercise 2.19(a), p. 95: the recursion `IQ_{t+1} = IQ_t + (y_t − IQ_t)/(t + 2)`. -/
noncomputable def ex19_IQ (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 100
  | t + 1 => ex19_IQ y t + 1 / (t + 2) * (y t - ex19_IQ y t)

/-- LS, Exercise 2.19(a), p. 95: `IQ_t = (100 + Σ_{s<t} y_s)/(t + 1)`, the average of the prior
mean and the scores. -/
theorem exercise_2_19_a_IQ (y : ℕ → ℝ) (t : ℕ) :
    ex19_IQ y t = (100 + ∑ s ∈ Finset.range t, y s) / (t + 1) := by
  induction t with
  | zero => simp [ex19_IQ]
  | succ t ih =>
    rw [ex19_IQ, ih, Finset.sum_range_succ]
    push_cast
    field_simp
    ring

/-- LS, Exercise 2.19(c), p. 96: `E(IQ_t − θ)² → 0`. -/
theorem exercise_2_19_c : Tendsto (jov_Sigma 100 100) atTop (𝓝 0) :=
  (jov_tendsto_zero (by norm_num) (by norm_num)).2

/-- LS, Exercise 2.20(a), p. 96: for `x_{t+1} = x_t + w_{t+1}`, `y_t = (1, 1)'x_t + v_t`, `R = I`,
the Riccati map is `Σ ↦ Σ + 1 − 2Σ²/(2Σ + 1) = (3Σ + 1)/(2Σ + 1)`; its positive fixed point is
`Σ = (1 + √3)/2` (`≈ 1.36602540378444`); the gain is `K = k(1, 1)` with `k(2Σ + 1) = Σ`,
`k = (√3 − 1)/2`, and `E[x_t|y^{t−1}] = x̂_t` with
`x̂_{t+1} = x̂_t + k(y_{1t} + y_{2t} − 2x̂_t)`. -/
theorem exercise_2_20_a :
    let s := (1 + Real.sqrt 3) / 2
    (∀ x : ℝ, 0 ≤ x → x + 1 - 2 * x ^ 2 / (2 * x + 1) = (3 * x + 1) / (2 * x + 1)) ∧
    0 < s ∧ (3 * s + 1) / (2 * s + 1) = s ∧
    (Real.sqrt 3 - 1) / 2 * (2 * s + 1) = s := by
  intro s
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : 0 < s := by positivity
  refine ⟨fun x hx => ?_, hs, ?_, ?_⟩
  · have : 2 * x + 1 ≠ 0 := by linarith
    field_simp; ring
  · have : 2 * s + 1 ≠ 0 := by linarith
    rw [div_eq_iff this]
    simp only [s]; nlinarith [h3]
  · simp only [s]; nlinarith [h3]

/-- LS, Exercise 2.20(b), p. 96: `A − KG = 1 − 2k = 2 − √3 ∈ (0, 1)`: the closed loop is stable
(proved, not checked numerically). -/
theorem exercise_2_20_b :
    1 - 2 * ((Real.sqrt 3 - 1) / 2) = 2 - Real.sqrt 3 ∧ 0 < 2 - Real.sqrt 3 ∧
      2 - Real.sqrt 3 < 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨by ring, by nlinarith, by nlinarith⟩

/-- LS, Exercise 2.20(c), p. 96: the bounded `x̂` with
`x̂_{t+1} = (2 − √3)x̂_t + k(y_{1t} + y_{2t})`
is `x̂_{t+1} = Σⱼ(2 − √3)ʲk(y_{1,t−j} + y_{2,t−j})`, so `y_t = (1, 1)'x̂_t + a_t` is the
infinite-order VAR `y_t = Σⱼ (1, 1)'(2 − √3)ʲk(1, 1)y_{t−1−j} + a_t`. -/
theorem exercise_2_20_c {B Bx : ℝ} {u xh : ℤ → ℝ} (hu : ∀ t, |u t| ≤ B)
    (hx : ∀ t, |xh t| ≤ Bx) (h : ∀ t, xh (t + 1) = (2 - Real.sqrt 3) * xh t + u t) (t : ℤ) :
    xh (t + 1) = de_lag (2 - Real.sqrt 3) u t := by
  obtain ⟨-, hp, hl⟩ := exercise_2_20_b
  have hlam : |2 - Real.sqrt 3| < 1 := by rw [abs_of_pos hp]; exact hl
  have := ex_lag_unique hlam hp.ne' hu (x := fun t => xh (t + 1)) (fun t => hx _)
    (fun t => by simp only [sub_add_cancel]; exact h t)
  exact congrFun this t

/-! ### Exercises 2.21 and 2.22 -/

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- LS, Exercise 2.21, p. 96: impulse responses of (2.9.1) `x̂_{t+1} = Ax̂_t + Ka_t`,
`y_t = Gx̂_t + a_t`: to a one-time innovation `a₀ = e` (from `x̂₀ = 0`), `y₀ = e` and
`y_{j+1} = GAʲKe`. -/
theorem exercise_2_21 (A : Matrix n n ℝ) (K : Matrix n m ℝ) (G : Matrix m n ℝ) (e : m → ℝ)
    {xh : ℕ → n → ℝ} {a : ℕ → m → ℝ} (hx0 : xh 0 = 0) (ha0 : a 0 = e)
    (ha : ∀ s, a (s + 1) = 0) (hx : ∀ s, xh (s + 1) = A *ᵥ xh s + K *ᵥ a s) (j : ℕ) :
    G *ᵥ xh 0 + a 0 = e ∧ G *ᵥ xh (j + 1) + a (j + 1) = G *ᵥ (A ^ j *ᵥ (K *ᵥ e)) := by
  have hxj : ∀ j, xh (j + 1) = A ^ j *ᵥ (K *ᵥ e) := by
    intro j
    induction j with
    | zero => rw [hx, hx0, ha0]; simp
    | succ j ih => rw [hx, ih, ha, mulVec_zero, add_zero, mulVec_mulVec, ← pow_succ']
  refine ⟨by rw [hx0, ha0]; simp, ?_⟩
  rw [hxj, ha, add_zero]

/-- LS, Exercise 2.22(a), p. 97: with `w = (w₁, w₂)`, `C = (1, 0)` and `D = (0, 1)`,
`CD' = 0` (uncorrelated); with `C = D = 1`, `CD' = 1` (correlated). -/
theorem exercise_2_22_a :
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = 0 ∧
    (!![1] : Matrix (Fin 1) (Fin 1) ℝ) * (!![1] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply] at this

omit [DecidableEq n] [DecidableEq m] in
/-- LS, Exercise 2.22(b), p. 97: with `x̂_{t+1} = Ax̂_t + Ka_{t+1}` and
`a_{t+1} = y_{t+1} − Gx̂_t = G(x_t − x̂_t) + Dw_{t+1}`, the error is
`x_{t+1} − x̂_{t+1} = (A − KG)(x_t − x̂_t) + (C − KD)w_{t+1}`. -/
theorem exercise_2_22_b_error {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) (D : Matrix m p ℝ) (K : Matrix n m ℝ) (x xh : n → ℝ) (w : p → ℝ) :
    (A *ᵥ x + C *ᵥ w) - (A *ᵥ xh + K *ᵥ (G *ᵥ (x - xh) + D *ᵥ w)) =
      (A - K * G) *ᵥ (x - xh) + (C - K * D) *ᵥ w := by
  simp only [sub_mulVec, mulVec_add, mulVec_sub, ← mulVec_mulVec]
  abel

/-- LS, Exercise 2.22(b), p. 97: `(A − KG)Σ(A − KG)' + (C − KD)(C − KD)'`. -/
def ex22_joseph {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    (D : Matrix m p ℝ) (S : Matrix n n ℝ) (K : Matrix n m ℝ) : Matrix n n ℝ :=
  (A - K * G) * S * (A - K * G)ᵀ + (C - K * D) * (C - K * D)ᵀ

omit [DecidableEq n] in
/-- LS, Exercise 2.22(b), p. 97: with `Ω = DD' + GΣG'` (the innovation covariance `Ea a'`) and
`V = CD' + AΣG'`, for every gain `K`,
`(A − KG)Σ(A − KG)' + (C − KD)(C − KD)' = AΣA' + CC' − VΩ⁻¹V' + (K − VΩ⁻¹)Ω(K − VΩ⁻¹)'`:
the error covariance is minimised by `K_t = (CD' + AΣG')(DD' + GΣG')⁻¹`. -/
theorem exercise_2_22_b {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m p ℝ} {S : Matrix n n ℝ} (hS : Sᵀ = S)
    (hOm : IsUnit (D * Dᵀ + G * S * Gᵀ).det) (K : Matrix n m ℝ) :
    ex22_joseph A C G D S K = A * S * Aᵀ + C * Cᵀ -
      (C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹ * (C * Dᵀ + A * S * Gᵀ)ᵀ +
      (K - (C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹) * (D * Dᵀ + G * S * Gᵀ) *
        (K - (C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹)ᵀ := by
  set Om := D * Dᵀ + G * S * Gᵀ with hOmdef
  set V := C * Dᵀ + A * S * Gᵀ with hV
  have hOms : Omᵀ = Om := by
    simp only [hOmdef, transpose_add, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
  have hK0 : V * Om⁻¹ * Om = V := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hOm, Matrix.mul_one]
  have hK0T : Om * (V * Om⁻¹)ᵀ = Vᵀ := by
    have := congrArg Matrix.transpose hK0
    rw [transpose_mul, hOms] at this
    exact this
  have e1 : (K - V * Om⁻¹) * Om * (K - V * Om⁻¹)ᵀ =
      K * Om * Kᵀ - K * Vᵀ - V * Kᵀ + V * Om⁻¹ * Vᵀ := by
    have e2 : (K - V * Om⁻¹) * Om * (K - V * Om⁻¹)ᵀ =
        K * Om * Kᵀ - K * (Om * (V * Om⁻¹)ᵀ) - V * Om⁻¹ * Om * Kᵀ +
          V * Om⁻¹ * (Om * (V * Om⁻¹)ᵀ) := by
      simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [e2, hK0T, hK0]
  rw [e1]
  simp only [ex22_joseph, hOmdef, hV, transpose_sub, transpose_mul, transpose_add,
    transpose_transpose, hS, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  abel

omit [DecidableEq n] in
/-- LS, Exercise 2.22(b), p. 97: at `K_t`,
`Σ_{t+1} = AΣ_tA' + CC' − (CD' + AΣ_tG')(DD' + GΣ_tG')⁻¹(CD' + AΣ_tG')'`. -/
theorem exercise_2_22_b_riccati {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m p ℝ} {S : Matrix n n ℝ} (hS : Sᵀ = S)
    (hOm : IsUnit (D * Dᵀ + G * S * Gᵀ).det) :
    ex22_joseph A C G D S ((C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹) =
      A * S * Aᵀ + C * Cᵀ -
        (C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹ * (C * Dᵀ + A * S * Gᵀ)ᵀ := by
  rw [exercise_2_22_b hS hOm]
  simp

/-! ### Exercises 2.23–2.25 -/

/-- LS, Exercise 2.23(a), p. 98: with `E_{t−1}a = m` and `b > 0`, `E_{t−1}p_tQ_t = (m − bQ)Q` is
maximised at `Q_t = m/(2b)`. -/
theorem exercise_2_23_a {b mm : ℝ} (hb : 0 < b) (Q : ℝ) :
    (mm - b * Q) * Q ≤ (mm - b * (mm / (2 * b))) * (mm / (2 * b)) := by
  have e : (mm - b * (mm / (2 * b))) * (mm / (2 * b)) - (mm - b * Q) * Q =
      b * (Q - mm / (2 * b)) ^ 2 := by
    field_simp; ring
  nlinarith [mul_nonneg hb.le (sq_nonneg (Q - mm / (2 * b)))]

/-- LS, Exercise 2.23(c)–(d), p. 98: at the optimum `E_{t−1}p_t = m_t − bQ_t = m_t/2`; the
signal `p_t + bQ_t = a + σ_pε_t` makes the belief state `(m_t, Σ_t)` the Kalman (Jovanovic)
filter with `R = σ_p²`, so the belief variance `Σ_t = E(a − m_t)² → 0` and `E_{t−1}p_t`
converges (in mean square) to `a/2`. -/
theorem exercise_2_23_d {b mm σp σa : ℝ} (hb : 0 < b) (hp : 0 < σp) (ha : 0 < σa) :
    mm - b * (mm / (2 * b)) = mm / 2 ∧ Tendsto (jov_Sigma (σp ^ 2) (σa ^ 2)) atTop (𝓝 0) := by
  refine ⟨by field_simp; ring, (jov_tendsto_zero (by positivity) (by positivity)).2⟩

/-- LS, Exercise 2.24(d), p. 99: `z_{t+1} = .9z_t + w_{t+1}` is covariance stationary iff
`ẑ₀ = .9ẑ₀` and `Σ₀ = .81Σ₀ + 1`, i.e. `(ẑ₀, Σ₀) = (0, 100/19)`. -/
theorem exercise_2_24_d (z S : ℝ) :
    (z = 9 / 10 * z ∧ S = 81 / 100 * S + 1) ↔ (z = 0 ∧ S = 100 / 19) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- LS, Exercise 2.24(f), p. 99: the steady-state filter for `y_t = z_t + v_t`:
`Σ = .81Σ/(Σ + 1) + 1` has the positive root `Σ* = (81 + √46561)/200`; then
`E[y_t|y^{t−1}] = ẑ_t` with `Ω = Σ* + 1` and `A − KG = .9/(Σ* + 1) ∈ (0, .9)`, so `E[y_t|y^{t−1}]`
loads on the whole history (`y` is not Markov). -/
theorem exercise_2_24_f :
    let s := (81 + Real.sqrt 46561) / 200
    0 < s ∧ s = 81 / 100 * s / (s + 1) + 1 ∧ 0 < 9 / 10 / (s + 1) ∧ 9 / 10 / (s + 1) < 9 / 10 := by
  intro s
  have h : Real.sqrt 46561 ^ 2 = 46561 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 46561 := Real.sqrt_pos.2 (by norm_num)
  have hs : 0 < s := by positivity
  refine ⟨hs, ?_, by positivity, ?_⟩
  · have : s + 1 ≠ 0 := by linarith
    field_simp
    simp only [s]; nlinarith [h]
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- LS, Exercise 2.25(b), p. 99: for `σ₁ = σ₂ = 1` the Kalman gain of §2.10.1 is
`K = (√5 − 1)/2`, so (2.12.23) reads `Δc = [1 − .95(1 − K)]a`. -/
theorem exercise_2_25_b : muth_K 1 1 = (Real.sqrt 5 - 1) / 2 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [muth_K, muth_Sstar]
  norm_num
  rw [div_eq_iff (by positivity)]
  nlinarith [h]

/-- LS, Exercise 2.25(c), p. 99: for `σ₁ = 2`, `σ₂ = 1` the gain is `K = 2√2 − 2`. -/
theorem exercise_2_25_c : muth_K 4 1 = 2 * Real.sqrt 2 - 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  simp only [muth_K, muth_Sstar]
  norm_num
  rw [h32, div_eq_iff (by positivity)]
  nlinarith [h]

/-! ### Exercise 2.26 -/

/-- LS, Exercise 2.26(a), p. 99: the precision (information) form of the Kalman update of the
constant state `θ` after a test `y = Gθ + v`, `var v = R`:
`(Σ − ΣG'(GΣG' + R)⁻¹GΣ)(Σ⁻¹ + G'G/R) = I`, i.e. `Σ_{t+1}⁻¹ = Σ_t⁻¹ + G_t'G_t/R`. -/
theorem exercise_2_26_a {Sg : Matrix n n ℝ} (hS : Sgᵀ = Sg) (hinv : IsUnit Sg.det) (g : n → ℝ)
    {R : ℝ} (hR : R ≠ 0) (hs : g ⬝ᵥ (Sg *ᵥ g) + R ≠ 0) :
    (Sg - (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ • vecMulVec (Sg *ᵥ g) (Sg *ᵥ g)) *
      (Sg⁻¹ + R⁻¹ • vecMulVec g g) = 1 := by
  have h1 : Sg * Sg⁻¹ = 1 := Matrix.mul_nonsing_inv _ hinv
  have h2 : (Sg *ᵥ g) ᵥ* Sg⁻¹ = g := by
    rw [← Matrix.mulVec_transpose, transpose_nonsing_inv, hS, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hinv, one_mulVec]
  have h3 : vecMulVec (Sg *ᵥ g) (Sg *ᵥ g) * vecMulVec g g =
      (g ⬝ᵥ (Sg *ᵥ g)) • vecMulVec (Sg *ᵥ g) g := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h4 : Sg * vecMulVec g g = vecMulVec (Sg *ᵥ g) g := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h5 : vecMulVec (Sg *ᵥ g) (Sg *ᵥ g) * Sg⁻¹ = vecMulVec (Sg *ᵥ g) g := by
    rw [vecMulVec_mul, h2]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h1, h4, h5, h3,
    smul_smul]
  have hc : R⁻¹ - (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ - (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ * R⁻¹ * (g ⬝ᵥ (Sg *ᵥ g)) = 0 := by
    field_simp; ring
  calc _ = (1 : Matrix n n ℝ) + (R⁻¹ - (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ -
        (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ * R⁻¹ * (g ⬝ᵥ (Sg *ᵥ g))) • vecMulVec (Sg *ᵥ g) g := by module
    _ = 1 := by rw [hc, zero_smul, add_zero]

/-- The precision after `2k` tests: `Λ₀ + k(G_e'G_e + G_o'G_o)/50`, where
`G_e = (.9, .1)`, `G_o = (.01, .99)`. -/
noncomputable def ex26_Lam (Lam0 : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Lam0 + ((k : ℝ) / 50) • (vecMulVec ![9 / 10, 1 / 10] ![9 / 10, 1 / 10] +
    vecMulVec ![1 / 100, 99 / 100] ![1 / 100, 99 / 100])

/-- LS, Exercise 2.26(a), p. 99: iterating `Λ_{t+1} = Λ_t + G_t'G_t/50` over two tests adds
`(G_e'G_e + G_o'G_o)/50`. -/
theorem exercise_2_26_a_precision (Lam0 : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    ex26_Lam Lam0 (k + 1) = ex26_Lam Lam0 k + (1 / 50 : ℝ) • vecMulVec ![9 / 10, 1 / 10]
      ![9 / 10, 1 / 10] + (1 / 50 : ℝ) • vecMulVec ![1 / 100, 99 / 100] ![1 / 100, 99 / 100] := by
  simp only [ex26_Lam]
  push_cast
  rw [add_div, add_smul, smul_add, smul_add]
  abel

/-- LS, Exercise 2.26(c), p. 100: since `G_e` and `G_o` are linearly independent, for every
direction `v ≠ 0` the posterior precision `v'Λ_{2k}v = v'Λ₀v + k((G_e·v)² + (G_o·v)²)/50`
diverges: every linear combination of `(θ₁, θ₂)` is learned (`E(IQ_t − θ)(IQ_t − θ)' → 0`). -/
theorem exercise_2_26_c (Lam0 : Matrix (Fin 2) (Fin 2) ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    Tendsto (fun k : ℕ => v ⬝ᵥ (ex26_Lam Lam0 k *ᵥ v)) atTop atTop := by
  have hq : ∀ k : ℕ, v ⬝ᵥ (ex26_Lam Lam0 k *ᵥ v) = v ⬝ᵥ (Lam0 *ᵥ v) +
      k * (((9 / 10 * v 0 + 1 / 10 * v 1) ^ 2 + (1 / 100 * v 0 + 99 / 100 * v 1) ^ 2) / 50) := by
    intro k
    simp [ex26_Lam, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hpos : 0 < ((9 / 10 * v 0 + 1 / 10 * v 1) ^ 2 + (1 / 100 * v 0 + 99 / 100 * v 1) ^ 2) / 50
      := by
    by_contra hc
    have hle : ((9 / 10 * v 0 + 1 / 10 * v 1) ^ 2 + (1 / 100 * v 0 + 99 / 100 * v 1) ^ 2) ≤ 0 := by
      linarith [not_lt.1 hc]
    have s1 := sq_nonneg (9 / 10 * v 0 + 1 / 10 * v 1)
    have s2 := sq_nonneg (1 / 100 * v 0 + 99 / 100 * v 1)
    have a1 : 9 / 10 * v 0 + 1 / 10 * v 1 = 0 := by nlinarith
    have a2 : 1 / 100 * v 0 + 99 / 100 * v 1 = 0 := by nlinarith
    apply hv
    funext i
    fin_cases i <;> simp <;> linarith
  simp_rw [hq]
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)

/-! ### Exercise 2.27: two permanent-income consumers -/

/-- LS, Exercise 2.27(a), p. 101: with i.i.d. income of mean `.75`, `E_tΣβʲy_{t+j} =
y_t + .75β/(1 − β)`, so (2.12.9) gives `c_t = (1 − β)(y_t − b_t) + .75β`. -/
noncomputable def ex27_c (β y b : ℝ) : ℝ := (1 - β) * (y - b) + 3 / 4 * β

/-- LS, Exercise 2.27(a), p. 101: the budget constraint `c + b = βb' + y` holds with
`b' = b − y + .75`; for consumer 1 (`y = 1 − .5s`) `b' = b ∓ .25` as `s = 0, 1`, and for
consumer 2 (`y = .5 + .5s`) `b' = b ± .25`; and `c_{t+1} − c_t = (1 − β)(y_{t+1} − .75)` has
conditional mean zero (the Euler equation). -/
theorem exercise_2_27_a (β y b y' : ℝ) :
    ex27_c β y b + b = β * (b - y + 3 / 4) + y ∧
    (b - (1 - 1 / 2 * 0) + 3 / 4 = b - 1 / 4 ∧ b - (1 - 1 / 2 * 1) + 3 / 4 = b + 1 / 4) ∧
    (b - (1 / 2 + 1 / 2 * 0) + 3 / 4 = b + 1 / 4 ∧ b - (1 / 2 + 1 / 2 * 1) + 3 / 4 = b - 1 / 4) ∧
    ex27_c β y' (b - y + 3 / 4) - ex27_c β y b = (1 - β) * (y' - 3 / 4) ∧
    1 / 2 * ((1 - β) * ((1 - 1 / 2 * 0) - 3 / 4)) + 1 / 2 * ((1 - β) * ((1 - 1 / 2 * 1) - 3 / 4))
      = 0 := by
  refine ⟨by unfold ex27_c; ring, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩,
    by unfold ex27_c; ring, by ring⟩

/-- LS, Exercise 2.27(b), p. 101: `c_t` and `b_t` are cointegrated:
`(1 − β)b_t + c_t = (1 − β)y_t + .75β` is stationary. -/
theorem exercise_2_27_b (β y b : ℝ) : (1 - β) * b + ex27_c β y b = (1 - β) * y + 3 / 4 * β := by
  unfold ex27_c; ring

/-- LS, Exercise 2.27(c)–(d), p. 101: `b_{t+1} = b_t − y_t + .75` is known at `t` (risk free);
with `b¹₀ = b²₀ = 0` and `y¹ + y² = 1.5`, `b¹_t + b²_t = 0` and `c¹_t + c²_t = 1.5` for all `t`: a
closed consumption-loans economy. -/
theorem exercise_2_27_d (β : ℝ) (s : ℕ → ℝ) (b1 b2 : ℕ → ℝ) (h10 : b1 0 = 0) (h20 : b2 0 = 0)
    (h1 : ∀ t, b1 (t + 1) = b1 t - (1 - 1 / 2 * s t) + 3 / 4)
    (h2 : ∀ t, b2 (t + 1) = b2 t - (1 / 2 + 1 / 2 * s t) + 3 / 4) (t : ℕ) :
    b1 t + b2 t = 0 ∧
    ex27_c β (1 - 1 / 2 * s t) (b1 t) + ex27_c β (1 / 2 + 1 / 2 * s t) (b2 t) = 3 / 2 := by
  have hb : ∀ t, b1 t + b2 t = 0 := by
    intro t
    induction t with
    | zero => rw [h10, h20, add_zero]
    | succ t ih => rw [h1, h2]; linarith
  refine ⟨hb t, ?_⟩
  unfold ex27_c
  have := hb t
  linear_combination (-(1 - β)) * this

/-- LS, Exercise 2.27(e), p. 101 (corrected): `m¹_{t+1} = βu'(c¹_{t+1})/u'(c¹_t) =
β(γ − c¹_{t+1})/(γ − c¹_t)` equals `β − .25β(1 − β)/(γ − c¹_t)` if `s_{t+1} = 0` (income `1`)
and `β + .25β(1 − β)/(γ − c¹_t)` if `s_{t+1} = 1`; for consumer 2 the signs are reversed. -/
theorem exercise_2_27_e {β γ c : ℝ} (hc : γ - c ≠ 0) :
    β * (γ - (c + (1 - β) * ((1 - 1 / 2 * 0) - 3 / 4))) / (γ - c) =
      β - 1 / 4 * β * (1 - β) / (γ - c) ∧
    β * (γ - (c + (1 - β) * ((1 - 1 / 2 * 1) - 3 / 4))) / (γ - c) =
      β + 1 / 4 * β * (1 - β) / (γ - c) ∧
    β * (γ - (c + (1 - β) * ((1 / 2 + 1 / 2 * 0) - 3 / 4))) / (γ - c) =
      β + 1 / 4 * β * (1 - β) / (γ - c) ∧
    β * (γ - (c + (1 - β) * ((1 / 2 + 1 / 2 * 1) - 3 / 4))) / (γ - c) =
      β - 1 / 4 * β * (1 - β) / (γ - c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- LS, Exercise 2.27(e), p. 101: the printed `m¹_{t+1}(s_{t+1} = 0) = β + .25β(1 − β)/(γ − c¹_t)`
is false whenever `β ∈ (0, 1)` (the signs are swapped); and the two consumers' discount factors
differ when both are below bliss. -/
theorem exercise_2_27_e_printed_false {β γ c c2 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < γ - c) (hc2 : 0 < γ - c2) :
    β * (γ - (c + (1 - β) * ((1 - 1 / 2 * 0) - 3 / 4))) / (γ - c) ≠
      β + 1 / 4 * β * (1 - β) / (γ - c) ∧
    β - 1 / 4 * β * (1 - β) / (γ - c) < β + 1 / 4 * β * (1 - β) / (γ - c2) := by
  have hx : 0 < 1 / 4 * β * (1 - β) / (γ - c) := by
    apply div_pos _ hc; nlinarith
  have hx2 : 0 < 1 / 4 * β * (1 - β) / (γ - c2) := by
    apply div_pos _ hc2; nlinarith
  refine ⟨?_, by linarith⟩
  rw [(exercise_2_27_e hc.ne').1]
  intro h; linarith

/-- LS, Exercise 2.27(f), p. 102: `E_tm¹_{t+1} = E_tm²_{t+1} = β`. -/
theorem exercise_2_27_f (β x : ℝ) : 1 / 2 * (β - x) + 1 / 2 * (β + x) = β := by ring

/-! ### Exercise 2.28: a non-invertible moving average -/

/-- LS, Exercise 2.28(b), p. 102: with `x_t = (ε_t, ε_{t−1})`, `A = [[0, 0], [1, 0]]`,
`C = (1, 0)'`, `G = (1, −2)`: `x_{t+1} = Ax_t + Cε_{t+1}` and `y_t = Gx_t = ε_t − 2ε_{t−1}`. -/
theorem exercise_2_28_b (e0 e1 e2 : ℝ) :
    !![0, 0; 1, 0] *ᵥ ![e1, e0] + e2 • ![1, 0] = ![e2, e1] ∧
    ![1, -2] ⬝ᵥ ![e1, e0] = e1 - 2 * e0 := by
  refine ⟨?_, by simp [dotProduct, Fin.sum_univ_two]; ring⟩
  funext i; fin_cases i <;> simp

/-- LS, Exercise 2.28(c), p. 102: `y = ε − 2ε_{−1}` (`var ε = 1`) and `y = a − .5a_{−1}` with
`var a = 4` have the same autocovariances `γ₀ = 5`, `γ₁ = −2` (and `γ_k = 0`, `k ≥ 2`); the
innovation variance `4` exceeds `var ε = 1`. -/
theorem exercise_2_28_c :
    (1 + (-2) ^ 2 : ℝ) = 4 * (1 + (-(1 / 2)) ^ 2) ∧ (1 * (-2) : ℝ) = 4 * (1 * (-(1 / 2))) ∧
    (1 : ℝ) < 4 := by norm_num

/-- LS, Exercise 2.28(d), p. 102: a bounded innovation sequence with `y_t = a_t − .5a_{t−1}` is
`a_t = Σⱼ .5ʲy_{t−j}`, so `y_t = −Σ_{j≥1} .5ʲy_{t−j} + a_t` (an AR(∞) with `A_j = −.5ʲ`). -/
theorem exercise_2_28_d {B Ba : ℝ} {y a : ℤ → ℝ} (hy : ∀ t, |y t| ≤ B) (ha : ∀ t, |a t| ≤ Ba)
    (h : ∀ t, y t = a t - 1 / 2 * a (t - 1)) (t : ℤ) :
    a t = de_lag (1 / 2) y t ∧ y t = a t - 1 / 2 * de_lag (1 / 2) y (t - 1) := by
  have hlag := ex_lag_unique (lam := 1 / 2) (by norm_num) (by norm_num) hy ha
    (fun t => by rw [h t]; ring)
  refine ⟨congrFun hlag t, ?_⟩
  rw [h t, ← congrFun hlag (t - 1)]

/-- LS, Exercise 2.28(f), p. 102: a bounded `ε` with `y_t = ε_t − 2ε_{t−1}` is
`ε_t = −Σⱼ (1/2)^{j+1}y_{t+j+1}`: `ε_t` is a square-summable combination of future `y`. -/
theorem exercise_2_28_f {B Be : ℝ} {y ε : ℤ → ℝ} (hy : ∀ t, |y t| ≤ B) (he : ∀ t, |ε t| ≤ Be)
    (h : ∀ t, y t = ε t - 2 * ε (t - 1)) : ε = de_lead 2 y :=
  ex_lead_unique (lam := 2) (by norm_num) hy he (fun t => by rw [h t]; ring)

/-! ### Exercise 2.29: pure prediction -/

omit [DecidableEq n] in
/-- LS, Exercise 2.29(a)–(b), p. 103: if `P = R + A'PA`, then `µ_t = Px_t` (with
`x_{t+1} = Ax_t`) solves `µ_t = Rx_t + A'µ_{t+1}`. -/
theorem exercise_2_29_a {A R P : Matrix n n ℝ} (hP : P = R + Aᵀ * P * A) (x : n → ℝ) :
    P *ᵥ x = R *ᵥ x + Aᵀ *ᵥ (P *ᵥ (A *ᵥ x)) := by
  conv_lhs => rw [hP]
  rw [add_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- LS, Exercise 2.29(b), p. 103: if `A'` is stable (equivalently `A`), `P = R + A'PA` has exactly
one solution. -/
theorem exercise_2_29_b {A R : Matrix n n ℝ} (hA : lss_IsStable Aᵀ) :
    ∃! P : Matrix n n ℝ, P = R + Aᵀ * P * A := by
  have h := qs_nu_unique (Y := R) (β := 1) zero_le_one (by rwa [Real.sqrt_one, one_smul])
  simpa only [one_smul] using h

omit [DecidableEq n] in
/-- LS, Exercise 2.29(a), p. 103 (corrected (2)): every solution of (1) satisfies
`µ_t = Σ_{j<N} A'ʲRx_{t+j} + A'ᴺµ_{t+N}`; the forward solution is `µ_t = Σⱼ A'ʲRx_{t+j}`. -/
theorem exercise_2_29_forward [DecidableEq n] {A R : Matrix n n ℝ} {x μ : ℕ → n → ℝ}
    (hμ : ∀ t, μ t = R *ᵥ x t + Aᵀ *ᵥ μ (t + 1)) (t N : ℕ) :
    μ t = ∑ j ∈ Finset.range N, (Aᵀ) ^ j *ᵥ (R *ᵥ x (t + j)) + (Aᵀ) ^ N *ᵥ μ (t + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, hμ (t + N), mulVec_add, show t + (N + 1) = t + N + 1 by ring,
      pow_succ, ← mulVec_mulVec]
    abel

/-- LS, Exercise 2.29(a), p. 103: the printed `µ_t = RΣⱼA'ʲx_{t+j}` does not solve (1):
with `A = [[0, 1], [0, 0]]` (stable), `R = diag(1, 2)` and `x_t = (0, 1)` (so `x_{t+1} = (1, 0)`,
`x_{t+2} = 0`), the printed `µ_t = (0, 4)`, `µ_{t+1} = (1, 0)` but `Rx_t + A'µ_{t+1} = (0, 3)`;
the corrected `Σⱼ A'ʲRx_{t+j}` gives `(0, 3)`. -/
theorem exercise_2_29_printed_false :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    R *ᵥ (![0, 1] + Aᵀ *ᵥ ![1, 0]) ≠ R *ᵥ ![0, 1] + Aᵀ *ᵥ (R *ᵥ ![1, 0]) ∧
    R *ᵥ ![0, 1] + Aᵀ *ᵥ (R *ᵥ ![1, 0]) = R *ᵥ ![0, 1] + Aᵀ *ᵥ (R *ᵥ ![1, 0] + Aᵀ *ᵥ 0) := by
  intro A R
  refine ⟨fun h => ?_, by simp⟩
  have := congrFun h 1
  simp [A, R, mulVec, dotProduct, Fin.sum_univ_two] at this
  norm_num at this

omit [DecidableEq n] [DecidableEq m] in
/-- LS, Exercise 2.29(d), p. 103: (2.4.25) `P = R + F'QF + β(A − BF)'P(A − BF)` is (3) with
`R ↦ R + F'QF` and `A ↦ √β(A − BF)`. -/
theorem exercise_2_29_d {A R P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {F : Matrix m n ℝ} {β : ℝ} (hβ : 0 ≤ β) :
    (P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F))) ↔
      P = (R + Fᵀ * Q * F) + (Real.sqrt β • (A - B * F))ᵀ * P * (Real.sqrt β • (A - B * F)) := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq,
    Real.sq_sqrt hβ]

/-! ### Exercise 2.30: Phelps and Pollak meet Howard -/

omit [DecidableEq n] [DecidableEq m] in
/-- LS, Exercise 2.30(a)–(b), p. 103: with the guess `V(x) = −x'Px`, the Bellman equation (1)
`V(x) = r(x, −Fx) + βV((A − BF)x)` holds for all `x` when
`P = R + F'QF + β(A − BF)'P(A − BF)` (a Lyapunov equation, solved by iteration or
`qs_nu_unique`): `V` is the value of following `u = −Fx` forever. -/
theorem exercise_2_30_b {A R P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {F : Matrix m n ℝ} {β : ℝ} (hP : P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F)))
    (x : n → ℝ) :
    -(x ⬝ᵥ (P *ᵥ x)) = -(x ⬝ᵥ (R *ᵥ x) + (-(F *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(F *ᵥ x)))) +
      β * (-(((A - B * F) *ᵥ x) ⬝ᵥ (P *ᵥ ((A - B * F) *ᵥ x)))) := by
  have key : x ⬝ᵥ (((A - B * F)ᵀ * P * (A - B * F)) *ᵥ x) =
      ((A - B * F) *ᵥ x) ⬝ᵥ (P *ᵥ ((A - B * F) *ᵥ x)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [(eq_2_4_23 A B F R Q x).2]
  conv_lhs => rw [hP]
  rw [add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, key]
  ring

omit [DecidableEq n] in
/-- LS, Exercise 2.30(c), p. 104: `U(x) = max_u{r(x, u) + δβV(Ax + Bu)}` with `V = −x'Px` is
attained at `u = −Gx`, `G = δβ(Q + δβB'PB)⁻¹B'PA` (eq. (2.4.28) at discount `δβ`). -/
theorem exercise_2_30_c {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {δ β : ℝ}
    (hP0 : Pᵀ = P) (hQ : Qᵀ = Q) (hM : (Q + (δ * β) • (Bᵀ * P * B)).PosDef) (x0 : n → ℝ)
    (v : m → ℝ) :
    (-(qs_howard_step A B Q (δ * β) P *ᵥ x0)) ⬝ᵥ (Q *ᵥ (-(qs_howard_step A B Q (δ * β) P *ᵥ x0))) +
        (δ * β) * ((A *ᵥ x0 + B *ᵥ (-(qs_howard_step A B Q (δ * β) P *ᵥ x0))) ⬝ᵥ
          (P *ᵥ (A *ᵥ x0 + B *ᵥ (-(qs_howard_step A B Q (δ * β) P *ᵥ x0))))) ≤
      v ⬝ᵥ (Q *ᵥ v) + (δ * β) * ((A *ᵥ x0 + B *ᵥ v) ⬝ᵥ (P *ᵥ (A *ᵥ x0 + B *ᵥ v))) :=
  eq_2_4_28 hP0 hQ hM x0 v

/-- LS, Exercise 2.30(d)–(e), p. 104: a (stationary linear) Markov perfect equilibrium is a rule
`F` with value matrix `P` such that `P` solves the Lyapunov equation (1) for `F` and each
decision maker's best response (2) to future `F` is `F` itself: `F = δβ(Q + δβB'PB)⁻¹B'PA`. It
is computed by iterating the two steps, as in Howard's algorithm but with `δβ` in the
improvement step. -/
def ex30_IsMPE (A R : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ) (δ β : ℝ)
    (F : Matrix m n ℝ) (P : Matrix n n ℝ) : Prop :=
  P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F)) ∧
    F = qs_howard_step A B Q (δ * β) P

omit [DecidableEq n] in
/-- LS, Exercise 2.30(e), p. 104: an instance: with `A = 0`, `F = 0`, `P = R` is a Markov perfect
equilibrium for every `δ`. -/
theorem exercise_2_30_mpe_instance (R : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (δ β : ℝ) : ex30_IsMPE 0 R B Q δ β 0 R := by
  refine ⟨by simp, ?_⟩
  simp [qs_howard_step]

omit [DecidableEq n] in
/-- LS, Exercise 2.30(g), p. 104: the MPE is stationary, so its continuation from any date is
the same pair `(F, P)`: a continuation of an MPE is an MPE (trivially, by time invariance). -/
theorem exercise_2_30_g {A R : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {δ β : ℝ}
    {F : Matrix m n ℝ} {P : Matrix n n ℝ} (h : ex30_IsMPE A R B Q δ β F P) :
    ∀ t : ℕ, ex30_IsMPE A R B Q δ β ((fun _ : ℕ => F) t) ((fun _ : ℕ => P) t) := fun _ => h

omit [DecidableEq n] in
/-- LS, Exercise 2.30(f), (j), p. 104: with `δ = 1` the MPE conditions are those of a fixed point
of Howard's algorithm, so `P` solves the algebraic Riccati equation of the time-0 dictator's
(optimal) problem: `δ = 1` makes the MPE outcome equal the dictator's plan. -/
theorem exercise_2_30_j {A R : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {β : ℝ}
    {F : Matrix m n ℝ} {P : Matrix n n ℝ} (hinv : IsUnit (Q + β • (Bᵀ * P * B)).det)
    (h : ex30_IsMPE A R B Q 1 β F P) :
    P = R + β • (Aᵀ * P * A) -
      β ^ 2 • (Aᵀ * P * B * (Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A) := by
  obtain ⟨hP, hF⟩ := h
  rw [one_mul] at hF
  exact qs_howard_fixed_riccati hinv hF hP

end LS.TimeSeries

set_option linter.style.longLine false
#print axioms LS.TimeSeries.chain_AssumptionM
#print axioms LS.TimeSeries.chain_isMarkov_iff_rowStochastic
#print axioms LS.TimeSeries.chain_two_step
#print axioms LS.TimeSeries.chain_pow_succ
#print axioms LS.TimeSeries.chain_dist
#print axioms LS.TimeSeries.eq_2_2_2
#print axioms LS.TimeSeries.chain_dist_isDistribution
#print axioms LS.TimeSeries.chain_IsStationary
#print axioms LS.TimeSeries.eq_2_2_4
#print axioms LS.TimeSeries.chain_isStationary_iff_mc
#print axioms LS.TimeSeries.chain_exists_stationary
#print axioms LS.TimeSeries.chain_unit_eigenvalue
#print axioms LS.TimeSeries.chain_P1
#print axioms LS.TimeSeries.chain_example1_stationary
#print axioms LS.TimeSeries.chain_example1_two
#print axioms LS.TimeSeries.chain_P2
#print axioms LS.TimeSeries.chain_example2_stationary
#print axioms LS.TimeSeries.chain_example2_printed
#print axioms LS.TimeSeries.chain_IsAsympStationary
#print axioms LS.TimeSeries.theorem_2_2_2
#print axioms LS.TimeSeries.theorem_2_2_1
#print axioms LS.TimeSeries.chain_no_distribution_of_isEmpty
#print axioms LS.TimeSeries.eq_2_2_5
#print axioms LS.TimeSeries.eq_2_2_6
#print axioms LS.TimeSeries.eq_2_2_7
#print axioms LS.TimeSeries.eq_2_2_8
#print axioms LS.TimeSeries.eq_2_2_9
#print axioms LS.TimeSeries.chain_iterated_expectations
#print axioms LS.TimeSeries.chain_uncond_mean
#print axioms LS.TimeSeries.eq_2_2_10
#print axioms LS.TimeSeries.chain_resolvent
#print axioms LS.TimeSeries.chain_P_of_forecasts
#print axioms LS.TimeSeries.chain_forecasts_determine
#print axioms LS.TimeSeries.chain_lik
#print axioms LS.TimeSeries.eq_2_2_15
#print axioms LS.TimeSeries.chain_count
#print axioms LS.TimeSeries.chain_lik_multinomial
#print axioms LS.TimeSeries.chain_lik_marginal
#print axioms LS.TimeSeries.chain_lik_sum
#print axioms LS.TimeSeries.erg_IsInvariantFn
#print axioms LS.TimeSeries.erg_invariantFn_pow
#print axioms LS.TimeSeries.erg_invariantFn_of_pow
#print axioms LS.TimeSeries.eq_2_2_13
#print axioms LS.TimeSeries.erg_sq_dev_eq
#print axioms LS.TimeSeries.erg_sq_dev_zero
#print axioms LS.TimeSeries.theorem_2_2_4_support
#print axioms LS.TimeSeries.theorem_2_2_4
#print axioms LS.TimeSeries.erg_invariantFn_iff
#print axioms LS.TimeSeries.erg_IsErgodic
#print axioms LS.TimeSeries.erg_closed_mass
#print axioms LS.TimeSeries.erg_support_closed
#print axioms LS.TimeSeries.erg_indicator_invariant
#print axioms LS.TimeSeries.erg_eq_of_le
#print axioms LS.TimeSeries.erg_restrict_invariant
#print axioms LS.TimeSeries.erg_ergodic_iff_extreme
#print axioms LS.TimeSeries.erg_stationary_convex
#print axioms LS.TimeSeries.erg_stationary_decomposition
#print axioms LS.TimeSeries.erg_swap
#print axioms LS.TimeSeries.erg_swap_isMarkov
#print axioms LS.TimeSeries.erg_swap_stationary
#print axioms LS.TimeSeries.erg_swap_invariant
#print axioms LS.TimeSeries.erg_swap_ergodic
#print axioms LS.TimeSeries.erg_identity_stationary
#print axioms LS.TimeSeries.erg_identity_all_invariant
#print axioms LS.TimeSeries.erg_identity_ergodic_iff
#print axioms LS.TimeSeries.erg_P3
#print axioms LS.TimeSeries.erg_ex3_stationary
#print axioms LS.TimeSeries.erg_ex3_invariant
#print axioms LS.TimeSeries.erg_ex3_ergodic_iff
#print axioms LS.TimeSeries.lln_measure
#print axioms LS.TimeSeries.lln_kernel
#print axioms LS.TimeSeries.lln_measure_singleton
#print axioms LS.TimeSeries.lln_kernel_apply
#print axioms LS.TimeSeries.lln_isProbabilityMeasure
#print axioms LS.TimeSeries.lln_isMarkovKernel
#print axioms LS.TimeSeries.lln_integral
#print axioms LS.TimeSeries.lln_ae_pos
#print axioms LS.TimeSeries.lln_isInvariant
#print axioms LS.TimeSeries.lln_isErgodicMeasure
#print axioms LS.TimeSeries.lln_extreme
#print axioms LS.TimeSeries.theorem_2_2_3
#print axioms LS.TimeSeries.theorem_2_2_5
#print axioms LS.TimeSeries.lln_identity_paths
#print axioms LS.TimeSeries.lln_swap_not_tendsto
#print axioms LS.TimeSeries.theorem_2_3_1
#print axioms LS.TimeSeries.lss_example1
#print axioms LS.TimeSeries.lss_example2
#print axioms LS.TimeSeries.lss_companion
#print axioms LS.TimeSeries.lss_example3
#print axioms LS.TimeSeries.lss_A1_implies_A2
#print axioms LS.TimeSeries.lss_A2_implies_A3
#print axioms LS.TimeSeries.lss_IsStable
#print axioms LS.TimeSeries.lss_blockA
#print axioms LS.TimeSeries.lss_block_pow
#print axioms LS.TimeSeries.lss_block_unit_eigvec
#print axioms LS.TimeSeries.lss_block_first_const
#print axioms LS.TimeSeries.lss_block_mean_tendsto
#print axioms LS.TimeSeries.eq_2_4_7
#print axioms LS.TimeSeries.eq_2_4_8
#print axioms LS.TimeSeries.lss_centred
#print axioms LS.TimeSeries.eq_2_4_9
#print axioms LS.TimeSeries.lss_cov
#print axioms LS.TimeSeries.lss_cov_rec
#print axioms LS.TimeSeries.eq_2_4_10
#print axioms LS.TimeSeries.eq_2_4_11
#print axioms LS.TimeSeries.eq_2_4_12
#print axioms LS.TimeSeries.lss_table_cond_cov
#print axioms LS.TimeSeries.eq_2_4_14
#print axioms LS.TimeSeries.eq_2_4_15
#print axioms LS.TimeSeries.eq_2_4_16
#print axioms LS.TimeSeries.lss_impulse_response
#print axioms LS.TimeSeries.eq_2_4_17
#print axioms LS.TimeSeries.lss_neumann
#print axioms LS.TimeSeries.eq_2_4_18
#print axioms LS.TimeSeries.qs_dot_transpose
#print axioms LS.TimeSeries.qs_mom_affine
#print axioms LS.TimeSeries.qs_quad_expect
#print axioms LS.TimeSeries.qs_fn8
#print axioms LS.TimeSeries.eq_2_4_19_20
#print axioms LS.TimeSeries.qs_sigma
#print axioms LS.TimeSeries.qs_nu_unique
#print axioms LS.TimeSeries.qs_asset_pricing
#print axioms LS.TimeSeries.qs_risk_premium_zero
#print axioms LS.TimeSeries.eq_2_4_23
#print axioms LS.TimeSeries.eq_2_4_25
#print axioms LS.TimeSeries.qs_complete_square
#print axioms LS.TimeSeries.eq_2_4_28
#print axioms LS.TimeSeries.qs_howard_step
#print axioms LS.TimeSeries.qs_riccati_step
#print axioms LS.TimeSeries.qs_howard_no_deviation
#print axioms LS.TimeSeries.qs_lyap_at_gain
#print axioms LS.TimeSeries.qs_howard_fixed_riccati
#print axioms LS.TimeSeries.reg_mse
#print axioms LS.TimeSeries.reg_complete_square
#print axioms LS.TimeSeries.reg_fn12
#print axioms LS.TimeSeries.eq_2_5_2
#print axioms LS.TimeSeries.eq_2_5_4
#print axioms LS.TimeSeries.eq_2_5_3
#print axioms LS.TimeSeries.reg_unique
#print axioms LS.TimeSeries.lik_gaussDensity
#print axioms LS.TimeSeries.lik_gaussDensity_pos
#print axioms LS.TimeSeries.lik_log_gaussDensity
#print axioms LS.TimeSeries.eq_2_6_3
#print axioms LS.TimeSeries.eq_2_8_3
#print axioms LS.TimeSeries.lik_joint
#print axioms LS.TimeSeries.eq_2_6_2
#print axioms LS.TimeSeries.lik_log_joint
#print axioms LS.TimeSeries.lik_posterior_integral
#print axioms LS.TimeSeries.lik_posterior_nonneg
#print axioms LS.TimeSeries.lik_posterior_discrete
#print axioms LS.TimeSeries.kal_gain
#print axioms LS.TimeSeries.kal_joseph
#print axioms LS.TimeSeries.kal_Sigma
#print axioms LS.TimeSeries.eq_2_7_7
#print axioms LS.TimeSeries.eq_2_7_10
#print axioms LS.TimeSeries.eq_2_7_11
#print axioms LS.TimeSeries.kal_innov_moments
#print axioms LS.TimeSeries.kal_regression
#print axioms LS.TimeSeries.eq_2_7_12
#print axioms LS.TimeSeries.kal_joseph_complete
#print axioms LS.TimeSeries.eq_2_7_15
#print axioms LS.TimeSeries.kal_gain_optimal
#print axioms LS.TimeSeries.kal_joseph_posSemidef
#print axioms LS.TimeSeries.kal_Sigma_posSemidef
#print axioms LS.TimeSeries.kal_Om_posDef
#print axioms LS.TimeSeries.kal_sys
#print axioms LS.TimeSeries.kal_cross_zero
#print axioms LS.TimeSeries.kal_Sigma_eq_Spred
#print axioms LS.TimeSeries.kal_gain_eq
#print axioms LS.TimeSeries.eq_2_8_1
#print axioms LS.TimeSeries.kal_model
#print axioms LS.TimeSeries.kal_innov_orth
#print axioms LS.TimeSeries.eq_2_7_4
#print axioms LS.TimeSeries.ivar_closed_loop
#print axioms LS.TimeSeries.ivar_finite_lag
#print axioms LS.TimeSeries.ivar_lag_int
#print axioms LS.TimeSeries.eq_2_9_2
#print axioms LS.TimeSeries.eq_2_9_3
#print axioms LS.TimeSeries.ivar_innov_xpred
#print axioms LS.TimeSeries.eq_2_9_4
#print axioms LS.TimeSeries.muth_f
#print axioms LS.TimeSeries.eq_2_10_3
#print axioms LS.TimeSeries.eq_2_10_4
#print axioms LS.TimeSeries.muth_f_zero
#print axioms LS.TimeSeries.muth_f_sub
#print axioms LS.TimeSeries.muth_f_strictMonoOn
#print axioms LS.TimeSeries.muth_Sstar
#print axioms LS.TimeSeries.muth_Sstar_pos
#print axioms LS.TimeSeries.muth_Sstar_sq
#print axioms LS.TimeSeries.muth_fixed_iff
#print axioms LS.TimeSeries.muth_fixed_pos
#print axioms LS.TimeSeries.muth_hasDerivAt
#print axioms LS.TimeSeries.muth_slope_lt_one
#print axioms LS.TimeSeries.muth_contract
#print axioms LS.TimeSeries.muth_converge
#print axioms LS.TimeSeries.muth_fig_2_10_1
#print axioms LS.TimeSeries.muth_K
#print axioms LS.TimeSeries.muth_K_mem
#print axioms LS.TimeSeries.muth_kappa
#print axioms LS.TimeSeries.muth_K_eq
#print axioms LS.TimeSeries.muth_K_strictMono
#print axioms LS.TimeSeries.eq_2_10_5
#print axioms LS.TimeSeries.muth_distributed_lag
#print axioms LS.TimeSeries.eq_2_10_1
#print axioms LS.TimeSeries.eq_2_10_6
#print axioms LS.TimeSeries.eq_2_10_7
#print axioms LS.TimeSeries.eq_2_10_8
#print axioms LS.TimeSeries.eq_2_10_9
#print axioms LS.TimeSeries.jov_Sigma
#print axioms LS.TimeSeries.jov_closed
#print axioms LS.TimeSeries.jov_tendsto_zero
#print axioms LS.TimeSeries.jov_fixed_zero
#print axioms LS.TimeSeries.jov_fn24
#print axioms LS.TimeSeries.jov_sample_mean
#print axioms LS.TimeSeries.jov_increment_var
#print axioms LS.TimeSeries.jov_g
#print axioms LS.TimeSeries.spec_density
#print axioms LS.TimeSeries.spec_density_apply
#print axioms LS.TimeSeries.spec_inversion
#print axioms LS.TimeSeries.spec_variance
#print axioms LS.TimeSeries.spec_zero
#print axioms LS.TimeSeries.spec_entry_bound
#print axioms LS.TimeSeries.spec_neumann
#print axioms LS.TimeSeries.spec_cov
#print axioms LS.TimeSeries.spec_alg0
#print axioms LS.TimeSeries.spec_alg
#print axioms LS.TimeSeries.spec_pos_hasSum
#print axioms LS.TimeSeries.spec_neg_hasSum
#print axioms LS.TimeSeries.spec_match
#print axioms LS.TimeSeries.eq_2_11_2
#print axioms LS.TimeSeries.spec_h
#print axioms LS.TimeSeries.spec_fig_2_11_4
#print axioms LS.TimeSeries.spec_normSq_ar4
#print axioms LS.TimeSeries.spec_fig_2_11_3
#print axioms LS.TimeSeries.spec_normSq_one_add_exp
#print axioms LS.TimeSeries.spec_normSq_one_sub_exp
#print axioms LS.TimeSeries.pih_forward_finite
#print axioms LS.TimeSeries.eq_2_12_7
#print axioms LS.TimeSeries.eq_2_12_8_iff_9
#print axioms LS.TimeSeries.eq_2_12_10
#print axioms LS.TimeSeries.pih_unique_jump
#print axioms LS.TimeSeries.pih_pv
#print axioms LS.TimeSeries.pih_pv_dot
#print axioms LS.TimeSeries.pih_z
#print axioms LS.TimeSeries.pih_c
#print axioms LS.TimeSeries.pih_b
#print axioms LS.TimeSeries.eq_2_12_18a
#print axioms LS.TimeSeries.eq_2_12_9
#print axioms LS.TimeSeries.eq_2_12_19
#print axioms LS.TimeSeries.pih_budget
#print axioms LS.TimeSeries.eq_2_12_20
#print axioms LS.TimeSeries.eq_2_12_11
#print axioms LS.TimeSeries.eq_2_12_14
#print axioms LS.TimeSeries.eq_2_12_15
#print axioms LS.TimeSeries.pih_box
#print axioms LS.TimeSeries.eq_2_12_6
#print axioms LS.TimeSeries.pih_var_linear
#print axioms LS.TimeSeries.pih_var_tendsto
#print axioms LS.TimeSeries.pih_M1
#print axioms LS.TimeSeries.pih_M1_inv
#print axioms LS.TimeSeries.eq_2_12_21
#print axioms LS.TimeSeries.eq_2_12_22
#print axioms LS.TimeSeries.pih_M2
#print axioms LS.TimeSeries.pih_M2_inv
#print axioms LS.TimeSeries.eq_2_12_23
#print axioms LS.TimeSeries.eq_2_12_24
#print axioms LS.TimeSeries.eq_2_12_25
#print axioms LS.TimeSeries.pih_fn30
#print axioms LS.TimeSeries.pih_fn30_counterexample
#print axioms LS.TimeSeries.de_summable
#print axioms LS.TimeSeries.de_lag
#print axioms LS.TimeSeries.eq_2_A_2
#print axioms LS.TimeSeries.de_lag_bound
#print axioms LS.TimeSeries.de_lead
#print axioms LS.TimeSeries.eq_2_A_5
#print axioms LS.TimeSeries.de_homog
#print axioms LS.TimeSeries.de_bounded_unique
#print axioms LS.TimeSeries.de_lag_diverges
#print axioms LS.TimeSeries.de_lead_diverges
#print axioms LS.TimeSeries.de2_ff
#print axioms LS.TimeSeries.de2_ff_rec
#print axioms LS.TimeSeries.eq_2_A_7
#print axioms LS.TimeSeries.de2_y
#print axioms LS.TimeSeries.de2_solves
#print axioms LS.TimeSeries.de2_bounded
#print axioms LS.TimeSeries.ex1_P
#print axioms LS.TimeSeries.exercise_2_1_a
#print axioms LS.TimeSeries.exercise_2_1_b
#print axioms LS.TimeSeries.exercise_2_1_c
#print axioms LS.TimeSeries.exercise_2_2_exists
#print axioms LS.TimeSeries.exercise_2_2_unique
#print axioms LS.TimeSeries.exercise_2_3_a
#print axioms LS.TimeSeries.exercise_2_3_b
#print axioms LS.TimeSeries.ex3_P2
#print axioms LS.TimeSeries.exercise_2_3_b_indifferent
#print axioms LS.TimeSeries.exercise_2_3_c
#print axioms LS.TimeSeries.exercise_2_3_d
#print axioms LS.TimeSeries.exercise_2_3_e
#print axioms LS.TimeSeries.ex4_last_row_unit
#print axioms LS.TimeSeries.ex4_A
#print axioms LS.TimeSeries.exercise_2_4_a
#print axioms LS.TimeSeries.exercise_2_4_unit_root
#print axioms LS.TimeSeries.exercise_2_4_mean
#print axioms LS.TimeSeries.exercise_2_4_b_i
#print axioms LS.TimeSeries.exercise_2_4_b_iii
#print axioms LS.TimeSeries.exercise_2_4_b_v
#print axioms LS.TimeSeries.exercise_2_5_a
#print axioms LS.TimeSeries.ex5_A
#print axioms LS.TimeSeries.exercise_2_5_unit_root
#print axioms LS.TimeSeries.ex8_p
#print axioms LS.TimeSeries.exercise_2_8_a
#print axioms LS.TimeSeries.exercise_2_8_b
#print axioms LS.TimeSeries.exercise_2_8_b_continuum
#print axioms LS.TimeSeries.exercise_2_8_c
#print axioms LS.TimeSeries.exercise_2_8_d
#print axioms LS.TimeSeries.exercise_2_8_d_bubble
#print axioms LS.TimeSeries.exercise_2_8_e
#print axioms LS.TimeSeries.ex9_quad
#print axioms LS.TimeSeries.exercise_2_9_a
#print axioms LS.TimeSeries.exercise_2_10
#print axioms LS.TimeSeries.exercise_2_11
#print axioms LS.TimeSeries.exercise_2_12
#print axioms LS.TimeSeries.ex13_A
#print axioms LS.TimeSeries.exercise_2_13_a
#print axioms LS.TimeSeries.exercise_2_13_a_eig
#print axioms LS.TimeSeries.ex14_P
#print axioms LS.TimeSeries.ex14_ψ
#print axioms LS.TimeSeries.exercise_2_14_a
#print axioms LS.TimeSeries.exercise_2_14_b
#print axioms LS.TimeSeries.exercise_2_14_c
#print axioms LS.TimeSeries.exercise_2_15
#print axioms LS.TimeSeries.exercise_2_15_zeros
#print axioms LS.TimeSeries.ex_lag_unique
#print axioms LS.TimeSeries.ex_lead_unique
#print axioms LS.TimeSeries.exercise_2_16_a
#print axioms LS.TimeSeries.exercise_2_16_b
#print axioms LS.TimeSeries.ex17_P
#print axioms LS.TimeSeries.exercise_2_17_a
#print axioms LS.TimeSeries.exercise_2_17_a_ergodic
#print axioms LS.TimeSeries.exercise_2_17_b
#print axioms LS.TimeSeries.ex17_g
#print axioms LS.TimeSeries.exercise_2_17_c
#print axioms LS.TimeSeries.exercise_2_17_e
#print axioms LS.TimeSeries.exercise_2_17_f
#print axioms LS.TimeSeries.exercise_2_17_g
#print axioms LS.TimeSeries.ex18_P
#print axioms LS.TimeSeries.ex18_isMarkov
#print axioms LS.TimeSeries.ex18_step
#print axioms LS.TimeSeries.exercise_2_18_a
#print axioms LS.TimeSeries.exercise_2_18_b
#print axioms LS.TimeSeries.exercise_2_18_b_invariant
#print axioms LS.TimeSeries.exercise_2_18_c
#print axioms LS.TimeSeries.exercise_2_18_e
#print axioms LS.TimeSeries.exercise_2_19_a
#print axioms LS.TimeSeries.ex19_IQ
#print axioms LS.TimeSeries.exercise_2_19_a_IQ
#print axioms LS.TimeSeries.exercise_2_19_c
#print axioms LS.TimeSeries.exercise_2_20_a
#print axioms LS.TimeSeries.exercise_2_20_b
#print axioms LS.TimeSeries.exercise_2_20_c
#print axioms LS.TimeSeries.exercise_2_21
#print axioms LS.TimeSeries.exercise_2_22_a
#print axioms LS.TimeSeries.exercise_2_22_b_error
#print axioms LS.TimeSeries.ex22_joseph
#print axioms LS.TimeSeries.exercise_2_22_b
#print axioms LS.TimeSeries.exercise_2_22_b_riccati
#print axioms LS.TimeSeries.exercise_2_23_a
#print axioms LS.TimeSeries.exercise_2_23_d
#print axioms LS.TimeSeries.exercise_2_24_d
#print axioms LS.TimeSeries.exercise_2_24_f
#print axioms LS.TimeSeries.exercise_2_25_b
#print axioms LS.TimeSeries.exercise_2_25_c
#print axioms LS.TimeSeries.exercise_2_26_a
#print axioms LS.TimeSeries.ex26_Lam
#print axioms LS.TimeSeries.exercise_2_26_a_precision
#print axioms LS.TimeSeries.exercise_2_26_c
#print axioms LS.TimeSeries.ex27_c
#print axioms LS.TimeSeries.exercise_2_27_a
#print axioms LS.TimeSeries.exercise_2_27_b
#print axioms LS.TimeSeries.exercise_2_27_d
#print axioms LS.TimeSeries.exercise_2_27_e
#print axioms LS.TimeSeries.exercise_2_27_e_printed_false
#print axioms LS.TimeSeries.exercise_2_27_f
#print axioms LS.TimeSeries.exercise_2_28_b
#print axioms LS.TimeSeries.exercise_2_28_c
#print axioms LS.TimeSeries.exercise_2_28_d
#print axioms LS.TimeSeries.exercise_2_28_f
#print axioms LS.TimeSeries.exercise_2_29_a
#print axioms LS.TimeSeries.exercise_2_29_b
#print axioms LS.TimeSeries.exercise_2_29_forward
#print axioms LS.TimeSeries.exercise_2_29_printed_false
#print axioms LS.TimeSeries.exercise_2_29_d
#print axioms LS.TimeSeries.exercise_2_30_b
#print axioms LS.TimeSeries.exercise_2_30_c
#print axioms LS.TimeSeries.ex30_IsMPE
#print axioms LS.TimeSeries.exercise_2_30_mpe_instance
#print axioms LS.TimeSeries.exercise_2_30_g
#print axioms LS.TimeSeries.exercise_2_30_j
