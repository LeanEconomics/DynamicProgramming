/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.MarkovChains
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment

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
