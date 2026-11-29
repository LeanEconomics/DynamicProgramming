/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MarkovProcesses.ChainStationary
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Markov chains and their ergodic distribution

HM, §16.4.2, pp. 860–863, for a chain on a finite state space `S` with transition matrix `P`
(nonnegative, unit row sums: Mathlib's `rowStochastic`).

* Conditional moments (p. 861): `condMean`, `condVar`, and `condVar_eq`
  (`var = Σ pᵢⱼyⱼ² − (pᵢ′y)²`).
* **(16.14)**: `π′_t = π′₀Pᵗ` (`eq_16_14`), a distribution for every `t` (`eq_16_14_dist`).
* **(16.15)**: `π′ = π′P ⇔ (I − P′)π = 0` (`eq_16_15`), i.e. `π` is an eigenvector of `P′` for
  the eigenvalue one.
* **Existence, uniqueness, convergence** (p. 861): if `Pᵏ > 0` for some `k ≥ 1`, there is a
  unique stationary distribution, it is strictly positive, and `π′₀Pᵗ → π′` for every initial
  distribution (`markov_ergodic`, via Miao's Theorem 3.1.3); moreover every signed solution of
  `v′ = v′P` is a multiple of `π` (`stationary_signed_unique`).
* **The linear system** (p. 863): replace the column `l` of `P − I` by ones (`statSystem`);
  `π′M = e_l′` iff `π′ = π′P` and `Σπᵢ = 1` (`statSystem_iff`); under `Pᵏ > 0`, `M` is
  invertible (`statSystem_isUnit`) and `π′ = e_l′M⁻¹` (`statSystem_solution`); and
  `rank(I − P′) = n − 1` (`rank_one_sub_transpose`).
* **Corrections.** "`I − P′` has rank `n − 1` (given that `P′` has rank `n`)": the rank of `P` is
  irrelevant; `P = I` has rank `n`, yet `I − P′ = 0` and the system matrix is singular
  (`rank_printed_counterexample`). "`π` is an eigenvector to the eigenvalue one of `−P′`": it is
  an eigenvector of `P′` (for `−P′` the eigenvalue is `−1`, `eigvec_neg_transpose`). "Reach each
  state `j` in at least `k` steps" must be "in exactly `k` steps" (`Pᵏ > 0`): with a `k` that may
  depend on `(i, j)` the distribution need not converge (`reach_counterexample`).
* Examples: the matrix `[0 1; 0.9 0.1]` has `P² = [0.9 0.1; 0.09 0.91] > 0`
  (`example_P_sq`, `example_P_sq_pos`); the two-state chain `[1 − a, a; b, 1 − b]` has
  stationary distribution `(b, a)/(a + b)` (`twoState_stationary`) and the closed form
  `π_{t,1} = π₁ + (π_{0,1} − π₁)(1 − a − b)ᵗ` (`twoState_iterate`); for the employment chain
  `π_u = 0.0435/0.5435 ∈ (0.08003, 0.08004)` (`employment_stationary`) and every entry of
  Table 16.1 is the iterate rounded to six decimals (`table_16_1_u`, `table_16_1_e`).
-/

namespace HM.DifferenceEquations

open Filter Topology Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- HM, p. 861: the conditional expectation `E(Y_{t+1} | Y_t = yᵢ) = Σⱼ pᵢⱼyⱼ`. -/
def condMean (P : Matrix S S ℝ) (y : S → ℝ) (i : S) : ℝ := ∑ j, P i j * y j

/-- HM, p. 861: the conditional variance `var(Y_{t+1} | Y_t = yᵢ) = Σⱼ pᵢⱼ(yⱼ − pᵢ′y)²`. -/
def condVar (P : Matrix S S ℝ) (y : S → ℝ) (i : S) : ℝ :=
  ∑ j, P i j * (y j - condMean P y i) ^ 2

/-- The conditional variance is `Σⱼ pᵢⱼyⱼ² − (pᵢ′y)²` for a stochastic row. -/
theorem condVar_eq (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (y : S → ℝ) (i : S) :
    condVar P y i = ∑ j, P i j * y j ^ 2 - condMean P y i ^ 2 := by
  have h1 := sum_row_of_mem_rowStochastic hP i
  unfold condVar
  have : ∀ j, P i j * (y j - condMean P y i) ^ 2 =
      P i j * y j ^ 2 - 2 * condMean P y i * (P i j * y j) + condMean P y i ^ 2 * P i j :=
    fun j => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
  unfold condMean
  ring

/-- HM, (16.14), p. 861: `π′_{t+1} = π′_tP` gives `π′_t = π′₀Pᵗ`. -/
theorem eq_16_14 (P : Matrix S S ℝ) (π : ℕ → S → ℝ) (h : ∀ t, π (t + 1) = π t ᵥ* P) (t : ℕ) :
    π t = π 0 ᵥ* (P ^ t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [h t, ih, vecMul_vecMul, pow_succ]

/-- HM, (16.14): each `π′₀Pᵗ` is a probability distribution. -/
theorem eq_16_14_dist (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (π₀ : S → ℝ)
    (h0 : ∀ i, 0 ≤ π₀ i) (h1 : ∑ i, π₀ i = 1) (t : ℕ) :
    (∀ j, 0 ≤ (π₀ ᵥ* (P ^ t)) j) ∧ ∑ j, (π₀ ᵥ* (P ^ t)) j = 1 := by
  have hPt := Miao.MarkovProcesses.mc_pow_mem hP t
  refine ⟨fun j => sum_nonneg fun i _ => mul_nonneg (h0 i) (nonneg_of_mem_rowStochastic hPt),
    ?_⟩
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  simp only [← mul_sum, sum_row_of_mem_rowStochastic hPt, mul_one, h1]

/-- HM, (16.15), p. 861: `π′ = π′P ⇔ (I − P′)π = 0`. -/
theorem eq_16_15 (P : Matrix S S ℝ) (π : S → ℝ) : π ᵥ* P = π ↔ (1 - Pᵀ) *ᵥ π = 0 := by
  rw [sub_mulVec, one_mulVec, mulVec_transpose, sub_eq_zero, eq_comm]

omit [DecidableEq S] in
/-- HM, p. 863: `π` is an eigenvector of `P′` for the eigenvalue one. -/
theorem stationary_iff_eigvec (P : Matrix S S ℝ) (π : S → ℝ) : π ᵥ* P = π ↔ Pᵀ *ᵥ π = π := by
  rw [mulVec_transpose]

omit [DecidableEq S] in
/-- HM, p. 863, **correction**: for `−P′` (as printed) a stationary `π ≠ 0` is an eigenvector for
the eigenvalue `−1`, not one. -/
theorem eigvec_neg_transpose (P : Matrix S S ℝ) (π : S → ℝ) (hπ : π ᵥ* P = π) (h0 : π ≠ 0) :
    (-Pᵀ) *ᵥ π = (-1 : ℝ) • π ∧ (-Pᵀ) *ᵥ π ≠ π := by
  have h : (-Pᵀ) *ᵥ π = -π := by rw [neg_mulVec, mulVec_transpose, hπ]
  refine ⟨by rw [h, neg_one_smul], fun h' => h0 ?_⟩
  rw [h] at h'
  have : (2 : ℝ) • π = 0 := by rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel π
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- A signed vector with `v′ = v′P` satisfies `v′ = v′Pᵗ`. -/
theorem vecMul_pow_of_stationary (P : Matrix S S ℝ) (v : S → ℝ) (hv : v ᵥ* P = v) (t : ℕ) :
    v ᵥ* (P ^ t) = v := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, hv]

/-- HM, p. 861 (Ljungqvist–Sargent, Theorems 2.2.1–2.2.2): **if `Pᵏ > 0` for some `k ≥ 1`, the
chain has a unique stationary distribution `π`, every `πⱼ > 0`, and `π′₀Pᵗ → π′` for every
initial distribution `π₀`.** -/
theorem markov_ergodic [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) :
    ∃ π : S → ℝ, Miao.MarkovProcesses.mc_IsStationary P π ∧ (∀ j, 0 < π j) ∧
      (∀ ν, Miao.MarkovProcesses.mc_IsStationary P ν → ν = π) ∧
      ∀ π₀ : S → ℝ, ∑ i, π₀ i = 1 → Tendsto (fun t : ℕ => π₀ ᵥ* (P ^ t)) atTop (𝓝 π) := by
  obtain ⟨π, hst, hpos, hlim, huniq⟩ := Miao.MarkovProcesses.theorem_3_1_3 hP hk
  refine ⟨π, hst, hpos, huniq, fun π₀ h1 => ?_⟩
  rw [tendsto_pi_nhds]
  intro j
  have := tendsto_finsetSum univ fun i _ => (hlim i j).const_mul (π₀ i)
  rw [← sum_mul, h1, one_mul] at this
  exact this

/-- HM, p. 863: under `Pᵏ > 0`, every signed solution of `v′ = v′P` is `(Σvᵢ)π`. -/
theorem stationary_signed_unique [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) (π : S → ℝ)
    (hπ : Miao.MarkovProcesses.mc_IsStationary P π) (v : S → ℝ) (hv : v ᵥ* P = v) :
    v = (∑ i, v i) • π := by
  obtain ⟨π', hst, -, hlim, huniq⟩ := Miao.MarkovProcesses.theorem_3_1_3 hP hk
  have hππ : π = π' := huniq π hπ
  subst hππ
  funext j
  have hconst : ∀ t : ℕ, (v ᵥ* (P ^ t)) j = v j := fun t => by
    rw [vecMul_pow_of_stationary P v hv t]
  have := tendsto_finsetSum univ fun i _ => (hlim i j).const_mul (v i)
  have h2 : Tendsto (fun t : ℕ => (v ᵥ* (P ^ t)) j) atTop (𝓝 ((∑ i, v i) * π j)) := by
    rw [sum_mul]; exact this
  simp only [hconst] at h2
  rw [Pi.smul_apply, smul_eq_mul]
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-! ### The linear system for `π` -/

/-- HM, p. 863: the matrix of the linear system for `π`: `P − I` with its column `l` replaced by
ones (the book takes `l = n`). -/
def statSystem (P : Matrix S S ℝ) (l : S) : Matrix S S ℝ :=
  fun i j => if j = l then 1 else P i j - (1 : Matrix S S ℝ) i j

/-- The entries of `v′M`. -/
theorem vecMul_statSystem (P : Matrix S S ℝ) (l : S) (v : S → ℝ) (j : S) :
    (v ᵥ* statSystem P l) j = if j = l then ∑ i, v i else (v ᵥ* P) j - v j := by
  simp only [vecMul, dotProduct, statSystem]
  split_ifs with hj
  · simp
  · simp only [mul_sub, sum_sub_distrib, one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq']
    simp

/-- The entries of `v′P` sum to `Σvᵢ` for a stochastic `P`. -/
theorem sum_vecMul_stoch (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (v : S → ℝ) :
    ∑ j, (v ᵥ* P) j = ∑ i, v i := by
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  simp only [← mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]

/-- `v′M = 0` (or `e_l′`) forces `v′ = v′P`: the column `l` of `v′(P − I)` is recovered from
the other columns and the row sums. -/
theorem stationary_of_statSystem (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (l : S)
    (v : S → ℝ) (c : ℝ) (h : v ᵥ* statSystem P l = Pi.single l c) :
    v ᵥ* P = v ∧ ∑ i, v i = c := by
  have hj : ∀ j, j ≠ l → (v ᵥ* P) j = v j := fun j hjl => by
    have := congrFun h j
    simp only [vecMul_statSystem, hjl, Pi.single_apply, ↓reduceIte] at this
    linarith
  have hl : ∑ i, v i = c := by
    have := congrFun h l
    simpa only [vecMul_statSystem, ↓reduceIte, Pi.single_eq_same] using this
  refine ⟨funext fun j => ?_, hl⟩
  by_cases hjl : j = l
  · rw [hjl]
    have hs := sum_vecMul_stoch P hP v
    rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ _ (mem_univ l)] at hs
    have hrest : ∑ x ∈ univ.erase l, (v ᵥ* P) x = ∑ x ∈ univ.erase l, v x :=
      sum_congr rfl fun x hx => hj x (ne_of_mem_erase hx)
    linarith
  · exact hj j hjl

/-- HM, p. 863: **`π′M = (0, …, 0, 1)` iff `π′ = π′P` and `Σπᵢ = 1`.** -/
theorem statSystem_iff (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (l : S) (π : S → ℝ) :
    π ᵥ* statSystem P l = Pi.single l 1 ↔ π ᵥ* P = π ∧ ∑ i, π i = 1 := by
  refine ⟨stationary_of_statSystem P hP l π 1, fun ⟨hst, h1⟩ => funext fun j => ?_⟩
  rw [vecMul_statSystem, Pi.single_apply]
  split_ifs with hj
  · exact h1
  · rw [hst, sub_self]

/-- HM, p. 863: under `Pᵏ > 0` the system matrix is invertible. -/
theorem statSystem_isUnit [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) (l : S) : IsUnit (statSystem P l) := by
  obtain ⟨π, hst, -, -, -⟩ := Miao.MarkovProcesses.theorem_3_1_3 hP hk
  refine vecMul_injective_iff_isUnit.1 fun v w hvw => ?_
  have hvw' : v ᵥ* statSystem P l = w ᵥ* statSystem P l := hvw
  have h0 : (v - w) ᵥ* statSystem P l = Pi.single l 0 := by
    rw [sub_vecMul, hvw', sub_self, Pi.single_zero]
  obtain ⟨hs, hsum⟩ := stationary_of_statSystem P hP l (v - w) 0 h0
  have := stationary_signed_unique P hP hk π hst (v - w) hs
  rw [hsum, zero_smul] at this
  exact sub_eq_zero.1 this

/-- HM, p. 863: under `Pᵏ > 0` the stationary distribution is `π′ = e_l′M⁻¹`. -/
theorem statSystem_solution [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) (l : S) (π : S → ℝ)
    (hπ : Miao.MarkovProcesses.mc_IsStationary P π) :
    π = Pi.single l 1 ᵥ* (statSystem P l)⁻¹ := by
  have hu := statSystem_isUnit P hP hk l
  have h := (statSystem_iff P hP l π).2 ⟨hπ.2.2, hπ.2.1⟩
  rw [← h, vecMul_vecMul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), vecMul_one]

/-- HM, p. 863 (corrected): under `Pᵏ > 0`, `rank(I − P′) = n − 1`, because the solutions of
`(I − P′)π = 0` form the line spanned by the stationary distribution. -/
theorem rank_one_sub_transpose [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) :
    (1 - Pᵀ).rank = Fintype.card S - 1 := by
  obtain ⟨π, hst, -, -, -⟩ := Miao.MarkovProcesses.theorem_3_1_3 hP hk
  have hπ0 : π ≠ 0 := fun h => by
    have := hst.2.1
    simp [h] at this
  have hker : LinearMap.ker (1 - Pᵀ).mulVecLin = Submodule.span ℝ {π} := by
    refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · rw [LinearMap.mem_ker, mulVecLin_apply, ← eq_16_15] at hv
      rw [stationary_signed_unique P hP hk π hst v hv]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self π)
    · rw [LinearMap.mem_ker, mulVecLin_apply, ← eq_16_15]
      exact hst.2.2
  have hrn := LinearMap.finrank_range_add_finrank_ker (1 - Pᵀ).mulVecLin
  rw [hker, finrank_span_singleton hπ0, Module.finrank_fintype_fun_eq_card] at hrn
  unfold Matrix.rank
  omega

/-- HM, p. 863, **counterexample**: "`I − P′` has rank `n − 1` (given that `P′` has rank `n`)".
For `P = I` (`n = 2`), `P` has rank `2`, but `I − P′ = 0` has rank `0`, the system matrix is
singular, and both unit vectors are stationary distributions. -/
theorem rank_printed_counterexample :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 ∧
      (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).rank = 0 ∧
      (statSystem (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).det = 0 ∧
      Pi.single 0 1 ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) = Pi.single 0 1 ∧
      Pi.single 1 1 ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) = Pi.single 1 1 := by
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  rw [det_fin_two]
  simp [statSystem]

/-- HM, p. 861, **counterexample** to "reach each state `j` in at least `k` steps": for the swap
`[0 1; 1 0]` every state is reached from every state in some number of steps, but `p⁽ᵗ⁾₀₀`
alternates and does not converge (Miao's Theorem 3.1.3 counterexample). -/
theorem reach_counterexample :
    (∀ i j, ∃ k, 0 < k ∧ 0 < (Miao.MarkovProcesses.mc_swap ^ k) i j) ∧
      ¬ (∃ L, Tendsto (fun t => (Miao.MarkovProcesses.mc_swap ^ t) 0 0) atTop (𝓝 L)) :=
  ⟨Miao.MarkovProcesses.theorem_3_1_3_counterexample.1,
    Miao.MarkovProcesses.theorem_3_1_3_counterexample.2.1⟩

/-! ### Examples -/

/-- HM, p. 861: the example `P = [0 1; 0.9 0.1]`. -/
noncomputable def exampleP : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 9 / 10, 1 / 10]

/-- HM, p. 861: `P² = [0.90 0.10; 0.09 0.91]`. -/
theorem example_P_sq : exampleP ^ 2 = !![9 / 10, 1 / 10; 9 / 100, 91 / 100] := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [exampleP, mul_apply, Fin.sum_univ_two]

/-- HM, p. 861: `P` has a zero entry but `P² > 0`, so the theorem applies with `k = 2`. -/
theorem example_P_sq_pos : exampleP 0 0 = 0 ∧ ∀ i j, 0 < (exampleP ^ 2) i j := by
  refine ⟨by simp [exampleP], fun i j => ?_⟩
  rw [example_P_sq]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The two-state chain `[1 − a, a; b, 1 − b]`. -/
noncomputable def twoState (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - a, a; b, 1 - b]

/-- The two-state chain is stationary at `(b, a)/(a + b)`. -/
theorem twoState_stationary {a b : ℝ} (hab : a + b ≠ 0) :
    ![b / (a + b), a / (a + b)] ᵥ* twoState a b = ![b / (a + b), a / (a + b)] := by
  ext j
  fin_cases j <;> simp [twoState, vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- HM, Table 16.1, p. 862: iterating (16.14) for the two-state chain,
`π_{t,1} = π₁ + (π_{0,1} − π₁)(1 − a − b)ᵗ` with `π₁ = b/(a + b)`, for any initial distribution
`(p, 1 − p)`. -/
theorem twoState_iterate {a b : ℝ} (hab : a + b ≠ 0) (p : ℝ) (t : ℕ) :
    ![p, 1 - p] ᵥ* (twoState a b ^ t) =
      ![b / (a + b) + (p - b / (a + b)) * (1 - a - b) ^ t,
        a / (a + b) - (p - b / (a + b)) * (1 - a - b) ^ t] := by
  induction t with
  | zero =>
    ext j
    fin_cases j
    · simp
    · simp
      field_simp
      ring
  | succ t ih =>
    rw [pow_succ, ← vecMul_vecMul, ih]
    ext j
    fin_cases j <;> simp [twoState, vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- HM, p. 862: the employment chain `P = [0.5 0.5; 0.0435 0.9565]` (states `u`, `e`) has the
stationary distribution `π_u = 0.0435/0.5435 ∈ (0.08003, 0.08004)`, `π_e = 1 − π_u`. -/
theorem employment_stationary :
    ![87 / 1087, 1000 / 1087] ᵥ* twoState (1 / 2) (435 / 10000) = ![87 / 1087, 1000 / 1087] ∧
      twoState (1 / 2) (435 / 10000) = !![5000 / 10000, 5000 / 10000; 435 / 10000, 9565 / 10000]
      ∧ (0.08003 : ℝ) < 87 / 1087 ∧ (87 / 1087 : ℝ) < 0.08004 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have := twoState_stationary (a := 1 / 2) (b := 435 / 10000) (by norm_num)
    norm_num at this ⊢
    exact this
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoState]

/-- The `u`-probability after `t` iterations from `(0.5, 0.5)` for the employment chain. -/
noncomputable def employmentU (t : ℕ) : ℝ :=
  (![1 / 2, 1 - 1 / 2] ᵥ* (twoState (1 / 2) (435 / 10000) ^ t)) 0

/-- The closed form of `employmentU`. -/
theorem employmentU_eq (t : ℕ) :
    employmentU t = 87 / 1087 + (1 / 2 - 87 / 1087) * (9130 / 20000) ^ t := by
  unfold employmentU
  rw [twoState_iterate (by norm_num)]
  norm_num

/-- HM, Table 16.1, p. 862, column `π_u`: the printed values are the iterates rounded to six
decimals (iterations 1–5, 10, 20). -/
theorem table_16_1_u :
    |employmentU 1 - 0.271750| ≤ 5e-7 ∧ |employmentU 2 - 0.167554| ≤ 5e-7 ∧
      |employmentU 3 - 0.119988| ≤ 5e-7 ∧ |employmentU 4 - 0.098275| ≤ 5e-7 ∧
      |employmentU 5 - 0.088362| ≤ 5e-7 ∧ |employmentU 10 - 0.080202| ≤ 5e-7 ∧
      |employmentU 20 - 0.080037| ≤ 5e-7 := by
  simp only [employmentU_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- HM, Table 16.1, column `π_e = 1 − π_u` (the iterates are distributions). -/
theorem table_16_1_e :
    |(1 - employmentU 1) - 0.728250| ≤ 5e-7 ∧ |(1 - employmentU 2) - 0.832446| ≤ 5e-7 ∧
      |(1 - employmentU 3) - 0.880012| ≤ 5e-7 ∧ |(1 - employmentU 4) - 0.901725| ≤ 5e-7 ∧
      |(1 - employmentU 5) - 0.911638| ≤ 5e-7 ∧ |(1 - employmentU 10) - 0.919798| ≤ 5e-7 ∧
      |(1 - employmentU 20) - 0.919963| ≤ 5e-7 := by
  simp only [employmentU_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

end HM.DifferenceEquations
