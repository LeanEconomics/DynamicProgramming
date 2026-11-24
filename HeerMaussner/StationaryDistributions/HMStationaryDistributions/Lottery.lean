/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferenceEquations.MarkovChains

/-!
# Discretisation of the density function (Algorithm 8.4.3)

Heer and Maußner (HM), §8.4.2, pp. 449–451. Next-period assets `a′(ε, aᵢ)` between the grid
points `a_j ≤ a′ ≤ a_{j+1}` are replaced by the two-point lottery that puts probability
`(a_{j+1} − a′)/(a_{j+1} − a_j)` on `a_j` and `(a′ − a_j)/(a_{j+1} − a_j)` on `a_{j+1}`
(indices from `0`, grid `a₀ < ⋯ < a_{n+1}`, cells `j ≤ n`). Proved here:

* every `a′ ∈ [a₀, a_{n+1}]` lies in a cell (`exists_cell`); the lottery weights are
  nonnegative, sum to one and preserve the mean, `Σ_k a_k w_k = a′` (`lottery_nonneg`,
  `lottery_sum_one`, `lottery_mean`); at a grid point the two adjacent cells give the same
  lottery (`lottery_cell_indep`);
* the Step 3 update is `f_{i+1} = f_i Q` for the transition matrix
  `Q((ε, i), (ε′, k)) = π(ε′|ε) w_k(a′(ε, aᵢ))` on the `2(n + 2)` states (`alg_8_4_3_step3`);
  `Q` is row-stochastic (`lotteryKernel_stochastic`), the update preserves mass
  (`alg_8_4_3_mass`) and aggregate capital: the mean of `f_{i+1}` is `Σf_i a′`, the mean of the
  next-period assets chosen (`alg_8_4_3_mean`);
* a stationary discrete density exists (`alg_8_4_3_exists_stationary`, from Miao's
  `mc_exists_stationary`), and if some power of `Q` is positive the iteration converges to the
  unique one from every initial density (`alg_8_4_3_converges`, from
  `HM.DifferenceEquations.markov_ergodic`). The book states no convergence claim.
-/

namespace HM.StationaryDistributions

open Finset Matrix

/-! ### The two-point lottery -/

/-- HM, p. 449: the lottery weight on grid index `k` for next-period assets `x` in the cell
`[a_j, a_{j+1}]`. -/
noncomputable def lotteryWeight (a : ℕ → ℝ) (j : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (if k = j then (a (j + 1) - x) / (a (j + 1) - a j) else 0) +
    (if k = j + 1 then (x - a j) / (a (j + 1) - a j) else 0)

/-- Every `x ∈ [a₀, a_{n+1}]` lies in some cell `[a_j, a_{j+1}]` with `j ≤ n`. -/
theorem exists_cell (a : ℕ → ℝ) (n : ℕ) {x : ℝ} (h0 : a 0 ≤ x) (h1 : x ≤ a (n + 1)) :
    ∃ j ≤ n, a j ≤ x ∧ x ≤ a (j + 1) := by
  classical
  have hex : ∃ j, x ≤ a (j + 1) := ⟨n, h1⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h1, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
  · rw [hz]; exact h0
  · have := Nat.find_min hex (Nat.sub_lt hz one_pos)
    rw [not_le, show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact this.le

/-- The lottery weights are nonnegative for `x` in the cell. -/
theorem lottery_nonneg {a : ℕ → ℝ} {j : ℕ} {x : ℝ} (ha : a j < a (j + 1)) (h0 : a j ≤ x)
    (h1 : x ≤ a (j + 1)) (k : ℕ) : 0 ≤ lotteryWeight a j x k := by
  have hd : 0 < a (j + 1) - a j := by linarith
  unfold lotteryWeight
  apply add_nonneg <;> split_ifs <;>
    first | exact le_rfl | exact div_nonneg (by linarith) hd.le

/-- HM, p. 449: the two probabilities sum to one: `Σ_{k ≤ m} w_k = 1` for `j + 1 ≤ m`. -/
theorem lottery_sum_one {a : ℕ → ℝ} {j : ℕ} {x : ℝ} (ha : a j ≠ a (j + 1)) {m : ℕ}
    (hm : j + 1 < m) : ∑ k ∈ range m, lotteryWeight a j x k = 1 := by
  have hd : a (j + 1) - a j ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  simp only [lotteryWeight, sum_add_distrib, sum_ite_eq', mem_range,
    show j < m by omega, hm, ↓reduceIte]
  field_simp
  ring

/-- HM, p. 449: the lottery preserves the mean: `Σ_k a_k w_k = x`. -/
theorem lottery_mean {a : ℕ → ℝ} {j : ℕ} {x : ℝ} (ha : a j ≠ a (j + 1)) {m : ℕ}
    (hm : j + 1 < m) : ∑ k ∈ range m, a k * lotteryWeight a j x k = x := by
  have hd : a (j + 1) - a j ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  simp only [lotteryWeight, mul_add, mul_ite, mul_zero, sum_add_distrib]
  rw [sum_ite_eq' (range m) j, sum_ite_eq' (range m) (j + 1)]
  simp only [mem_range, show j < m by omega, hm, ↓reduceIte]
  field_simp
  ring

/-- At a grid point `x = a_{j+1}` the cells `j` and `j + 1` give the same lottery (all mass on
`a_{j+1}`), so the algorithm does not depend on the choice of cell. -/
theorem lottery_cell_indep {a : ℕ → ℝ} (ha : StrictMono a) (j k : ℕ) :
    lotteryWeight a j (a (j + 1)) k = lotteryWeight a (j + 1) (a (j + 1)) k := by
  have h1 : a (j + 1) - a j ≠ 0 := sub_ne_zero.2 (ha (Nat.lt_add_one j)).ne'
  have h2 : a (j + 1 + 1) - a (j + 1) ≠ 0 := sub_ne_zero.2 (ha (Nat.lt_add_one (j + 1))).ne'
  unfold lotteryWeight
  by_cases hk : k = j
  · subst hk; simp
  · by_cases hk1 : k = j + 1
    · subst hk1; simp [h1, h2]
    · by_cases hk2 : k = j + 1 + 1
      · subst hk2; simp
      · simp [hk, hk1, hk2]

/-! ### The transition matrix of Algorithm 8.4.3 -/

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- HM, Algorithm 8.4.3, Step 3, p. 450: the transition matrix on states `(ε, i)`,
`Q((ε, i), (ε′, k)) = π(ε′|ε) w_k(a′(ε, aᵢ))`, with `J(ε, i)` the cell of `a′(ε, aᵢ)`. -/
noncomputable def lotteryKernel (π : E → E → ℝ) (a : ℕ → ℝ) (σ : E → ℕ → ℝ) (J : E → ℕ → ℕ) :
    Matrix (E × Fin (n + 2)) (E × Fin (n + 2)) ℝ :=
  fun x z => π x.1 z.1 * lotteryWeight a (J x.1 x.2) (σ x.1 x.2) z.2

omit [DecidableEq E] in
/-- Row sums of the lottery kernel: `Σ_{(ε′, k)} Q((ε, i), (ε′, k)) = Σ_{ε′} π(ε′|ε)`. -/
theorem lotteryKernel_row (π : E → E → ℝ) (a : ℕ → ℝ) (σ : E → ℕ → ℝ) (J : E → ℕ → ℕ)
    (x : E × Fin (n + 2)) (g : ℕ → ℝ) :
    ∑ z : E × Fin (n + 2), lotteryKernel π a σ J x z * g z.2 =
      ∑ e', π x.1 e' * ∑ k ∈ range (n + 2), lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k * g k := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e' _ => ?_
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun k => π x.1 e' * (lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k * g k))]
  refine sum_congr rfl fun k _ => ?_
  simp only [lotteryKernel]
  ring

omit [DecidableEq E] in
/-- Row sums of the lottery kernel: `Σ_{(ε′, k)} Q((ε, i), (ε′, k)) = Σ_{ε′} π(ε′|ε)` when
`a′(ε, aᵢ)` lies in a cell `j ≤ n`. -/
theorem lotteryKernel_rowsum {π : E → E → ℝ} (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ}
    (ha : StrictMono a) {σ : E → ℕ → ℝ} {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (x : E × Fin (n + 2)) : ∑ z : E × Fin (n + 2), lotteryKernel π a σ J x z = 1 := by
  have hs : ∑ k ∈ range (n + 2), lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k = 1 :=
    lottery_sum_one (ha (Nat.lt_add_one _)).ne (by have := hJ x.1 x.2; omega)
  rw [Fintype.sum_prod_type]
  have e : ∀ e', ∑ k : Fin (n + 2), lotteryKernel π a σ J x (e', k) = π x.1 e' := fun e' => by
    rw [← mul_one (π x.1 e'), ← hs, mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun k => π x.1 e' * lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k)]
    rfl
  simp only [e, hπ1]

/-- HM, Algorithm 8.4.3: the lottery kernel is row-stochastic when `π` is and every
`a′(ε, aᵢ)` lies in its cell. -/
theorem lotteryKernel_stochastic {π : E → E → ℝ} (hπ0 : ∀ e e', 0 ≤ π e e')
    (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ} (ha : StrictMono a) {σ : E → ℕ → ℝ}
    {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (hcell : ∀ e (i : Fin (n + 2)), a (J e i) ≤ σ e i ∧ σ e i ≤ a (J e i + 1)) :
    lotteryKernel π a σ J ∈ rowStochastic ℝ (E × Fin (n + 2)) := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun x z => mul_nonneg (hπ0 _ _) (lottery_nonneg (ha (Nat.lt_add_one _))
    (hcell x.1 x.2).1 (hcell x.1 x.2).2 _), lotteryKernel_rowsum hπ1 ha hJ⟩

omit [DecidableEq E] in
/-- HM, Algorithm 8.4.3, Step 3, p. 450: the two sums of Step 3 are the entries of `f_iQ`:
`f_{i+1}(ε′, a_k) = Σ_{(ε, a)} π(ε′|ε) w_k(a′(ε, a)) f_i(ε, a)`. -/
theorem alg_8_4_3_step3 (π : E → E → ℝ) (a : ℕ → ℝ) (σ : E → ℕ → ℝ) (J : E → ℕ → ℕ)
    (f : E × Fin (n + 2) → ℝ) (z : E × Fin (n + 2)) :
    (f ᵥ* lotteryKernel π a σ J) z =
      ∑ x, π x.1 z.1 * lotteryWeight a (J x.1 x.2) (σ x.1 x.2) z.2 * f x := by
  simp only [vecMul, dotProduct, lotteryKernel]
  exact sum_congr rfl fun x _ => by ring

omit [DecidableEq E] in
/-- HM, Algorithm 8.4.3: the update preserves total mass. -/
theorem alg_8_4_3_mass {π : E → E → ℝ} (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ}
    (ha : StrictMono a) {σ : E → ℕ → ℝ} {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (f : E × Fin (n + 2) → ℝ) :
    ∑ z, (f ᵥ* lotteryKernel π a σ J) z = ∑ x, f x := by
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, lotteryKernel_rowsum hπ1 ha hJ, mul_one]

omit [DecidableEq E] in
/-- HM, §8.4.2, p. 450: the lottery update preserves aggregate capital: the mean of `f_{i+1}`
is `Σ f_i(ε, aᵢ) a′(ε, aᵢ)` (so both discretisation methods target `∫a′ dF`). -/
theorem alg_8_4_3_mean {π : E → E → ℝ} (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ}
    (ha : StrictMono a) {σ : E → ℕ → ℝ} {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (f : E × Fin (n + 2) → ℝ) :
    ∑ z, (f ᵥ* lotteryKernel π a σ J) z * a z.2 = ∑ x, f x * σ x.1 x.2 := by
  simp only [vecMul, dotProduct, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e : ∑ z : E × Fin (n + 2), f x * lotteryKernel π a σ J x z * a z.2 =
      f x * ∑ z : E × Fin (n + 2), lotteryKernel π a σ J x z * a z.2 := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  rw [e, lotteryKernel_row π a σ J x a]
  have hs : ∑ k ∈ range (n + 2), lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k * a k =
      σ x.1 x.2 := by
    calc ∑ k ∈ range (n + 2), lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k * a k
        = ∑ k ∈ range (n + 2), a k * lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k :=
          sum_congr rfl fun k _ => mul_comm _ _
      _ = σ x.1 x.2 := lottery_mean (ha (Nat.lt_add_one (J x.1 x.2))).ne
          (by have := hJ x.1 x.2; omega)
  simp only [hs, ← sum_mul, hπ1, one_mul]

omit [DecidableEq E] in
/-- HM, Algorithm 8.4.3, Step 4, p. 450: a stationary discrete density exists. -/
theorem alg_8_4_3_exists_stationary [Nonempty E] {π : E → E → ℝ} (hπ0 : ∀ e e', 0 ≤ π e e')
    (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ} (ha : StrictMono a) {σ : E → ℕ → ℝ}
    {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (hcell : ∀ e (i : Fin (n + 2)), a (J e i) ≤ σ e i ∧ σ e i ≤ a (J e i + 1)) :
    ∃ f, Miao.MarkovProcesses.mc_IsStationary (lotteryKernel (n := n) π a σ J) f := by
  classical
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨f, hf, -⟩ := Miao.MarkovProcesses.mc_exists_stationary
    (lotteryKernel_stochastic hπ0 hπ1 ha hJ hcell) (e, 0)
  exact ⟨f, hf⟩

/-- HM, Algorithm 8.4.3, Step 4: if some power of the lottery kernel is positive, the
stationary density is unique and the iteration `f_{i+1} = f_iQ` converges to it from every
initial density (`HM.DifferenceEquations.markov_ergodic`). -/
theorem alg_8_4_3_converges [Nonempty E] {π : E → E → ℝ} (hπ0 : ∀ e e', 0 ≤ π e e')
    (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ} (ha : StrictMono a) {σ : E → ℕ → ℝ}
    {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (hcell : ∀ e (i : Fin (n + 2)), a (J e i) ≤ σ e i ∧ σ e i ≤ a (J e i + 1))
    (hk : ∃ k, 0 < k ∧ ∀ x z, 0 < (lotteryKernel (n := n) π a σ J ^ k) x z) :
    ∃ f, Miao.MarkovProcesses.mc_IsStationary (lotteryKernel (n := n) π a σ J) f ∧
      (∀ g, Miao.MarkovProcesses.mc_IsStationary (lotteryKernel π a σ J) g → g = f) ∧
      ∀ f₀ : E × Fin (n + 2) → ℝ, ∑ x, f₀ x = 1 →
        Filter.Tendsto (fun t : ℕ => f₀ ᵥ* (lotteryKernel π a σ J ^ t)) Filter.atTop
          (nhds f) := by
  obtain ⟨f, h1, -, h3, h4⟩ := HM.DifferenceEquations.markov_ergodic _
    (lotteryKernel_stochastic hπ0 hπ1 ha hJ hcell) hk
  exact ⟨f, h1, h3, h4⟩

end HM.StationaryDistributions
