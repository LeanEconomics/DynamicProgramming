/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Genetic search algorithms

HM, §15.4.4, pp. 838–846. The book states no convergence theorem for genetic algorithms (its
remark that GAs act "as contractive mappings" is a heuristic, Michalewicz 1996, and is not
formalised). Proved here are the elementary properties of the operators the text describes.

* Fitness-proportionate selection, Algorithm 15.4.4: with cumulative shares `q(i)`, the draw
  `y` selects `i` exactly when `q(i − 1) < y ≤ q(i)` (`algorithm_15_4_4_select_iff`), so a
  uniform `y` selects `i` with probability `p(i)` (`algorithm_15_4_4_prob`).
* Stochastic universal sampling, Algorithm 15.4.5: a slice of length `r(i) = np(i)` receives
  `⌊r(i)⌋` or `⌈r(i)⌉` of the equally spaced pointers (`algorithm_15_4_5_count`), all of them
  among the pointers `y, y + 1, …, y + n − 1` (`algorithm_15_4_5_range`).
* Sigma scaling: the weights add to `n` (`sigma_scaling_sum`) but can be negative, so they are
  not probabilities without truncation (`sigma_scaling_negative`).
* Crossover: simple and shuffle crossover exchange genes (`crossover_swap`); arithmetical
  crossover keeps each gene between the parents' (`arithmetical_crossover`); BLX-α samples an
  interval containing the parents' (`blx_interval`); linear crossover, corrected
  (`linear_crossover`, `linear_crossover_printed_counterexample`).
* Mutation (15.32): `∆(t) ∈ [0, y]`, `∆(T) = 0`, and `∆` falls with `t`
  (`eq_15_32`); (15.33): `π(t)` falls to `µ₁` (`eq_15_33`).
* Elitism (p. 842, Algorithm 15.4.6): the best fitness never falls from one generation to the
  next (`elitism_best_monotone`).

Departure: the linear-crossover child printed as `c₂ = (2/3)p₁ − (1/2)p₂` is
`(3/2)p₁ − (1/2)p₂` (Wright 1991; Herrera et al. 1998): the printed coefficients sum to `1/6`,
so `c₂` is not on the line through the parents and two equal parents give a different child.
-/

namespace HM.NonlinearEquations

open Filter Topology MeasureTheory

/-- HM, Algorithm 15.4.4, Step 3, p. 840: cumulative shares `Q k = p(0) + ⋯ + p(k − 1)`. -/
def gaCum (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, p j

/-- Cumulative shares of nonnegative shares are monotone. -/
theorem gaCum_mono {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) : Monotone (gaCum p) := by
  intro a b hab
  unfold gaCum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun j _ _ => hp j)

open Classical in
/-- HM, Algorithm 15.4.4, Step 3, p. 840: select the first `i` (counting from `0`) with
`y ≤ q(i) = Q(i + 1)`. -/
noncomputable def fpsSelect (p : ℕ → ℝ) (y : ℝ) : ℕ :=
  if h : ∃ i, y ≤ gaCum p (i + 1) then Nat.find h else 0

/-- HM, Algorithm 15.4.4, p. 840: with nonnegative shares and `0 < y ≤ Q(n)`, the draw `y`
selects `i` exactly when `Q(i) < y ≤ Q(i + 1)`. -/
theorem algorithm_15_4_4_select_iff {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) {n : ℕ} {y : ℝ}
    (hy0 : 0 < y) (hyn : y ≤ gaCum p n) (i : ℕ) :
    fpsSelect p y = i ↔ gaCum p i < y ∧ y ≤ gaCum p (i + 1) := by
  classical
  have hex : ∃ i, y ≤ gaCum p (i + 1) := ⟨n, hyn.trans (gaCum_mono hp (Nat.le_succ n))⟩
  have hsel : fpsSelect p y = Nat.find hex := by
    unfold fpsSelect
    simp only [hex, ↓reduceDIte]
  rw [hsel, Nat.find_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rcases i with _ | i
    · simpa [gaCum] using hy0
    · exact lt_of_not_ge (h2 i (Nat.lt_succ_self i))
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun j hj => ?_⟩
    exact not_le.2 (lt_of_le_of_lt (gaCum_mono hp (Nat.succ_le_of_lt hj)) h1)

/-- HM, Algorithm 15.4.4, p. 840: if the shares `p(i) = f(i)/∑ f` are nonnegative and add to
one over `i < n`, a draw `y` uniform on `(0, 1]` selects chromosome `i < n` with probability
`p(i)`. -/
theorem algorithm_15_4_4_prob {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) {n : ℕ} (hsum : gaCum p n = 1)
    {i : ℕ} (hi : i < n) :
    volume (Set.Ioc (0 : ℝ) 1 ∩ {y | fpsSelect p y = i}) = ENNReal.ofReal (p i) := by
  have hset : Set.Ioc (0 : ℝ) 1 ∩ {y | fpsSelect p y = i} =
      Set.Ioc (gaCum p i) (gaCum p (i + 1)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
    have h0 : 0 ≤ gaCum p i := Finset.sum_nonneg (fun j _ => hp j)
    have h1 : gaCum p (i + 1) ≤ 1 := hsum ▸ gaCum_mono hp (Nat.succ_le_of_lt hi)
    constructor
    · rintro ⟨⟨hy0, hy1⟩, hsel⟩
      exact (algorithm_15_4_4_select_iff hp hy0 (hsum ▸ hy1) i).1 hsel
    · rintro ⟨hlo, hhi⟩
      have hy0 : 0 < y := lt_of_le_of_lt h0 hlo
      exact ⟨⟨hy0, hhi.trans h1⟩,
        (algorithm_15_4_4_select_iff hp hy0 (hsum ▸ hhi.trans h1) i).2 ⟨hlo, hhi⟩⟩
  rw [hset, Real.volume_Ioc]
  congr 1
  simp [gaCum, Finset.sum_range_succ]

/-- HM, Algorithm 15.4.5 and footnote 26, pp. 840–842: the pointers `y + k`, `k ∈ ℤ`, falling in
a slice `[c + y, c + y + L)` of length `L ≥ 0` are those with `⌈c⌉ ≤ k < ⌈c + L⌉`, and there are
`⌊L⌋` or `⌈L⌉` of them. -/
theorem algorithm_15_4_5_count (c y L : ℝ) (hL : 0 ≤ L) :
    (∀ k : ℤ, k ∈ Finset.Ico ⌈c⌉ ⌈c + L⌉ ↔ c + y ≤ y + k ∧ y + k < c + y + L) ∧
      (((Finset.Ico ⌈c⌉ ⌈c + L⌉).card : ℤ) = ⌊L⌋ ∨ ((Finset.Ico ⌈c⌉ ⌈c + L⌉).card : ℤ) = ⌈L⌉) := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rw [Int.card_Ico]
    have hup : ⌈c + L⌉ ≤ ⌈c⌉ + ⌈L⌉ := Int.ceil_add_le c L
    have hlo : ⌈c⌉ + ⌊L⌋ ≤ ⌈c + L⌉ := by
      rw [← Int.ceil_add_intCast]
      exact Int.ceil_mono (by linarith [Int.floor_le L])
    have hfc : ⌈L⌉ ≤ ⌊L⌋ + 1 := Int.ceil_le_floor_add_one L
    have hfl : ⌊L⌋ ≤ ⌈L⌉ := Int.floor_le_ceil L
    have hf0 : 0 ≤ ⌊L⌋ := Int.floor_nonneg.2 hL
    omega

/-- HM, Algorithm 15.4.5, p. 841–842: if the slice `[R, R + L)` lies in `[0, n]` and `y ∈ [0, 1)`,
every pointer `y + k` in it has `0 ≤ k < n`: it is one of the `n` pointers
`y, y + 1, …, y + n − 1`. -/
theorem algorithm_15_4_5_range {R L y : ℝ} {n : ℕ} (hR : 0 ≤ R) (hRL : R + L ≤ n) (hy0 : 0 ≤ y)
    (hy1 : y < 1) {k : ℤ} (hk : R ≤ y + k ∧ y + k < R + L) : 0 ≤ k ∧ k < n := by
  have h1 : (-1 : ℝ) < k := by linarith [hk.1]
  have h2 : (k : ℝ) < n := by linarith [hk.2]
  exact ⟨by exact_mod_cast (Int.lt_iff_add_one_le.1 (by exact_mod_cast h1 : (-1 : ℤ) < k)),
    by exact_mod_cast h2⟩

/-- HM, p. 842: sigma scaling `p(i) = 1 + (f(i) − f̄)/(2σ)` (`σ ≠ 0`) gives weights adding to
`n`, the population size, as do the weights `1` when `σ = 0`. -/
theorem sigma_scaling_sum {n : ℕ} (f : Fin n → ℝ) (σ : ℝ) :
    ∑ i, (1 + (f i - (∑ j, f j) / n) / (2 * σ)) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_div_cancel₀ _ hn', sub_self, zero_div, add_zero]

/-- HM, p. 842: sigma-scaling weights can be negative, so they are not probabilities without
truncation. With fitnesses `(0, 1, 1, 1, 1, 1)` the mean is `5/6`, the standard deviation
`σ = √5/6`, and chromosome `0` gets `p = 1 − √5/2 < 0`. -/
theorem sigma_scaling_negative :
    let f : Fin 6 → ℝ := ![0, 1, 1, 1, 1, 1]
    let fbar := (∑ j, f j) / 6
    let σ := Real.sqrt ((∑ j, (f j - fbar) ^ 2) / 6)
    fbar = 5 / 6 ∧ σ = Real.sqrt 5 / 6 ∧ 1 + (f 0 - fbar) / (2 * σ) < 0 := by
  intro f fbar σ
  have hfbar : fbar = 5 / 6 := by
    simp only [fbar, f, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hvar : (∑ j, (f j - fbar) ^ 2) / 6 = 5 / 36 := by
    rw [hfbar]
    simp only [f, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hσ : σ = Real.sqrt 5 / 6 := by
    simp only [σ]
    rw [hvar, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 36),
      show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hfbar, hσ, ?_⟩
  rw [hfbar, hσ]
  have h5 : 2 < Real.sqrt 5 := by
    have : Real.sqrt 4 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := by linarith
  simp only [f, Matrix.cons_val_zero]
  rw [show (1 : ℝ) + (0 - 5 / 6) / (2 * (Real.sqrt 5 / 6)) = 1 - 5 / (2 * Real.sqrt 5) by
    field_simp; ring]
  rw [sub_neg, lt_div_iff₀ (by positivity)]
  nlinarith

/-- HM, p. 842: simple crossover (mask `j ≤ i`) and shuffle crossover (mask `λⱼ < 0.5`) are both
of the form "child 1 takes parent 1's gene where the mask is true, child 2 the other one"; the
children's genes are the parents' genes, exchanged, and `c₁ + c₂ = p₁ + p₂`. -/
theorem crossover_swap {m : ℕ} (mask : Fin m → Bool) (p1 p2 : Fin m → ℝ) (j : Fin m) :
    let c1 := fun j => if mask j then p1 j else p2 j
    let c2 := fun j => if mask j then p2 j else p1 j
    ((c1 j = p1 j ∧ c2 j = p2 j) ∨ (c1 j = p2 j ∧ c2 j = p1 j)) ∧ c1 j + c2 j = p1 j + p2 j := by
  intro c1 c2
  cases h : mask j
  · simp [c1, c2, h, add_comm]
  · simp [c1, c2, h]

/-- HM, p. 843: arithmetical crossover with `λ ∈ [0, 1]`: each child gene lies between the
parents' genes, and `c₁ + c₂ = p₁ + p₂`. -/
theorem arithmetical_crossover {lam p1 p2 : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    min p1 p2 ≤ lam * p1 + (1 - lam) * p2 ∧ lam * p1 + (1 - lam) * p2 ≤ max p1 p2 ∧
      min p1 p2 ≤ (1 - lam) * p1 + lam * p2 ∧ (1 - lam) * p1 + lam * p2 ≤ max p1 p2 ∧
      (lam * p1 + (1 - lam) * p2) + ((1 - lam) * p1 + lam * p2) = p1 + p2 := by
  have hm1 := min_le_left p1 p2
  have hm2 := min_le_right p1 p2
  have hM1 := le_max_left p1 p2
  have hM2 := le_max_right p1 p2
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring⟩

/-- HM, p. 843: the BLX-α interval `[p_min − α∆, p_max + α∆]`, `∆ = p_max − p_min`, contains the
parents' interval for `α ≥ 0` and has length `(1 + 2α)∆`. -/
theorem blx_interval {α p1 p2 : ℝ} (hα : 0 ≤ α) :
    let pmin := min p1 p2
    let pmax := max p1 p2
    Set.Icc pmin pmax ⊆ Set.Icc (pmin - α * (pmax - pmin)) (pmax + α * (pmax - pmin)) ∧
      (pmax + α * (pmax - pmin)) - (pmin - α * (pmax - pmin)) = (1 + 2 * α) * (pmax - pmin) := by
  intro pmin pmax
  have hΔ : 0 ≤ pmax - pmin := sub_nonneg.2 (min_le_max)
  refine ⟨fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, by ring⟩

/-- HM, p. 843, corrected: the linear-crossover children `c₁ = ½p₁ + ½p₂`,
`c₂ = (3/2)p₁ − ½p₂`, `c₃ = −½p₁ + (3/2)p₂` are affine combinations of the parents (on the line
through them, reproducing two equal parents), with `c₂ = p₁ + ½(p₁ − p₂)` and
`c₃ = p₂ + ½(p₂ − p₁)`. -/
theorem linear_crossover (p1 p2 : ℝ) :
    (1 / 2 + 1 / 2 : ℝ) = 1 ∧ (3 / 2 - 1 / 2 : ℝ) = 1 ∧ (-1 / 2 + 3 / 2 : ℝ) = 1 ∧
      3 / 2 * p1 - 1 / 2 * p2 = p1 + 1 / 2 * (p1 - p2) ∧
      -1 / 2 * p1 + 3 / 2 * p2 = p2 + 1 / 2 * (p2 - p1) ∧
      (∀ p : ℝ, 1 / 2 * p + 1 / 2 * p = p ∧ 3 / 2 * p - 1 / 2 * p = p ∧
        -1 / 2 * p + 3 / 2 * p = p) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by ring, by ring, fun p => ⟨by ring, by ring,
    by ring⟩⟩

/-- HM, p. 843, correction: the printed `c₂ = (2/3)p₁ − (1/2)p₂` has coefficients summing to
`1/6`; two equal parents `p₁ = p₂ = 1` give `c₂ = 1/6 ≠ 1`, so `c₂` is not on the line through
the parents. -/
theorem linear_crossover_printed_counterexample :
    (2 / 3 - 1 / 2 : ℝ) = 1 / 6 ∧ (2 / 3 * 1 - 1 / 2 * 1 : ℝ) ≠ 1 := by
  norm_num

/-- HM, (15.32), p. 844: the nonuniform mutation step `∆(t) = y(1 − r^{(1 − t/T)^b})`. -/
noncomputable def mutationStep (y r T b t : ℝ) : ℝ := y * (1 - r ^ ((1 - t / T) ^ b))

/-- HM, (15.32), p. 844: for `y ≥ 0`, `r ∈ [0, 1]`, `T > 0`, `b > 0` and `t ∈ [0, T]`:
`0 ≤ ∆(t) ≤ y`, `∆(T) = 0` (no mutation in the last generation), and for `r ∈ (0, 1)` the step
`∆(t)` is nonincreasing in `t`, decreasing toward zero. -/
theorem eq_15_32 {y r T b : ℝ} (hy : 0 ≤ y) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hT : 0 < T)
    (hb : 0 < b) :
    (∀ t, 0 ≤ t → t ≤ T → 0 ≤ mutationStep y r T b t ∧ mutationStep y r T b t ≤ y) ∧
      mutationStep y r T b T = 0 ∧
      (0 < r → ∀ t1 t2, 0 ≤ t1 → t1 ≤ t2 → t2 ≤ T →
        mutationStep y r T b t2 ≤ mutationStep y r T b t1) := by
  have hexp : ∀ t, t ≤ T → 0 ≤ (1 - t / T) ^ b := fun t ht =>
    Real.rpow_nonneg (by rw [sub_nonneg, div_le_one hT]; exact ht) b
  refine ⟨fun t _ ht => ?_, ?_, fun hr t1 t2 h1 h12 h2 => ?_⟩
  · have hle1 : r ^ ((1 - t / T) ^ b) ≤ 1 := Real.rpow_le_one hr0 hr1 (hexp t ht)
    have hge0 : 0 ≤ r ^ ((1 - t / T) ^ b) := Real.rpow_nonneg hr0 _
    unfold mutationStep
    constructor
    · exact mul_nonneg hy (by linarith)
    · nlinarith
  · unfold mutationStep
    rw [div_self hT.ne', sub_self, Real.zero_rpow hb.ne', Real.rpow_zero, sub_self, mul_zero]
  · unfold mutationStep
    have he : (1 - t2 / T) ^ b ≤ (1 - t1 / T) ^ b := by
      apply Real.rpow_le_rpow (by rw [sub_nonneg, div_le_one hT]; exact h2)
      · have : t1 / T ≤ t2 / T := div_le_div_of_nonneg_right h12 hT.le
        linarith
      · exact hb.le
    have hrr : r ^ ((1 - t1 / T) ^ b) ≤ r ^ ((1 - t2 / T) ^ b) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 he
    nlinarith

/-- HM, (15.33), p. 845: the mutation probability `π(t) = µ₁ + µ₂/t` (`µ₂ ≥ 0`) is
nonincreasing in `t ≥ 1` and tends to `µ₁`; with Duffy and McNelis's `µ₁ = 0.15`, `µ₂ = 0.33`
it lies in `(0.15, 0.48]`, a probability. -/
theorem eq_15_33 {mu1 mu2 : ℝ} (h2 : 0 ≤ mu2) :
    (∀ t1 t2 : ℝ, 1 ≤ t1 → t1 ≤ t2 → mu1 + mu2 / t2 ≤ mu1 + mu2 / t1) ∧
      Tendsto (fun t : ℕ => mu1 + mu2 / (t : ℝ)) atTop (𝓝 mu1) ∧
      ∀ t : ℝ, 1 ≤ t → (0.15 : ℝ) < 0.15 + 0.33 / t ∧ 0.15 + 0.33 / t ≤ (0.48 : ℝ) := by
  refine ⟨fun t1 t2 h1 h12 => ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have := div_le_div_of_nonneg_left h2 (by linarith) h12
    linarith
  · simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat mu2)
  · have : 0 < 0.33 / t := div_pos (by norm_num) (by linarith)
    linarith
  · have : 0.33 / t ≤ 0.33 := div_le_self (by norm_num) ht
    linarith

/-- HM, p. 842 and p. 845 (elitism): if the best chromosome `P(ib)` of the old generation replaces
chromosome `iw` of the new generation, the best fitness of the new generation is at least that of
the old one. -/
theorem elitism_best_monotone {X : Type*} {n : ℕ} (hn : 0 < n) (fit : X → ℝ)
    (P P' : Fin n → X) (ib iw : Fin n) (hbest : ∀ i, fit (P i) ≤ fit (P ib)) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i => fit (P i)) ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
        (fun i => fit (Function.update P' iw (P ib) i)) := by
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  refine le_trans (hbest i) ?_
  refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ iw))
  simp

end HM.NonlinearEquations
