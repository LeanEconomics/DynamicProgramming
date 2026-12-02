/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.Rate
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.IdentDistrib

/-!
# Class frequencies and the law of large numbers for multiclass agents (BFY §8.2, pp. 67–72)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.2, the assumption (8.1) and the law of
large numbers step of pp. 70–71 behind (8.14) and (8.18), at level (a).

Agent `j` has the known characteristic `αʲ ∈ K`. For a bounded test function `φ` let
`c_k = ∫ φ m_k` be its integral against the class law `m_k(t)`. The book splits the empirical
average of the others, `(N − 1)⁻¹ Σ_{j ≠ i} φ(x̂ʲ)`, into a fluctuation
`(N − 1)⁻¹ Σ_{j ≠ i} (φ(x̂ʲ) − Eφ(x̂ʲ))` and the deterministic term
`(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ}` (`pop_others`).

* **(8.1)**: class counts and frequencies (`pop_count`, `pop_freq`, `pop_Freq81`); the counts add
  up to `N` (`pop_count_sum`); classes drawn independently from `π` satisfy (8.1) almost surely
  (`pop_freq81_ae`).
* **p. 71, the deterministic term**: `Σ_{j<N} c_{αʲ} = Σ_k c_k #{j < N : αʲ = k}` (`pop_sum_class`,
  `pop_others_eq`), and under (8.1) it converges to `Σ_k π_k c_k = ∫ φ m` (`pop_others_tendsto`).
* **The rate**: if the class frequencies converge at rate `C/√N` (an assumption the book does not
  state), the deterministic term is within `2B(|K| C + 2)/√N` of its limit (`pop_others_rate`).
  **The rate is needed**: a class sequence satisfying (8.1) with `π = (0, 1)` (class `0` holds
  `⌊N^{3/4}⌋` of the first `N` agents, `pop_ceAlpha`, `pop_ceAlpha_count`, `pop_ceAlpha_freq81`)
  makes the deterministic term `≥ N^{1/4}/2` times `1/√N` along `N = n⁴`, so no `O(1/√N)` bound
  holds (`pop_ceAlpha_not_rate`).
* **p. 71, the fluctuation**: the summands `φ(x̂ʲ) − Eφ(x̂ʲ)` are **not** identically distributed
  when the classes differ (`pop_not_identDistrib`), contrary to the text; independence suffices:
  `E|(N − 1)⁻¹ Σ_{j ≠ i} (Yⱼ − EYⱼ)| ≤ B/√(N − 1)` for pairwise independent `|Yⱼ| ≤ B` with any
  class means (`pop_fluct_le`, from `BFY.NashApproximation.na_integral_abs_sum_sub_le`).
* **The driving term of (8.14)** (`pop_driving_le`, `pop_driving_rate`): the empirical average of
  the others is within `B/√(N − 1) + |deterministic error|` of `∫ φ m` in mean, hence
  `O(1/√N)` under the rate assumption.

The book asserts almost sure convergence of the fluctuation by "the law of large numbers" for
identically distributed variables; the proof here gives convergence in mean with the rate, which
is what the cost comparison (5.36) uses (see `docs/corrections.md`).
-/

namespace BFY.Populations

open Filter Topology MeasureTheory ProbabilityTheory

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- BFY, (8.1), p. 67 [level (a)]: the number of agents `j < N` with characteristic `k`,
`Σ_{j<N} 1{αʲ = k}` (as a real number). -/
def pop_count (α : ℕ → K) (N : ℕ) (k : K) : ℝ :=
  ∑ j ∈ Finset.range N, if α j = k then 1 else 0

/-- BFY, (8.1), p. 67 [level (a)]: the class frequency `N⁻¹ Σ_{j<N} 1{αʲ = k}`. -/
noncomputable def pop_freq (α : ℕ → K) (N : ℕ) (k : K) : ℝ := pop_count α N k / N

/-- BFY, (8.1), p. 67 [level (a)]: the assumption (8.1): the class frequencies converge to the
class probabilities `π_k`. -/
def pop_Freq81 (α : ℕ → K) (wt : K → ℝ) : Prop :=
  ∀ k, Tendsto (fun N => pop_freq α N k) atTop (𝓝 (wt k))

/-- BFY, p. 71 [level (a)]: the deterministic term `(N − 1)⁻¹ Σ_{j ≠ i, j < N} c_{αʲ}`, where
`c_k = ∫ φ(x) m_k(x, t) dx` (so that `c_{αʲ} = Eφ(x̂ʲ(t))`). -/
noncomputable def pop_others (α : ℕ → K) (c : K → ℝ) (N i : ℕ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, c (α j)

/-- BFY, (8.1), p. 67 [level (a)]: the class counts add up to `N`. -/
theorem pop_count_sum (α : ℕ → K) (N : ℕ) : ∑ k, pop_count α N k = N := by
  simp only [pop_count]
  rw [Finset.sum_comm]
  simp

/-- BFY, p. 71 [level (a)]: grouping by class,
`Σ_{j<N} c_{αʲ} = Σ_k c_k #{j < N : αʲ = k}`. -/
theorem pop_sum_class (α : ℕ → K) (c : K → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, c (α j) = ∑ k, c k * pop_count α N k := by
  simp only [pop_count, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- BFY, p. 71 [level (a)]: the deterministic term in class form,
`(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} = (N − 1)⁻¹ (Σ_k c_k #{j < N : αʲ = k} − c_{αⁱ})`. -/
theorem pop_others_eq (α : ℕ → K) (c : K → ℝ) {N i : ℕ} (hi : i < N) :
    pop_others α c N i = ((N : ℝ) - 1)⁻¹ * (∑ k, c k * pop_count α N k - c (α i)) := by
  rw [pop_others, Finset.sum_erase_eq_sub (Finset.mem_range.2 hi), pop_sum_class]

/-- BFY, p. 71 [level (a)]: **"from the assumption (8.1) we obtain"**: under (8.1), for each
fixed `i`, `(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} → Σ_k π_k c_k` (`= ∫ φ m` when `c_k = ∫ φ m_k`). -/
theorem pop_others_tendsto {α : ℕ → K} {wt : K → ℝ} (h81 : pop_Freq81 α wt) (c : K → ℝ)
    (i : ℕ) : Tendsto (fun N => pop_others α c N i) atTop (𝓝 (∑ k, wt k * c k)) := by
  set e : ℕ → ℝ := fun N => ((N : ℝ) - 1)⁻¹ with he
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1)
      tendsto_natCast_atTop_atTop)
  have hS : Tendsto (fun N => ∑ k, c k * pop_freq α N k) atTop (𝓝 (∑ k, wt k * c k)) := by
    have := tendsto_finsetSum (s := Finset.univ) fun k _ => (h81 k).const_mul (c k)
    simpa only [mul_comm (c _)] using this
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add he0).mul hS |>.sub
    (he0.mul_const (c (α i)))
  simp only [add_zero, one_mul, zero_mul, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max (i + 1) 2)] with N hN
  have hi : i < N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [pop_others_eq α c hi]
  simp only [he, pop_freq]
  have hsum : ∑ k, c k * pop_count α N k = N * ∑ k, c k * (pop_count α N k / N) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [hsum]
  field_simp
  ring

/-- BFY, (8.14), p. 70 [level (a)], with the rate assumption the book omits: **the deterministic
term at rate `1/√N`.** If `|c_k| ≤ B`, the weights are a probability vector and the class
frequencies satisfy `|N⁻¹ #{j < N : αʲ = k} − π_k| ≤ C/√N`, then for `N ≥ 2` and `i < N`,
`|(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} − Σ_k π_k c_k| ≤ 2B(|K| C + 2)/√N`. -/
theorem pop_others_rate (α : ℕ → K) {wt : K → ℝ} (hwt0 : ∀ k, 0 ≤ wt k) (hwt : ∑ k, wt k = 1)
    {c : K → ℝ} {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hcB : ∀ k, |c k| ≤ B) {N i : ℕ}
    (hN : 2 ≤ N) (hi : i < N) (hrate : ∀ k, |pop_freq α N k - wt k| ≤ C / √(N : ℝ)) :
    |pop_others α c N i - ∑ k, wt k * c k| ≤ 2 * B * (Fintype.card K * C + 2) / √(N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set n : ℝ := (N : ℝ) with hn
  set s : ℝ := √n with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s * s = n := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ s := by nlinarith
  have hn1 : 0 < n - 1 := by linarith
  -- the error in class form
  have hkey : pop_others α c N i - ∑ k, wt k * c k = (n - 1)⁻¹ *
      (∑ k, c k * (pop_count α N k - n * wt k) + (∑ k, wt k * c k - c (α i))) := by
    have h1 : ∑ k, c k * (pop_count α N k - n * wt k) =
        ∑ k, c k * pop_count α N k - n * ∑ k, wt k * c k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [pop_others_eq α c hi, ← hn, h1]
    have hn1' : n - 1 ≠ 0 := hn1.ne'
    field_simp
    ring
  have hcount : ∀ k, |pop_count α N k - n * wt k| ≤ C * s := fun k => by
    have h := hrate k
    rw [pop_freq] at h
    have heq : pop_count α N k - n * wt k = n * (pop_count α N k / n - wt k) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
    calc n * |pop_count α N k / n - wt k| ≤ n * (C / s) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = C * s := by rw [← hss]; field_simp
  have hA : |∑ k, c k * (pop_count α N k - n * wt k)| ≤ B * (Fintype.card K * C * s) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |c k * (pop_count α N k - n * wt k)| ≤ ∑ _k : K, B * (C * s) :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (hcB k) (hcount k) (abs_nonneg _) hB0
      _ = B * (Fintype.card K * C * s) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hW : |∑ k, wt k * c k| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |wt k * c k| ≤ ∑ k, wt k * B := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (hwt0 k)]
          exact mul_le_mul_of_nonneg_left (hcB k) (hwt0 k)
      _ = B := by rw [← Finset.sum_mul, hwt, one_mul]
  have hD : |∑ k, wt k * c k - c (α i)| ≤ 2 * B := by
    refine (abs_sub _ _).trans ?_
    linarith [hcB (α i)]
  rw [hkey, abs_mul, abs_of_pos (inv_pos.2 hn1)]
  have hsum := (abs_add_le _ _).trans (add_le_add hA hD)
  calc (n - 1)⁻¹ * |∑ k, c k * (pop_count α N k - n * wt k) + (∑ k, wt k * c k - c (α i))|
      ≤ (n - 1)⁻¹ * (B * (Fintype.card K * C * s) + 2 * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn1.le)
    _ ≤ 2 * B * (Fintype.card K * C + 2) / s := by
        rw [inv_mul_le_iff₀ hn1, ← hss, mul_div_assoc', le_div_iff₀ hs0]
        have hK : (0 : ℝ) ≤ Fintype.card K * C := by positivity
        have hs2 : 0 ≤ s * s - 2 := by linarith
        have hs3 : 0 ≤ s * s - s := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg hB0 hK) hs2, mul_nonneg hB0 hs3, mul_nonneg hB0 hs2]

/-- The class sizes of the counterexample: `⌊N^{3/4}⌋`. -/
noncomputable def pop_ceCount (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((3 : ℝ) / 4)⌋₊

/-- The counterexample sizes grow by `0` or `1` at each step. -/
theorem pop_ceCount_step (N : ℕ) :
    pop_ceCount (N + 1) = pop_ceCount N ∨ pop_ceCount (N + 1) = pop_ceCount N + 1 := by
  have hp0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hmono : pop_ceCount N ≤ pop_ceCount (N + 1) := by
    refine Nat.floor_le_floor (Real.rpow_le_rpow hN0 ?_ hp0)
    push_cast
    linarith
  have hup : pop_ceCount (N + 1) ≤ pop_ceCount N + 1 := by
    have h1 : ((N + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) + 1 := by
      have := Real.rpow_add_le_add_rpow hN0 zero_le_one hp0 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rw [Real.one_rpow] at this
      push_cast
      exact this
    calc pop_ceCount (N + 1) ≤ ⌊(N : ℝ) ^ ((3 : ℝ) / 4) + 1⌋₊ := Nat.floor_le_floor h1
      _ = pop_ceCount N + 1 := Nat.floor_add_one (Real.rpow_nonneg hN0 _)
  omega

/-- The class sequence of the counterexample: agent `j` is in class `0` iff `⌊N^{3/4}⌋` steps up
at `N = j + 1`, so that class `0` holds exactly `⌊N^{3/4}⌋` of the first `N` agents. -/
noncomputable def pop_ceAlpha (j : ℕ) : Fin 2 :=
  if pop_ceCount (j + 1) = pop_ceCount j + 1 then 0 else 1

/-- The counterexample: class `0` holds exactly `⌊N^{3/4}⌋` of the first `N` agents. -/
theorem pop_ceAlpha_count (N : ℕ) : pop_count pop_ceAlpha N 0 = pop_ceCount N := by
  induction N with
  | zero =>
    simp [pop_count, pop_ceCount, Real.zero_rpow (by norm_num : (3 : ℝ) / 4 ≠ 0)]
  | succ N ih =>
    rw [pop_count, Finset.sum_range_succ, ← pop_count, ih]
    rcases pop_ceCount_step N with h | h
    · have : pop_ceAlpha N = 1 := by simp [pop_ceAlpha, h]
      rw [this, h]
      simp
    · have : pop_ceAlpha N = 0 := by simp [pop_ceAlpha, h]
      rw [this, h]
      simp

/-- The class weights of the counterexample: `π = (0, 1)`. -/
def pop_ceWt (k : Fin 2) : ℝ := if k = 0 then 0 else 1

/-- BFY, (8.1), p. 67 [level (a)]: **the counterexample satisfies (8.1)** with `π = (0, 1)`:
`⌊N^{3/4}⌋/N → 0`. -/
theorem pop_ceAlpha_freq81 : pop_Freq81 pop_ceAlpha pop_ceWt := by
  have h0 : Tendsto (fun N => pop_freq pop_ceAlpha N 0) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-((1 : ℝ) / 4))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun N => ?_) ?_
    · rw [pop_freq]
      exact div_nonneg (by rw [pop_ceAlpha_count]; positivity) N.cast_nonneg
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [pop_freq, pop_ceAlpha_count, pop_ceCount]
      calc (⌊(N : ℝ) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) / N ≤ (N : ℝ) ^ ((3 : ℝ) / 4) / N :=
            div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hN0.le _)) hN0.le
        _ = (N : ℝ) ^ (-((1 : ℝ) / 4)) := by
            rw [← Real.rpow_sub_one hN0.ne']
            norm_num
  intro k
  fin_cases k
  · simpa [pop_ceWt] using h0
  · have h1 : ∀ N : ℕ, 1 ≤ N → pop_freq pop_ceAlpha N 1 = 1 - pop_freq pop_ceAlpha N 0 := by
      intro N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have hs := pop_count_sum pop_ceAlpha N
      rw [Fin.sum_univ_two] at hs
      simp only [pop_freq]
      field_simp
      linarith
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simp only [sub_zero] at this
    refine (this.congr' ?_).trans (by simp [pop_ceWt])
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (h1 N hN).symm

/-- BFY, (8.14), p. 70 [level (a)]: **without a rate in (8.1) there is no `O(1/√N)` bound.** For
the counterexample sequence, which satisfies (8.1) (`pop_ceAlpha_freq81`), and the bounded class
integrals `c = (1, 0)` (`|c_k| ≤ 1`), no constant `C` gives
`|(N − 1)⁻¹ Σ_{j ≠ 0} c_{αʲ} − Σ_k π_k c_k| ≤ C/√N` for all `N ≥ 2`. -/
theorem pop_ceAlpha_not_rate :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |pop_others pop_ceAlpha (fun k => if k = 0 then 1 else 0) N 0 -
        ∑ k, pop_ceWt k * (if k = 0 then 1 else 0)| ≤ C / √(N : ℝ) := by
  rintro ⟨C, hC⟩
  set n : ℕ := ⌈C⌉₊ * 2 + 2 with hn
  have hn2 : 2 ≤ n := by omega
  have hnC : 2 * C < n := by
    have := Nat.le_ceil C
    have : ((⌈C⌉₊ * 2 + 2 : ℕ) : ℝ) = (⌈C⌉₊ : ℝ) * 2 + 2 := by push_cast; ring
    rw [hn, this]
    linarith
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hN : 2 ≤ n ^ 4 := le_trans hn2 (Nat.le_self_pow (by norm_num) n)
  have h := hC (n ^ 4) hN
  have hα0 : pop_ceAlpha 0 = 0 := by
    have h0 : pop_ceCount 0 = 0 := by
      simp [pop_ceCount, Real.zero_rpow (by norm_num : (3 : ℝ) / 4 ≠ 0)]
    have h1 : pop_ceCount 1 = 1 := by simp [pop_ceCount]
    simp [pop_ceAlpha, h0, h1]
  have hcount : pop_ceCount (n ^ 4) = n ^ 3 := by
    rw [pop_ceCount]
    have : ((n ^ 4 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = ((n ^ 3 : ℕ) : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
      norm_num
    rw [this, Nat.floor_natCast]
  have hsq : √((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    push_cast
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hsumc : ∑ k, pop_ceWt k * (if k = 0 then (1 : ℝ) else 0) = 0 := by
    simp [pop_ceWt]
  have hcl : ∑ k : Fin 2, (if k = 0 then (1 : ℝ) else 0) * pop_count pop_ceAlpha (n ^ 4) k =
      pop_count pop_ceAlpha (n ^ 4) 0 := by
    simp
  rw [pop_others_eq _ _ (by omega : 0 < n ^ 4), hcl, pop_ceAlpha_count, hcount, hα0, hsumc,
    hsq] at h
  simp only [↓reduceIte, sub_zero] at h
  push_cast at h
  have h16 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hnr 4
  have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hnr 3
  norm_num at h16 h8
  have hn4 : (1 : ℝ) < (n : ℝ) ^ 4 := by linarith
  have hpos : 0 < ((n : ℝ) ^ 4 - 1)⁻¹ * ((n : ℝ) ^ 3 - 1) := by
    apply mul_pos (inv_pos.2 (by linarith))
    linarith
  rw [abs_of_pos hpos, inv_mul_le_iff₀ (by linarith), mul_div_assoc', le_div_iff₀ (by positivity)]
    at h
  -- `n²(n³ − 1) ≥ (n/2)(n⁴ − 1)`, so `n/2 ≤ C`
  have hn5 : (n : ℝ) / 2 * ((n : ℝ) ^ 4 - 1) ≤ ((n : ℝ) ^ 3 - 1) * (n : ℝ) ^ 2 := by
    nlinarith
  have : (n : ℝ) / 2 * ((n : ℝ) ^ 4 - 1) ≤ C * ((n : ℝ) ^ 4 - 1) :=
    hn5.trans (h.trans (le_of_eq (mul_comm _ _)))
  have := le_of_mul_le_mul_right this (by linarith)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype K] in
/-- BFY, (8.1), p. 67 [level (a)]: **classes drawn at random satisfy (8.1).** If the classes
`κʲ` are independent with the common law `π`, then almost surely the class frequencies converge
to `π` (the strong law of large numbers, `BFY.NashApproximation.na_empVec_tendsto_ae`). -/
theorem pop_freq81_ae [Finite K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [IsProbabilityMeasure P]
    (κ : ℕ → Ω → K) (hκ : ∀ j, Measurable (κ j)) (hind : iIndepFun κ P) (wt : K → ℝ)
    (hlaw : ∀ j k, P.real (κ j ⁻¹' {k}) = wt k) :
    ∀ᵐ ω ∂P, pop_Freq81 (fun j => κ j ω) wt := by
  have := Fintype.ofFinite K
  filter_upwards [BFY.NashApproximation.na_empVec_tendsto_ae κ hκ hind wt hlaw] with ω hω
  intro k
  have hk := ((continuous_apply k).tendsto wt).comp hω
  refine hk.congr fun N => ?_
  simp only [Function.comp_apply, BFY.NashApproximation.na_empVec, pop_freq, pop_count]
  rw [div_eq_inv_mul, Finset.sum_range (fun j => if κ j ω = k then (1 : ℝ) else 0)]

omit [Fintype K] [DecidableEq K] in
/-- BFY, p. 71 [level (a)]: **the summands are not identically distributed**: if two agents' class
integrals differ, `c_{αʲ} ≠ c_{αˡ}`, then `φ(x̂ʲ)` and `φ(x̂ˡ)` (with means `c_{αʲ}`, `c_{αˡ}`) are
not identically distributed (the text says "independent and identically distributed"). -/
theorem pop_not_identDistrib (Y : ℕ → Ω → ℝ) (α : ℕ → K) (c : K → ℝ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = c (α j)) {j l : ℕ} (hjl : c (α j) ≠ c (α l)) :
    ¬ IdentDistrib (Y j) (Y l) P P := fun h => hjl (by
  rw [← hmean j, ← hmean l]
  exact h.integral_eq)

omit [Fintype K] [DecidableEq K] in
/-- BFY, p. 71 [level (a)], corrected: **the fluctuation for independent, not identically
distributed summands.** If the `Yⱼ` (`= φ(x̂ʲ(t))`) are measurable, pairwise independent,
bounded by `B` and have the class means `EYⱼ = c_{αʲ}`, then for `N ≥ 2` and `i < N`,
`E|(N − 1)⁻¹ Σ_{j ≠ i} Yⱼ − (N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ}| ≤ B/√(N − 1)`. -/
theorem pop_fluct_le [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j ω, |Y j ω| ≤ B)
    (hind : Pairwise fun j l => IndepFun (Y j) (Y l) P) (α : ℕ → K) (c : K → ℝ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = c (α j)) {N i : ℕ} (hN : 2 ≤ N) (hi : i < N) :
    ∫ ω, |((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, Y j ω - pop_others α c N i| ∂P ≤
      B / √((N : ℝ) - 1) := by
  set s := (Finset.range N).erase i with hsdef
  have hcard : (s.card : ℝ) = (N : ℝ) - 1 := by
    rw [hsdef, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]
    rw [Nat.cast_sub (by omega)]
    simp
  have hfl := BFY.NashApproximation.na_integral_abs_sum_sub_le (P := P) Y s
    (fun j _ => hY j) B hB0 (fun j _ ω => hB j ω) (fun j _ l _ hjl => hind hjl)
  rw [hcard] at hfl
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpt : ∀ ω, |((N : ℝ) - 1)⁻¹ * ∑ j ∈ s, Y j ω - pop_others α c N i| =
      ((N : ℝ) - 1)⁻¹ * |∑ j ∈ s, (Y j ω - ∫ ω', Y j ω' ∂P)| := fun ω => by
    rw [pop_others, ← hsdef, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN1),
      Finset.sum_sub_distrib]
    simp only [hmean]
  simp only [hpt]
  rw [integral_const_mul]
  calc ((N : ℝ) - 1)⁻¹ * ∫ ω, |∑ j ∈ s, (Y j ω - ∫ ω', Y j ω' ∂P)| ∂P
      ≤ ((N : ℝ) - 1)⁻¹ * (B * √((N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hfl (inv_nonneg.2 hN1.le)
    _ = B / √((N : ℝ) - 1) := by
        set r := √((N : ℝ) - 1) with hr
        have hsq : r * r = (N : ℝ) - 1 := Real.mul_self_sqrt hN1.le
        have hpos : 0 < r := Real.sqrt_pos.2 hN1
        rw [← hsq]
        field_simp

omit [DecidableEq K] in
/-- BFY, (8.14), pp. 70–71 [level (a)]: **the driving term of (8.14).** Under the hypotheses of
`pop_fluct_le`, the empirical average of the others is within the fluctuation bound plus the
deterministic error of `Σ_k π_k c_k = ∫ φ m`:
`E|(N − 1)⁻¹ Σ_{j ≠ i} Yⱼ − Σ_k π_k c_k|
≤ B/√(N − 1) + |(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} − Σ_k π_k c_k|`. -/
theorem pop_driving_le [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j ω, |Y j ω| ≤ B)
    (hind : Pairwise fun j l => IndepFun (Y j) (Y l) P) (α : ℕ → K) (c : K → ℝ) (wt : K → ℝ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = c (α j)) {N i : ℕ} (hN : 2 ≤ N) (hi : i < N) :
    ∫ ω, |((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, Y j ω - ∑ k, wt k * c k| ∂P ≤
      B / √((N : ℝ) - 1) + |pop_others α c N i - ∑ k, wt k * c k| := by
  set d := pop_others α c N i
  set L := ∑ k, wt k * c k
  set S : Ω → ℝ := fun ω => ((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, Y j ω
  have hSm : Measurable S :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ => hY j)
  have hbdd : ∀ ω, |S ω| ≤ ((N : ℝ) - 1)⁻¹ * (((Finset.range N).erase i).card * B) := by
    intro ω
    have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      exact inv_nonneg.2 (by linarith)
    simp only [S, abs_mul, abs_of_nonneg hN1]
    refine mul_le_mul_of_nonneg_left ?_ hN1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ (Finset.range N).erase i, |Y j ω| ≤ ∑ _j ∈ (Finset.range N).erase i, B :=
          Finset.sum_le_sum fun j _ => hB j ω
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSi : Integrable S P := Integrable.of_bound hSm.aestronglyMeasurable _
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbdd ω)
  have h1 : Integrable (fun ω => |S ω - d|) P := (hSi.sub (integrable_const d)).abs
  have hle : ∀ ω, |S ω - L| ≤ |S ω - d| + |d - L| := fun ω => abs_sub_le _ _ _
  calc ∫ ω, |S ω - L| ∂P ≤ ∫ ω, (|S ω - d| + |d - L|) ∂P :=
        integral_mono ((hSi.sub (integrable_const L)).abs) (h1.add (integrable_const _)) hle
    _ = ∫ ω, |S ω - d| ∂P + |d - L| := by
        rw [integral_add h1 (integrable_const _), integral_const]
        simp
    _ ≤ B / √((N : ℝ) - 1) + |d - L| := by
        gcongr
        exact pop_fluct_le Y hY hB0 hB hind α c hmean hN hi

/-- BFY, (8.14), pp. 70–71 [level (a)], with the rate assumption: **the driving term is
`O(1/√N)`** when the class frequencies converge at rate `C/√N`:
`E|(N − 1)⁻¹ Σ_{j ≠ i} Yⱼ − Σ_k π_k c_k| ≤ B/√(N − 1) + 2B(|K| C + 2)/√N`. -/
theorem pop_driving_rate [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j))
    {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ j ω, |Y j ω| ≤ B)
    (hind : Pairwise fun j l => IndepFun (Y j) (Y l) P) (α : ℕ → K) {c : K → ℝ}
    (hcB : ∀ k, |c k| ≤ B) {wt : K → ℝ} (hwt0 : ∀ k, 0 ≤ wt k) (hwt : ∑ k, wt k = 1)
    (hmean : ∀ j, ∫ ω, Y j ω ∂P = c (α j)) {N i : ℕ} (hN : 2 ≤ N) (hi : i < N)
    (hrate : ∀ k, |pop_freq α N k - wt k| ≤ C / √(N : ℝ)) :
    ∫ ω, |((N : ℝ) - 1)⁻¹ * ∑ j ∈ (Finset.range N).erase i, Y j ω - ∑ k, wt k * c k| ∂P ≤
      B / √((N : ℝ) - 1) + 2 * B * (Fintype.card K * C + 2) / √(N : ℝ) :=
  (pop_driving_le Y hY hB0 hB hind α c wt hmean hN hi).trans
    (add_le_add le_rfl (pop_others_rate α hwt0 hwt hB0 hC0 hcB hN hi hrate))

end BFY.Populations
