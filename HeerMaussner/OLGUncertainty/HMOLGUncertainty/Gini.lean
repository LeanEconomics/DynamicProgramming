/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Gini coefficient across cohorts (11.54)

Heer and Maußner (HM), §11.3.2, (11.54), p. 683: with cohort weights `μ^s` (summing to one)
and holdings `k^s`, `Gini = 1 − Σ_s μ^s(S_{s−1} + S_s)/S_T`, `S_s = Σ_{j≤s} μ^jk^j`, `S_0 = 0`
(the trapezoid rule for the area under the Lorenz curve, compare (8.16)). Cohorts are indexed
`0, …, T − 1` here.

* `gini_trapezoid_identity`: `Σ_s μ^s(S_{s−1} + S_s) + Σ_{j<s} μ^sμ^j(k^s − k^j) = S_T Σ_s μ^s`.
* `eq_11_54_signed`: hence (11.54) equals `Σ_{j<s} μ^sμ^j(k^s − k^j)/S_T` for any order of the
  cohorts.
* `eq_11_54_sorted`: if the cohorts are ordered by `k` (nondecreasing), (11.54) is the standard
  Gini coefficient `Σ_s Σ_j μ^sμ^j|k^s − k^j|/(2S_T)` (half the relative mean difference), and it
  is nonnegative (`eq_11_54_nonneg`).
* `eq_11_54_by_age_counterexample` (correction): ordered by age, as written, the formula can be
  negative (two equal cohorts with `k = (1, 0)` give `−1/2`); since wealth is hump-shaped in
  age, the cohorts must be sorted by `k^s` first.
-/

namespace HM.OLGUncertainty

open Finset

/-- Accumulated holdings `S_n = Σ_{j<n} μ^jk^j`. -/
def giniS (μ k : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, μ j * k j

/-- HM, (11.54), p. 683, as printed: `1 − Σ_{s<T} μ^s(S_s + S_{s+1})/S_T` (zero-based). -/
noncomputable def giniPrinted (μ k : ℕ → ℝ) (T : ℕ) : ℝ :=
  1 - (∑ s ∈ range T, μ s * (giniS μ k s + giniS μ k (s + 1))) / giniS μ k T

/-- The signed pair sum `Σ_{s<T} Σ_{j<s} μ^sμ^j(k^s − k^j)`. -/
def giniPairs (μ k : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ s ∈ range T, ∑ j ∈ range s, μ s * μ j * (k s - k j)

/-- The trapezoid sum of (11.54) plus the signed pair sum is `S_T Σ_s μ^s`. -/
theorem gini_trapezoid_identity (μ k : ℕ → ℝ) (T : ℕ) :
    ∑ s ∈ range T, μ s * (giniS μ k s + giniS μ k (s + 1)) + giniPairs μ k T
      = giniS μ k T * ∑ s ∈ range T, μ s := by
  induction T with
  | zero => simp [giniPairs, giniS]
  | succ T ih =>
    have hP : ∑ j ∈ range T, μ T * μ j * (k T - k j)
        = μ T * k T * ∑ j ∈ range T, μ j - μ T * giniS μ k T := by
      unfold giniS
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp only [giniPairs, sum_range_succ] at ih ⊢
    rw [hP]
    simp only [giniS, sum_range_succ] at ih ⊢
    linear_combination ih

/-- **HM, (11.54), p. 683.** With weights summing to one and `S_T ≠ 0`, the printed formula is
`Σ_{j<s} μ^sμ^j(k^s − k^j)/S_T`. -/
theorem eq_11_54_signed {μ k : ℕ → ℝ} {T : ℕ} (hμ : ∑ s ∈ range T, μ s = 1)
    (hS : giniS μ k T ≠ 0) : giniPrinted μ k T = giniPairs μ k T / giniS μ k T := by
  have h := gini_trapezoid_identity μ k T
  rw [hμ, mul_one] at h
  unfold giniPrinted
  field_simp
  linarith

/-- The absolute pair sum is twice the signed one when `k` is nondecreasing on `[0, T)`. -/
theorem gini_abs_pairs {μ k : ℕ → ℝ} {T : ℕ} (hsort : ∀ j s, j ≤ s → s < T → k j ≤ k s) :
    ∑ s ∈ range T, ∑ j ∈ range T, μ s * μ j * |k s - k j| = 2 * giniPairs μ k T := by
  induction T with
  | zero => simp [giniPairs]
  | succ T ih =>
    have ih' := ih fun j s hjs hs => hsort j s hjs (by omega)
    have hrow : ∀ j ∈ range T, μ T * μ j * |k T - k j| = μ T * μ j * (k T - k j) := by
      intro j hj
      rw [abs_of_nonneg (sub_nonneg.2 (hsort j T (mem_range.1 hj).le (by omega)))]
    have hcol : ∀ s ∈ range T, μ s * μ T * |k s - k T| = μ T * μ s * (k T - k s) := by
      intro s hs
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hsort s T (mem_range.1 hs).le (by omega)))]
      ring
    rw [sum_range_succ]
    simp only [sum_range_succ]
    rw [sum_add_distrib, ih', sum_congr rfl hrow, sum_congr rfl hcol]
    simp only [giniPairs, sum_range_succ, sub_self, abs_zero, mul_zero, add_zero]
    ring

/-- **HM, (11.54), p. 683, with the cohorts sorted by `k`.** If `k` is nondecreasing, the
weights sum to one and `S_T ≠ 0`, (11.54) is the Gini coefficient
`Σ_s Σ_j μ^sμ^j|k^s − k^j|/(2S_T)`. -/
theorem eq_11_54_sorted {μ k : ℕ → ℝ} {T : ℕ} (hμ : ∑ s ∈ range T, μ s = 1)
    (hS : giniS μ k T ≠ 0) (hsort : ∀ j s, j ≤ s → s < T → k j ≤ k s) :
    giniPrinted μ k T
      = (∑ s ∈ range T, ∑ j ∈ range T, μ s * μ j * |k s - k j|) / (2 * giniS μ k T) := by
  rw [eq_11_54_signed hμ hS, gini_abs_pairs hsort]
  field_simp

/-- HM, (11.54): with sorted holdings, nonnegative weights and `S_T > 0` the coefficient is
nonnegative. -/
theorem eq_11_54_nonneg {μ k : ℕ → ℝ} {T : ℕ} (hμ : ∑ s ∈ range T, μ s = 1)
    (hμ0 : ∀ s, 0 ≤ μ s) (hS : 0 < giniS μ k T) (hsort : ∀ j s, j ≤ s → s < T → k j ≤ k s) :
    0 ≤ giniPrinted μ k T := by
  rw [eq_11_54_sorted hμ hS.ne' hsort]
  refine div_nonneg (sum_nonneg fun s _ => sum_nonneg fun j _ => ?_) (by positivity)
  exact mul_nonneg (mul_nonneg (hμ0 s) (hμ0 j)) (abs_nonneg _)

/-- **HM, (11.54), p. 683 (correction).** Ordered by age, as written, the formula need not be a
Gini coefficient: two equal cohorts with holdings `(1, 0)` (the older one poorer, as after the
wealth peak) give `−1/2`. -/
theorem eq_11_54_by_age_counterexample :
    giniPrinted (fun _ => 1 / 2) (fun s => if s = 0 then 1 else 0) 2 = -1 / 2 := by
  simp [giniPrinted, giniS, sum_range_succ]
  norm_num

end HM.OLGUncertainty
