/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFunctionalAnalysis.MetricSpaces
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The contraction mapping theorem

LS, Appendix A.1, pp. 1377–1378: Definition A.1.7 and Theorem A.1.1.

* `IsContractionLS f k`: Definition A.1.7, `0 ≤ k < 1` and `d(f(x), f(y)) ≤ k d(x, y)`;
  `isContractionLS_iff` identifies it with Mathlib's `ContractingWith`, and
  `IsContractionLS.continuous` is the remark that a contraction is continuous.
* `theorem_A_1_1`: a contraction of a nonempty complete metric space has exactly one fixed point,
  and the iterates `xₙ = fⁿ(x)` from any `x` converge to it.
* `eq_star`: the book's inequality (∗), `d(xₙ, xₘ) ≤ kᵐ d(x_{n−m}, x)` for `m ≤ n`.
* `eq_dagger`: the inequality (†), `d(xₙ, xₘ) ≤ kᵐ/(1 − k) · d(x₁, x)`. The book prints
  `d(x_t, x)` inside the sum; the bound holds with `d(x₁, x)`, which is what the next equality
  of (†) uses.
* `contraction_fixedPoint_unique`: the book's uniqueness argument.

Departure: the book states Theorem A.1.1 for any complete metric space; existence of a fixed
point needs the space to be nonempty (`[Nonempty X]`).
-/

open Filter Topology

namespace LS.FunctionalAnalysis

variable {X : Type*} [MetricSpace X]

/-- **Definition A.1.7** (LS, p. 1377): `f` is a contraction with modulus `k` if `0 ≤ k < 1`
and `d(f(x), f(y)) ≤ k d(x, y)` for all `x, y`. -/
def IsContractionLS (f : X → X) (k : ℝ) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x y, dist (f x) (f y) ≤ k * dist x y

/-- Definition A.1.7 is Mathlib's `ContractingWith`. -/
theorem isContractionLS_iff {f : X → X} {k : ℝ} (hk : 0 ≤ k) :
    IsContractionLS f k ↔ ContractingWith ⟨k, hk⟩ f := by
  constructor
  · rintro ⟨-, hk1, hf⟩
    exact ⟨by exact_mod_cast hk1, LipschitzWith.of_dist_le_mul hf⟩
  · rintro ⟨hk1, hf⟩
    exact ⟨hk, by exact_mod_cast hk1, fun x y => hf.dist_le_mul x y⟩

/-- LS, p. 1377: "It follows directly from the definition that a contraction mapping is a
continuous operator." -/
theorem IsContractionLS.continuous {f : X → X} {k : ℝ} (hf : IsContractionLS f k) :
    Continuous f :=
  ((isContractionLS_iff hf.1).1 hf).toLipschitzWith.continuous

/-- The iterates of a contraction contract by `kᵐ`. -/
theorem IsContractionLS.dist_iterate {f : X → X} {k : ℝ} (hf : IsContractionLS f k) (m : ℕ)
    (x y : X) : dist (f^[m] x) (f^[m] y) ≤ k ^ m * dist x y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc dist (f (f^[m] x)) (f (f^[m] y)) ≤ k * dist (f^[m] x) (f^[m] y) := hf.2.2 _ _
      _ ≤ k * (k ^ m * dist x y) := mul_le_mul_of_nonneg_left ih hf.1
      _ = k * k ^ m * dist x y := by ring

/-- LS, (∗), p. 1377: for `m ≤ n`, `d(xₙ, xₘ) ≤ kᵐ d(x_{n−m}, x)` where `xₙ = fⁿ(x)`. -/
theorem eq_star {f : X → X} {k : ℝ} (hf : IsContractionLS f k) (x : X) {m n : ℕ}
    (hmn : m ≤ n) : dist (f^[n] x) (f^[m] x) ≤ k ^ m * dist (f^[n - m] x) x := by
  have : f^[n] x = f^[m] (f^[n - m] x) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn]
  rw [this]
  exact hf.dist_iterate m _ _

/-- The triangle-inequality step of the proof: `d(xⱼ, x) ≤ (∑_{i<j} kⁱ) d(x₁, x)`. -/
theorem lsfa_dist_iterate_self_le {f : X → X} {k : ℝ} (hf : IsContractionLS f k) (x : X)
    (j : ℕ) : dist (f^[j] x) x ≤ (∑ i ∈ Finset.range j, k ^ i) * dist (f x) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, add_mul]
    calc dist (f^[j + 1] x) x ≤ dist (f^[j + 1] x) (f^[j] x) + dist (f^[j] x) x :=
          dist_triangle _ _ _
      _ ≤ k ^ j * dist (f x) x + (∑ i ∈ Finset.range j, k ^ i) * dist (f x) x := by
          refine add_le_add ?_ ih
          rw [Function.iterate_succ_apply']
          have := hf.dist_iterate j (f x) x
          rwa [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at this
      _ = _ := by ring

/-- LS, (†), p. 1378: for `m ≤ n`, `d(xₙ, xₘ) ≤ kᵐ/(1 − k) · d(x₁, x)`. (The book prints
`d(x_t, x)` in the middle term; `d(x₁, x)` is meant.) -/
theorem eq_dagger {f : X → X} {k : ℝ} (hf : IsContractionLS f k) (x : X) {m n : ℕ}
    (hmn : m ≤ n) : dist (f^[n] x) (f^[m] x) ≤ k ^ m / (1 - k) * dist (f x) x := by
  have hk1 : 0 < 1 - k := sub_pos.2 hf.2.1
  have hsum : ∑ i ∈ Finset.range (n - m), k ^ i ≤ 1 / (1 - k) := by
    rw [le_div_iff₀ hk1]
    have h := geom_sum_mul k (n - m)
    have h2 : (∑ i ∈ Finset.range (n - m), k ^ i) * (1 - k) = 1 - k ^ (n - m) := by
      linear_combination -h
    rw [h2]
    linarith [pow_nonneg hf.1 (n - m)]
  calc dist (f^[n] x) (f^[m] x) ≤ k ^ m * dist (f^[n - m] x) x := eq_star hf x hmn
    _ ≤ k ^ m * ((∑ i ∈ Finset.range (n - m), k ^ i) * dist (f x) x) :=
        mul_le_mul_of_nonneg_left (lsfa_dist_iterate_self_le hf x _) (pow_nonneg hf.1 m)
    _ ≤ k ^ m * (1 / (1 - k) * dist (f x) x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum dist_nonneg)
          (pow_nonneg hf.1 m)
    _ = k ^ m / (1 - k) * dist (f x) x := by ring

/-- LS, p. 1378: the iterates form a Cauchy sequence ("the right side of (†) can be made
arbitrarily small"). -/
theorem lsfa_cauchySeq_iterate {f : X → X} {k : ℝ} (hf : IsContractionLS f k) (x : X) :
    CauchySeq fun n => f^[n] x := by
  have hk1 : 0 < 1 - k := sub_pos.2 hf.2.1
  have hlim : Tendsto (fun m => k ^ m / (1 - k) * dist (f x) x) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hf.1 hf.2.1).div_const (1 - k)).mul_const
      (dist (f x) x)
    simpa using this
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨N, fun n hn m hm => ?_⟩
  rcases le_total m n with h | h
  · exact (eq_dagger hf x h).trans_lt (hN m hm)
  · rw [dist_comm]
    exact (eq_dagger hf x h).trans_lt (hN n hn)

/-- LS, p. 1378: the uniqueness argument. Two fixed points of a contraction coincide. -/
theorem contraction_fixedPoint_unique {f : X → X} {k : ℝ} (hf : IsContractionLS f k)
    {x₀ y₀ : X} (hx : f x₀ = x₀) (hy : f y₀ = y₀) : x₀ = y₀ := by
  by_contra hne
  have hpos : 0 < dist x₀ y₀ := dist_pos.2 hne
  have := hf.2.2 x₀ y₀
  rw [hx, hy] at this
  nlinarith [hf.2.1]

/-- **Theorem A.1.1 (Contraction Mapping)** (LS, p. 1377). Let `(X, d)` be a nonempty complete
metric space and `f` a contraction. Then `f` has a unique fixed point `x₀`, and for every `x`
the iterates `xₙ = fⁿ(x)` converge to `x₀`. The proof follows the book: the iterates are Cauchy
by (†), their limit is fixed by continuity, and fixed points are unique. -/
theorem theorem_A_1_1 [CompleteSpace X] [Nonempty X] {f : X → X} {k : ℝ}
    (hf : IsContractionLS f k) :
    ∃ x₀, f x₀ = x₀ ∧ (∀ y₀, f y₀ = y₀ → y₀ = x₀) ∧
      ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 x₀) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete (lsfa_cauchySeq_iterate hf x)
  have hfix : f x₀ = x₀ := by
    have h1 : Tendsto (fun n => f (f^[n] x)) atTop (𝓝 (f x₀)) :=
      (hf.continuous.tendsto x₀).comp hx₀
    have h2 : Tendsto (fun n => f (f^[n] x)) atTop (𝓝 x₀) := by
      have := hx₀.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Function.iterate_succ_apply'] using this
    exact tendsto_nhds_unique h1 h2
  refine ⟨x₀, hfix, fun y₀ hy => contraction_fixedPoint_unique hf hy hfix, fun y => ?_⟩
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete (lsfa_cauchySeq_iterate hf y)
  have hyfix : f y₀ = y₀ := by
    have h1 : Tendsto (fun n => f (f^[n] y)) atTop (𝓝 (f y₀)) :=
      (hf.continuous.tendsto y₀).comp hy₀
    have h2 : Tendsto (fun n => f (f^[n] y)) atTop (𝓝 y₀) := by
      have := hy₀.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Function.iterate_succ_apply'] using this
    exact tendsto_nhds_unique h1 h2
  rwa [contraction_fixedPoint_unique hf hyfix hfix] at hy₀

/-- Theorem A.1.1 with the a-priori error bound (Mathlib): `d(xₙ, x₀) ≤ kⁿ/(1 − k) d(x₁, x)`. -/
theorem theorem_A_1_1_rate [CompleteSpace X] [Nonempty X] {f : X → X} {k : ℝ}
    (hf : IsContractionLS f k) {x₀ : X} (hx₀ : f x₀ = x₀) (x : X) (n : ℕ) :
    dist (f^[n] x) x₀ ≤ k ^ n / (1 - k) * dist (f x) x := by
  have hc := (isContractionLS_iff hf.1).1 hf
  have hfp : x₀ = ContractingWith.fixedPoint f hc :=
    ContractingWith.fixedPoint_unique hc hx₀
  have := hc.apriori_dist_iterate_fixedPoint_le x n
  rw [← hfp] at this
  convert this using 1
  rw [dist_comm]
  change k ^ n / (1 - k) * dist x (f x) = dist x (f x) * k ^ n / (1 - k)
  ring

end LS.FunctionalAnalysis
