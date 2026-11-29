import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import MathematicalPreliminaries.Blackwell
import DeterministicDP.BoundedReturns
import MathematicalPreliminaries.L1Incomplete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DeterministicDP.Concavity
import Mathlib.Order.Filter.AtTopBot.Basic
import AdditionalApplications.ContinuationValues
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Metric spaces, sequences and operators

LS, Appendix A.1, pp. 1373–1377: Definitions A.1.1–A.1.6, Examples A.1–A.4 and A.6, Lemma A.1.1
and the list of complete spaces on p. 1376.

Mathlib's `MetricSpace` is the book's metric space, and its Cauchy sequences, limits,
completeness and continuity are the book's; the theorems here record the equivalences.

* `def_A_1_1`: the axioms M1–M4.
* `example_A_1`–`example_A_4`: `ℓᵖ[0, ∞)`, `ℓ^∞[0, ∞)` and their two-sided versions (indexed
  by `ℤ`), as sequences of complex numbers: membership, the distance formulas and completeness.
* `example_A_6`: `C[0, T]` with the sup distance is complete.
* `def_A_1_2`, `def_A_1_3`, `def_A_1_4`, `def_A_1_6`: Cauchy sequences, convergence,
  completeness and continuity in the book's `ε`–`N` and `ε`–`δ` form.
* `lemma_A_1_1`: a convergent sequence is Cauchy.

The two-sided spaces of Examples A.3–A.4 are `lp` over the index type `ℤ`; the book takes
`1 ≤ p < ∞` in Examples A.1 and A.3, which is the hypothesis `p ≠ ∞` with `[Fact (1 ≤ p)]`.
-/

open Filter Topology ENNReal

namespace LS.FunctionalAnalysis

/-- **Definition A.1.1** (LS, p. 1373): a metric satisfies M1 (positivity), M2 (strict
positivity), M3 (symmetry) and M4 (the triangle inequality, in the book's order of the points). -/
theorem def_A_1_1 {X : Type*} [MetricSpace X] (x y z : X) :
    0 ≤ dist x y ∧ (dist x y = 0 ↔ x = y) ∧ dist x y = dist y x ∧
      dist x y ≤ dist x z + dist z y :=
  ⟨dist_nonneg, dist_eq_zero, dist_comm x y, dist_triangle x z y⟩

/-- **Example A.1** (LS, p. 1373): for `1 ≤ p < ∞`, a complex sequence lies in `ℓᵖ[0, ∞)` iff
`∑ |x_t|ᵖ` converges. -/
theorem example_A_1_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : ℕ → ℂ) :
    Memℓp x p ↔ Summable fun t => ‖x t‖ ^ p.toReal := by
  have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  exact memℓp_gen_iff (ENNReal.toReal_pos (by positivity) hp)

/-- **Example A.1** (LS, p. 1373): on `ℓᵖ[0, ∞)`, `1 ≤ p < ∞`, the distance is
`d_p(x, y) = (∑ |x_t − y_t|ᵖ)^{1/p}`, and the space is complete (p. 1376). -/
theorem example_A_1 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (∀ x y : lp (fun _ : ℕ => ℂ) p,
      dist x y = (∑' t, ‖x t - y t‖ ^ p.toReal) ^ (1 / p.toReal)) ∧
      CompleteSpace (lp (fun _ : ℕ => ℂ) p) := by
  have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  refine ⟨fun x y => ?_, inferInstance⟩
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (ENNReal.toReal_pos (by positivity) hp)]
  rfl

/-- **Example A.2** (LS, p. 1373): `ℓ^∞[0, ∞)` is the set of bounded sequences, with distance
`d_∞(x, y) = sup_t |x_t − y_t|`; it is complete (p. 1376). -/
theorem example_A_2 :
    (∀ x : ℕ → ℂ, Memℓp x ∞ ↔ BddAbove (Set.range fun t => ‖x t‖)) ∧
      (∀ x y : lp (fun _ : ℕ => ℂ) ∞, dist x y = ⨆ t, ‖x t - y t‖) ∧
      CompleteSpace (lp (fun _ : ℕ => ℂ) ∞) :=
  ⟨fun _ => memℓp_infty_iff, fun x y => by rw [dist_eq_norm, lp.norm_eq_ciSup]; rfl,
    inferInstance⟩

/-- **Example A.3** (LS, p. 1373): the two-sided space `ℓᵖ(−∞, ∞)`, `1 ≤ p < ∞`: membership
is `∑_{t ∈ ℤ} |x_t|ᵖ < ∞`, the distance is `(∑_{t ∈ ℤ} |x_t − y_t|ᵖ)^{1/p}`, and the space is
complete. -/
theorem example_A_3 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (∀ x : ℤ → ℂ, Memℓp x p ↔ Summable fun t => ‖x t‖ ^ p.toReal) ∧
      (∀ x y : lp (fun _ : ℤ => ℂ) p,
        dist x y = (∑' t, ‖x t - y t‖ ^ p.toReal) ^ (1 / p.toReal)) ∧
      CompleteSpace (lp (fun _ : ℤ => ℂ) p) := by
  have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp
  refine ⟨fun _ => memℓp_gen_iff hp0, fun x y => ?_, inferInstance⟩
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow hp0]
  rfl

/-- **Example A.4** (LS, p. 1374): the two-sided bounded sequences `ℓ^∞(−∞, ∞)` with
`d_∞(x, y) = sup_t |x_t − y_t|`, a complete space. -/
theorem example_A_4 :
    (∀ x : ℤ → ℂ, Memℓp x ∞ ↔ BddAbove (Set.range fun t => ‖x t‖)) ∧
      (∀ x y : lp (fun _ : ℤ => ℂ) ∞, dist x y = ⨆ t, ‖x t - y t‖) ∧
      CompleteSpace (lp (fun _ : ℤ => ℂ) ∞) :=
  ⟨fun _ => memℓp_infty_iff, fun x y => by rw [dist_eq_norm, lp.norm_eq_ciSup]; rfl,
    inferInstance⟩

/-- **Example A.6** (LS, p. 1374, and the list on p. 1376): `C[0, T]` with
`d_∞(x, y) = sup_{0 ≤ t ≤ T} |x(t) − y(t)|` is a complete metric space; `d_∞` is the least bound
of `|x(t) − y(t)|`. -/
theorem example_A_6 (T : ℝ) :
    CompleteSpace C(Set.Icc 0 T, ℝ) ∧
      ∀ (x y : C(Set.Icc 0 T, ℝ)) (C : ℝ), 0 ≤ C →
        (dist x y ≤ C ↔ ∀ t, |x t - y t| ≤ C) := by
  refine ⟨inferInstance, fun x y C hC => ?_⟩
  rw [ContinuousMap.dist_le hC]
  simp only [Real.dist_eq]

variable {X : Type*} [MetricSpace X]

/-- **Definition A.1.2** (LS, p. 1374): a Cauchy sequence. -/
theorem def_A_1_2 (x : ℕ → X) :
    CauchySeq x ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (x n) (x m) < ε :=
  Metric.cauchySeq_iff

/-- **Definition A.1.3** (LS, p. 1374): convergence to `x₀`. -/
theorem def_A_1_3 (x : ℕ → X) (x₀ : X) :
    Tendsto x atTop (𝓝 x₀) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (x n) x₀ < ε :=
  Metric.tendsto_atTop

/-- **Lemma A.1.1** (LS, p. 1374): a convergent sequence is a Cauchy sequence, proved as in the
book with the triangle inequality and `ε/2`. -/
theorem lemma_A_1_1 {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀)) : CauchySeq x := by
  rw [def_A_1_2]
  intro ε hε
  obtain ⟨N, hN⟩ := (def_A_1_3 x x₀).1 hx (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn m hm => ?_⟩
  have h1 := hN n hn
  have h2 := hN m hm
  calc dist (x n) (x m) ≤ dist (x n) x₀ + dist (x m) x₀ := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Definition A.1.4** (LS, p. 1376): a metric space is complete iff every Cauchy sequence
converges to a point of the space. -/
theorem def_A_1_4 :
    CompleteSpace X ↔ ∀ x : ℕ → X, CauchySeq x → ∃ x₀, Tendsto x atTop (𝓝 x₀) :=
  ⟨fun _ _ hx => cauchySeq_tendsto_of_complete hx, fun h => Metric.complete_of_cauchySeq_tendsto h⟩

/-- **Definition A.1.6** (LS, pp. 1376–1377): an operator is continuous at `x₀` iff for every
`ε > 0` there is `δ > 0` with `d(f(x), f(x₀)) < ε` whenever `d(x, x₀) < δ`. -/
theorem def_A_1_6 (f : X → X) (x₀ : X) :
    ContinuousAt f x₀ ↔ ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ → dist (f x) (f x₀) < ε :=
  Metric.continuousAt_iff.trans (by simp only [gt_iff_lt])

end LS.FunctionalAnalysis

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Blackwell's sufficient conditions

LS, Appendix A.1, pp. 1378–1379: Definition A.1.8 and Theorem A.1.2.

Two spaces of functions with the sup distance are used.

* Arbitrary bounded functions `X → ℝ` with SLP's `supDist` (`theorem_A_1_2`, from SLP
  Theorem 3.3 in `RecursiveMethods/MathematicalPreliminaries`).
* Bounded continuous functions `Y →ᵇ ℝ` on any topological space (`theorem_A_1_2_bcf`, from
  `StokeyLucasPrescott.DeterministicDP.blackwell`). With the discrete topology these are all
  the bounded functions, so this form also covers finite and countable state spaces.

The book's discounting condition is required for positive constants `c > 0` only; the case
`c = 0` follows from monotonicity, so the hypotheses are exactly the book's.

* `def_A_1_8`: the pointwise order.
* `blackwell_contractingWith`: monotone and discounting with `β < 1` gives Mathlib's
  `ContractingWith` and Definition A.1.7.
* `blackwell_fixedPoint`: the resulting fixed point theorem on `Y →ᵇ ℝ`: a unique fixed point,
  `‖Tⁿv₀ − v‖ ≤ βⁿ‖v₀ − v‖`, and uniform convergence of `Tⁿv₀`. Later chapters use this form.
-/

open Filter Topology BoundedContinuousFunction

namespace LS.FunctionalAnalysis

/-- **Definition A.1.8** (LS, p. 1378): for functions, `x ≥ y` iff `x(t) ≥ y(t)` at every `t`;
on bounded continuous functions the order is the same. -/
theorem def_A_1_8 {Y : Type*} [TopologicalSpace Y] (x y : Y →ᵇ ℝ) :
    y ≤ x ↔ ∀ t, y t ≤ x t :=
  Iff.rfl

/-- **Theorem A.1.2 (Blackwell's sufficient conditions)** (LS, pp. 1378–1379), on bounded
functions `X → ℝ` with `d_∞(x, y) = supₜ |x(t) − y(t)|`: if `T` is (a) monotone and
(b) discounts, `T(x + c) ≤ T(x) + βc` for every `c > 0`, then
`d_∞(T(x), T(y)) ≤ β d_∞(x, y)`. -/
theorem theorem_A_1_2 {X : Type*} [Nonempty X] {T : (X → ℝ) → (X → ℝ)} {β : ℝ}
    (hmono : ∀ x y, StokeyLucasPrescott.MathematicalPreliminaries.IsBdd x →
      StokeyLucasPrescott.MathematicalPreliminaries.IsBdd y → x ≤ y → T x ≤ T y)
    (hdisc : ∀ x, StokeyLucasPrescott.MathematicalPreliminaries.IsBdd x → ∀ c : ℝ, 0 < c →
      T (fun t => x t + c) ≤ fun t => T x t + β * c)
    {x y : X → ℝ} (hx : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd x)
    (hy : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd y) :
    StokeyLucasPrescott.MathematicalPreliminaries.supDist (T x) (T y) ≤
      β * StokeyLucasPrescott.MathematicalPreliminaries.supDist x y := by
  refine StokeyLucasPrescott.MathematicalPreliminaries.theorem_3_3 hmono (fun f hf a ha => ?_)
    hx hy
  rcases ha.eq_or_lt with rfl | ha
  · intro t
    simp only [add_zero, mul_zero]
    exact le_rfl
  · exact hdisc f hf a ha

variable {Y : Type*} [TopologicalSpace Y]

/-- **Theorem A.1.2** (LS, pp. 1378–1379) on bounded continuous functions `Y →ᵇ ℝ`: a monotone
operator that discounts positive constants satisfies `d_∞(T(x), T(y)) ≤ β d_∞(x, y)`. -/
theorem theorem_A_1_2_bcf {T : (Y →ᵇ ℝ) → (Y →ᵇ ℝ)} {β : ℝ} (hβ : 0 ≤ β)
    (hmono : ∀ x y, x ≤ y → T x ≤ T y)
    (hdisc : ∀ x (c : ℝ), 0 < c → T (x + const Y c) ≤ T x + const Y (β * c)) (x y : Y →ᵇ ℝ) :
    dist (T x) (T y) ≤ β * dist x y := by
  refine StokeyLucasPrescott.DeterministicDP.blackwell hβ hmono (fun f a ha => ?_) x y
  rcases ha.eq_or_lt with rfl | ha
  · have h0 : ∀ g : Y →ᵇ ℝ, g + const Y 0 = g := fun g => by ext; simp
    rw [h0, mul_zero, h0]
  · exact hdisc f a ha

/-- Theorem A.1.2: with `β < 1`, `T` is a contraction with modulus `β` (Definition A.1.7 and
Mathlib's `ContractingWith`). -/
theorem blackwell_contractingWith {T : (Y →ᵇ ℝ) → (Y →ᵇ ℝ)} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hmono : ∀ x y, x ≤ y → T x ≤ T y)
    (hdisc : ∀ x (c : ℝ), 0 < c → T (x + const Y c) ≤ T x + const Y (β * c)) :
    IsContractionLS T β ∧ ContractingWith ⟨β, hβ⟩ T := by
  have h : IsContractionLS T β := ⟨hβ, hβ1, theorem_A_1_2_bcf hβ hmono hdisc⟩
  exact ⟨h, (isContractionLS_iff hβ).1 h⟩

/-- Blackwell's conditions with Theorem A.1.1 on `Y →ᵇ ℝ`: `T` has a unique fixed point `v`,
`d_∞(Tⁿv₀, v) ≤ βⁿ d_∞(v₀, v)`, and `Tⁿv₀ → v` uniformly, for every `v₀`. -/
theorem blackwell_fixedPoint {T : (Y →ᵇ ℝ) → (Y →ᵇ ℝ)} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hmono : ∀ x y, x ≤ y → T x ≤ T y)
    (hdisc : ∀ x (c : ℝ), 0 < c → T (x + const Y c) ≤ T x + const Y (β * c)) :
    ∃ v, T v = v ∧ (∀ w, T w = w → w = v) ∧
      (∀ v₀ (n : ℕ), dist (T^[n] v₀) v ≤ β ^ n * dist v₀ v) ∧
      ∀ v₀, TendstoUniformly (fun n => ⇑(T^[n] v₀)) v atTop := by
  obtain ⟨h, -⟩ := blackwell_contractingWith hβ hβ1 hmono hdisc
  obtain ⟨v, hv, huniq, hlim⟩ := theorem_A_1_1 h
  refine ⟨v, hv, huniq, fun v₀ n => ?_, fun v₀ =>
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim v₀)⟩
  have := h.dist_iterate n v₀ v
  rwa [Function.iterate_fixed hv] at this

end LS.FunctionalAnalysis

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# `C[a, b]` with the `Lᵖ` distance

LS, Appendix A.1, Example A.5 (p. 1374) and the list of incomplete spaces on p. 1376.

`distLp p hab x y = (∫ₐᵇ |x(t) − y(t)|ᵖ dt)^{1/p}` on `C[a, b]` (the book's `C[0, T]` is
`a = 0`, `b = T`). Functions in `C[a, b]` are continuous maps on the subtype `Icc a b`;
integrals use their continuous extension `ext` to `ℝ` from SLP
(`RecursiveMethods/MathematicalPreliminaries`). For continuous integrands the Lebesgue
integral used here is the book's Riemann integral.

* `example_A_5`: for `1 ≤ p` and `a < b`, `distLp p` is a metric (SLP's `IsMetric`). The
  triangle inequality is Minkowski's inequality (Mathlib's `eLpNorm'_add_le`); strict
  positivity uses continuity.
* `not_isComplete_distLp`: for `1 ≤ p` and `a < b`, `(C[a, b], d_p)` is not complete. The
  ramps `sₙ` rising from `0` to `1` at the midpoint are `d_p`-Cauchy (`isCauchy_distLp_ramp`),
  and a `d_p` limit would be an `L¹` limit (`lsfa_converges_l1_of_distLp`, by
  `u ≤ ε + ε^{1−p} uᵖ`), which SLP shows is `0` left of the midpoint and `1` right of it.

Departures: the book does not restrict `p` in Example A.5; `p ≥ 1` (as in its list on p. 1376)
is needed for the triangle inequality, and `T > 0` for strict positivity (on `C[0, 0]` every
`d_p` distance is zero). The book's own argument for incompleteness (the sequence `tⁿ`) fails,
see `LSFunctionalAnalysis.PowerSequence`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

namespace LS.FunctionalAnalysis

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- LS, Example A.5, p. 1374: `d_p(x, y) = (∫ₐᵇ |x(t) − y(t)|ᵖ dt)^{1/p}` on `C[a, b]`. -/
noncomputable def distLp (p : ℝ) {a b : ℝ} (hab : a ≤ b) (x y : C(Icc a b, ℝ)) : ℝ :=
  (∫ t in a..b, |ext hab x t - ext hab y t| ^ p) ^ (1 / p)

/-- For a continuous `h`, `(∫ₐᵇ |h|ᵖ)^{1/p}` is the (finite) `Lᵖ` seminorm `eLpNorm'` of `h`
on `(a, b]`. -/
theorem lsfa_integral_rpow_eq_eLpNorm' {p : ℝ} (hp : 0 < p) {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ t in a..b, |h t| ^ p) ^ (1 / p) = (eLpNorm' h p (volume.restrict (Ioc a b))).toReal ∧
      eLpNorm' h p (volume.restrict (Ioc a b)) ≠ ⊤ := by
  have hc : Continuous fun t => |h t| ^ p := hh.abs.rpow_const fun _ => Or.inr hp.le
  have hint : IntegrableOn (fun t => |h t| ^ p) (Ioc a b) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlin : ∫⁻ t, ‖h t‖ₑ ^ p ∂(volume.restrict (Ioc a b)) =
      ENNReal.ofReal (∫ t in Ioc a b, |h t| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t => Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun t => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [intervalIntegral.integral_of_le hab, eLpNorm', hlin]
  refine ⟨?_, ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (integral_nonneg fun t => Real.rpow_nonneg (abs_nonneg _) p)]

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- **Example A.5** (LS, p. 1374): for `1 ≤ p` and `a < b`, `d_p` is a metric on `C[a, b]`. -/
theorem example_A_5 {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b) :
    IsMetric (distLp p hab.le) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hcont : ∀ x y : C(Icc a b, ℝ), Continuous fun t => ext hab.le x t - ext hab.le y t :=
    fun x y => (continuous_ext hab.le x).sub (continuous_ext hab.le y)
  have hInn : ∀ x y : C(Icc a b, ℝ),
      0 ≤ ∫ t in a..b, |ext hab.le x t - ext hab.le y t| ^ p := fun x y =>
    intervalIntegral.integral_nonneg hab.le fun t _ => Real.rpow_nonneg (abs_nonneg _) p
  refine ⟨fun x y => Real.rpow_nonneg (hInn x y) _, fun x y => ⟨fun h => ?_, ?_⟩,
    fun x y => ?_, fun x y z => ?_⟩
  · -- strict positivity
    have hI : ∫ t in a..b, |ext hab.le x t - ext hab.le y t| ^ p = 0 :=
      (Real.rpow_eq_zero (hInn x y) (by positivity)).1 h
    by_contra hne
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hne
    have hpos := integral_pos_of_pos ((hcont x y).abs.rpow_const fun _ => Or.inr hp0.le) hab
      (fun s _ => Real.rpow_nonneg (abs_nonneg _) p) t.2 (by
        rw [ext_of_mem hab.le x t.2, ext_of_mem hab.le y t.2]
        exact Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 ht)) p)
    linarith
  · rintro rfl
    simp only [distLp, sub_self, abs_zero, Real.zero_rpow hp0.ne', intervalIntegral.integral_zero]
    exact Real.zero_rpow (by positivity)
  · unfold distLp
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [abs_sub_comm]
  · -- the triangle inequality is Minkowski's
    set μ := volume.restrict (Ioc a b)
    obtain ⟨exz, hxz⟩ := lsfa_integral_rpow_eq_eLpNorm' hp0 hab.le (hcont x z)
    obtain ⟨exy, hxy⟩ := lsfa_integral_rpow_eq_eLpNorm' hp0 hab.le (hcont x y)
    obtain ⟨eyz, hyz⟩ := lsfa_integral_rpow_eq_eLpNorm' hp0 hab.le (hcont y z)
    simp only [distLp]
    rw [exz, exy, eyz, ← ENNReal.toReal_add hxy hyz]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hxy, hyz⟩) ?_
    have hsum : (fun t => ext hab.le x t - ext hab.le z t) =
        (fun t => ext hab.le x t - ext hab.le y t) + fun t => ext hab.le y t - ext hab.le z t := by
      funext t
      simp only [Pi.add_apply]
      ring
    rw [hsum]
    exact eLpNorm'_add_le (hcont x y).aestronglyMeasurable (hcont y z).aestronglyMeasurable hp

/-- For `p ≥ 1`, `ε > 0` and `u ≥ 0`: `u ≤ ε + ε^{1−p} uᵖ`. -/
theorem lsfa_le_eps_add_rpow {p ε u : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) (hu : 0 ≤ u) :
    u ≤ ε + ε ^ (1 - p) * u ^ p := by
  rcases le_or_gt u ε with h | h
  · have := mul_nonneg (Real.rpow_nonneg hε.le (1 - p)) (Real.rpow_nonneg hu p)
    linarith
  · have hu0 : 0 < u := hε.trans h
    have h1 : u ^ p = u * u ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hu0, Real.rpow_one]
    have h2 : ε ^ (p - 1) ≤ u ^ (p - 1) := Real.rpow_le_rpow hε.le h.le (by linarith)
    have h3 : ε ^ (1 - p) * ε ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hε, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
    have h4 : u ≤ ε ^ (1 - p) * u ^ p := by
      calc u = u * (ε ^ (1 - p) * ε ^ (p - 1)) := by rw [h3, mul_one]
        _ ≤ u * (ε ^ (1 - p) * u ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hε.le _)) hu
        _ = ε ^ (1 - p) * u ^ p := by rw [h1]; ring
    linarith

/-- `∫ₐᵇ |h| ≤ ε(b − a) + ε^{1−p} ∫ₐᵇ |h|ᵖ` for continuous `h`, `p ≥ 1`, `ε > 0`. -/
theorem lsfa_integral_abs_le {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ t in a..b, |h t| ≤ ε * (b - a) + ε ^ (1 - p) * ∫ t in a..b, |h t| ^ p := by
  have hc : Continuous fun t => |h t| ^ p :=
    hh.abs.rpow_const fun _ => Or.inr (lt_of_lt_of_le one_pos hp).le
  have hc2 : Continuous fun t => ε + ε ^ (1 - p) * |h t| ^ p :=
    continuous_const.add (continuous_const.mul hc)
  have hle := intervalIntegral.integral_mono_on (μ := volume) hab
    (hh.abs.intervalIntegrable a b) (hc2.intervalIntegrable a b)
    fun t _ => lsfa_le_eps_add_rpow hp hε (abs_nonneg (h t))
  rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
    ((hc.intervalIntegrable a b).const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hle
  linarith

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- The ramps `sₙ` of SLP form a `d_p`-Cauchy sequence, `p ≥ 1`: `|sₙ − s_k| ≤ 1`, so
`d_p(sₙ, s_k)ᵖ ≤ ∫ |sₙ − s_k|`, and the ramps are `L¹`-Cauchy. -/
theorem isCauchy_distLp_ramp {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a ≤ b) :
    IsCauchy (distLp p hab) (stepRamp a b) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  intro ε hε
  obtain ⟨N, hN⟩ := isCauchy_stepRamp hab (ε ^ p) (Real.rpow_pos_of_pos hε p)
  refine ⟨N, fun n hn k hk => ?_⟩
  have hl1 : l1 hab (stepRamp a b n - stepRamp a b k) < ε ^ p := hN n hn k hk
  have hcont : Continuous fun t => ext hab (stepRamp a b n) t - ext hab (stepRamp a b k) t :=
    (continuous_ext hab _).sub (continuous_ext hab _)
  have hle : ∫ t in a..b, |ext hab (stepRamp a b n) t - ext hab (stepRamp a b k) t| ^ p ≤
      l1 hab (stepRamp a b n - stepRamp a b k) := by
    unfold l1
    refine intervalIntegral.integral_mono_on hab
      ((hcont.abs.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable a b)
      ((continuous_ext hab _).abs.intervalIntegrable a b) fun t ht => ?_
    rw [ext_sub, ext_of_mem hab _ ht, ext_of_mem hab _ ht]
    have h1 := stepRamp_nonneg n ⟨t, ht⟩
    have h2 := stepRamp_le_one n ⟨t, ht⟩
    have h3 := stepRamp_nonneg k ⟨t, ht⟩
    have h4 := stepRamp_le_one k ⟨t, ht⟩
    exact Real.rpow_le_self_of_le_one (abs_nonneg _) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
      hp
  have hI0 : 0 ≤ ∫ t in a..b, |ext hab (stepRamp a b n) t - ext hab (stepRamp a b k) t| ^ p :=
    intervalIntegral.integral_nonneg hab fun t _ => Real.rpow_nonneg (abs_nonneg _) p
  calc distLp p hab (stepRamp a b n) (stepRamp a b k)
      ≤ (l1 hab (stepRamp a b n - stepRamp a b k)) ^ (1 / p) :=
        Real.rpow_le_rpow hI0 hle (by positivity)
    _ < (ε ^ p) ^ (1 / p) :=
        Real.rpow_lt_rpow (l1_nonneg hab _) hl1 (by positivity)
    _ = ε := by rw [one_div, Real.rpow_rpow_inv hε.le hp0.ne']

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- A `d_p` limit (`p ≥ 1`) of continuous functions on `[a, b]`, `a < b`, is an `L¹` limit. -/
theorem lsfa_converges_l1_of_distLp {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b)
    {x : ℕ → C(Icc a b, ℝ)} {g : C(Icc a b, ℝ)} (hg : Converges (distLp p hab.le) x g) :
    Converges (fun u v : C(Icc a b, ℝ) => l1 hab.le (u - v)) x g := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  intro ε hε
  have hba : 0 < b - a := sub_pos.2 hab
  set η := ε / (2 * (b - a)) with hη_def
  have hη : 0 < η := by positivity
  have hηp : 0 < η ^ (1 - p) := Real.rpow_pos_of_pos hη _
  set c := ε / 2 / η ^ (1 - p) with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨N, hN⟩ := hg (c ^ (1 / p)) (Real.rpow_pos_of_pos hc _)
  refine ⟨N, fun n hn => ?_⟩
  have hcont : Continuous fun t => ext hab.le (x n) t - ext hab.le g t :=
    (continuous_ext hab.le _).sub (continuous_ext hab.le _)
  have hI0 : 0 ≤ ∫ t in a..b, |ext hab.le (x n) t - ext hab.le g t| ^ p :=
    intervalIntegral.integral_nonneg hab.le fun t _ => Real.rpow_nonneg (abs_nonneg _) p
  have hIc : ∫ t in a..b, |ext hab.le (x n) t - ext hab.le g t| ^ p < c :=
    (Real.rpow_lt_rpow_iff hI0 hc.le (by positivity)).1 (hN n hn)
  have hmain := lsfa_integral_abs_le hp hη hab.le hcont
  have h1 : η * (b - a) = ε / 2 := by rw [hη_def]; field_simp
  have h2 : η ^ (1 - p) * ∫ t in a..b, |ext hab.le (x n) t - ext hab.le g t| ^ p < ε / 2 := by
    calc _ < η ^ (1 - p) * c := mul_lt_mul_of_pos_left hIc hηp
      _ = ε / 2 := by rw [hc_def]; field_simp
  change l1 hab.le (x n - g) < ε
  unfold l1
  simp only [ext_sub]
  linarith

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- LS, p. 1376: for `1 ≤ p < ∞`, `(C[a, b], d_p)` is **not complete** (`a < b`; the book's
`C[0, T]`). -/
theorem not_isComplete_distLp {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b) :
    ¬ IsCompleteFor (distLp p hab.le) := by
  intro hc
  obtain ⟨g, hg⟩ := hc _ (isCauchy_distLp_ramp hp hab.le)
  have hg1 := lsfa_converges_l1_of_distLp hp hab hg
  set m := (a + b) / 2 with hm
  have hcont := (continuous_ext hab.le g).tendsto m
  have h0 : ext hab.le g m = 0 := by
    have hl : Tendsto (ext hab.le g) (𝓝[<] m) (𝓝 (ext hab.le g m)) :=
      hcont.mono_left nhdsWithin_le_nhds
    have hl0 : Tendsto (ext hab.le g) (𝓝[<] m) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show a < m by linarith)] with t ht
      exact (limit_eq_zero_left hab hg1 ht.1.le ht.2).symm
    exact tendsto_nhds_unique hl hl0
  have h1 : ext hab.le g m = 1 := by
    have hl : Tendsto (ext hab.le g) (𝓝[>] m) (𝓝 (ext hab.le g m)) :=
      hcont.mono_left nhdsWithin_le_nhds
    have hl1 : Tendsto (ext hab.le g) (𝓝[>] m) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show m < b by linarith)] with t ht
      exact (limit_eq_one_right hab hg1 ht.1 ht.2.le).symm
    exact tendsto_nhds_unique hl hl1
  rw [h0] at h1
  exact zero_ne_one h1

end LS.FunctionalAnalysis

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The sequence `tⁿ` in `C[0, 1]`

LS, Appendix A.1, pp. 1375–1376: the two examples illustrating Cauchy sequences.

* `eq_d2_powSeq`: `d₂(tⁿ, tᵐ)² = 1/(2n + 1) + 1/(2m + 1) − 2/(m + n + 1)`, as printed.
* `powSeq_isCauchy_d2`: `{tⁿ}` is Cauchy in `(C[0, 1], d₂)`, as the book says.
* `powSeq_tendsto_pointwise`, `not_exists_continuous_pointwise_limit`: `tⁿ` converges pointwise
  to `x₀ = 1_{t = 1}`, which is not continuous.
* **Correction.** `powSeq_converges_zero_d2`, `powSeq_d2_limit_eq_zero`: in `(C[0, 1], d₂)` the
  sequence converges to the zero function, `d₂(tⁿ, 0) = (2n + 1)^{−1/2} → 0`, which is
  continuous. The book's conclusion that the limit "does not belong to" the space, and that this
  example shows `(C[0, 1], d₂)` incomplete, is wrong: the `d₂` limit is not the pointwise limit.
  The space is nevertheless incomplete (`LSFunctionalAnalysis.not_isComplete_distLp`).
* `iSup_dist_powSeq`: for each `m`, `sup_n sup_t |tⁿ − tᵐ| = 1`, as printed;
  `powSeq_not_cauchySeq`: `{tⁿ}` is not Cauchy in `(C[0, 1], d_∞)`, since
  `d_∞(t^N, t^{2N}) ≥ 1/4` for every `N ≥ 1`.
* **Correction.** `powSeq_sup_ne_lim`: the parenthetical chain on p. 1375 replaces `sup_n` by
  `lim_n` for fixed `t`; these differ (`m = 3`, `t = 1/2`: the `n = 1` term is `3/8`, the limit
  `1/8`). Only the final value `1` is right.
-/

open Set Filter Topology MeasureTheory intervalIntegral

namespace LS.FunctionalAnalysis

/-- LS, p. 1375: the functions `xₙ(t) = tⁿ` in `C[0, 1]`. -/
def powSeq (n : ℕ) : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t => (t : ℝ) ^ n, by fun_prop⟩

theorem powSeq_apply (n : ℕ) (t : Icc (0 : ℝ) 1) : powSeq n t = (t : ℝ) ^ n := rfl

open StokeyLucasPrescott.MathematicalPreliminaries in
theorem lsfa_ext_powSeq (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ext zero_le_one (powSeq n) t = t ^ n := by
  rw [ext_of_mem zero_le_one _ ht]
  rfl

/-- `∫₀¹ tᵏ dt = 1/(k + 1)`. -/
theorem lsfa_integral_pow_01 (k : ℕ) : ∫ t in (0 : ℝ)..1, t ^ k = 1 / (k + 1) := by
  rw [integral_pow]
  simp

/-- `(I^{1/2})² = I` for `I ≥ 0`. -/
theorem lsfa_rpow_half_sq {I : ℝ} (hI : 0 ≤ I) : (I ^ (1 / 2 : ℝ)) ^ 2 = I := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- LS, p. 1375: `d₂(tᵐ, tⁿ)² = ∫₀¹ (tⁿ − tᵐ)² dt = 1/(2n + 1) + 1/(2m + 1) − 2/(m + n + 1)`. -/
theorem eq_d2_powSeq (n m : ℕ) :
    distLp 2 zero_le_one (powSeq n) (powSeq m) ^ 2 =
      1 / (2 * n + 1) + 1 / (2 * m + 1) - 2 / (m + n + 1) := by
  have hI : ∫ t in (0 : ℝ)..1, |ext zero_le_one (powSeq n) t - ext zero_le_one (powSeq m) t| ^
      (2 : ℝ) = ∫ t in (0 : ℝ)..1, (t ^ (2 * n) - 2 * t ^ (n + m) + t ^ (2 * m)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [lsfa_ext_powSeq n ht, lsfa_ext_powSeq m ht, Real.rpow_two, sq_abs]
    ring
  have hc : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => t ^ k) volume 0 1 :=
    fun k => (continuous_pow k).intervalIntegrable 0 1
  have hval : ∫ t in (0 : ℝ)..1, (t ^ (2 * n) - 2 * t ^ (n + m) + t ^ (2 * m)) =
      1 / (2 * n + 1) + 1 / (2 * m + 1) - 2 / (m + n + 1) := by
    rw [intervalIntegral.integral_add ((hc _).sub ((hc _).const_mul 2)) (hc _),
      intervalIntegral.integral_sub (hc _) ((hc _).const_mul 2),
      intervalIntegral.integral_const_mul, lsfa_integral_pow_01, lsfa_integral_pow_01,
      lsfa_integral_pow_01]
    push_cast
    ring
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1,
      |ext zero_le_one (powSeq n) t - ext zero_le_one (powSeq m) t| ^ (2 : ℝ) :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold distLp
  rw [lsfa_rpow_half_sq hnn, hI, hval]

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- `d₂(tⁿ, 0)² = 1/(2n + 1)`. -/
theorem lsfa_d2_powSeq_zero (n : ℕ) :
    distLp 2 zero_le_one (powSeq n) 0 ^ 2 = 1 / (2 * n + 1) := by
  have hI : ∫ t in (0 : ℝ)..1, |ext zero_le_one (powSeq n) t - ext zero_le_one 0 t| ^ (2 : ℝ) =
      ∫ t in (0 : ℝ)..1, t ^ (2 * n) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [lsfa_ext_powSeq n ht, ext_of_mem zero_le_one _ ht, Real.rpow_two, sq_abs]
    simp only [ContinuousMap.zero_apply, sub_zero]
    ring
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1,
      |ext zero_le_one (powSeq n) t - ext zero_le_one 0 t| ^ (2 : ℝ) :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold distLp
  rw [lsfa_rpow_half_sq hnn, hI, lsfa_integral_pow_01]
  push_cast
  ring

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- **Correction** (LS, p. 1375): in `(C[0, 1], d₂)` the sequence `tⁿ` converges to the zero
function, a point of the space. -/
theorem powSeq_converges_zero_d2 : Converges (distLp 2 zero_le_one) powSeq 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have hd0 : 0 ≤ distLp 2 zero_le_one (powSeq n) 0 :=
    (example_A_5 (by norm_num) zero_lt_one).nonneg _ _
  have hsq : distLp 2 zero_le_one (powSeq n) 0 ^ 2 < ε ^ 2 := by
    rw [lsfa_d2_powSeq_zero]
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε2] at hN
    nlinarith
  exact (pow_lt_pow_iff_left₀ hd0 hε.le two_ne_zero).1 hsq

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- LS, p. 1375: `{tⁿ}` is a Cauchy sequence in `(C[0, 1], d₂)` (as a convergent sequence,
Lemma A.1.1). -/
theorem powSeq_isCauchy_d2 : IsCauchy (distLp 2 zero_le_one) powSeq :=
  IsCauchy.of_converges (example_A_5 (by norm_num) zero_lt_one) powSeq_converges_zero_d2

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- **Correction** (LS, p. 1375): every `d₂` limit of `tⁿ` is the zero function, so the
example does not exhibit a Cauchy sequence without a limit in `(C[0, 1], d₂)`. -/
theorem powSeq_d2_limit_eq_zero {x : C(Icc (0 : ℝ) 1, ℝ)}
    (hx : Converges (distLp 2 zero_le_one) powSeq x) : x = 0 :=
  limit_unique (example_A_5 (by norm_num) zero_lt_one) hx powSeq_converges_zero_d2

/-- LS, p. 1375: `tⁿ` converges pointwise on `[0, 1]` to `x₀(t) = 0` for `t < 1`, `x₀(1) = 1`. -/
theorem powSeq_tendsto_pointwise {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 (if t = 1 then 1 else 0)) := by
  split_ifs with h
  · subst h
    simp only [one_pow]
    exact tendsto_const_nhds
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one ht.1 (lt_of_le_of_ne ht.2 h)

/-- LS, p. 1375: the pointwise limit `x₀` is not continuous: no `x ∈ C[0, 1]` equals it. -/
theorem not_exists_continuous_pointwise_limit :
    ¬ ∃ x : C(Icc (0 : ℝ) 1, ℝ), ∀ t, x t = if (t : ℝ) = 1 then 1 else 0 := by
  rintro ⟨x, hx⟩
  set s : ℕ → Icc (0 : ℝ) 1 := fun k => ⟨1 - 1 / ((k : ℝ) + 2), by
    constructor
    · have : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith
    · have : 0 ≤ 1 / ((k : ℝ) + 2) := by positivity
      linarith⟩
  have hs : Tendsto s atTop (𝓝 ⟨1, by norm_num⟩) := by
    rw [tendsto_subtype_rng]
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simp only [sub_zero] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, s]
    ring_nf
  have hlim := (x.continuous.tendsto _).comp hs
  have h1 : x ⟨1, by norm_num⟩ = 1 := by rw [hx]; simp
  have h0 : ∀ k, (x ∘ s) k = 0 := fun k => by
    simp only [Function.comp_apply]
    rw [hx]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hne : (1 : ℝ) - 1 / ((k : ℝ) + 2) ≠ 1 := by linarith
    simp only [s, hne, ↓reduceIte]
  have : Tendsto (x ∘ s) atTop (𝓝 0) := tendsto_const_nhds.congr fun k => (h0 k).symm
  have := tendsto_nhds_unique hlim this
  rw [h1] at this
  exact one_ne_zero this

/-- Both `tⁿ` and `tᵐ` lie in `[0, 1]`, so `d_∞(tⁿ, tᵐ) ≤ 1`. -/
theorem lsfa_dist_powSeq_le_one (n m : ℕ) : dist (powSeq n) (powSeq m) ≤ 1 := by
  refine (ContinuousMap.dist_le zero_le_one).2 fun t => ?_
  rw [Real.dist_eq, powSeq_apply, powSeq_apply]
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have a1 := pow_nonneg h0 n
  have a2 := pow_le_one₀ h0 h1 (n := n)
  have a3 := pow_nonneg h0 m
  have a4 := pow_le_one₀ h0 h1 (n := m)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- LS, p. 1375: for fixed `m`, `sup_n sup_{0 ≤ t ≤ 1} |tⁿ − tᵐ| = 1`. -/
theorem iSup_dist_powSeq (m : ℕ) : ⨆ n, dist (powSeq n) (powSeq m) = 1 := by
  have hbdd : BddAbove (range fun n => dist (powSeq n) (powSeq m)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact lsfa_dist_powSeq_le_one n m⟩
  refine le_antisymm (ciSup_le fun n => lsfa_dist_powSeq_le_one n m) ?_
  refine le_of_forall_lt fun c hc => ?_
  have key : ∃ n, c < dist (powSeq n) (powSeq m) := by
    rcases lt_or_ge c 0 with hc0 | hc0
    · exact ⟨0, hc0.trans_le dist_nonneg⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨1, lt_of_lt_of_le hc ?_⟩
      have := ContinuousMap.dist_apply_le_dist (f := powSeq 1) (g := powSeq 0)
        (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)
      rw [powSeq_apply, powSeq_apply, Real.dist_eq] at this
      simpa using this
    · have hε : 0 < 1 - c := by linarith
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hδ0 : 0 < (1 - c) / (2 * m) := by positivity
      have hδ1 : (1 - c) / (2 * m) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hber := one_add_mul_le_pow (a := -((1 - c) / (2 * m))) (by linarith) m
      have e : (m : ℝ) * -((1 - c) / (2 * m)) = -((1 - c) / 2) := by
        field_simp
      rw [e] at hber
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε)
        (show 1 + -((1 - c) / (2 * m)) < 1 by linarith)
      refine ⟨n, ?_⟩
      have ht : 1 + -((1 - c) / (2 * m)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have := ContinuousMap.dist_apply_le_dist (f := powSeq n) (g := powSeq m)
        (⟨_, ht⟩ : Icc (0 : ℝ) 1)
      rw [powSeq_apply, powSeq_apply, Real.dist_eq] at this
      have h2 := neg_abs_le ((1 + -((1 - c) / (2 * m))) ^ n - (1 + -((1 - c) / (2 * m))) ^ m)
      linarith
  obtain ⟨n, hn⟩ := key
  exact hn.trans_le (le_ciSup hbdd n)

/-- LS, p. 1375: `{tⁿ}` is **not** a Cauchy sequence in `(C[0, 1], d_∞)`: at
`t = (1/2)^{1/M}`, `|t^M − t^{2M}| = 1/4`. -/
theorem powSeq_not_cauchySeq : ¬ CauchySeq powSeq := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h (1 / 4) (by norm_num)
  have hM : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / ((N + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have ht1 : (1 / 2 : ℝ) ^ (1 / ((N + 1 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have htM : ((1 / 2 : ℝ) ^ (1 / ((N + 1 : ℕ) : ℝ))) ^ (N + 1) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hM,
      Real.rpow_one]
  have hd := hN (N + 1) (by omega) ((N + 1) * 2) (by omega)
  have := ContinuousMap.dist_apply_le_dist (f := powSeq (N + 1)) (g := powSeq ((N + 1) * 2))
    (⟨_, ht0, ht1⟩ : Icc (0 : ℝ) 1)
  rw [powSeq_apply, powSeq_apply, Real.dist_eq, pow_mul, htM] at this
  norm_num at this
  linarith

/-- **Correction** (LS, p. 1375): for fixed `t`, `sup_n |tⁿ − tᵐ|` is not `lim_n |tⁿ − tᵐ|`.
With `m = 3` and `t = 1/2` the limit is `1/8`, but the `n = 1` term is `3/8`. -/
theorem powSeq_sup_ne_lim :
    Tendsto (fun n : ℕ => |(1 / 2 : ℝ) ^ n - (1 / 2) ^ 3|) atTop (𝓝 (1 / 8)) ∧
      1 / 8 < |(1 / 2 : ℝ) ^ 1 - (1 / 2) ^ 3| := by
  constructor
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).sub_const ((1 / 2 : ℝ) ^ 3)
    have h2 := (continuous_abs.tendsto _).comp h
    have h3 : |(0 : ℝ) - (1 / 2) ^ 3| = 1 / 8 := by
      rw [zero_sub, abs_neg, abs_of_pos (by norm_num)]
      norm_num
    rw [h3] at h2
    exact h2
  · norm_num

end LS.FunctionalAnalysis

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Discounted dynamic programming

LS, Appendix A.2, pp. 1379–1380: the functional equation (A.2.1) and its operator `T`.

**The operator in control form.** `lsBellman U r g β v x = sup_{u ∈ U(x)} [r(x, u) + βv(g(x, u))]`
acts on arbitrary bounded functions, with a nonempty control set `U(x)` and bounded `r`.
* `lsBellman_isBdd`: `T` maps bounded functions to bounded functions.
* `lsBellman_mono`: `T` is monotone.
* `lsBellman_add_const`: `T(v + c) = Tv + βc`.
* `lsBellman_contraction`: `d_∞(Tv, Tw) ≤ β d_∞(v, w)`, by Blackwell (`theorem_A_1_2`).

**Bounded continuous functions.** The book's existence claim, that `T` maps bounded continuous
functions into bounded continuous functions (cited to SLP), is SLP's Theorem 4.6 in
`RecursiveMethods/DeterministicDP`. That theorem is stated in reduced form: the next state is
chosen from a continuous, compact-valued, nonempty correspondence `Γ`, and the return `F(x, x′)`
is bounded and continuous on its graph (Assumptions 4.3–4.4).
* `section_A_2`: `C_b(X)` is complete, and `T` is monotone, discounts and is a contraction. It
  has a unique fixed point `v`, approached at rate `βⁿ` and uniformly by `vⁿ = Tⁿv⁰` from any
  `v⁰`.
* `section_A_2_concave`: if `F` is concave on the graph and the graph is convex, then `T` maps
  concave functions to concave functions (`lsfa_bellman_maps_concave`), so `v` is concave.

The constraint `x′ ≤ g(x, u)` in (A.2.1) is read as part of the choice: the maximum is over
`u` and `x′` jointly. For nondecreasing `v` the best `x′` is `g(x, u)`
(`lsfa_iSup_le_of_monotone`), which is the equality form the book uses in §A.2.1.
-/

open Filter Topology BoundedContinuousFunction

namespace LS.FunctionalAnalysis

variable {X A : Type*}

/-- LS, (A.2.1), p. 1379, in control form: `(Tv)(x) = sup_{u ∈ U(x)} [r(x, u) + βv(g(x, u))]`. -/
noncomputable def lsBellman (U : X → Set A) (r : X → A → ℝ) (g : X → A → X) (β : ℝ)
    (v : X → ℝ) (x : X) : ℝ :=
  ⨆ u : U x, r x u + β * v (g x u)

variable {U : X → Set A} {r : X → A → ℝ} {g : X → A → X} {β : ℝ}

theorem lsfa_bddAbove_lsBellman {M : ℝ} (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M) {v : X → ℝ}
    (hv : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd v) (x : X) :
    BddAbove (Set.range fun u : U x => r x u + β * v (g x u)) := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨M + |β| * K, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 := (le_abs_self _).trans (hr x u u.2)
  have h2 : β * v (g x u) ≤ |β| * K := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg β))
  linarith

/-- LS, p. 1379: `T` maps bounded functions to bounded functions. -/
theorem lsBellman_isBdd (hU : ∀ x, (U x).Nonempty) {M : ℝ} (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M)
    {v : X → ℝ} (hv : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd v) :
    StokeyLucasPrescott.MathematicalPreliminaries.IsBdd (lsBellman U r g β v) := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨M + |β| * K, fun x => ?_⟩
  have := (hU x).to_subtype
  have hterm : ∀ u : U x, |r x u + β * v (g x u)| ≤ M + |β| * K := fun u => by
    refine (abs_add_le _ _).trans (add_le_add (hr x u u.2) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg β)
  unfold lsBellman
  rw [abs_le]
  constructor
  · obtain ⟨u⟩ := (inferInstance : Nonempty (U x))
    have := le_ciSup (f := fun u : U x => r x u + β * v (g x u))
      (lsfa_bddAbove_lsBellman hr ⟨K, hK⟩ x) u
    linarith [(abs_le.1 (hterm u)).1]
  · exact ciSup_le fun u => (abs_le.1 (hterm u)).2

/-- LS, p. 1380: `T` is **monotone**: `v ≥ w` implies `Tv ≥ Tw`. -/
theorem lsBellman_mono {M : ℝ} (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M) (hβ : 0 ≤ β)
    {v w : X → ℝ} (hw : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd w) (hvw : v ≤ w) :
    lsBellman U r g β v ≤ lsBellman U r g β w :=
  fun x => ciSup_mono (lsfa_bddAbove_lsBellman hr hw x) fun _ =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hvw _) hβ)

/-- LS, p. 1380: `T` **discounts**, with equality: `T(v + c) = Tv + βc`. -/
theorem lsBellman_add_const (hU : ∀ x, (U x).Nonempty) {M : ℝ}
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M) {v : X → ℝ}
    (hv : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd v) (c : ℝ) :
    lsBellman U r g β (fun x => v x + c) = fun x => lsBellman U r g β v x + β * c := by
  funext x
  have := (hU x).to_subtype
  unfold lsBellman
  rw [← StokeyLucasPrescott.MathematicalPreliminaries.ciSup_add_const
    (lsfa_bddAbove_lsBellman hr hv x)]
  congr 1
  funext u
  ring

/-- LS, p. 1380: `T` satisfies Blackwell's conditions, so `d_∞(Tv, Tw) ≤ β d_∞(v, w)` on
bounded functions. -/
theorem lsBellman_contraction [Nonempty X] (hU : ∀ x, (U x).Nonempty) {M : ℝ}
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M) (hβ : 0 ≤ β) {v w : X → ℝ}
    (hv : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd v)
    (hw : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd w) :
    StokeyLucasPrescott.MathematicalPreliminaries.supDist (lsBellman U r g β v)
        (lsBellman U r g β w) ≤
      β * StokeyLucasPrescott.MathematicalPreliminaries.supDist v w :=
  theorem_A_1_2 (fun _ _ _ hy hxy => lsBellman_mono hr hβ hy hxy)
    (fun _ hx c _ => (lsBellman_add_const hU hr hx c).le) hv hw

/-- LS, (A.2.1), p. 1379: with the constraint `x′ ≤ y` and `v` nondecreasing, the best `x′` is
`y` itself: `sup_{x′ ≤ y} v(x′) = v(y)`. -/
theorem lsfa_iSup_le_of_monotone {Y : Type*} [Preorder Y] {v : Y → ℝ} (hv : Monotone v)
    (y : Y) : ⨆ x' : {x' // x' ≤ y}, v x' = v y := by
  have : Nonempty {x' // x' ≤ y} := ⟨⟨y, le_rfl⟩⟩
  refine le_antisymm (ciSup_le fun x' => hv x'.2) ?_
  exact le_ciSup (f := fun x' : {x' // x' ≤ y} => v x') ⟨v y, by
    rintro _ ⟨x', rfl⟩; exact hv x'.2⟩ ⟨y, le_rfl⟩

/-- **§A.2** (LS, pp. 1379–1380), via SLP Theorem 4.6. Under SLP's Assumptions 4.3–4.4
(compact-valued continuous feasibility, bounded continuous return, `0 < β < 1`), on the
complete space `C_b(X)` the operator `T` is monotone and discounts, so it is a contraction.
The functional equation `v = Tv` has a unique solution, and the iterates `vⁿ = Tⁿv⁰` converge
to it at rate `βⁿ` and uniformly, from any `v⁰`. -/
theorem section_A_2 {S : Type*} [MetricSpace S] [Nonempty S] {Γ : S → Set S} {F : S × S → ℝ}
    {β : ℝ} (h43 : StokeyLucasPrescott.DeterministicDP.Assumption43 Γ)
    (h44 : StokeyLucasPrescott.DeterministicDP.Assumption44 Γ F β) :
    CompleteSpace (S →ᵇ ℝ) ∧
    (∀ v w : S →ᵇ ℝ, w ≤ v → StokeyLucasPrescott.DeterministicDP.bellman h43 h44 w ≤
      StokeyLucasPrescott.DeterministicDP.bellman h43 h44 v) ∧
    (∀ (v : S →ᵇ ℝ) (c : ℝ), StokeyLucasPrescott.DeterministicDP.bellman h43 h44 (v + const S c) =
      StokeyLucasPrescott.DeterministicDP.bellman h43 h44 v + const S (β * c)) ∧
    IsContractionLS (StokeyLucasPrescott.DeterministicDP.bellman h43 h44) β ∧
    ∃ v : S →ᵇ ℝ, StokeyLucasPrescott.DeterministicDP.bellman h43 h44 v = v ∧
      (∀ w, StokeyLucasPrescott.DeterministicDP.bellman h43 h44 w = w → w = v) ∧
      (∀ v₀ (n : ℕ),
        dist ((StokeyLucasPrescott.DeterministicDP.bellman h43 h44)^[n] v₀) v ≤
          β ^ n * dist v₀ v) ∧
      ∀ v₀, TendstoUniformly
        (fun n => ⇑((StokeyLucasPrescott.DeterministicDP.bellman h43 h44)^[n] v₀)) v atTop := by
  obtain ⟨hβ0, hβ1, hc⟩ := StokeyLucasPrescott.DeterministicDP.bellman_contraction h43 h44
  obtain ⟨v, hv, huniq, hrate, -⟩ := StokeyLucasPrescott.DeterministicDP.theorem_4_6 h43 h44
  refine ⟨inferInstance, fun v w hwv =>
    StokeyLucasPrescott.DeterministicDP.bellman_mono h43 h44 hwv,
    StokeyLucasPrescott.DeterministicDP.bellman_add_const h43 h44, ⟨hβ0.le, hβ1, hc⟩,
    v, hv, huniq, hrate, fun v₀ => ?_⟩
  refine BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => β ^ n * dist v₀ v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (dist v₀ v)
  exact squeeze_zero (fun _ => dist_nonneg) (hrate v₀) hlim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- LS, p. 1380: if `F` is concave on the graph of `Γ` and the graph is convex
(SLP Assumption 4.8), then `T` maps concave functions into concave functions. -/
theorem lsfa_bellman_maps_concave {hS : Convex ℝ S} {Γ : S → Set S} {F : S × S → ℝ} {β : ℝ}
    (h43 : StokeyLucasPrescott.DeterministicDP.Assumption43 Γ)
    (h44 : StokeyLucasPrescott.DeterministicDP.Assumption44 Γ F β)
    (hF : ∀ x y x' y', y ∈ Γ x → y' ∈ Γ x' → ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
      θ * F (x, y) + (1 - θ) * F (x', y') ≤
        F (StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 x x',
          StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 y y'))
    (h48 : StokeyLucasPrescott.DeterministicDP.Assumption48 hS Γ) {f : S →ᵇ ℝ}
    (hf : StokeyLucasPrescott.DeterministicDP.IsConcaveS hS f) :
    StokeyLucasPrescott.DeterministicDP.IsConcaveS hS
      (StokeyLucasPrescott.DeterministicDP.bellman h43 h44 f) := by
  intro x x' θ h0 h1
  obtain ⟨y, hy, hv, -⟩ := StokeyLucasPrescott.DeterministicDP.exists_bellman_argmax h43 h44 f x
  obtain ⟨y', hy', hv', -⟩ :=
    StokeyLucasPrescott.DeterministicDP.exists_bellman_argmax h43 h44 f x'
  obtain ⟨-, -, -, hmax⟩ := StokeyLucasPrescott.DeterministicDP.exists_bellman_argmax h43 h44 f
    (StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 x x')
  have hyθ := h48 x y x' y' hy hy' θ h0 h1
  have hFθ := hF x y x' y' hy hy' θ h0 h1
  have hfc := mul_le_mul_of_nonneg_left (hf y y' θ h0 h1) h44.β_pos.le
  rw [hv, hv']
  refine le_trans ?_ (hmax _ hyθ)
  nlinarith

/-- LS, p. 1380: under the same hypotheses the solution of `v = Tv` is concave. -/
theorem section_A_2_concave [Nonempty S] {hS : Convex ℝ S} {Γ : S → Set S} {F : S × S → ℝ}
    {β : ℝ} (h43 : StokeyLucasPrescott.DeterministicDP.Assumption43 Γ)
    (h44 : StokeyLucasPrescott.DeterministicDP.Assumption44 Γ F β)
    (hF : ∀ x y x' y', y ∈ Γ x → y' ∈ Γ x' → ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
      θ * F (x, y) + (1 - θ) * F (x', y') ≤
        F (StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 x x',
          StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 y y'))
    (h48 : StokeyLucasPrescott.DeterministicDP.Assumption48 hS Γ) {v : S →ᵇ ℝ}
    (hv : StokeyLucasPrescott.DeterministicDP.bellman h43 h44 v = v) :
    StokeyLucasPrescott.DeterministicDP.IsConcaveS hS v :=
  (StokeyLucasPrescott.DeterministicDP.corollary_1
    (S' := {f : S →ᵇ ℝ | StokeyLucasPrescott.DeterministicDP.IsConcaveS hS f})
    (S'' := {f : S →ᵇ ℝ | StokeyLucasPrescott.DeterministicDP.IsConcaveS hS f})
    (StokeyLucasPrescott.DeterministicDP.bellman_contraction h43 h44) hv
    ⟨0, fun x x' θ _ _ => by simp⟩ (StokeyLucasPrescott.DeterministicDP.isClosed_concave hS)
    (fun _ hf => lsfa_bellman_maps_concave h43 h44 hF h48 hf)
    (fun _ hf => lsfa_bellman_maps_concave h43 h44 hF h48 hf)).1

end LS.FunctionalAnalysis

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The policy improvement algorithm

LS, Appendix A.2.1, pp. 1380–1382: the operators `T_μ`, their fixed points `v_μ`, Theorem A.2.1
and the two-step policy improvement (Howard) algorithm.

**Abstract form.** A `PolicySystem` is a family of operators `T_σ` on `X →ᵇ ℝ`, indexed by
policies `σ`, together with an operator `T`. Each `T_σ` is monotone and discounts with a common
`β < 1`. Also `T_σ v ≤ Tv` for every `σ`, and every `v` has a greedy policy `σ` with
`T_σ v = Tv`. This covers the deterministic problem of the text and also stochastic problems and
finite Markov chains, which later chapters need.
* `Tσ_contraction`, `T_contraction`: each `T_σ` and `T` is a contraction (Blackwell).
* `value σ` (`v_σ`): the fixed point of `T_σ`, the limit of `T_σᵏ v₀`; `vstar`: the fixed
  point of `T`.
* `theorem_A_2_1`: if `T_μ̄ v_μ = T v_μ`, then `v_μ̄ ≥ v_μ`; and `v_μ̄ = v_μ` forces the Bellman
  equation `T v_μ = v_μ`.
* `theorem_A_2_1_strict`: if `μ` is not optimal, then `v_μ̄(x) > v_μ(x)` for some `x`.
* `value_le_vstar`, `isOptimal_iff`, `exists_optimal`: `v* ≥ v_σ` for every `σ`, a policy is
  optimal iff `v_σ = v*`, and an optimal policy exists.
* `policyIteration_ge_iterate`, `policyIteration_tendsto`: the algorithm from any `μ₀`
  satisfies `Tᵏ v_{μ₀} ≤ v_{μₖ} ≤ v*`, so `d_∞(v_{μₖ}, v*) ≤ βᵏ d_∞(v_{μ₀}, v*)` and
  `v_{μₖ} → v*`.

**The deterministic problem** (`detSystem`): the state space `X` is discrete, control sets
`U(x)` are finite and nonempty, the return `r` is bounded, and `x′ = g(x, u)`. Here
`T_μ v(x) = r(x, μ(x)) + βv(g(x, μ(x)))` and `Tv(x) = max_{u ∈ U(x)} [r(x, u) + βv(g(x, u))]`.
* `detValue_eq_tsum`: `v_μ(x) = ∑ₜ βᵗ r(xₜ, μ(xₜ))` along `x_{t+1} = g(xₜ, μ(xₜ))`, the value
  of following `μ` forever.

**Correction.** The book says that, for a fixed `μ`, `T_μ` maps bounded continuous functions
into bounded continuous functions. This needs `μ` to be continuous, and a policy attaining
`T(v)` need not be. `lsfa_policyOp_discontinuous` gives a continuous problem, a policy attaining
`T(0)` at every state, and a bounded continuous `w` with `T_μ w` discontinuous. This is why the
abstract form uses `X →ᵇ ℝ` and the deterministic form uses a discrete `X`.
-/

open Filter Topology BoundedContinuousFunction

namespace LS.FunctionalAnalysis

/-- LS, §A.2.1, p. 1381: a family of policy operators `T_σ` and the Bellman operator `T` on
`X →ᵇ ℝ`. -/
structure PolicySystem (X P : Type*) [TopologicalSpace X] where
  /-- The operator `T_σ` of a policy `σ`. -/
  Tσ : P → (X →ᵇ ℝ) → (X →ᵇ ℝ)
  /-- The Bellman operator `T`. -/
  T : (X →ᵇ ℝ) → (X →ᵇ ℝ)
  /-- The discount factor. -/
  β : ℝ
  β_nonneg : 0 ≤ β
  β_lt_one : β < 1
  mono : ∀ σ v w, v ≤ w → Tσ σ v ≤ Tσ σ w
  disc : ∀ σ v (c : ℝ), 0 < c → Tσ σ (v + const X c) ≤ Tσ σ v + const X (β * c)
  le_T : ∀ σ v, Tσ σ v ≤ T v
  greedy : ∀ v, ∃ σ, Tσ σ v = T v

namespace PolicySystem

variable {X P : Type*} [TopologicalSpace X] (S : PolicySystem X P)

/-- `T` is monotone. -/
theorem T_mono {v w : X →ᵇ ℝ} (h : v ≤ w) : S.T v ≤ S.T w := by
  obtain ⟨σ, hσ⟩ := S.greedy v
  rw [← hσ]
  exact (S.mono σ v w h).trans (S.le_T σ w)

/-- `T` discounts. -/
theorem T_disc (v : X →ᵇ ℝ) (c : ℝ) (hc : 0 < c) :
    S.T (v + const X c) ≤ S.T v + const X (S.β * c) := by
  obtain ⟨σ, hσ⟩ := S.greedy (v + const X c)
  rw [← hσ]
  refine (S.disc σ v c hc).trans fun x => ?_
  have : (S.Tσ σ v) x ≤ (S.T v) x := S.le_T σ v x
  change (S.Tσ σ v) x + S.β * c ≤ (S.T v) x + S.β * c
  linarith

/-- LS, p. 1381: each `T_σ` is a contraction (Blackwell's conditions). -/
theorem Tσ_contraction (σ : P) :
    IsContractionLS (S.Tσ σ) S.β ∧ ContractingWith ⟨S.β, S.β_nonneg⟩ (S.Tσ σ) :=
  blackwell_contractingWith S.β_nonneg S.β_lt_one (S.mono σ) (S.disc σ)

/-- `T` is a contraction. -/
theorem T_contraction : IsContractionLS S.T S.β ∧ ContractingWith ⟨S.β, S.β_nonneg⟩ S.T :=
  blackwell_contractingWith S.β_nonneg S.β_lt_one (fun _ _ h => S.T_mono h) S.T_disc

/-- LS, p. 1381: `v_σ`, the unique solution of `v_σ = T_σ v_σ`. -/
noncomputable def value (σ : P) : X →ᵇ ℝ :=
  ContractingWith.fixedPoint (S.Tσ σ) (S.Tσ_contraction σ).2

/-- The unique fixed point `v*` of `T`. -/
noncomputable def vstar : X →ᵇ ℝ := ContractingWith.fixedPoint S.T S.T_contraction.2

/-- Being optimal: `v_μ ≥ v_σ` for every policy `σ`. -/
def IsOptimal (μ : P) : Prop := ∀ σ, S.value σ ≤ S.value μ

theorem value_fixed (σ : P) : S.Tσ σ (S.value σ) = S.value σ :=
  ContractingWith.fixedPoint_isFixedPt _

theorem value_unique (σ : P) {v : X →ᵇ ℝ} (hv : S.Tσ σ v = v) : v = S.value σ :=
  ContractingWith.fixedPoint_unique _ hv

theorem vstar_fixed : S.T S.vstar = S.vstar := ContractingWith.fixedPoint_isFixedPt _

theorem vstar_unique {v : X →ᵇ ℝ} (hv : S.T v = v) : v = S.vstar :=
  ContractingWith.fixedPoint_unique _ hv

/-- LS, p. 1381: `v_σ = lim_k T_σᵏ v₀` from any `v₀`, uniformly. -/
theorem tendsto_value (σ : P) (v₀ : X →ᵇ ℝ) :
    Tendsto (fun k => (S.Tσ σ)^[k] v₀) atTop (𝓝 (S.value σ)) ∧
      TendstoUniformly (fun k => ⇑((S.Tσ σ)^[k] v₀)) (S.value σ) atTop := by
  have h := ContractingWith.tendsto_iterate_fixedPoint (S.Tσ_contraction σ).2 v₀
  exact ⟨h, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 h⟩

theorem lsfa_isClosed_ge (v : X →ᵇ ℝ) : IsClosed {f : X →ᵇ ℝ | v ≤ f} := by
  have : {f : X →ᵇ ℝ | v ≤ f} = ⋂ x, {f : X →ᵇ ℝ | v x ≤ f x} := by
    ext f
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_eval_const x)

theorem lsfa_isClosed_le (v : X →ᵇ ℝ) : IsClosed {f : X →ᵇ ℝ | f ≤ v} := by
  have : {f : X →ᵇ ℝ | f ≤ v} = ⋂ x, {f : X →ᵇ ℝ | f x ≤ v x} := by
    ext f
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => isClosed_le (continuous_eval_const x) continuous_const

/-- LS, p. 1382 (proof of Theorem A.2.1): if `T_σ v ≥ v` then `v_σ ≥ v` ("apply `T_μ̄`
repeatedly and use monotonicity"). -/
theorem le_value_of_le {σ : P} {v : X →ᵇ ℝ} (h : v ≤ S.Tσ σ v) : v ≤ S.value σ := by
  have hit : ∀ n, v ≤ (S.Tσ σ)^[n] v := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h.trans (S.mono σ _ _ ih)
  exact (lsfa_isClosed_ge v).mem_of_tendsto (S.tendsto_value σ v).1 (Eventually.of_forall hit)

/-- If `T_σ v ≤ v` then `v_σ ≤ v`. -/
theorem value_le_of_le {σ : P} {v : X →ᵇ ℝ} (h : S.Tσ σ v ≤ v) : S.value σ ≤ v := by
  have hit : ∀ n, (S.Tσ σ)^[n] v ≤ v := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (S.mono σ _ _ ih).trans h
  exact (lsfa_isClosed_le v).mem_of_tendsto (S.tendsto_value σ v).1 (Eventually.of_forall hit)

/-- **Theorem A.2.1** (LS, p. 1381). Let `μ̄` attain `T` at `v_μ`: `T_μ̄ v_μ = T v_μ`. Then
`v_μ̄ ≥ v_μ`; and if `v_μ̄ = v_μ`, then `v_μ` satisfies the Bellman equation `v_μ = T v_μ`. -/
theorem theorem_A_2_1 {μ μbar : P} (hμbar : S.Tσ μbar (S.value μ) = S.T (S.value μ)) :
    S.value μ ≤ S.value μbar ∧ (S.value μbar = S.value μ → S.T (S.value μ) = S.value μ) := by
  have hge : S.value μ ≤ S.Tσ μbar (S.value μ) := by
    rw [hμbar]
    calc S.value μ = S.Tσ μ (S.value μ) := (S.value_fixed μ).symm
      _ ≤ S.T (S.value μ) := S.le_T μ _
  refine ⟨S.le_value_of_le hge, fun heq => ?_⟩
  rw [← hμbar]
  conv_rhs => rw [← heq, ← S.value_fixed μbar]
  rw [heq]

/-- `v* ≥ v_σ` for every policy `σ`. -/
theorem value_le_vstar (σ : P) : S.value σ ≤ S.vstar :=
  S.value_le_of_le ((S.le_T σ _).trans_eq S.vstar_fixed)

/-- A policy that is greedy at `v*` has value `v*`; in particular an optimal policy exists. -/
theorem exists_optimal : ∃ σ, S.value σ = S.vstar := by
  obtain ⟨σ, hσ⟩ := S.greedy S.vstar
  exact ⟨σ, (S.value_unique σ (hσ.trans S.vstar_fixed)).symm⟩

/-- A policy is optimal iff its value is `v*`. -/
theorem isOptimal_iff (μ : P) : S.IsOptimal μ ↔ S.value μ = S.vstar := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := S.exists_optimal
    exact le_antisymm (S.value_le_vstar μ) (hσ ▸ h σ)
  · intro h σ
    rw [h]
    exact S.value_le_vstar σ

/-- **Theorem A.2.1**, second part (LS, p. 1381): if `μ` is not optimal, the improved policy
`μ̄` is strictly better somewhere, `v_μ̄(x) > v_μ(x)`. -/
theorem theorem_A_2_1_strict {μ μbar : P} (hμbar : S.Tσ μbar (S.value μ) = S.T (S.value μ))
    (hμ : ¬ S.IsOptimal μ) : ∃ x, S.value μ x < S.value μbar x := by
  by_contra h
  push Not at h
  obtain ⟨hle, hbell⟩ := S.theorem_A_2_1 hμbar
  have heq : S.value μbar = S.value μ := le_antisymm h hle
  exact hμ ((S.isOptimal_iff μ).2 (S.vstar_unique (hbell heq)))

/-- Improvement goes at least as far as one Bellman step: `v_μ̄ ≥ T v_μ`. -/
theorem T_value_le {μ μbar : P} (hμbar : S.Tσ μbar (S.value μ) = S.T (S.value μ)) :
    S.T (S.value μ) ≤ S.value μbar := by
  have h1 : S.value μ ≤ S.Tσ μbar (S.value μ) := by
    rw [hμbar]
    exact (S.value_fixed μ).symm.le.trans (S.le_T μ _)
  refine S.le_value_of_le ?_
  rw [← hμbar]
  exact S.mono μbar _ _ h1

/-- LS, p. 1382: the policy improvement algorithm from `μ₀`; step 1 computes `v_μ`, step 2
takes a policy attaining `T(v_μ)`. -/
noncomputable def policyIteration (μ₀ : P) : ℕ → P
  | 0 => μ₀
  | k + 1 => (S.greedy (S.value (policyIteration μ₀ k))).choose

theorem policyIteration_greedy (μ₀ : P) (k : ℕ) :
    S.Tσ (S.policyIteration μ₀ (k + 1)) (S.value (S.policyIteration μ₀ k)) =
      S.T (S.value (S.policyIteration μ₀ k)) := by
  rw [policyIteration]
  exact (S.greedy (S.value (S.policyIteration μ₀ k))).choose_spec

/-- The values of the algorithm increase. -/
theorem policyIteration_mono (μ₀ : P) (k : ℕ) :
    S.value (S.policyIteration μ₀ k) ≤ S.value (S.policyIteration μ₀ (k + 1)) :=
  (S.theorem_A_2_1 (S.policyIteration_greedy μ₀ k)).1

/-- `Tᵏ v_{μ₀} ≤ v_{μₖ} ≤ v*`. -/
theorem policyIteration_ge_iterate (μ₀ : P) (k : ℕ) :
    S.T^[k] (S.value μ₀) ≤ S.value (S.policyIteration μ₀ k) ∧
      S.value (S.policyIteration μ₀ k) ≤ S.vstar := by
  refine ⟨?_, S.value_le_vstar _⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (S.T_mono ih).trans (S.T_value_le (S.policyIteration_greedy μ₀ k))

/-- LS, p. 1382: the policy improvement algorithm converges:
`d_∞(v_{μₖ}, v*) ≤ βᵏ d_∞(v_{μ₀}, v*)`, so `v_{μₖ} → v*`. -/
theorem policyIteration_tendsto (μ₀ : P) :
    (∀ k, dist (S.value (S.policyIteration μ₀ k)) S.vstar ≤
      S.β ^ k * dist (S.value μ₀) S.vstar) ∧
      Tendsto (fun k => S.value (S.policyIteration μ₀ k)) atTop (𝓝 S.vstar) := by
  have hc := S.T_contraction.1
  have hrate : ∀ k, dist (S.value (S.policyIteration μ₀ k)) S.vstar ≤
      S.β ^ k * dist (S.value μ₀) S.vstar := by
    intro k
    obtain ⟨h1, h2⟩ := S.policyIteration_ge_iterate μ₀ k
    have hT := hc.dist_iterate k (S.value μ₀) S.vstar
    rw [Function.iterate_fixed S.vstar_fixed] at hT
    refine (dist_le (by positivity [S.β_nonneg])).2 fun x => ?_
    have hx := dist_coe_le_dist (f := S.T^[k] (S.value μ₀)) (g := S.vstar) x
    rw [Real.dist_eq] at hx ⊢
    have a : (S.T^[k] (S.value μ₀)) x ≤ (S.value (S.policyIteration μ₀ k)) x := h1 x
    have b : (S.value (S.policyIteration μ₀ k)) x ≤ S.vstar x := h2 x
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hx.1, hx.2, hT]
  refine ⟨hrate, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ => S.β ^ k * dist (S.value μ₀) S.vstar) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one S.β_nonneg S.β_lt_one).mul_const
      (dist (S.value μ₀) S.vstar)
  exact squeeze_zero (fun _ => dist_nonneg) hrate hlim

end PolicySystem

/-! ### The deterministic problem on a discrete state space -/

variable {X A : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- LS, p. 1381: `T_μ v(x) = r(x, μ(x)) + βv(g(x, μ(x)))` for a feasible policy `μ`. -/
noncomputable def detPolicyOp (U : X → Finset A) (r : X → A → ℝ) (g : X → A → X) (β B : ℝ)
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ B) (μ : {μ : X → A // ∀ x, μ x ∈ U x}) (v : X →ᵇ ℝ) :
    X →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun x => r x (μ.1 x) + β * v (g x (μ.1 x))) (B + |β| * ‖v‖)
    fun x => by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (hr x _ (μ.2 x)) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (v.norm_coe_le_norm _))
        (abs_nonneg β)

/-- LS, p. 1379: `Tv(x) = max_{u ∈ U(x)} [r(x, u) + βv(g(x, u))]`. -/
noncomputable def detBellman (U : X → Finset A) (hU : ∀ x, (U x).Nonempty) (r : X → A → ℝ)
    (g : X → A → X) (β B : ℝ) (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ B) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun x => (U x).sup' (hU x) fun u => r x u + β * v (g x u))
    (B + |β| * ‖v‖) fun x => by
      obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_sup' (hU x) fun u => r x u + β * v (g x u)
      rw [he, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (hr x u hu) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (v.norm_coe_le_norm _))
        (abs_nonneg β)

/-- LS, §A.2.1, pp. 1380–1381: the deterministic problem as a `PolicySystem`. `T_μ` is
monotone and discounts (the book's items 1–2, p. 1381), `T_μ ≤ T`, and every `v` has a policy
attaining `T(v)`. -/
noncomputable def detSystem (U : X → Finset A) (hU : ∀ x, (U x).Nonempty) (r : X → A → ℝ)
    (g : X → A → X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (B : ℝ)
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ B) : PolicySystem X {μ : X → A // ∀ x, μ x ∈ U x} where
  Tσ := detPolicyOp U r g β B hr
  T := detBellman U hU r g β B hr
  β := β
  β_nonneg := hβ0
  β_lt_one := hβ1
  mono := fun μ v w h x => by
    change r x (μ.1 x) + β * v (g x (μ.1 x)) ≤ r x (μ.1 x) + β * w (g x (μ.1 x))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h _) hβ0)
  disc := fun μ v c _ x => by
    change r x (μ.1 x) + β * (v (g x (μ.1 x)) + c) ≤ r x (μ.1 x) + β * v (g x (μ.1 x)) + β * c
    linarith
  le_T := fun μ v x => by
    change r x (μ.1 x) + β * v (g x (μ.1 x)) ≤
      (U x).sup' (hU x) fun u => r x u + β * v (g x u)
    exact Finset.le_sup' (fun u => r x u + β * v (g x u)) (μ.2 x)
  greedy := fun v => by
    choose μ hμ he using fun x =>
      Finset.exists_mem_eq_sup' (hU x) fun u => r x u + β * v (g x u)
    refine ⟨⟨μ, hμ⟩, ?_⟩
    ext x
    exact (he x).symm

/-- The path `xₜ` generated by a policy: `x_{t+1} = g(xₜ, μ(xₜ))`. -/
def detPath (g : X → A → X) (μ : X → A) (x : X) (t : ℕ) : X := (fun y => g y (μ y))^[t] x

/-- LS, p. 1381: "`v_μ(x)` is the value of the objective function that would be attained by
using the stationary policy `μ(x)` each period": `v_μ(x) = ∑ₜ βᵗ r(xₜ, μ(xₜ))`. -/
theorem detValue_eq_tsum (U : X → Finset A) (hU : ∀ x, (U x).Nonempty) (r : X → A → ℝ)
    (g : X → A → X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (B : ℝ)
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ B) (μ : {μ : X → A // ∀ x, μ x ∈ U x}) (x : X) :
    (detSystem U hU r g hβ0 hβ1 B hr).value μ x =
      ∑' t, β ^ t * r (detPath g μ.1 x t) (μ.1 (detPath g μ.1 x t)) := by
  set f : X → ℕ → ℝ := fun x t => β ^ t * r (detPath g μ.1 x t) (μ.1 (detPath g μ.1 x t))
  have hbd : ∀ x t, ‖f x t‖ ≤ B * β ^ t := fun x t => by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hr _ _ (μ.2 _)) (pow_nonneg hβ0 t)
  have hsg : Summable fun t : ℕ => B * β ^ t :=
    (summable_geometric_of_lt_one hβ0 hβ1).mul_left B
  have hsum : ∀ x, Summable (f x) := fun x => Summable.of_norm_bounded hsg (hbd x)
  have hnorm : ∀ x, ‖∑' t, f x t‖ ≤ B / (1 - β) := fun x => by
    rw [div_eq_mul_inv]
    exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hβ0 hβ1).mul_left B) (hbd x)
  set w : X →ᵇ ℝ := ofNormedAddCommGroupDiscrete (fun x => ∑' t, f x t) (B / (1 - β)) hnorm
  have hw : (detSystem U hU r g hβ0 hβ1 B hr).Tσ μ w = w := by
    ext y
    change r y (μ.1 y) + β * (∑' t, f (g y (μ.1 y)) t) = ∑' t, f y t
    rw [(hsum y).tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp [f, detPath]
    · refine tsum_congr fun t => ?_
      simp only [f, detPath]
      rw [Function.iterate_succ_apply, pow_succ]
      ring
  rw [← (detSystem U hU r g hβ0 hβ1 B hr).value_unique μ hw]
  rfl

/-- **Correction** (LS, p. 1381): a policy attaining `T(v)` need not be continuous, and then
`T_μ` need not map bounded continuous functions into bounded continuous functions. Take
`X = ℝ`, `U(x) = {0, 1}`, `r = 0`, `g(x, u) = u` and `β = 1/2`. Then `T(0) = 0`, and
`μ(x) = 1_{x > 0}` attains it at every `x`. For the bounded continuous
`w(y) = min{1, max{0, y}}`, `T_μ w(x) = w(μ(x))/2 = 1_{x > 0}/2` is not continuous. -/
theorem lsfa_policyOp_discontinuous :
    let μ : ℝ → ℝ := fun x => if 0 < x then 1 else 0
    let w : ℝ → ℝ := fun y => min 1 (max 0 y)
    (∀ x, μ x ∈ ({0, 1} : Set ℝ)) ∧
      (∀ _x : ℝ, ∀ u ∈ ({0, 1} : Set ℝ), (0 : ℝ) + 1 / 2 * 0 ≤ 0 + 1 / 2 * (0 : ℝ)) ∧
      Continuous w ∧ (∀ y, |w y| ≤ 1) ∧ ¬ Continuous fun x => (0 : ℝ) + 1 / 2 * w (μ x) := by
  intro μ w
  refine ⟨fun x => ?_, fun _ _ _ => le_rfl, by fun_prop, fun y => ?_, fun hc => ?_⟩
  · simp only [μ]
    split_ifs <;> simp
  · rw [abs_le]
    constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (le_min zero_le_one (le_max_left _ _))
    · exact min_le_left _ _
  · have h1 : Tendsto (fun x => (0 : ℝ) + 1 / 2 * w (μ x)) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) + 1 / 2 * w (μ 0))) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x => (0 : ℝ) + 1 / 2 * w (μ x)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : (0 : ℝ) < x := hx
      simp only [μ, w, hx', ↓reduceIte]
      norm_num
    have := tendsto_nhds_unique h1 h2
    simp only [μ, w, lt_irrefl, ↓reduceIte] at this
    norm_num at this

end LS.FunctionalAnalysis

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A search problem

LS, Appendix A.2.2, pp. 1383–1384: the McCall functional equation (A.2.2),
`v(w) = max{w/(1 − β), β ∫ v(w′) dF(w′)}`, and its operator (A.2.3).

Wage offers lie in `[0, w̄]` with distribution `F` (`F(0) = 0`, `F(w̄) = 1`), here any
probability measure `μ` on `[0, w̄]` (a distribution function on `[0, w̄]` is one,
through its Lebesgue–Stieltjes measure). `C[0, w̄]` is `Icc 0 w̄ →ᵇ ℝ`, the continuous
functions on the compact interval with the sup distance.

* `mcCall`: the operator (A.2.3); `Tz` is continuous, so `T` maps `C[0, w̄]` into itself.
* `mcCall_mono`: `T` is monotone.
* `mcCall_add_const`, `mcCall_disc`: the book's computation
  `T(f + c) = max{w/(1 − β), β∫f dF + βc} ≤ Tf + βc`.
* `section_A_2_2`: `T` is a contraction, so `Tv = v` has a unique solution in `C[0, w̄]`,
  approached uniformly by `Tⁿv⁰` from any `v⁰`.
* `mcCall_fixedPoint_eq`: the solution is `v(w) = max{w/(1 − β), h*}`, where `h* = β∫v dF` is
  the optimal continuation value `SargentStachurski.AdditionalApplications.hstar` (with zero
  unemployment compensation) of Sargent–Stachurski's §8.1.2.1; the reservation wage is
  `(1 − β)h*`.
-/

open Filter Topology MeasureTheory BoundedContinuousFunction

namespace LS.FunctionalAnalysis

variable {wbar : ℝ}

/-- LS, (A.2.3), p. 1383: `(Tz)(w) = max{w/(1 − β), β ∫ z(w′) dF(w′)}` on `C[0, w̄]`. -/
noncomputable def mcCall (β : ℝ) (μ : Measure (Set.Icc 0 wbar)) (z : Set.Icc 0 wbar →ᵇ ℝ) :
    Set.Icc 0 wbar →ᵇ ℝ :=
  mkOfCompact ⟨fun w => max ((w : ℝ) / (1 - β)) (β * ∫ w', z w' ∂μ),
    (continuous_subtype_val.div_const _).max continuous_const⟩

theorem mcCall_apply (β : ℝ) (μ : Measure (Set.Icc 0 wbar)) (z : Set.Icc 0 wbar →ᵇ ℝ)
    (w : Set.Icc 0 wbar) : mcCall β μ z w = max ((w : ℝ) / (1 - β)) (β * ∫ w', z w' ∂μ) :=
  rfl

variable {β : ℝ} {μ : Measure (Set.Icc 0 wbar)} [IsProbabilityMeasure μ]

/-- LS, p. 1383: `T` is **monotone**: `f ≥ g` implies `Tf ≥ Tg`. -/
theorem mcCall_mono (hβ : 0 ≤ β) {f g : Set.Icc 0 wbar →ᵇ ℝ} (h : g ≤ f) :
    mcCall β μ g ≤ mcCall β μ f := fun w => by
  change max _ _ ≤ max _ _
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (MeasureTheory.integral_mono (g.integrable μ) (f.integrable μ) h) hβ)

/-- LS, p. 1384: `T(f + c) = max{w/(1 − β), β∫f dF + βc}`. -/
theorem mcCall_add_const (f : Set.Icc 0 wbar →ᵇ ℝ) (c : ℝ) (w : Set.Icc 0 wbar) :
    mcCall β μ (f + const _ c) w = max ((w : ℝ) / (1 - β)) (β * ∫ w', f w' ∂μ + β * c) := by
  rw [mcCall_apply]
  congr 1
  have : ∫ w', (f + const (Set.Icc 0 wbar) c) w' ∂μ = ∫ w', f w' ∂μ + c := by
    simp only [BoundedContinuousFunction.add_apply, const_apply]
    rw [MeasureTheory.integral_add (f.integrable μ) (integrable_const c),
      MeasureTheory.integral_const]
    simp
  rw [this]
  ring

/-- LS, p. 1384: `T` **discounts**: `T(f + c) ≤ Tf + βc` for `c > 0`. -/
theorem mcCall_disc (hβ : 0 ≤ β) (f : Set.Icc 0 wbar →ᵇ ℝ) (c : ℝ) (hc : 0 < c) :
    mcCall β μ (f + const _ c) ≤ mcCall β μ f + const _ (β * c) := fun w => by
  change mcCall β μ (f + const _ c) w ≤ mcCall β μ f w + β * c
  rw [mcCall_add_const]
  rw [mcCall_apply]
  have hβc : 0 ≤ β * c := mul_nonneg hβ hc.le
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hβc))
    (add_le_add (le_max_right _ _) le_rfl)

/-- **§A.2.2** (LS, pp. 1383–1384): `T` satisfies Blackwell's conditions, so it is a
contraction of modulus `β`. The functional equation `Tv = v` has a unique solution in
`C[0, w̄]`, and `Tⁿv⁰ → v` uniformly from any `v⁰`, with `d_∞(Tⁿv⁰, v) ≤ βⁿ d_∞(v⁰, v)`. -/
theorem section_A_2_2 (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsContractionLS (mcCall β μ) β ∧
      ∃ v, mcCall β μ v = v ∧ (∀ w, mcCall β μ w = w → w = v) ∧
        (∀ v₀ (n : ℕ), dist ((mcCall β μ)^[n] v₀) v ≤ β ^ n * dist v₀ v) ∧
        ∀ v₀, TendstoUniformly (fun n => ⇑((mcCall β μ)^[n] v₀)) v atTop :=
  ⟨(blackwell_contractingWith hβ0.le hβ1 (fun _ _ h => mcCall_mono hβ0.le h)
      (mcCall_disc hβ0.le)).1,
    blackwell_fixedPoint hβ0.le hβ1 (fun _ _ h => mcCall_mono hβ0.le h) (mcCall_disc hβ0.le)⟩

/-- The wage `w ↦ w` on `[0, w̄]` is integrable. -/
theorem lsfa_integrable_wage :
    Integrable (fun w : Set.Icc 0 wbar => (w : ℝ)) μ :=
  (mkOfCompact (⟨fun w : Set.Icc 0 wbar => (w : ℝ), continuous_subtype_val⟩ :
    C(Set.Icc 0 wbar, ℝ))).integrable μ

/-- LS, (A.2.2), p. 1383: the solution is `v(w) = max{w/(1 − β), h}` with `h = β∫v dF`, and `h`
is Sargent–Stachurski's optimal continuation value `h*` (§8.1.2.1, unemployment compensation
`0`), the unique fixed point of `h ↦ β ∫ max{w/(1 − β), h} dF`. -/
theorem mcCall_fixedPoint_eq (hβ0 : 0 ≤ β) (hβ1 : β < 1) {v : Set.Icc 0 wbar →ᵇ ℝ}
    (hv : mcCall β μ v = v) :
    β * ∫ w, v w ∂μ = SargentStachurski.AdditionalApplications.hstar μ lsfa_integrable_wage 0
        hβ0 hβ1 ∧
      ∀ w, v w = max ((w : ℝ) / (1 - β))
        (SargentStachurski.AdditionalApplications.hstar μ lsfa_integrable_wage 0 hβ0 hβ1) := by
  have hpt : ∀ w, v w = max ((w : ℝ) / (1 - β)) (β * ∫ w', v w' ∂μ) := fun w => by
    conv_lhs => rw [← hv]
    rfl
  have hfix : SargentStachurski.AdditionalApplications.gfun μ (fun w => (w : ℝ)) 0 β
      (β * ∫ w, v w ∂μ) = β * ∫ w, v w ∂μ := by
    unfold SargentStachurski.AdditionalApplications.gfun
    rw [zero_add]
    congr 1
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => (hpt w).symm)
  have hh := SargentStachurski.AdditionalApplications.hstar_unique μ lsfa_integrable_wage 0
    hβ0 hβ1 hfix
  exact ⟨hh, fun w => by rw [hpt w, hh]⟩

end LS.FunctionalAnalysis

set_option linter.style.longLine false
#print axioms LS.FunctionalAnalysis.def_A_1_1
#print axioms LS.FunctionalAnalysis.example_A_1_mem
#print axioms LS.FunctionalAnalysis.example_A_1
#print axioms LS.FunctionalAnalysis.example_A_2
#print axioms LS.FunctionalAnalysis.example_A_3
#print axioms LS.FunctionalAnalysis.example_A_4
#print axioms LS.FunctionalAnalysis.example_A_6
#print axioms LS.FunctionalAnalysis.def_A_1_2
#print axioms LS.FunctionalAnalysis.def_A_1_3
#print axioms LS.FunctionalAnalysis.lemma_A_1_1
#print axioms LS.FunctionalAnalysis.def_A_1_4
#print axioms LS.FunctionalAnalysis.def_A_1_6
#print axioms LS.FunctionalAnalysis.IsContractionLS
#print axioms LS.FunctionalAnalysis.isContractionLS_iff
#print axioms LS.FunctionalAnalysis.IsContractionLS.continuous
#print axioms LS.FunctionalAnalysis.IsContractionLS.dist_iterate
#print axioms LS.FunctionalAnalysis.eq_star
#print axioms LS.FunctionalAnalysis.lsfa_dist_iterate_self_le
#print axioms LS.FunctionalAnalysis.eq_dagger
#print axioms LS.FunctionalAnalysis.lsfa_cauchySeq_iterate
#print axioms LS.FunctionalAnalysis.contraction_fixedPoint_unique
#print axioms LS.FunctionalAnalysis.theorem_A_1_1
#print axioms LS.FunctionalAnalysis.theorem_A_1_1_rate
#print axioms LS.FunctionalAnalysis.def_A_1_8
#print axioms LS.FunctionalAnalysis.theorem_A_1_2
#print axioms LS.FunctionalAnalysis.theorem_A_1_2_bcf
#print axioms LS.FunctionalAnalysis.blackwell_contractingWith
#print axioms LS.FunctionalAnalysis.blackwell_fixedPoint
#print axioms LS.FunctionalAnalysis.distLp
#print axioms LS.FunctionalAnalysis.lsfa_integral_rpow_eq_eLpNorm'
#print axioms LS.FunctionalAnalysis.example_A_5
#print axioms LS.FunctionalAnalysis.lsfa_le_eps_add_rpow
#print axioms LS.FunctionalAnalysis.lsfa_integral_abs_le
#print axioms LS.FunctionalAnalysis.isCauchy_distLp_ramp
#print axioms LS.FunctionalAnalysis.lsfa_converges_l1_of_distLp
#print axioms LS.FunctionalAnalysis.not_isComplete_distLp
#print axioms LS.FunctionalAnalysis.powSeq
#print axioms LS.FunctionalAnalysis.powSeq_apply
#print axioms LS.FunctionalAnalysis.lsfa_ext_powSeq
#print axioms LS.FunctionalAnalysis.lsfa_integral_pow_01
#print axioms LS.FunctionalAnalysis.lsfa_rpow_half_sq
#print axioms LS.FunctionalAnalysis.eq_d2_powSeq
#print axioms LS.FunctionalAnalysis.lsfa_d2_powSeq_zero
#print axioms LS.FunctionalAnalysis.powSeq_converges_zero_d2
#print axioms LS.FunctionalAnalysis.powSeq_isCauchy_d2
#print axioms LS.FunctionalAnalysis.powSeq_d2_limit_eq_zero
#print axioms LS.FunctionalAnalysis.powSeq_tendsto_pointwise
#print axioms LS.FunctionalAnalysis.not_exists_continuous_pointwise_limit
#print axioms LS.FunctionalAnalysis.lsfa_dist_powSeq_le_one
#print axioms LS.FunctionalAnalysis.iSup_dist_powSeq
#print axioms LS.FunctionalAnalysis.powSeq_not_cauchySeq
#print axioms LS.FunctionalAnalysis.powSeq_sup_ne_lim
#print axioms LS.FunctionalAnalysis.lsBellman
#print axioms LS.FunctionalAnalysis.lsfa_bddAbove_lsBellman
#print axioms LS.FunctionalAnalysis.lsBellman_isBdd
#print axioms LS.FunctionalAnalysis.lsBellman_mono
#print axioms LS.FunctionalAnalysis.lsBellman_add_const
#print axioms LS.FunctionalAnalysis.lsBellman_contraction
#print axioms LS.FunctionalAnalysis.lsfa_iSup_le_of_monotone
#print axioms LS.FunctionalAnalysis.section_A_2
#print axioms LS.FunctionalAnalysis.lsfa_bellman_maps_concave
#print axioms LS.FunctionalAnalysis.section_A_2_concave
#print axioms LS.FunctionalAnalysis.PolicySystem
#print axioms LS.FunctionalAnalysis.PolicySystem.mk
#print axioms LS.FunctionalAnalysis.PolicySystem.Tσ
#print axioms LS.FunctionalAnalysis.PolicySystem.T
#print axioms LS.FunctionalAnalysis.PolicySystem.β
#print axioms LS.FunctionalAnalysis.PolicySystem.β_nonneg
#print axioms LS.FunctionalAnalysis.PolicySystem.β_lt_one
#print axioms LS.FunctionalAnalysis.PolicySystem.mono
#print axioms LS.FunctionalAnalysis.PolicySystem.disc
#print axioms LS.FunctionalAnalysis.PolicySystem.le_T
#print axioms LS.FunctionalAnalysis.PolicySystem.greedy
#print axioms LS.FunctionalAnalysis.PolicySystem.T_mono
#print axioms LS.FunctionalAnalysis.PolicySystem.T_disc
#print axioms LS.FunctionalAnalysis.PolicySystem.Tσ_contraction
#print axioms LS.FunctionalAnalysis.PolicySystem.T_contraction
#print axioms LS.FunctionalAnalysis.PolicySystem.value
#print axioms LS.FunctionalAnalysis.PolicySystem.vstar
#print axioms LS.FunctionalAnalysis.PolicySystem.IsOptimal
#print axioms LS.FunctionalAnalysis.PolicySystem.value_fixed
#print axioms LS.FunctionalAnalysis.PolicySystem.value_unique
#print axioms LS.FunctionalAnalysis.PolicySystem.vstar_fixed
#print axioms LS.FunctionalAnalysis.PolicySystem.vstar_unique
#print axioms LS.FunctionalAnalysis.PolicySystem.tendsto_value
#print axioms LS.FunctionalAnalysis.PolicySystem.lsfa_isClosed_ge
#print axioms LS.FunctionalAnalysis.PolicySystem.lsfa_isClosed_le
#print axioms LS.FunctionalAnalysis.PolicySystem.le_value_of_le
#print axioms LS.FunctionalAnalysis.PolicySystem.value_le_of_le
#print axioms LS.FunctionalAnalysis.PolicySystem.theorem_A_2_1
#print axioms LS.FunctionalAnalysis.PolicySystem.value_le_vstar
#print axioms LS.FunctionalAnalysis.PolicySystem.exists_optimal
#print axioms LS.FunctionalAnalysis.PolicySystem.isOptimal_iff
#print axioms LS.FunctionalAnalysis.PolicySystem.theorem_A_2_1_strict
#print axioms LS.FunctionalAnalysis.PolicySystem.T_value_le
#print axioms LS.FunctionalAnalysis.PolicySystem.policyIteration
#print axioms LS.FunctionalAnalysis.PolicySystem.policyIteration_greedy
#print axioms LS.FunctionalAnalysis.PolicySystem.policyIteration_mono
#print axioms LS.FunctionalAnalysis.PolicySystem.policyIteration_ge_iterate
#print axioms LS.FunctionalAnalysis.PolicySystem.policyIteration_tendsto
#print axioms LS.FunctionalAnalysis.detPolicyOp
#print axioms LS.FunctionalAnalysis.detBellman
#print axioms LS.FunctionalAnalysis.detSystem
#print axioms LS.FunctionalAnalysis.detPath
#print axioms LS.FunctionalAnalysis.detValue_eq_tsum
#print axioms LS.FunctionalAnalysis.lsfa_policyOp_discontinuous
#print axioms LS.FunctionalAnalysis.mcCall
#print axioms LS.FunctionalAnalysis.mcCall_apply
#print axioms LS.FunctionalAnalysis.mcCall_mono
#print axioms LS.FunctionalAnalysis.mcCall_add_const
#print axioms LS.FunctionalAnalysis.mcCall_disc
#print axioms LS.FunctionalAnalysis.section_A_2_2
#print axioms LS.FunctionalAnalysis.lsfa_integrable_wage
#print axioms LS.FunctionalAnalysis.mcCall_fixedPoint_eq
