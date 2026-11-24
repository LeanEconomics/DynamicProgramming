/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Cauchy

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
