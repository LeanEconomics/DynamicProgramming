/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Chebyshev evaluation and the Clenshaw algorithm

HM, §13.8.5, pp. 774–775. Both printed algorithms are wrong; the corrected versions are proved
to return `p_K(z) = ∑_{k=0}^{K} γₖTₖ(z)` and Lean counterexamples refute the printed ones.

* **Algorithm 13.8.2** (corrected, `chebEvalY`, `algorithm_13_8_2`): `y₁ = 1`, `y₂ = z`,
  `y_{k+1} = 2z y_k − y_{k−1}` for `k = 2, …, K`, and `p_K(z) = ∑_{k=0}^{K} γₖ y_{k+1}`; then
  `y_{k+1} = Tₖ(z)`. As printed the loop stops at `k = K − 1` and Step 3 returns
  `∑_{k=0}^{K} γₖ yₖ`, which uses an undefined `y₀` and is off by one
  (`algorithm_13_8_2_printed_counterexample`: `K = 1`, `γ = (0, 1)`, `z = 0` gives `1`, not `0`,
  whatever `y₀` is).
* **Algorithm 13.8.3** (Clenshaw, corrected, `clenshawY`, `algorithm_13_8_3`): `y_K = γ_K`,
  `y_{K+1} = y_{K+2} = 0`, `y_k = γₖ + 2z y_{k+1} − y_{k+2}` for `k = K − 1, …, 1`, and
  `p_K(z) = (γ₀ − y₂) + y₁ z`; proved via the invariant
  `p_K(z) = ∑_{j<k} γⱼTⱼ(z) + y_k T_k(z) − y_{k+1}T_{k−1}(z)` (`clenshaw_invariant`). As printed
  (`γ_{k+1}` for `γₖ`, starting at `k = K − 2`) it returns `γ₀ − γ₂` at `K = 2` for every `z`
  (`algorithm_13_8_3_printed`), so it fails at `γ = (0, 1, 0)`, `z = 1/2`
  (`algorithm_13_8_3_printed_counterexample`).

The FLOP counts are implementation claims and are not formalised.
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Finset

/-- HM, Algorithm 13.8.2 (corrected), 0-based: `y_{k+1}` of the book is `chebEvalY z k`, with
`y₁ = 1`, `y₂ = z`, `y_{k+1} = 2z yₖ − y_{k−1}`. -/
noncomputable def chebEvalY (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | k + 2 => 2 * z * chebEvalY z (k + 1) - chebEvalY z k

/-- The recursion of Algorithm 13.8.2 produces `y_{k+1} = Tₖ(z)` (by (13.26c)). -/
theorem chebEvalY_eq (z : ℝ) : ∀ k : ℕ, chebEvalY z k = (T ℝ k).eval z
  | 0 => by simp [chebEvalY]
  | 1 => by simp [chebEvalY]
  | k + 2 => by
    rw [chebEvalY, chebEvalY_eq z (k + 1), chebEvalY_eq z k]
    push_cast
    rw [T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]

/-- **HM, Algorithm 13.8.2** (corrected), p. 774: Step 3 returns
`∑_{k=0}^{K} γₖ y_{k+1} = ∑_{k=0}^{K} γₖ Tₖ(z) = p_K(z)`. -/
theorem algorithm_13_8_2 (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) :
    ∑ k ∈ range (K + 1), γ k * chebEvalY z k = ∑ k ∈ range (K + 1), γ k * (T ℝ k).eval z :=
  sum_congr rfl (fun k _ => by rw [chebEvalY_eq])

/-- HM, Algorithm 13.8.2 as printed (1-based `y`): `y₀ = c` is undefined (any value),
`y₁ = 1`, `y₂ = z`, `y_{k+1} = 2z yₖ − y_{k−1}` only for `k ≤ K − 1`, other entries `0`. -/
noncomputable def chebEvalYPrinted (K : ℕ) (z c : ℝ) : ℕ → ℝ
  | 0 => c
  | 1 => 1
  | 2 => z
  | k + 3 => if k + 3 ≤ K then
      2 * z * chebEvalYPrinted K z c (k + 2) - chebEvalYPrinted K z c (k + 1) else 0

/-- **HM, Algorithm 13.8.2** as printed is wrong: for `K = 1`, `γ = (0, 1)` and `z = 0`, Step 3
returns `∑_{k=0}^{1} γₖ yₖ = 1` whatever the undefined `y₀` is, but `p₁(0) = T₁(0) = 0`. -/
theorem algorithm_13_8_2_printed_counterexample (c : ℝ) :
    ∑ k ∈ range 2, (if k = 1 then (1 : ℝ) else 0) * chebEvalYPrinted 1 0 c k = 1 ∧
      ∑ k ∈ range 2, (if k = 1 then (1 : ℝ) else 0) * (T ℝ k).eval 0 = 0 := by
  constructor
  · simp [chebEvalYPrinted]
  · simp

/-- HM, Algorithm 13.8.3 (corrected): `y_k = 0` for `k > K`, `y_K = γ_K`, and
`y_k = γₖ + 2z y_{k+1} − y_{k+2}` for `k < K`. -/
noncomputable def clenshawY (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  if K < k then 0 else if k = K then γ K else
    γ k + 2 * z * clenshawY γ K z (k + 1) - clenshawY γ K z (k + 2)
termination_by K + 1 - k

theorem clenshawY_gt {γ : ℕ → ℝ} {K : ℕ} {z : ℝ} {k : ℕ} (hk : K < k) :
    clenshawY γ K z k = 0 := by
  rw [clenshawY]; simp [hk]

theorem clenshawY_top (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) : clenshawY γ K z K = γ K := by
  rw [clenshawY]; simp

theorem clenshawY_step {γ : ℕ → ℝ} {K : ℕ} {z : ℝ} {k : ℕ} (hk : k < K) :
    clenshawY γ K z k = γ k + 2 * z * clenshawY γ K z (k + 1) - clenshawY γ K z (k + 2) := by
  rw [clenshawY]; simp [show ¬ K < k by omega, show k ≠ K by omega]

/-- The Clenshaw invariant (HM, p. 775): for `1 ≤ k ≤ K`,
`∑_{j ≤ K} γⱼTⱼ(z) = ∑_{j < k} γⱼTⱼ(z) + y_k T_k(z) − y_{k+1}T_{k−1}(z)`. -/
theorem clenshaw_invariant (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) :
    ∀ d k : ℕ, k + 1 + d = K →
      ∑ j ∈ range (K + 1), γ j * (T ℝ j).eval z =
        ∑ j ∈ range (k + 1), γ j * (T ℝ j).eval z +
          clenshawY γ K z (k + 1) * (T ℝ ((k + 1 : ℕ) : ℤ)).eval z -
          clenshawY γ K z (k + 2) * (T ℝ (k : ℤ)).eval z := by
  intro d
  induction d with
  | zero =>
    intro k hk
    subst hk
    rw [clenshawY_top, clenshawY_gt (by omega), sum_range_succ]
    ring
  | succ d ih =>
    intro k hk
    rw [ih (k + 1) (by omega), clenshawY_step (show k + 1 < K by omega), sum_range_succ]
    have hT : (T ℝ ((k + 1 + 1 : ℕ) : ℤ)).eval z =
        2 * z * (T ℝ ((k + 1 : ℕ) : ℤ)).eval z - (T ℝ (k : ℤ)).eval z := by
      rw [show ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring, T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      push_cast
      ring_nf
    rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at *
    rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 + 1 : ℕ) : ℤ) by rfl, hT]
    ring

/-- **HM, Algorithm 13.8.3** (Clenshaw, corrected), p. 775: for `K ≥ 1`, Step 3 returns
`(γ₀ − y₂) + y₁ z = ∑_{k=0}^{K} γₖTₖ(z) = p_K(z)`. -/
theorem algorithm_13_8_3 (γ : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) (z : ℝ) :
    (γ 0 - clenshawY γ K z 2) + clenshawY γ K z 1 * z =
      ∑ k ∈ range (K + 1), γ k * (T ℝ k).eval z := by
  rw [clenshaw_invariant γ K z (K - 1) 0 (by omega)]
  simp
  ring

/-- HM, Algorithm 13.8.3 as printed: `y_K = γ_K`, the loop `k = K − 2, …, 1` sets
`y_k = γ_{k+1} + 2z y_{k+1} − y_{k+2}`, and every other entry is `0`. -/
noncomputable def clenshawYPrinted (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  if K < k then 0 else if k = K then γ K else if k + 2 ≤ K ∧ 1 ≤ k then
    γ (k + 1) + 2 * z * clenshawYPrinted γ K z (k + 1) - clenshawYPrinted γ K z (k + 2)
  else 0
termination_by K + 1 - k

/-- HM, Algorithm 13.8.3 as printed: at `K = 2` it returns `γ₀ − γ₂` for every `z`. -/
theorem algorithm_13_8_3_printed (γ : ℕ → ℝ) (z : ℝ) :
    (γ 0 - clenshawYPrinted γ 2 z 2) + clenshawYPrinted γ 2 z 1 * z = γ 0 - γ 2 := by
  have h1 : clenshawYPrinted γ 2 z 1 = 0 := by rw [clenshawYPrinted]; simp
  have h2 : clenshawYPrinted γ 2 z 2 = γ 2 := by rw [clenshawYPrinted]; simp
  rw [h1, h2]
  ring

/-- **HM, Algorithm 13.8.3** as printed is wrong: at `K = 2`, `γ = (0, 1, 0)` and `z = 1/2` it
returns `0`, but `p₂(1/2) = T₁(1/2) = 1/2`. -/
theorem algorithm_13_8_3_printed_counterexample :
    ((fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 0 -
        clenshawYPrinted (fun k => if k = 1 then 1 else 0) 2 (1 / 2) 2) +
        clenshawYPrinted (fun k => if k = 1 then 1 else 0) 2 (1 / 2) 1 * (1 / 2) = 0 ∧
      ∑ k ∈ range 3, (if k = 1 then (1 : ℝ) else 0) * (T ℝ k).eval (1 / 2) = 1 / 2 := by
  constructor
  · rw [algorithm_13_8_3_printed (fun k => if k = 1 then (1 : ℝ) else 0) (1 / 2)]; simp
  · simp

end HM.FunctionApproximation
