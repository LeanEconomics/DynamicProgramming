/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYLinearQuadratic.Setting
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The `N`-player linear–quadratic game (6.59)–(6.64)

Bensoussan, Frehse and Yam (2013), Section 6.5, p. 57, at level (a) for the structure of the
game; the approximation claim is level (c).

* **The game (6.59)–(6.61) is (5.1)–(5.2) with the data (6.1)–(6.3)** (`eq_6_61`): player `i`
  faces the empirical measure `m⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} δ_{xʲ}` of the others, whose first moment
  is the mean of the others `(N − 1)⁻¹ Σ_{j ≠ i} xʲ` (`lq_np_others`); hence the drift of (6.59)
  is `g(xⁱ, m⁻ⁱ, vⁱ)` and the integrands of (6.61) are `f(xⁱ, m⁻ⁱ, vⁱ)` and `h(xⁱ, m⁻ⁱ)`.
* **The mean of the others averages to the population mean** (`lq_np_others_avg`):
  `N⁻¹ Σᵢ (N − 1)⁻¹ Σ_{j ≠ i} xʲ = N⁻¹ Σⱼ xʲ` for `N ≥ 2`; so the average drift of (6.59) is
  `(A + Ā)x̄ + Bv̄` (`eq_6_59_mean`), the finite-`N` form of the mean dynamics (6.7).
* (6.62)–(6.64): the feedback `v̂(x) = −R⁻¹Bᵀ(P(t)x + r(t))` minimises the Lagrangian
  (`lq_ham`); the closed loop (6.63), corrected, is `BFYLinearQuadratic.ClosedLoop`.

Not formalised (level (c)): that the duplicated controls `v̂ⁱ` form an approximate Nash
equilibrium, open loop or among Lipschitz feedbacks (Sections 5.4–5.5 applied to (6.59)–(6.61)),
which needs the coupled `N`-player SDE in `ℝⁿ` and propagation of chaos.
-/

namespace BFY.LinearQuadratic

open Matrix MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}

/-- BFY, (6.59), p. 57 [level (a)]: the mean of the other players,
`(N − 1)⁻¹ Σ_{j ≠ i} xʲ`. -/
noncomputable def lq_np_others (x : Fin N → ι → ℝ) (i : Fin N) : ι → ℝ :=
  ((N : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i, x j

/-- BFY, (6.59), p. 57 [level (a)]: the drift of player `i`,
`Axⁱ + Bvⁱ + Ā(N − 1)⁻¹ Σ_{j ≠ i} xʲ`. -/
noncomputable def lq_np_drift (A Abar : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (x : Fin N → ι → ℝ)
    (v : Fin N → κ → ℝ) (i : Fin N) : ι → ℝ :=
  A *ᵥ x i + B *ᵥ v i + Abar *ᵥ lq_np_others x i

/-- BFY, (6.59)–(6.61), p. 57, with (5.1)–(5.2) and (6.1)–(6.3) [level (a)]: **the `N`-player game
is the mean field game data evaluated at the empirical measure of the others.** For `N ≥ 2`, the
first moment of `m⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} δ_{xʲ}` is the mean of the others; consequently the
drift of (6.59) is `g(xⁱ, m⁻ⁱ, vⁱ)` and the running and terminal integrands of (6.61) are
`f(xⁱ, m⁻ⁱ, vⁱ)` and `h(xⁱ, m⁻ⁱ)`. -/
theorem eq_6_61 (hN : 2 ≤ N) (A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (x : Fin N → ι → ℝ) (v : Fin N → κ → ℝ) (i : Fin N) :
    (∫ y, y ∂(((N : ℝ) - 1)⁻¹.toNNReal • ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)))
        = lq_np_others x i ∧
      lq_np_drift A Abar B x v i = lq_g A Abar B (x i) (lq_np_others x i) (v i) ∧
      (1 / 2 : ℝ) * (x i ⬝ᵥ (Q *ᵥ x i) + (x i - S *ᵥ lq_np_others x i) ⬝ᵥ
          (Qbar *ᵥ (x i - S *ᵥ lq_np_others x i)) + v i ⬝ᵥ (R *ᵥ v i)) =
        lq_f Q Qbar S R (x i) (lq_np_others x i) (v i) ∧
      (1 / 2 : ℝ) * (x i ⬝ᵥ (QT *ᵥ x i) + (x i - ST *ᵥ lq_np_others x i) ⬝ᵥ
          (QbarT *ᵥ (x i - ST *ᵥ lq_np_others x i))) =
        lq_h QT QbarT ST (x i) (lq_np_others x i) := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_smul_nnreal_measure, integral_finsetSum_measure]
    · simp only [integral_dirac, lq_np_others, NNReal.smul_def, Real.coe_toNNReal _ hN1]
    · exact fun j _ => integrable_dirac enorm_lt_top
  · simp only [lq_np_drift, lq_g]
    abel
  · simp only [lq_f]
    ring
  · rfl

omit [Fintype ι] in
/-- BFY, (6.59), p. 57 [level (a)]: **the others' means average to the population mean**:
for `N ≥ 2`, `Σᵢ (N − 1)⁻¹ Σ_{j ≠ i} xʲ = Σⱼ xʲ`. -/
theorem lq_np_others_avg (hN : 2 ≤ N) (x : Fin N → ι → ℝ) :
    ∑ i, lq_np_others x i = ∑ j, x j := by
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, x j = (∑ j, x j) - x i := fun i => by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp only [lq_np_others, h1, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  have e : (N : ℝ) • ∑ j, x j - ∑ j, x j = ((N : ℝ) - 1) • ∑ j, x j := by
    rw [sub_smul, one_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ N, e, smul_smul, inv_mul_cancel₀ hN1, one_smul]

/-- BFY, (6.59), p. 57, and (6.7), p. 46 [level (a)]: **the population mean of the drifts.** For
`N ≥ 2`, `N⁻¹ Σᵢ [Axⁱ + Bvⁱ + Ā(N − 1)⁻¹ Σ_{j ≠ i} xʲ] = (A + Ā)x̄ + Bv̄` with `x̄ = N⁻¹ Σ xʲ`,
`v̄ = N⁻¹ Σ vʲ`. -/
theorem eq_6_59_mean (hN : 2 ≤ N) (A Abar : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (x : Fin N → ι → ℝ) (v : Fin N → κ → ℝ) :
    (N : ℝ)⁻¹ • ∑ i, lq_np_drift A Abar B x v i =
      (A + Abar) *ᵥ ((N : ℝ)⁻¹ • ∑ j, x j) + B *ᵥ ((N : ℝ)⁻¹ • ∑ j, v j) := by
  simp only [lq_np_drift, Finset.sum_add_distrib, ← mulVec_sum, lq_np_others_avg hN, add_mulVec,
    mulVec_smul, smul_add]
  abel

end BFY.LinearQuadratic
