import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import LinearQuadratic.LSStability
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import LSLinearQuadraticDP.Regulator
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Stackelberg problem: the model

Ljungqvist and Sargent (LS), §19.2, pp. 840–842.

The state is `y = (z, x)`: `z ∈ ℝ^Z` the natural, predetermined state and `x ∈ ℝ^W` the
forward-looking variables. A vector on `Z ⊕ W` is written `Sum.elim z x`, a block matrix
`fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`, and a matrix with row blocks `fromRows B₁ B₂`.

* The matrix on the left of (19.2.3) has determinant `det G₂₂`, so it is invertible iff `G₂₂` is
  (`model_lhs_det`, `model_lhs_isUnit`).
* (19.2.3) blockwise: its first block is `z' = Â₁₁z + Â₁₂x + B̂₁u`, its second block
  `G₂₁z' + G₂₂x' = Â₂₁z + Â₂₂x + B̂₂u` (`eq_19_2_3`).
* (19.2.4)–(19.2.5): multiplying by the inverse of the left matrix gives `y' = Ay + Bu` with
  `A = L⁻¹Â`, `B = L⁻¹B̂` (`eq_19_2_4`).
* (19.2.6): when `Â₂₂` is invertible the second block is
  `x_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t + φ₀x_{t+1}` with `φ₀ = Â₂₂⁻¹G₂₂`, `φ₁ = −Â₂₂⁻¹Â₂₁`,
  `φ₂ = Â₂₂⁻¹G₂₁`, `φ₃ = −Â₂₂⁻¹B̂₂` (`eq_19_2_6`).

**Departure.** The book writes `φ₀ = Â₂₂⁻¹G₂₂` without stating that `Â₂₂` is invertible; it is
an explicit hypothesis here. The book's `φ₁, φ₂, φ₃` are not written out; they are given above.
-/

namespace LS.DynamicStackelberg

open Matrix

variable {Z W U : Type*} [Fintype Z] [Fintype W] [Fintype U] [DecidableEq Z] [DecidableEq W]

/-- LS, (19.2.3), p. 841: the matrix `[[I, 0], [G₂₁, G₂₂]]` on the left of (19.2.3) has
determinant `det G₂₂`. -/
theorem model_lhs_det (G21 : Matrix W Z ℝ) (G22 : Matrix W W ℝ) :
    (fromBlocks (1 : Matrix Z Z ℝ) 0 G21 G22).det = G22.det := by
  rw [det_fromBlocks_zero₁₂, det_one, one_mul]

/-- LS, p. 841: "the matrix on the left is invertible" holds iff `G₂₂` is invertible. -/
theorem model_lhs_isUnit (G21 : Matrix W Z ℝ) (G22 : Matrix W W ℝ) :
    IsUnit (fromBlocks (1 : Matrix Z Z ℝ) 0 G21 G22).det ↔ IsUnit G22.det := by
  rw [model_lhs_det]

omit [DecidableEq W] in
/-- LS, (19.2.3), p. 841, blockwise: with `y = (z, x)`, `y' = (z', x')`,
`B̂ = [B̂₁; B̂₂]`, system (19.2.3) says `z' = Â₁₁z + Â₁₂x + B̂₁u` (the natural state) and
`G₂₁z' + G₂₂x' = Â₂₁z + Â₂₂x + B̂₂u` (the followers' block). -/
theorem eq_19_2_3 (G21 : Matrix W Z ℝ) (G22 : Matrix W W ℝ) (A11 : Matrix Z Z ℝ)
    (A12 : Matrix Z W ℝ) (A21 : Matrix W Z ℝ) (A22 : Matrix W W ℝ) (B1 : Matrix Z U ℝ)
    (B2 : Matrix W U ℝ) (z z' : Z → ℝ) (x x' : W → ℝ) (u : U → ℝ) :
    fromBlocks (1 : Matrix Z Z ℝ) 0 G21 G22 *ᵥ Sum.elim z' x' =
        fromBlocks A11 A12 A21 A22 *ᵥ Sum.elim z x + fromRows B1 B2 *ᵥ u ↔
      z' = A11 *ᵥ z + A12 *ᵥ x + B1 *ᵥ u ∧
        G21 *ᵥ z' + G22 *ᵥ x' = A21 *ᵥ z + A22 *ᵥ x + B2 *ᵥ u := by
  rw [fromBlocks_mulVec, fromBlocks_mulVec, fromRows_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, add_zero]
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simpa using congrFun h (Sum.inl i)
    · simpa using congrFun h (Sum.inr i)
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | i
    · simp [h1]
    · simpa using congrFun h2 i

/-- LS, (19.2.4)–(19.2.5), p. 841: if the left matrix `L` of (19.2.3) is invertible, then
`L y' = Ây + B̂u` iff `y' = Ay + Bu` with `A = L⁻¹Â` and `B = L⁻¹B̂`. -/
theorem eq_19_2_4 {L Ahat : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (Bhat : Matrix (Z ⊕ W) U ℝ)
    (hL : IsUnit L.det) (y y' : Z ⊕ W → ℝ) (u : U → ℝ) :
    L *ᵥ y' = Ahat *ᵥ y + Bhat *ᵥ u ↔ y' = (L⁻¹ * Ahat) *ᵥ y + (L⁻¹ * Bhat) *ᵥ u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hL, one_mulVec]

omit [DecidableEq Z] in
/-- LS, (19.2.6), p. 842: if `Â₂₂` is invertible, the second block of (19.2.3),
`G₂₁z_{t+1} + G₂₂x_{t+1} = Â₂₁z_t + Â₂₂x_t + B̂₂u_t`, is equivalent to
`x_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t + φ₀x_{t+1}` with `φ₀ = Â₂₂⁻¹G₂₂`, `φ₁ = −Â₂₂⁻¹Â₂₁`,
`φ₂ = Â₂₂⁻¹G₂₁` and `φ₃ = −Â₂₂⁻¹B̂₂`. -/
theorem eq_19_2_6 (G21 : Matrix W Z ℝ) (G22 : Matrix W W ℝ) (A21 : Matrix W Z ℝ)
    {A22 : Matrix W W ℝ} (hA : IsUnit A22.det) (B2 : Matrix W U ℝ) (z z' : Z → ℝ)
    (x x' : W → ℝ) (u : U → ℝ) :
    G21 *ᵥ z' + G22 *ᵥ x' = A21 *ᵥ z + A22 *ᵥ x + B2 *ᵥ u ↔
      x = (-(A22⁻¹ * A21)) *ᵥ z + (A22⁻¹ * G21) *ᵥ z' + (-(A22⁻¹ * B2)) *ᵥ u +
        (A22⁻¹ * G22) *ᵥ x' := by
  simp only [neg_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    have hx : A22 *ᵥ x = G21 *ᵥ z' + G22 *ᵥ x' - A21 *ᵥ z - B2 *ᵥ u := by
      rw [h]
      abel
    have : x = A22⁻¹ *ᵥ (A22 *ᵥ x) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
    rw [this, hx, mulVec_sub, mulVec_sub, mulVec_add]
    abel
  · intro h
    have hx : A22 *ᵥ x = -(A21 *ᵥ z) + G21 *ᵥ z' - B2 *ᵥ u + G22 *ᵥ x' := by
      rw [h]
      simp only [mulVec_add, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hA,
        Matrix.one_mul]
      abel
    rw [hx]
    abel

end LS.DynamicStackelberg

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Solving the followers' equations forward

Ljungqvist and Sargent (LS), §19.2, p. 842: Condition A, the forward solution (19.2.7) and
footnote 6.

The followers' block (19.2.6) is `x_t = w_t + φ₀x_{t+1}` with
`w_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t`. Everything is first proved for a continuous linear map `T` on a
Banach space whose powers decay, `‖Tⁿv‖ ≤ K aⁿ‖v‖`, and data growing at most like `bᵗ` with
`ab < 1`:

* the partial-sum identity `x_t = ∑_{j<N} Tʲw_{t+j} + Tᴺx_{t+N}` (`fwd_partial`);
* every solution growing at most like `bᵗ` is the forward sum `x_t = ∑ⱼ Tʲw_{t+j}`
  (`fwd_hasSum`), so there is at most one (`fwd_unique`);
* the forward sum exists and solves the equation (`fwd_sol_eq`, `fwd_sol_norm_le`).

For matrices, Condition A ("the eigenvalues of `φ₀` are bounded in modulus by 1", read as the
strict bound, Miao's `ls_Stable`) gives the decay (`fwd_matrix_decay`), and:

* (19.2.7): for bounded `z`, `u`, the unique bounded solution of (19.2.6) is
  `x_t = ∑ⱼ φ₀ʲ[φ₁z_{t+j} + φ₂z_{t+j+1} + φ₃u_{t+j}]` (`eq_19_2_7`, `eq_19_2_7_unique`,
  `eq_19_2_7_exists`).

**Footnote 6 is false as printed.** It says that eigenvalues of `φ₀` bounded in modulus by
`β^{-1/2}` suffice. For a scalar `φ₀ = a` with `1 < a` and `a²β < 1` (such an `a` exists for every
`β ∈ (0, 1)`, `footnote_19_6_exists`), with `w_t = 1`, the series (19.2.7) diverges and
`x_t = w_t + ax_{t+1}` has two different bounded solutions (`footnote_19_6_false`). What is true
(`footnote_19_6_corrected`): for paths that may grow like `β^{-t/2}`, which is the growth that
`√β`-stability of the leader's closed loop allows, the forward solution holds when the
eigenvalues of `φ₀` are bounded in modulus by `β^{1/2}` (`β^{-1/2}·φ₀` stable). This is a
strengthening of Condition A, not a weakening.
-/

namespace LS.DynamicStackelberg

open Matrix Filter Topology
open Miao.LinearQuadratic

/-! ### The forward solution for a decaying operator -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- LS, (19.2.6)–(19.2.7), p. 842: iterating `x_t = w_t + Tx_{t+1}` forward `N` times gives
`x_t = ∑_{j<N} Tʲw_{t+j} + Tᴺx_{t+N}`. -/
theorem fwd_partial (T : E →L[ℝ] E) {x w : ℕ → E} (hx : ∀ t, x t = w t + T (x (t + 1)))
    (t N : ℕ) :
    x t = ∑ j ∈ Finset.range N, (T ^ j) (w (t + j)) + (T ^ N) (x (t + N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, hx (t + N), map_add, ← mul_apply_eq_comp, ← pow_succ,
      show t + N + 1 = t + (N + 1) by ring, add_assoc]

/-- The terms of the forward sum are summable in norm when `‖Tⁿv‖ ≤ K aⁿ‖v‖`,
`‖w_t‖ ≤ C bᵗ` and `ab < 1`. -/
theorem fwd_summable (T : E →L[ℝ] E) {K a b Cw : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b < 1) (hT : ∀ n v, ‖(T ^ n) v‖ ≤ K * a ^ n * ‖v‖) {w : ℕ → E}
    (hw : ∀ t, ‖w t‖ ≤ Cw * b ^ t) (t : ℕ) :
    Summable (fun j => ‖(T ^ j) (w (t + j))‖) := by
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
    ((summable_geometric_of_lt_one (mul_nonneg ha hb) hab).mul_left (K * Cw * b ^ t))
  calc ‖(T ^ j) (w (t + j))‖ ≤ K * a ^ j * ‖w (t + j)‖ := hT j _
    _ ≤ K * a ^ j * (Cw * b ^ (t + j)) := mul_le_mul_of_nonneg_left (hw _) (by positivity)
    _ = K * Cw * b ^ t * (a * b) ^ j := by rw [pow_add, mul_pow]; ring

/-- LS, (19.2.7), p. 842, abstractly: if `‖Tⁿv‖ ≤ K aⁿ‖v‖`, `ab < 1`, and `x`, `w` grow at most
like `bᵗ`, then every solution of `x_t = w_t + Tx_{t+1}` is the forward sum
`x_t = ∑ⱼ Tʲw_{t+j}`. -/
theorem fwd_hasSum [CompleteSpace E] (T : E →L[ℝ] E) {K a b Cw Cx : ℝ} (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) (hT : ∀ n v, ‖(T ^ n) v‖ ≤ K * a ^ n * ‖v‖)
    {x w : ℕ → E} (hw : ∀ t, ‖w t‖ ≤ Cw * b ^ t) (hxb : ∀ t, ‖x t‖ ≤ Cx * b ^ t)
    (hx : ∀ t, x t = w t + T (x (t + 1))) (t : ℕ) :
    HasSum (fun j => (T ^ j) (w (t + j))) (x t) := by
  have hs := (fwd_summable T hK ha hb hab hT hw t).of_norm
  rw [hs.hasSum_iff_tendsto_nat]
  have hlim : Tendsto (fun N => (T ^ N) (x (t + N))) atTop (𝓝 0) := by
    have hg : Tendsto (fun N => K * Cx * b ^ t * (a * b) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg ha hb) hab).const_mul
        (K * Cx * b ^ t)
    refine squeeze_zero_norm (fun N => ?_) hg
    calc ‖(T ^ N) (x (t + N))‖ ≤ K * a ^ N * ‖x (t + N)‖ := hT N _
      _ ≤ K * a ^ N * (Cx * b ^ (t + N)) := mul_le_mul_of_nonneg_left (hxb _) (by positivity)
      _ = K * Cx * b ^ t * (a * b) ^ N := by rw [pow_add, mul_pow]; ring
  have hp : (fun N => ∑ j ∈ Finset.range N, (T ^ j) (w (t + j))) =
      fun N => x t - (T ^ N) (x (t + N)) :=
    funext fun N => by rw [eq_sub_iff_add_eq]; exact (fwd_partial T hx t N).symm
  rw [hp]
  simpa using (tendsto_const_nhds (x := x t)).sub hlim

/-- LS, p. 842: under the hypotheses of `fwd_hasSum` the solution is unique: two solutions of
`x_t = w_t + Tx_{t+1}` growing at most like `bᵗ` coincide. -/
theorem fwd_unique [CompleteSpace E] (T : E →L[ℝ] E) {K a b Cw Cx Cx' : ℝ} (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) (hT : ∀ n v, ‖(T ^ n) v‖ ≤ K * a ^ n * ‖v‖)
    {x x' w : ℕ → E} (hw : ∀ t, ‖w t‖ ≤ Cw * b ^ t) (hxb : ∀ t, ‖x t‖ ≤ Cx * b ^ t)
    (hxb' : ∀ t, ‖x' t‖ ≤ Cx' * b ^ t) (hx : ∀ t, x t = w t + T (x (t + 1)))
    (hx' : ∀ t, x' t = w t + T (x' (t + 1))) : x = x' :=
  funext fun t => (fwd_hasSum T hK ha hb hab hT hw hxb hx t).unique
    (fwd_hasSum T hK ha hb hab hT hw hxb' hx' t)

/-- The forward sum `x_t = ∑ⱼ Tʲw_{t+j}` of (19.2.7). -/
noncomputable def fwdSol (T : E →L[ℝ] E) (w : ℕ → E) (t : ℕ) : E :=
  ∑' j, (T ^ j) (w (t + j))

/-- LS, (19.2.7), p. 842: the forward sum solves `x_t = w_t + Tx_{t+1}`. -/
theorem fwd_sol_eq [CompleteSpace E] (T : E →L[ℝ] E) {K a b Cw : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * b < 1) (hT : ∀ n v, ‖(T ^ n) v‖ ≤ K * a ^ n * ‖v‖) {w : ℕ → E}
    (hw : ∀ t, ‖w t‖ ≤ Cw * b ^ t) (t : ℕ) :
    fwdSol T w t = w t + T (fwdSol T w (t + 1)) := by
  have h0 := ((fwd_summable T hK ha hb hab hT hw t).of_norm).hasSum
  have h1 := ((fwd_summable T hK ha hb hab hT hw (t + 1)).of_norm).hasSum.mapL T
  have h3 := (hasSum_nat_add_iff' 1).2 h0
  have hf : (fun j => T ((T ^ j) (w (t + 1 + j)))) =
      fun n => (T ^ (n + 1)) (w (t + (n + 1))) := funext fun j => by
    rw [pow_succ', mul_apply_eq_comp, show t + 1 + j = t + (j + 1) by ring]
  rw [hf] at h1
  have h4 := h3.unique h1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, add_zero,
    one_apply_eq_self] at h4
  unfold fwdSol
  rw [← h4]
  abel

/-- The forward sum grows at most like `bᵗ`: `‖x_t‖ ≤ K C bᵗ/(1 − ab)`. -/
theorem fwd_sol_norm_le (T : E →L[ℝ] E) {K a b Cw : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * b < 1) (hT : ∀ n v, ‖(T ^ n) v‖ ≤ K * a ^ n * ‖v‖) {w : ℕ → E}
    (hw : ∀ t, ‖w t‖ ≤ Cw * b ^ t) (t : ℕ) :
    ‖fwdSol T w t‖ ≤ K * Cw / (1 - a * b) * b ^ t := by
  have hg := (hasSum_geometric_of_lt_one (mul_nonneg ha hb) hab).mul_left (K * Cw * b ^ t)
  have h := tsum_of_norm_bounded hg fun j => (show ‖(T ^ j) (w (t + j))‖ ≤
      K * Cw * b ^ t * (a * b) ^ j from by
    calc ‖(T ^ j) (w (t + j))‖ ≤ K * a ^ j * ‖w (t + j)‖ := hT j _
      _ ≤ K * a ^ j * (Cw * b ^ (t + j)) := mul_le_mul_of_nonneg_left (hw _) (by positivity)
      _ = K * Cw * b ^ t * (a * b) ^ j := by rw [pow_add, mul_pow]; ring)
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv]
  ring

/-! ### Matrices -/

/-- A matrix as a continuous linear map on `ℝⁿ` with the sup norm. -/
noncomputable def fwdCLM {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- `fwdCLM M v = Mv`. -/
theorem fwdCLM_apply {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) :
    fwdCLM M v = M *ᵥ v := by
  simp [fwdCLM]

/-- Powers of `fwdCLM M` are the matrix powers: `(fwdCLM M)ⁿ v = Mⁿv`. -/
theorem fwdCLM_pow_apply {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (n : ℕ)
    (v : X → ℝ) : (fwdCLM M ^ n) v = (M ^ n) *ᵥ v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, fwdCLM_apply, mulVec_mulVec, ← pow_succ]

/-- LS, Condition A, p. 842: if every eigenvalue of `φ₀` has modulus below one (Miao's
`ls_Stable`), the powers decay geometrically, `‖φ₀ⁿv‖ ≤ K aⁿ‖v‖` with `0 ≤ a < 1`. -/
theorem fwd_matrix_decay {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hM : ls_Stable M) :
    ∃ K a : ℝ, 0 ≤ K ∧ 0 ≤ a ∧ a < 1 ∧ ∀ n v, ‖(fwdCLM M ^ n) v‖ ≤ K * a ^ n * ‖v‖ := by
  obtain ⟨K, a, ha0, ha1, hK0, hK⟩ := hasGeomDecay_of_isStableMatrix M hM
  exact ⟨K, a, hK0, ha0, ha1, fun n v => by rw [fwdCLM_pow_apply]; exact hK n v⟩

/-- If `s⁻¹M` is stable (`s > 0`: every eigenvalue of `M` has modulus below `s`), then
`‖Mⁿv‖ ≤ K (as)ⁿ‖v‖` with `0 ≤ a < 1`. -/
theorem fwd_matrix_decay_scaled {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    {s : ℝ} (hs : 0 < s) (hM : ls_Stable (s⁻¹ • M)) :
    ∃ K a : ℝ, 0 ≤ K ∧ 0 ≤ a ∧ a < 1 ∧
      ∀ n v, ‖(fwdCLM M ^ n) v‖ ≤ K * (a * s) ^ n * ‖v‖ := by
  obtain ⟨K, a, ha0, ha1, hK0, hK⟩ := hasGeomDecay_of_isStableMatrix _ hM
  refine ⟨K, a, hK0, ha0, ha1, fun n v => ?_⟩
  have he : (M ^ n) *ᵥ v = s ^ n • (((s⁻¹ • M) ^ n) *ᵥ v) := by
    rw [smul_pow, smul_mulVec, smul_smul, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow,
      one_smul]
  rw [fwdCLM_pow_apply, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_pow]
  have := hK n v
  calc s ^ n * ‖((s⁻¹ • M) ^ n) *ᵥ v‖ ≤ s ^ n * (K * a ^ n * ‖v‖) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = K * (a ^ n * s ^ n) * ‖v‖ := by ring

/-- A closed loop `y_{t+1} = My_t` with `sM` stable (`s > 0`) grows at most like `s^{-t}`:
`‖y_t‖ ≤ K (a/s)ᵗ‖y₀‖` with `0 ≤ a < 1`. -/
theorem fwd_closed_loop_growth {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    {s : ℝ} (hs : 0 < s) (hM : ls_Stable (s • M)) :
    ∃ K a : ℝ, 0 ≤ K ∧ 0 ≤ a ∧ a < 1 ∧ ∀ y : ℕ → X → ℝ, (∀ t, y (t + 1) = M *ᵥ y t) →
      ∀ t, ‖y t‖ ≤ K * ‖y 0‖ * (a / s) ^ t := by
  have hM' : ls_Stable (s⁻¹⁻¹ • M) := by rwa [inv_inv]
  obtain ⟨K, a, hK0, ha0, ha1, hK⟩ := fwd_matrix_decay_scaled (inv_pos.2 hs) hM'
  refine ⟨K, a, hK0, ha0, ha1, fun y hy t => ?_⟩
  have hyt : y t = (M ^ t) *ᵥ y 0 := by
    induction t with
    | zero => simp
    | succ t ih => rw [hy, ih, mulVec_mulVec, ← pow_succ']
  rw [hyt, ← fwdCLM_pow_apply, div_eq_mul_inv]
  have := hK t (y 0)
  linarith

/-- The block of a vector on `Z ⊕ W` has norm at most the norm of the vector. -/
theorem fwd_norm_inr_le {Z W : Type*} [Fintype Z] [Fintype W] (y : Z ⊕ W → ℝ) :
    ‖fun i => y (Sum.inr i)‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => norm_le_pi_norm y (Sum.inr i)

/-- The `z`-block of a vector on `Z ⊕ W` has norm at most the norm of the vector. -/
theorem fwd_norm_inl_le {Z W : Type*} [Fintype Z] [Fintype W] (y : Z ⊕ W → ℝ) :
    ‖fun i => y (Sum.inl i)‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => norm_le_pi_norm y (Sum.inl i)

/-! ### (19.2.7) -/

variable {Z W U : Type*} [Fintype Z] [Fintype W] [Fintype U] [DecidableEq W]

omit [DecidableEq W] in
/-- The forcing term `w_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t` of (19.2.6) grows at most like `bᵗ` when
`z`, `u` do. -/
theorem fwd_forcing_bound (φ1 φ2 : Matrix W Z ℝ) (φ3 : Matrix W U ℝ) {b C : ℝ}
    {z : ℕ → Z → ℝ} {u : ℕ → U → ℝ} (hz : ∀ t, ‖z t‖ ≤ C * b ^ t)
    (hu : ∀ t, ‖u t‖ ≤ C * b ^ t) (t : ℕ) :
    ‖φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t‖ ≤
      ((‖fwdCLM φ1‖ + ‖fwdCLM φ2‖ * b + ‖fwdCLM φ3‖) * C) * b ^ t := by
  have h1 := (fwdCLM φ1).le_opNorm (z t)
  have h2 := (fwdCLM φ2).le_opNorm (z (t + 1))
  have h3 := (fwdCLM φ3).le_opNorm (u t)
  rw [fwdCLM_apply] at h1 h2 h3
  have n1 := mul_le_mul_of_nonneg_left (hz t) (norm_nonneg (fwdCLM φ1))
  have n2 := mul_le_mul_of_nonneg_left (hz (t + 1)) (norm_nonneg (fwdCLM φ2))
  have n3 := mul_le_mul_of_nonneg_left (hu t) (norm_nonneg (fwdCLM φ3))
  calc ‖φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t‖
      ≤ ‖φ1 *ᵥ z t‖ + ‖φ2 *ᵥ z (t + 1)‖ + ‖φ3 *ᵥ u t‖ := norm_add₃_le
    _ ≤ ‖fwdCLM φ1‖ * (C * b ^ t) + ‖fwdCLM φ2‖ * (C * b ^ (t + 1)) +
        ‖fwdCLM φ3‖ * (C * b ^ t) := by linarith
    _ = _ := by ring

/-- LS, (19.2.6)–(19.2.7), p. 842, in growth form: if `‖φ₀ⁿv‖ ≤ K aⁿ‖v‖`, `ab < 1`, and `z`,
`u`, `x` grow at most like `bᵗ` and satisfy (19.2.6)
`x_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t + φ₀x_{t+1}` for all `t`, then
`x_t = ∑ⱼ φ₀ʲ[φ₁z_{t+j} + φ₂z_{t+j+1} + φ₃u_{t+j}]`. -/
theorem fwd_matrix_hasSum (φ0 : Matrix W W ℝ) (φ1 φ2 : Matrix W Z ℝ) (φ3 : Matrix W U ℝ)
    {K a b C : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1)
    (hT : ∀ n v, ‖(fwdCLM φ0 ^ n) v‖ ≤ K * a ^ n * ‖v‖) {z : ℕ → Z → ℝ} {u : ℕ → U → ℝ}
    {x : ℕ → W → ℝ} (hz : ∀ t, ‖z t‖ ≤ C * b ^ t) (hu : ∀ t, ‖u t‖ ≤ C * b ^ t)
    (hxb : ∀ t, ‖x t‖ ≤ C * b ^ t)
    (hx : ∀ t, x t = φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t + φ0 *ᵥ x (t + 1)) (t : ℕ) :
    HasSum (fun j => (φ0 ^ j) *ᵥ (φ1 *ᵥ z (t + j) + φ2 *ᵥ z (t + j + 1) + φ3 *ᵥ u (t + j)))
      (x t) := by
  have h := fwd_hasSum (fwdCLM φ0) hK ha hb hab hT
    (w := fun t => φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t)
    (fwd_forcing_bound φ1 φ2 φ3 hz hu) hxb (fun t => by rw [fwdCLM_apply]; exact hx t) t
  simpa only [fwdCLM_pow_apply] using h

/-- LS, (19.2.7), p. 842, under Condition A: if every eigenvalue of `φ₀` has modulus below one,
and `z`, `u`, `x` are bounded and satisfy (19.2.6) for all `t`, then
`x_t = ∑_{j≥0} φ₀ʲ[φ₁z_{t+j} + φ₂z_{t+j+1} + φ₃u_{t+j}]` (the series converges). -/
theorem eq_19_2_7 {φ0 : Matrix W W ℝ} (hA : ls_Stable φ0) (φ1 φ2 : Matrix W Z ℝ)
    (φ3 : Matrix W U ℝ) {C : ℝ} {z : ℕ → Z → ℝ} {u : ℕ → U → ℝ} {x : ℕ → W → ℝ}
    (hz : ∀ t, ‖z t‖ ≤ C) (hu : ∀ t, ‖u t‖ ≤ C) (hxb : ∀ t, ‖x t‖ ≤ C)
    (hx : ∀ t, x t = φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t + φ0 *ᵥ x (t + 1)) (t : ℕ) :
    HasSum (fun j => (φ0 ^ j) *ᵥ (φ1 *ᵥ z (t + j) + φ2 *ᵥ z (t + j + 1) + φ3 *ᵥ u (t + j)))
      (x t) := by
  obtain ⟨K, a, hK, ha0, ha1, hT⟩ := fwd_matrix_decay hA
  exact fwd_matrix_hasSum φ0 φ1 φ2 φ3 hK ha0 zero_le_one (by simpa using ha1) hT
    (by simpa using hz) (by simpa using hu) (by simpa using hxb) hx t

/-- LS, p. 842 ("stable if solved forward"): under Condition A, (19.2.6) has at most one bounded
solution `x` for given bounded `z`, `u`. -/
theorem eq_19_2_7_unique {φ0 : Matrix W W ℝ} (hA : ls_Stable φ0) (φ1 φ2 : Matrix W Z ℝ)
    (φ3 : Matrix W U ℝ) {C : ℝ} {z : ℕ → Z → ℝ} {u : ℕ → U → ℝ} {x x' : ℕ → W → ℝ}
    (hz : ∀ t, ‖z t‖ ≤ C) (hu : ∀ t, ‖u t‖ ≤ C) (hxb : ∀ t, ‖x t‖ ≤ C)
    (hxb' : ∀ t, ‖x' t‖ ≤ C)
    (hx : ∀ t, x t = φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t + φ0 *ᵥ x (t + 1))
    (hx' : ∀ t, x' t = φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t + φ0 *ᵥ x' (t + 1)) :
    x = x' :=
  funext fun t => (eq_19_2_7 hA φ1 φ2 φ3 hz hu hxb hx t).unique
    (eq_19_2_7 hA φ1 φ2 φ3 hz hu hxb' hx' t)

/-- LS, (19.2.7), p. 842: under Condition A, for bounded `z`, `u` the forward sum (19.2.7)
converges, is bounded, and solves (19.2.6) for every `t`. -/
theorem eq_19_2_7_exists {φ0 : Matrix W W ℝ} (hA : ls_Stable φ0) (φ1 φ2 : Matrix W Z ℝ)
    (φ3 : Matrix W U ℝ) {C : ℝ} {z : ℕ → Z → ℝ} {u : ℕ → U → ℝ} (hz : ∀ t, ‖z t‖ ≤ C)
    (hu : ∀ t, ‖u t‖ ≤ C) :
    ∃ x : ℕ → W → ℝ, (∃ C', ∀ t, ‖x t‖ ≤ C') ∧
      ∀ t, x t = φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t + φ0 *ᵥ x (t + 1) := by
  obtain ⟨K, a, hK, ha0, ha1, hT⟩ := fwd_matrix_decay hA
  have hab : a * 1 < 1 := by simpa using ha1
  have hw := fwd_forcing_bound φ1 φ2 φ3 (b := 1) (C := C) (z := z) (u := u)
    (by simpa using hz) (by simpa using hu)
  refine ⟨fwdSol (fwdCLM φ0) (fun t => φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t),
    ⟨K * ((‖fwdCLM φ1‖ + ‖fwdCLM φ2‖ * 1 + ‖fwdCLM φ3‖) * C) / (1 - a * 1), fun t => ?_⟩,
    fun t => ?_⟩
  · have := fwd_sol_norm_le (fwdCLM φ0) hK ha0 zero_le_one hab hT hw t
    rwa [one_pow, mul_one] at this
  · have := fwd_sol_eq (fwdCLM φ0) hK ha0 zero_le_one hab hT hw t
    rwa [fwdCLM_apply] at this

/-! ### Footnote 6 -/

/-- LS, footnote 6, p. 842: for every `β ∈ (0, 1)` there is `a > 1` with `a²β < 1`, i.e. an
eigenvalue `a` with `1 < |a| < β^{-1/2}` admitted by the footnote. -/
theorem footnote_19_6_exists {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ a : ℝ, 1 < a ∧ a ^ 2 * β < 1 := by
  refine ⟨Real.sqrt ((1 + β⁻¹) / 2), ?_, ?_⟩
  · have h1 : 1 < β⁻¹ := one_lt_inv₀ hβ0 |>.2 hβ1
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  · rw [Real.sq_sqrt (by positivity)]
    have : (1 + β⁻¹) / 2 * β = (β + 1) / 2 := by field_simp
    rw [this]
    linarith

/-- LS, footnote 6, p. 842, **false as printed**: with a scalar `φ₀ = a > 1` (allowed by the
footnote when `a²β < 1`) and `w_t = 1`, the forward series `∑ aʲw_{t+j}` of (19.2.7) diverges,
and `x_t = w_t + ax_{t+1}` has two different bounded solutions, `x_t = 1/(1 − a)` and
`x_t = 1/(1 − a) + a^{-t}`. -/
theorem footnote_19_6_false {a : ℝ} (ha : 1 < a) :
    ¬ Summable (fun j : ℕ => a ^ j * 1) ∧
      ∃ x x' : ℕ → ℝ, x ≠ x' ∧ (∀ t, x t = 1 + a * x (t + 1)) ∧
        (∀ t, x' t = 1 + a * x' (t + 1)) ∧ (∀ t, |x t| ≤ |1 / (1 - a)| + 1) ∧
        ∀ t, |x' t| ≤ |1 / (1 - a)| + 1 := by
  have ha0 : 0 < a := by linarith
  have h1a : 1 - a ≠ 0 := by linarith
  refine ⟨fun hs => ?_, fun _ => 1 / (1 - a), fun t => 1 / (1 - a) + a⁻¹ ^ t, ?_, fun _ => ?_,
    fun t => ?_, fun _ => by linarith, fun t => ?_⟩
  · have ht := hs.tendsto_atTop_zero
    simp only [mul_one] at ht
    have hge : ∀ j : ℕ, 1 ≤ a ^ j := fun j => one_le_pow₀ ha.le
    have := ge_of_tendsto' ht hge
    linarith
  · intro h
    have := congrFun h 0
    simp at this
  · field_simp
    ring
  · simp only [pow_succ]
    field_simp
    ring
  · have hp : 0 ≤ a⁻¹ ^ t := by positivity
    have hp1 : a⁻¹ ^ t ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha.le)
    calc |1 / (1 - a) + a⁻¹ ^ t| ≤ |1 / (1 - a)| + |a⁻¹ ^ t| := abs_add_le _ _
      _ ≤ |1 / (1 - a)| + 1 := by rw [abs_of_nonneg hp]; linarith

/-- LS, footnote 6, p. 842, **corrected**: when the leader's closed loop is only `√β`-stable,
paths may grow like `β^{-t/2}`. If every eigenvalue of `φ₀` has modulus below `β^{1/2}`
(`β^{-1/2}φ₀` stable) and `z`, `u`, `x` satisfy (19.2.6) and grow at most like `β^{-t/2}`, then
(19.2.7) holds. -/
theorem footnote_19_6_corrected {β : ℝ} (hβ : 0 < β) {φ0 : Matrix W W ℝ}
    (hA : ls_Stable ((Real.sqrt β)⁻¹ • φ0)) (φ1 φ2 : Matrix W Z ℝ) (φ3 : Matrix W U ℝ)
    {C : ℝ} {z : ℕ → Z → ℝ} {u : ℕ → U → ℝ} {x : ℕ → W → ℝ}
    (hz : ∀ t, ‖z t‖ ≤ C * (Real.sqrt β)⁻¹ ^ t) (hu : ∀ t, ‖u t‖ ≤ C * (Real.sqrt β)⁻¹ ^ t)
    (hxb : ∀ t, ‖x t‖ ≤ C * (Real.sqrt β)⁻¹ ^ t)
    (hx : ∀ t, x t = φ1 *ᵥ z t + φ2 *ᵥ z (t + 1) + φ3 *ᵥ u t + φ0 *ᵥ x (t + 1)) (t : ℕ) :
    HasSum (fun j => (φ0 ^ j) *ᵥ (φ1 *ᵥ z (t + j) + φ2 *ᵥ z (t + j + 1) + φ3 *ᵥ u (t + j)))
      (x t) := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  obtain ⟨K, a, hK, ha0, ha1, hT⟩ := fwd_matrix_decay_scaled hs hA
  have hab : a * Real.sqrt β * (Real.sqrt β)⁻¹ < 1 := by
    rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    exact ha1
  exact fwd_matrix_hasSum φ0 φ1 φ2 φ3 hK (by positivity) (by positivity) hab hT hz hu hxb hx t

end LS.DynamicStackelberg

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The recursive formulation: dynamic programming squared

Ljungqvist and Sargent (LS), §19.3–§19.4, pp. 843–846.

The leader's loss is `r(y, u) = y'Ry + u'Qu` (19.2.1) and the transition `y' = Ay + Bu` (19.2.5),
with `y = (z, x)` on `Z ⊕ W`. We use LS Chapter 5's Riccati operator `ric` and gain `gainF`
(`LS.LinearQuadraticDP`), which are Miao's `T` and `F`.

**Subproblem 1** (§19.4.2).
* (19.4.3)–(19.4.4): completing the square, for symmetric `R`, `Q`, `P` and invertible
  `Q + βB'PB`: `−y'Ry − u'Qu − β(Ay + Bu)'P(Ay + Bu) = −y'ric(P)y − (u + Fy)'(Q + βB'PB)(u + Fy)`
  (`eq_19_4_3`).
* (19.4.6)–(19.4.7): if `Q + βB'PB ≻ 0` the maximum over `u` is `−y'ric(P)y`, attained exactly
  at `u = −Fy`, `F = β(Q + βB'PB)⁻¹B'PA` (`eq_19_4_7`). No sign condition on `R` or `P` is
  needed, which matters because the `R` of §19.5 is indefinite.
* (19.4.5): `v(y) = −y'Py` solves the Bellman equation (19.4.3) iff `P` solves the Riccati
  equation (`eq_19_4_5`).

**Subproblem 2** (§19.4.3).
* (19.4.8): `v(z, x) = −z'P₁₁z − 2x'P₂₁z − x'P₂₂x` (`eq_19_4_8`), whose variation in `x` is
  `2h'(P₂₁z + P₂₂x) + h'P₂₂h` (`eq_19_4_9_variation`): the gradient is `−2P₂₁z − 2P₂₂x`.
* (19.4.9): for `P₂₂ ≻ 0`, `x₀ = −P₂₂⁻¹P₂₁z₀` is the unique maximiser (`eq_19_4_9`), and the
  maximum is `w(z₀) = −z₀'(P₁₁ − P₁₂P₂₂⁻¹P₂₁)z₀` (`eq_19_4_2_value`).
* (19.4.10)–(19.4.11): the shadow price `μ = Py` has `μ_x = P₂₁z + P₂₂x`, and (19.4.9) iff
  `μ_{x0} = 0` (`eq_19_4_10`, `eq_19_4_11`).

**The Stackelberg plan** (§19.3, §19.4.4). Under LS Chapter 5's conditions (`R ≻ 0`, `Q ≻ 0`,
`(√βA, √βB)` stabilizable, `β > 0`):
* the positive semidefinite Riccati solution is the value of subproblem 1 (`stack_value`), is
  positive definite (`stack_P_posDef`), so `P₂₂ ≻ 0` (`stack_P22_posDef`);
* the recursive plan `x₀ = −P₂₂⁻¹P₂₁z₀`, `u_t = −Fy_t` solves the Stackelberg problem: every
  feasible `(x₀, y, u)` from `z₀` loses at least `z₀'(P₁₁ − P₁₂P₂₂⁻¹P₂₁)z₀`, which the plan
  attains (`stackelberg_plan`).

**Time inconsistency** (§19.4.5). The continuation from date `t` of the plan's path is a
Stackelberg plan from `z_t` iff `μ_{xt} = 0` (`time_inconsistency`); Exercise 19.1(f) shows that
`μ_{x1} ≠ 0` happens. The shadow prices obey `μ_t = Ry_t + βA'μ_{t+1}` and
`Qu_t + βB'μ_{t+1} = 0` (`stack_costate`, `stack_costate_path`). Footnote 9 ("`μ_{xt}` different
from zero at `t ≥ 1`") fails when `z₀ = 0` (`footnote_19_9_zero`).

**The closed loop and (19.2.7).** Along the plan's path the followers' variables are the forward
sum (19.2.7) whenever the path obeys (19.2.6) and the eigenvalues of `φ₀` have modulus below
`β^{1/2}` (`stack_forward`; the closed loop is only `√β`-stable, `stack_closed_loop_stable`).
-/

namespace LS.DynamicStackelberg

open Matrix Filter Topology
open Miao.LinearQuadratic

variable {Y Z W U : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype W] [Fintype U]
  [DecidableEq Z] [DecidableEq W] [DecidableEq U]

/-! ### Subproblem 1 -/

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq W] in
/-- LS, (19.4.3)–(19.4.4), p. 844, completing the square: for symmetric `R`, `Q`, `P` and
invertible `G = Q + βB'PB`, the right side of the Bellman equation is
`−y'Ry − u'Qu − β(Ay + Bu)'P(Ay + Bu) = −y'ric(P)y − (u + Fy)'G(u + Fy)`. -/
theorem eq_19_4_3 (β : ℝ) (A : Matrix Y Y ℝ) (B : Matrix Y U ℝ) (R : Matrix Y Y ℝ)
    {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) {P : Matrix Y Y ℝ} (hP : Pᵀ = P)
    (hG : IsUnit (Q + β • (Bᵀ * P * B)).det) (y : Y → ℝ) (u : U → ℝ) :
    -(y ⬝ᵥ (R *ᵥ y)) - u ⬝ᵥ (Q *ᵥ u) - β * ((A *ᵥ y + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ y + B *ᵥ u))) =
      -(y ⬝ᵥ (LinearQuadraticDP.ric β A B R Q P *ᵥ y)) -
        (u + LinearQuadraticDP.gainF β A B Q P *ᵥ y) ⬝ᵥ
          ((Q + β • (Bᵀ * P * B)) *ᵥ (u + LinearQuadraticDP.gainF β A B Q P *ᵥ y)) := by
  set L := LinearQuadraticDP.lqp β A B (0 : Matrix Y Unit ℝ) R Q
  have hGe : L.G P = Q + β • (Bᵀ * P * B) := rfl
  have h := L.loss_add_cont hQ hP (by rw [hGe]; exact hG) y u
  rw [LinearQuadraticDP.reg_loss_eq, LinearQuadraticDP.reg_T_eq, LinearQuadraticDP.reg_F_eq,
    hGe] at h
  change (y ⬝ᵥ (R *ᵥ y) + u ⬝ᵥ (Q *ᵥ u)) + β * ((A *ᵥ y + B *ᵥ u) ⬝ᵥ
    (P *ᵥ (A *ᵥ y + B *ᵥ u))) = _ at h
  linarith

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq W] in
/-- LS, (19.4.6)–(19.4.7), p. 845: if `Q + βB'PB` is positive definite (and `R`, `Q`, `P` are
symmetric; no sign condition on `R` or `P`), the maximum of the right side of (19.4.3) over
`u` is `−y'ric(P)y`, attained exactly at `u = −Fy` with `F = β(Q + βB'PB)⁻¹B'PA`. -/
theorem eq_19_4_7 (β : ℝ) (A : Matrix Y Y ℝ) (B : Matrix Y U ℝ) (R : Matrix Y Y ℝ)
    {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) {P : Matrix Y Y ℝ} (hP : Pᵀ = P)
    (hG : (Q + β • (Bᵀ * P * B)).PosDef) (y : Y → ℝ) :
    IsGreatest (Set.range fun u : U → ℝ => -(y ⬝ᵥ (R *ᵥ y)) - u ⬝ᵥ (Q *ᵥ u) -
        β * ((A *ᵥ y + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ y + B *ᵥ u))))
        (-(y ⬝ᵥ (LinearQuadraticDP.ric β A B R Q P *ᵥ y))) ∧
      ∀ u : U → ℝ, -(y ⬝ᵥ (R *ᵥ y)) - u ⬝ᵥ (Q *ᵥ u) -
          β * ((A *ᵥ y + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ y + B *ᵥ u))) =
          -(y ⬝ᵥ (LinearQuadraticDP.ric β A B R Q P *ᵥ y)) ↔
        u = -(LinearQuadraticDP.gainF β A B Q P *ᵥ y) := by
  have hu := (isUnit_iff_isUnit_det _).1 hG.isUnit
  have hG' := SS.LQProblem.posDef_iff_real.1 hG
  have hq : ∀ v, 0 ≤ v ⬝ᵥ ((Q + β • (Bᵀ * P * B)) *ᵥ v) :=
    (SS.LQProblem.posSemidef_iff_real.1 hG.posSemidef).2
  have key := eq_19_4_3 β A B R hQ hP hu y
  refine ⟨⟨⟨-(LinearQuadraticDP.gainF β A B Q P *ᵥ y), ?_⟩, ?_⟩, fun u => ?_⟩
  · simp only
    rw [key, neg_add_cancel, mulVec_zero, dotProduct_zero, sub_zero]
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [key]
    linarith [hq (u + LinearQuadraticDP.gainF β A B Q P *ᵥ y)]
  · rw [key, sub_eq_self]
    constructor
    · intro h
      by_contra hne
      have : u + LinearQuadraticDP.gainF β A B Q P *ᵥ y ≠ 0 :=
        fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
      linarith [hG'.2 this]
    · rintro rfl
      rw [neg_add_cancel, mulVec_zero, dotProduct_zero]

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq W] in
/-- LS, (19.4.5), p. 844: for symmetric `R`, `Q`, `P` with `Q + βB'PB ≻ 0`, the guess
`v(y) = −y'Py` solves the Bellman equation (19.4.3)–(19.4.4) at every `y` iff `P` solves the
algebraic Riccati equation `P = R + βA'PA − β²A'PB(Q + βB'PB)⁻¹B'PA`. -/
theorem eq_19_4_5 (β : ℝ) (A : Matrix Y Y ℝ) (B : Matrix Y U ℝ) {R : Matrix Y Y ℝ}
    (hR : Rᵀ = R) {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) {P : Matrix Y Y ℝ} (hP : Pᵀ = P)
    (hG : (Q + β • (Bᵀ * P * B)).PosDef) :
    (∀ y, IsGreatest (Set.range fun u : U → ℝ => -(y ⬝ᵥ (R *ᵥ y)) - u ⬝ᵥ (Q *ᵥ u) -
        β * ((A *ᵥ y + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ y + B *ᵥ u)))) (-(y ⬝ᵥ (P *ᵥ y)))) ↔
      P = LinearQuadraticDP.ric β A B R Q P := by
  constructor
  · intro h
    refine LinearQuadraticDP.reg_eq_of_quad hP
      (LinearQuadraticDP.reg_ric_transpose β A B hR hQ hP) fun y => ?_
    have := (h y).unique (eq_19_4_7 β A B R hQ hP hG y).1
    linarith
  · intro h y
    have := (eq_19_4_7 β A B R hQ hP hG y).1
    rwa [← h] at this

/-! ### Subproblem 2 -/

/-- LS, (19.4.9), p. 845: the leader's initial choice `x₀ = −P₂₂⁻¹P₂₁z₀`. -/
noncomputable def stackX0 (P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ) (z : Z → ℝ) : W → ℝ :=
  -((P.toBlocks₂₂)⁻¹ * P.toBlocks₂₁) *ᵥ z

/-- The value of subproblem 2: `P₁₁ − P₁₂P₂₂⁻¹P₂₁`, so `w(z₀) = −z₀'(P₁₁ − P₁₂P₂₂⁻¹P₂₁)z₀`. -/
noncomputable def stackSchur (P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ) : Matrix Z Z ℝ :=
  P.toBlocks₁₁ - P.toBlocks₁₂ * (P.toBlocks₂₂)⁻¹ * P.toBlocks₂₁

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq W] [DecidableEq U] [Fintype Z]
  [Fintype W] in
/-- For symmetric `P`, `P₁₂ = P₂₁'`. -/
theorem stack_P12 {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : Pᵀ = P) :
    P.toBlocks₁₂ = (P.toBlocks₂₁)ᵀ := by
  ext i j
  simp only [toBlocks₁₂, toBlocks₂₁, transpose_apply, of_apply]
  nth_rw 1 [← hP]
  rfl

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq W] [DecidableEq U] [Fintype Z]
  [Fintype W] in
/-- For symmetric `P`, `P₂₂` is symmetric. -/
theorem stack_P22_symm {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : Pᵀ = P) :
    (P.toBlocks₂₂)ᵀ = P.toBlocks₂₂ := by
  ext i j
  simp only [toBlocks₂₂, transpose_apply, of_apply]
  nth_rw 1 [← hP]
  rfl

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq W] [DecidableEq U] in
/-- LS, (19.4.8), p. 845: for symmetric `P`,
`v(y₀) = −y₀'Py₀ = −z₀'P₁₁z₀ − 2x₀'P₂₁z₀ − x₀'P₂₂x₀`. -/
theorem eq_19_4_8 {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : Pᵀ = P) (z : Z → ℝ) (x : W → ℝ) :
    -(Sum.elim z x ⬝ᵥ (P *ᵥ Sum.elim z x)) =
      -(z ⬝ᵥ (P.toBlocks₁₁ *ᵥ z)) - 2 * (x ⬝ᵥ (P.toBlocks₂₁ *ᵥ z)) -
        x ⬝ᵥ (P.toBlocks₂₂ *ᵥ x) := by
  have h12 : z ⬝ᵥ (P.toBlocks₁₂ *ᵥ x) = x ⬝ᵥ (P.toBlocks₂₁ *ᵥ z) := by
    rw [stack_P12 hP, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  conv_lhs => rw [← fromBlocks_toBlocks P]
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, dotProduct_add]
  rw [h12]
  ring

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq W] [DecidableEq U] in
/-- LS, p. 845, the gradient in (19.4.9): for symmetric `P`, the first variation of
`f(x) = y'Py`, `y = (z, x)`, is `f(x + h) − f(x) = 2h'(P₂₁z + P₂₂x) + h'P₂₂h`; so the gradient of
`v = −f` with respect to `x` is `−2P₂₁z − 2P₂₂x`. -/
theorem eq_19_4_9_variation {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : Pᵀ = P) (z : Z → ℝ)
    (x h : W → ℝ) :
    Sum.elim z (x + h) ⬝ᵥ (P *ᵥ Sum.elim z (x + h)) - Sum.elim z x ⬝ᵥ (P *ᵥ Sum.elim z x) =
      2 * (h ⬝ᵥ (P.toBlocks₂₁ *ᵥ z + P.toBlocks₂₂ *ᵥ x)) + h ⬝ᵥ (P.toBlocks₂₂ *ᵥ h) := by
  have e1 := eq_19_4_8 hP z (x + h)
  have e2 := eq_19_4_8 hP z x
  have hq := SS.LQProblem.quad_add (stack_P22_symm hP) x h
  have hc : x ⬝ᵥ (P.toBlocks₂₂ *ᵥ h) = h ⬝ᵥ (P.toBlocks₂₂ *ᵥ x) :=
    SS.LQProblem.dotProduct_mulVec_comm_of_symm (stack_P22_symm hP) x h
  rw [add_dotProduct] at e1
  rw [dotProduct_add]
  linarith

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- LS, (19.4.9), p. 845, the first-order condition: `P₂₁z₀ + P₂₂x₀ = 0` at
`x₀ = −P₂₂⁻¹P₂₁z₀` (for invertible `P₂₂`). -/
theorem stack_foc {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (h22 : IsUnit P.toBlocks₂₂.det) (z : Z → ℝ) :
    P.toBlocks₂₁ *ᵥ z + P.toBlocks₂₂ *ᵥ stackX0 P z = 0 := by
  rw [stackX0, neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv _ h22, Matrix.one_mul, add_neg_cancel]

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- LS, (19.4.8)–(19.4.9), p. 845, completing the square in `x`: for symmetric `P` with `P₂₂`
invertible, `y'Py = ŷ'Pŷ + (x − x̂)'P₂₂(x − x̂)` where `x̂ = −P₂₂⁻¹P₂₁z`. -/
theorem stack_complete_square {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : Pᵀ = P)
    (h22 : IsUnit P.toBlocks₂₂.det) (z : Z → ℝ) (x : W → ℝ) :
    Sum.elim z x ⬝ᵥ (P *ᵥ Sum.elim z x) =
      Sum.elim z (stackX0 P z) ⬝ᵥ (P *ᵥ Sum.elim z (stackX0 P z)) +
        (x - stackX0 P z) ⬝ᵥ (P.toBlocks₂₂ *ᵥ (x - stackX0 P z)) := by
  have h := eq_19_4_9_variation hP z (stackX0 P z) (x - stackX0 P z)
  rw [stack_foc h22, dotProduct_zero, mul_zero, zero_add, add_sub_cancel] at h
  linarith

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- LS, (19.4.9), p. 845: for symmetric `P` with `P₂₂ ≻ 0`, `v(z₀, x₀) = −y₀'Py₀` is maximised
over `x₀` exactly at `x₀ = −P₂₂⁻¹P₂₁z₀`. -/
theorem eq_19_4_9 {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : Pᵀ = P) (h22 : P.toBlocks₂₂.PosDef)
    (z : Z → ℝ) :
    IsGreatest (Set.range fun x : W → ℝ => -(Sum.elim z x ⬝ᵥ (P *ᵥ Sum.elim z x)))
        (-(Sum.elim z (stackX0 P z) ⬝ᵥ (P *ᵥ Sum.elim z (stackX0 P z)))) ∧
      ∀ x : W → ℝ, -(Sum.elim z x ⬝ᵥ (P *ᵥ Sum.elim z x)) =
          -(Sum.elim z (stackX0 P z) ⬝ᵥ (P *ᵥ Sum.elim z (stackX0 P z))) ↔ x = stackX0 P z := by
  have hu := (isUnit_iff_isUnit_det _).1 h22.isUnit
  have hpd := SS.LQProblem.posDef_iff_real.1 h22
  have hps := (SS.LQProblem.posSemidef_iff_real.1 h22.posSemidef).2
  refine ⟨⟨⟨stackX0 P z, rfl⟩, ?_⟩, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    simp only
    rw [stack_complete_square hP hu z x]
    linarith [hps (x - stackX0 P z)]
  · rw [stack_complete_square hP hu z x]
    constructor
    · intro h
      by_contra hne
      have : x - stackX0 P z ≠ 0 := sub_ne_zero.2 hne
      linarith [hpd.2 this]
    · rintro rfl
      rw [sub_self, mulVec_zero, dotProduct_zero, add_zero]

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- LS, (19.4.2), p. 844: the value of subproblem 2, `w(z₀) = v(z₀, x̂₀) = −z₀'(P₁₁ −
P₁₂P₂₂⁻¹P₂₁)z₀`, for symmetric `P` with invertible `P₂₂`. -/
theorem eq_19_4_2_value {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : Pᵀ = P)
    (h22 : IsUnit P.toBlocks₂₂.det) (z : Z → ℝ) :
    Sum.elim z (stackX0 P z) ⬝ᵥ (P *ᵥ Sum.elim z (stackX0 P z)) = z ⬝ᵥ (stackSchur P *ᵥ z) := by
  have e := eq_19_4_8 hP z (stackX0 P z)
  have hf := stack_foc h22 z
  have h1 : P.toBlocks₂₂ *ᵥ stackX0 P z = -(P.toBlocks₂₁ *ᵥ z) := eq_neg_of_add_eq_zero_right hf
  have h2 : z ⬝ᵥ ((P.toBlocks₁₂ * (P.toBlocks₂₂)⁻¹ * P.toBlocks₂₁) *ᵥ z) =
      -(stackX0 P z ⬝ᵥ (P.toBlocks₂₁ *ᵥ z)) := by
    rw [stack_P12 hP, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      stackX0, neg_mulVec, neg_dotProduct, neg_neg, ← mulVec_mulVec]
    exact dotProduct_comm _ _
  have e3 : stackX0 P z ⬝ᵥ (P.toBlocks₂₂ *ᵥ stackX0 P z) =
      -(stackX0 P z ⬝ᵥ (P.toBlocks₂₁ *ᵥ z)) := by
    rw [h1, dotProduct_neg]
  rw [stackSchur, sub_mulVec, dotProduct_sub, h2]
  linarith

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq W] [DecidableEq U] in
/-- LS, (19.4.10), p. 845: the `x`-block of the shadow price `μ = Py` is
`μ_x = P₂₁z + P₂₂x`. -/
theorem eq_19_4_10 (P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ) (z : Z → ℝ) (x : W → ℝ) :
    (fun i => (P *ᵥ Sum.elim z x) (Sum.inr i)) = P.toBlocks₂₁ *ᵥ z + P.toBlocks₂₂ *ᵥ x := by
  conv_lhs => rw [← fromBlocks_toBlocks P]
  rw [fromBlocks_mulVec]
  rfl

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- LS, (19.4.11), p. 845: for invertible `P₂₂`, `x₀ = −P₂₂⁻¹P₂₁z₀` iff `μ_{x0} = 0`. -/
theorem eq_19_4_11 {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (h22 : IsUnit P.toBlocks₂₂.det) (z : Z → ℝ)
    (x : W → ℝ) : x = stackX0 P z ↔ (fun i => (P *ᵥ Sum.elim z x) (Sum.inr i)) = 0 := by
  rw [eq_19_4_10]
  constructor
  · rintro rfl
    exact stack_foc h22 z
  · intro h
    have h1 : P.toBlocks₂₂ *ᵥ x = -(P.toBlocks₂₁ *ᵥ z) := eq_neg_of_add_eq_zero_right h
    have : x = (P.toBlocks₂₂)⁻¹ *ᵥ (P.toBlocks₂₂ *ᵥ x) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ h22, one_mulVec]
    rw [this, h1, stackX0, mulVec_neg, neg_mulVec, mulVec_mulVec]

/-! ### The Stackelberg plan -/

/-- The discounted period loss `βᵗ(y_t'Ry_t + u_t'Qu_t)` of (19.2.2). -/
def stackLoss (β : ℝ) (R : Matrix Y Y ℝ) (Q : Matrix U U ℝ) (y : ℕ → Y → ℝ) (u : ℕ → U → ℝ)
    (t : ℕ) : ℝ :=
  β ^ t * (y t ⬝ᵥ (R *ᵥ y t) + u t ⬝ᵥ (Q *ᵥ u t))

omit [DecidableEq Z] [DecidableEq W] in
/-- LS, §19.4.2, p. 844, with LS Chapter 5: under `R ≻ 0`, `Q ≻ 0`, `β > 0` and `(√βA, √βB)`
stabilizable, every positive semidefinite solution `P` of the Riccati equation (19.4.5) gives the
value of subproblem 1: every feasible path from `y₀` loses at least `y₀'Py₀`, and the closed loop
`u_t = −Fy_t` loses exactly `y₀'Py₀`. -/
theorem stack_value [Nonempty Y] {β : ℝ} (hβ : 0 < β) (A : Matrix Y Y ℝ) (B : Matrix Y U ℝ)
    {R : Matrix Y Y ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B)) {P : Matrix Y Y ℝ}
    (hP : P.PosSemidef) (hfix : LinearQuadraticDP.ric β A B R Q P = P) (y0 : Y → ℝ) :
    (∀ (y : ℕ → Y → ℝ) (u : ℕ → U → ℝ), y 0 = y0 → (∀ t, y (t + 1) = A *ᵥ y t + B *ᵥ u t) →
        Summable (stackLoss β R Q y u) → y0 ⬝ᵥ (P *ᵥ y0) ≤ ∑' t, stackLoss β R Q y u t) ∧
      ∀ y : ℕ → Y → ℝ, y 0 = y0 →
        (∀ t, y (t + 1) = (A - B * LinearQuadraticDP.gainF β A B Q P) *ᵥ y t) →
        HasSum (stackLoss β R Q y fun t => -(LinearQuadraticDP.gainF β A B Q P *ᵥ y t))
          (y0 ⬝ᵥ (P *ᵥ y0)) := by
  obtain ⟨P', hP', hfix', hval⟩ := LinearQuadraticDP.reg_optimal β hβ A B hR hQ hstab
  obtain ⟨P'', -, -, huniq, -⟩ := LinearQuadraticDP.eq_5_2_9 β hβ.le A B hR hQ hstab
  have e : P = P' := (huniq P hP hfix).trans (huniq P' hP' hfix').symm
  subst e
  exact hval y0

omit [DecidableEq Z] [DecidableEq W] in
/-- LS, §19.4.2, p. 845, with LS (5.2.9): under the conditions of `stack_value` the closed loop
`√β(A − BF)` is stable. -/
theorem stack_closed_loop_stable [Nonempty Y] {β : ℝ} (hβ : 0 < β) (A : Matrix Y Y ℝ)
    (B : Matrix Y U ℝ) {R : Matrix Y Y ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B)) {P : Matrix Y Y ℝ}
    (hP : P.PosSemidef) (hfix : LinearQuadraticDP.ric β A B R Q P = P) :
    ls_Stable (Real.sqrt β • (A - B * LinearQuadraticDP.gainF β A B Q P)) := by
  obtain ⟨P', -, -, huniq, -, -, hst⟩ := LinearQuadraticDP.eq_5_2_9 β hβ.le A B hR hQ hstab
  rwa [huniq P hP hfix]

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq W] in
/-- LS, §19.4.3, p. 845: with `R ≻ 0`, `Q ≻ 0`, `β ≥ 0`, a positive semidefinite solution of the
Riccati equation is positive definite: `y'Py = y'Ry + u'Qu + β(Ay + Bu)'P(Ay + Bu) ≥ y'Ry > 0`
for `y ≠ 0`, at the minimising `u`. -/
theorem stack_P_posDef {β : ℝ} (hβ : 0 ≤ β) (A : Matrix Y Y ℝ) (B : Matrix Y U ℝ)
    {R : Matrix Y Y ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix Y Y ℝ}
    (hP : P.PosSemidef) (hfix : LinearQuadraticDP.ric β A B R Q P = P) : P.PosDef := by
  have hPs := SS.LQProblem.posSemidef_iff_real.1 hP
  have hRd := SS.LQProblem.posDef_iff_real.1 hR
  refine SS.LQProblem.posDef_iff_real.2 ⟨hPs.1, fun y hy => ?_⟩
  obtain ⟨u, hu⟩ := (LinearQuadraticDP.eq_5_2_2 β hβ A B R hQ hP y).1.1
  simp only at hu
  rw [hfix] at hu
  have h1 := hRd.2 hy
  have h2 := mul_nonneg hβ (hPs.2 (A *ᵥ y + B *ᵥ u))
  have h3 := (SS.LQProblem.posSemidef_iff_real.1 hQ.posSemidef).2 u
  linarith

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq W] [DecidableEq U] [Fintype Z]
  [Fintype W] in
/-- LS, §19.4.3, p. 845: a positive definite `P` has `P₂₂ ≻ 0`. -/
theorem stack_P22_posDef [Finite Z] [Finite W] {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ}
    (hP : P.PosDef) : P.toBlocks₂₂.PosDef := by
  have := Fintype.ofFinite Z
  have := Fintype.ofFinite W
  have hPd := SS.LQProblem.posDef_iff_real.1 hP
  refine SS.LQProblem.posDef_iff_real.2 ⟨stack_P22_symm hPd.1, fun x hx => ?_⟩
  have hne : Sum.elim (0 : Z → ℝ) x ≠ 0 := by
    intro h
    exact hx (funext fun i => by simpa using congrFun h (Sum.inr i))
  have h := hPd.2 hne
  have e := eq_19_4_8 hPd.1 0 x
  simp only [mulVec_zero, dotProduct_zero, mul_zero, neg_zero, zero_sub] at e
  linarith

/-- **The Stackelberg plan** (LS, Definition §19.3, p. 843, and §19.4.4, p. 846). Under
`R ≻ 0`, `Q ≻ 0`, `β > 0` and `(√βA, √βB)` stabilizable, let `P` be the positive semidefinite
solution of (19.4.5) and `F` the gain (19.4.7). Given `z₀`, every `x₀` and every path
`y_{t+1} = Ay_t + Bu_t` from `(z₀, x₀)` with summable losses loses at least
`z₀'(P₁₁ − P₁₂P₂₂⁻¹P₂₁)z₀`, and the recursive plan `x₀ = −P₂₂⁻¹P₂₁z₀`, `u_t = −Fy_t` attains it.
So the two subproblems solve the Stackelberg problem. -/
theorem stackelberg_plan [Nonempty (Z ⊕ W)] {β : ℝ} (hβ : 0 < β)
    (A : Matrix (Z ⊕ W) (Z ⊕ W) ℝ) (B : Matrix (Z ⊕ W) U ℝ) {R : Matrix (Z ⊕ W) (Z ⊕ W) ℝ}
    (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B))
    {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : P.PosSemidef)
    (hfix : LinearQuadraticDP.ric β A B R Q P = P) (z0 : Z → ℝ) :
    (∀ (x0 : W → ℝ) (y : ℕ → Z ⊕ W → ℝ) (u : ℕ → U → ℝ), y 0 = Sum.elim z0 x0 →
        (∀ t, y (t + 1) = A *ᵥ y t + B *ᵥ u t) → Summable (stackLoss β R Q y u) →
        z0 ⬝ᵥ (stackSchur P *ᵥ z0) ≤ ∑' t, stackLoss β R Q y u t) ∧
      ∀ y : ℕ → Z ⊕ W → ℝ, y 0 = Sum.elim z0 (stackX0 P z0) →
        (∀ t, y (t + 1) = (A - B * LinearQuadraticDP.gainF β A B Q P) *ᵥ y t) →
        HasSum (stackLoss β R Q y fun t => -(LinearQuadraticDP.gainF β A B Q P *ᵥ y t))
          (z0 ⬝ᵥ (stackSchur P *ᵥ z0)) := by
  have hPD := stack_P_posDef hβ.le A B hR hQ hP hfix
  have hPs := (SS.LQProblem.posSemidef_iff_real.1 hP).1
  have h22 := stack_P22_posDef hPD
  have hu := (isUnit_iff_isUnit_det _).1 h22.isUnit
  have hq := (SS.LQProblem.posSemidef_iff_real.1 h22.posSemidef).2
  rw [← eq_19_4_2_value hPs hu z0]
  refine ⟨fun x0 y u h0 hy hs => ?_, fun y h0 hy => ?_⟩
  · have hv := (stack_value hβ A B hR hQ hstab hP hfix (Sum.elim z0 x0)).1 y u h0 hy hs
    rw [stack_complete_square hPs hu z0 x0] at hv
    linarith [hq (x0 - stackX0 P z0)]
  · exact (stack_value hβ A B hR hQ hstab hP hfix _).2 y h0 hy

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq W] [DecidableEq U] in
/-- The closed loop is feasible: `(A − BF)y = Ay + B(−Fy)`. -/
theorem stack_closed_loop_feasible (A : Matrix Y Y ℝ) (B : Matrix Y U ℝ) (F : Matrix U Y ℝ)
    (y : Y → ℝ) : (A - B * F) *ᵥ y = A *ᵥ y + B *ᵥ (-(F *ᵥ y)) := by
  rw [sub_mulVec, mulVec_neg, mulVec_mulVec, sub_eq_add_neg]

/-- **Time inconsistency** (LS, §19.4.5, p. 846, and footnote 10). Under the conditions of
`stackelberg_plan`, let `y` follow the plan's closed loop. At every date `t` the continuation
`(y_{t+s}, −Fy_{t+s})_{s ≥ 0}` loses `y_t'Py_t`, and it is a Stackelberg plan from `z_t` (no
feasible path from `(z_t, x')`, for any `x'`, loses less) iff `μ_{xt} = P₂₁z_t + P₂₂x_t = 0`.
So whenever `μ_{xt} ≠ 0` the continuation of a Stackelberg plan is not a Stackelberg plan. -/
theorem time_inconsistency [Nonempty (Z ⊕ W)] {β : ℝ} (hβ : 0 < β)
    (A : Matrix (Z ⊕ W) (Z ⊕ W) ℝ) (B : Matrix (Z ⊕ W) U ℝ) {R : Matrix (Z ⊕ W) (Z ⊕ W) ℝ}
    (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B))
    {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : P.PosSemidef)
    (hfix : LinearQuadraticDP.ric β A B R Q P = P) {y : ℕ → Z ⊕ W → ℝ}
    (hy : ∀ t, y (t + 1) = (A - B * LinearQuadraticDP.gainF β A B Q P) *ᵥ y t) (t : ℕ) :
    HasSum (stackLoss β R Q (fun s => y (t + s))
        fun s => -(LinearQuadraticDP.gainF β A B Q P *ᵥ y (t + s))) (y t ⬝ᵥ (P *ᵥ y t)) ∧
      ((∀ (x' : W → ℝ) (y' : ℕ → Z ⊕ W → ℝ) (u' : ℕ → U → ℝ),
          y' 0 = Sum.elim (fun i => y t (Sum.inl i)) x' →
          (∀ s, y' (s + 1) = A *ᵥ y' s + B *ᵥ u' s) → Summable (stackLoss β R Q y' u') →
          y t ⬝ᵥ (P *ᵥ y t) ≤ ∑' s, stackLoss β R Q y' u' s) ↔
        (fun i => (P *ᵥ y t) (Sum.inr i)) = 0) := by
  set F := LinearQuadraticDP.gainF β A B Q P
  have hPD := stack_P_posDef hβ.le A B hR hQ hP hfix
  have hPs := (SS.LQProblem.posSemidef_iff_real.1 hP).1
  have h22 := stack_P22_posDef hPD
  have hu := (isUnit_iff_isUnit_det _).1 h22.isUnit
  have hpd := SS.LQProblem.posDef_iff_real.1 h22
  have hq := (SS.LQProblem.posSemidef_iff_real.1 h22.posSemidef).2
  set z : Z → ℝ := fun i => y t (Sum.inl i)
  set x : W → ℝ := fun i => y t (Sum.inr i)
  have hyt : y t = Sum.elim z x := (Sum.elim_comp_inl_inr (y t)).symm
  have hval := stack_value hβ A B hR hQ hstab hP hfix
  refine ⟨(hval (y t)).2 (fun s => y (t + s)) rfl fun s => hy (t + s), ?_⟩
  rw [hyt]
  constructor
  · intro h
    set y' : ℕ → Z ⊕ W → ℝ := fun s => ((A - B * F) ^ s) *ᵥ Sum.elim z (stackX0 P z)
    have hy' : ∀ s, y' (s + 1) = (A - B * F) *ᵥ y' s := fun s => by
      simp only [y', mulVec_mulVec, pow_succ']
    have hs := (hval (Sum.elim z (stackX0 P z))).2 y' (by simp [y']) hy'
    have hle := h (stackX0 P z) y' (fun s => -(F *ᵥ y' s)) (by simp [y'])
      (fun s => by rw [hy' s, stack_closed_loop_feasible]) hs.summable
    rw [hs.tsum_eq, stack_complete_square hPs hu z x] at hle
    have h0 : (x - stackX0 P z) ⬝ᵥ (P.toBlocks₂₂ *ᵥ (x - stackX0 P z)) = 0 :=
      le_antisymm (by linarith) (hq _)
    have hx : x = stackX0 P z := by
      by_contra hne
      have := hpd.2 (sub_ne_zero.2 hne)
      linarith
    exact (eq_19_4_11 hu z x).1 hx
  · intro h x' y' u' h0 hy' hs
    have hx := (eq_19_4_11 hu z x).2 h
    have hv := (hval (Sum.elim z x')).1 y' u' h0 hy' hs
    rw [stack_complete_square hPs hu z x'] at hv
    rw [hx]
    linarith [hq (x' - stackX0 P z)]

/-! ### Shadow prices along the plan -/

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq W] in
/-- LS, p. 845 with LS (5.4.1): for symmetric `P` with `Q + βB'PB` invertible and `P = ric(P)`,
`P = R + βA'P(A − BF)` and `QF = βB'P(A − BF)`. -/
theorem stack_costate {β : ℝ} (A : Matrix Y Y ℝ) (B : Matrix Y U ℝ) (R : Matrix Y Y ℝ)
    (Q : Matrix U U ℝ) {P : Matrix Y Y ℝ} (hG : IsUnit (Q + β • (Bᵀ * P * B)).det)
    (hfix : LinearQuadraticDP.ric β A B R Q P = P) :
    P = R + β • (Aᵀ * P * (A - B * LinearQuadraticDP.gainF β A B Q P)) ∧
      Q * LinearQuadraticDP.gainF β A B Q P =
        β • (Bᵀ * P * (A - B * LinearQuadraticDP.gainF β A B Q P)) := by
  have hGF : (Q + β • (Bᵀ * P * B)) * LinearQuadraticDP.gainF β A B Q P =
      β • (Bᵀ * P * A) := by
    rw [LinearQuadraticDP.gainF, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hG, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hfix]
    rw [LinearQuadraticDP.ric, LinearQuadraticDP.gainF]
    simp only [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc, sq]
    abel
  · rw [Matrix.add_mul, Matrix.smul_mul] at hGF
    rw [Matrix.mul_sub, smul_sub, ← hGF]
    simp only [Matrix.mul_assoc]
    abel

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq W] in
/-- LS, p. 845 and footnote 9, with LS (5.4.1): along the closed loop
`y_{t+1} = (A − BF)y_t`, `u_t = −Fy_t`, the shadow prices `μ_t = Py_t` satisfy
`μ_t = Ry_t + βA'μ_{t+1}` and `Qu_t + βB'μ_{t+1} = 0`. -/
theorem stack_costate_path {β : ℝ} (A : Matrix Y Y ℝ) (B : Matrix Y U ℝ) (R : Matrix Y Y ℝ)
    (Q : Matrix U U ℝ) {P : Matrix Y Y ℝ} (hG : IsUnit (Q + β • (Bᵀ * P * B)).det)
    (hfix : LinearQuadraticDP.ric β A B R Q P = P) (y : Y → ℝ) :
    P *ᵥ y = R *ᵥ y + β • (Aᵀ *ᵥ (P *ᵥ ((A - B * LinearQuadraticDP.gainF β A B Q P) *ᵥ y))) ∧
      Q *ᵥ (-(LinearQuadraticDP.gainF β A B Q P *ᵥ y)) +
        β • (Bᵀ *ᵥ (P *ᵥ ((A - B * LinearQuadraticDP.gainF β A B Q P) *ᵥ y))) = 0 := by
  obtain ⟨h1, h2⟩ := stack_costate A B R Q hG hfix
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [h1]
    rw [add_mulVec, smul_mulVec, mulVec_mulVec, mulVec_mulVec]
  · rw [mulVec_neg, mulVec_mulVec, h2, mulVec_mulVec, mulVec_mulVec, smul_mulVec,
      neg_add_cancel]

omit [DecidableEq Y] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- LS, footnote 9, p. 846, made precise: "`μ_{xt}` is ... different from zero at `t ≥ 1`" fails
when `z₀ = 0`: then `x₀ = 0` and the path, hence every `μ_t = Py_t`, is zero. -/
theorem footnote_19_9_zero (P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ) (M : Matrix (Z ⊕ W) (Z ⊕ W) ℝ)
    {y : ℕ → Z ⊕ W → ℝ} (h0 : y 0 = Sum.elim (0 : Z → ℝ) (stackX0 P 0))
    (hy : ∀ t, y (t + 1) = M *ᵥ y t) (t : ℕ) : (fun i => (P *ᵥ y t) (Sum.inr i)) = 0 := by
  have hyt : y t = 0 := by
    induction t with
    | zero =>
      rw [h0, stackX0, mulVec_zero]
      funext i
      cases i <;> rfl
    | succ t ih => rw [hy, ih, mulVec_zero]
  funext i
  simp [hyt]

/-! ### The closed loop and the forward solution (19.2.7) -/

/-- LS, (19.2.7), p. 842, along the Stackelberg plan: under the conditions of `stack_value`, let
`y` follow the closed loop `y_{t+1} = (A − BF)y_t`, `u_t = −Fy_t`, and suppose the path obeys the
followers' equations (19.2.6) `x_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t + φ₀x_{t+1}`. If every eigenvalue
of `φ₀` has modulus below `β^{1/2}`, then `x_t = ∑ⱼ φ₀ʲ[φ₁z_{t+j} + φ₂z_{t+j+1} + φ₃u_{t+j}]`. -/
theorem stack_forward [Nonempty (Z ⊕ W)] {β : ℝ} (hβ : 0 < β)
    (A : Matrix (Z ⊕ W) (Z ⊕ W) ℝ) (B : Matrix (Z ⊕ W) U ℝ) {R : Matrix (Z ⊕ W) (Z ⊕ W) ℝ}
    (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B))
    {P : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (hP : P.PosSemidef)
    (hfix : LinearQuadraticDP.ric β A B R Q P = P) {φ0 : Matrix W W ℝ}
    (hA : ls_Stable ((Real.sqrt β)⁻¹ • φ0)) (φ1 φ2 : Matrix W Z ℝ) (φ3 : Matrix W U ℝ)
    {y : ℕ → Z ⊕ W → ℝ}
    (hy : ∀ t, y (t + 1) = (A - B * LinearQuadraticDP.gainF β A B Q P) *ᵥ y t)
    (hfol : ∀ t, (fun i => y t (Sum.inr i)) = φ1 *ᵥ (fun i => y t (Sum.inl i)) +
      φ2 *ᵥ (fun i => y (t + 1) (Sum.inl i)) +
      φ3 *ᵥ (-(LinearQuadraticDP.gainF β A B Q P *ᵥ y t)) +
      φ0 *ᵥ (fun i => y (t + 1) (Sum.inr i))) (t : ℕ) :
    HasSum (fun j => (φ0 ^ j) *ᵥ (φ1 *ᵥ (fun i => y (t + j) (Sum.inl i)) +
        φ2 *ᵥ (fun i => y (t + j + 1) (Sum.inl i)) +
        φ3 *ᵥ (-(LinearQuadraticDP.gainF β A B Q P *ᵥ y (t + j)))))
      (fun i => y t (Sum.inr i)) := by
  set F := LinearQuadraticDP.gainF β A B Q P
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  obtain ⟨K, a, hK, ha0, ha1, hgr⟩ := fwd_closed_loop_growth hs
    (stack_closed_loop_stable hβ A B hR hQ hstab hP hfix)
  have hyb : ∀ t, ‖y t‖ ≤ K * ‖y 0‖ * (Real.sqrt β)⁻¹ ^ t := fun t => by
    refine (hgr y hy t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ?_ t) (by positivity))
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) ha1.le
  set C := (1 + ‖fwdCLM F‖) * (K * ‖y 0‖)
  have hC0 : 0 ≤ K * ‖y 0‖ := by positivity
  have hle : ∀ t, K * ‖y 0‖ * (Real.sqrt β)⁻¹ ^ t ≤ C * (Real.sqrt β)⁻¹ ^ t := fun t =>
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC0
      (le_add_of_nonneg_right (norm_nonneg _))) (by positivity)
  refine footnote_19_6_corrected hβ hA φ1 φ2 φ3 (C := C) (fun t => ?_) (fun t => ?_)
    (fun t => ?_) hfol t
  · exact ((fwd_norm_inl_le (y t)).trans (hyb t)).trans (hle t)
  · rw [norm_neg, ← fwdCLM_apply]
    refine ((fwdCLM F).le_opNorm (y t)).trans ?_
    calc ‖fwdCLM F‖ * ‖y t‖ ≤ ‖fwdCLM F‖ * (K * ‖y 0‖ * (Real.sqrt β)⁻¹ ^ t) :=
          mul_le_mul_of_nonneg_left (hyb t) (norm_nonneg _)
      _ ≤ C * (Real.sqrt β)⁻¹ ^ t := by
          simp only [C]
          nlinarith [pow_nonneg (inv_nonneg.2 hs.le) t, norm_nonneg (fwdCLM F)]
  · exact ((fwd_norm_inr_le (y t)).trans (hyb t)).trans (hle t)

end LS.DynamicStackelberg

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A large firm facing a competitive fringe

Ljungqvist and Sargent (LS), §19.5, pp. 847–851.

* (19.5.4): the fringe firm's first-order condition in `q_{t+1}`. The two periods' profits that
  involve `q_{t+1} = s` form a strictly concave quadratic `J(s)` whose derivative is
  `D(s) = −βᵗc(s − q_t) + βᵗ⁺¹(p_{t+1} − d − hs + c(q_{t+2} − s))` (`fringe_deriv`,
  `fringe_quadratic`); `D = 0` is (19.5.4) (`eq_19_5_4`), and then `s` maximises `J`
  (`eq_19_5_4_max`).
* (19.5.5): substituting the inverse demand curve (19.5.1) into (19.5.4) (`eq_19_5_5`).
* (19.5.6)–(19.5.7): the transition law of the large firm, with the implementability constraint
  as its last row (`eq_19_5_6`, `eq_19_5_6_row`), solved explicitly as `y_{t+1} = Ay_t + Bu_t`
  (`eq_19_5_7`).
* (19.5.8)–(19.5.9): the large firm's period return is `−(y'Ry + u'Qu)` with the printed `R` and
  `Q = c/2` (`eq_19_5_9`). This `R` is indefinite when `A₀ ≠ e` (`fringe_R_not_posSemidef`), so
  LS Chapter 5's assumption `R ⪰ 0` fails; the Bellman/Riccati steps (19.4.3)–(19.4.7) of
  `Recursive` need only `Q + βB'PB ≻ 0`.
* The fringe's forward solution (p. 848): the characteristic polynomial
  `βcλ² − (c(1 + β) + β(h + A₁))λ + c` has exactly one root `λ ∈ (0, 1)`, the other root being
  `1/(βλ) > 1/β` (`fringe_lambda_exists`, `fringe_root_reciprocal`, `fringe_lambda_unique`);
  then every bounded solution of (19.5.5) satisfies
  `q̄_{t+1} = λq̄_t + k₀ + k₁∑ⱼ(βλ)ʲQ_{t+j+1} + k₂∑ⱼ(βλ)ʲv_{t+j+1}` with
  `k₀ = βλ(A₀ − d)/(c(1 − βλ))`, `k₁ = −βλA₁/c`, `k₂ = βλ/c` (`fringe_forward`).

The book leaves `λ` and the `kᵢ` unspecified ("constants that are functions of demand and cost
parameters"); they are given above. The demand shock is deterministic, `v_{t+1} = ρv_t`, as the
book does by certainty equivalence. The numerical example of §19.5.3 is computational.
-/

namespace LS.DynamicStackelberg

open Matrix Filter Topology

/-! ### The fringe's first-order condition -/

/-- LS, (19.5.3), p. 848: the two terms of the fringe firm's objective that involve
`q_{t+1} = s`, `βᵗ(p_tq_t − σ_t) + βᵗ⁺¹(p_{t+1}s − σ_{t+1})` with
`σ_t = dq_t + h q_t²/2 + c(q_{t+1} − q_t)²/2`. -/
noncomputable def fringeJ (β c d h p0 p1 q0 q2 : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  β ^ t * (p0 * q0 - (d * q0 + h / 2 * q0 ^ 2 + c / 2 * (s - q0) ^ 2)) +
    β ^ (t + 1) * (p1 * s - (d * s + h / 2 * s ^ 2 + c / 2 * (q2 - s) ^ 2))

/-- The derivative of `fringeJ` in `s`. -/
def fringeD (β c d h q0 p1 q2 : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  -(β ^ t * (c * (s - q0))) + β ^ (t + 1) * (p1 - d - h * s + c * (q2 - s))

/-- LS, (19.5.4), p. 848: `fringeD` is the derivative of the fringe's objective in
`q_{t+1}`. -/
theorem fringe_deriv (β c d h p0 p1 q0 q2 : ℝ) (t : ℕ) (s : ℝ) :
    HasDerivAt (fringeJ β c d h p0 p1 q0 q2 t) (fringeD β c d h q0 p1 q2 t s) s := by
  have hp := ((((hasDerivAt_pow 2 s).const_mul
    (-(β ^ t * c / 2) - β ^ (t + 1) * (h / 2 + c / 2))).add
    ((hasDerivAt_id' s).const_mul (β ^ t * c * q0 + β ^ (t + 1) * (p1 - d + c * q2)))).add_const
    (β ^ t * (p0 * q0 - d * q0 - h / 2 * q0 ^ 2 - c / 2 * q0 ^ 2) +
      β ^ (t + 1) * (-(c / 2 * q2 ^ 2))))
  convert hp using 1
  · funext s
    simp only [fringeJ, Pi.add_apply]
    ring
  · simp only [fringeD]
    push_cast
    ring

/-- LS, (19.5.4), p. 848: the objective is a strictly concave quadratic in `q_{t+1} = s`:
`J(s') = J(s) + D(s)(s' − s) − ½βᵗ(c + β(h + c))(s' − s)²`. -/
theorem fringe_quadratic (β c d h p0 p1 q0 q2 : ℝ) (t : ℕ) (s s' : ℝ) :
    fringeJ β c d h p0 p1 q0 q2 t s' = fringeJ β c d h p0 p1 q0 q2 t s +
      fringeD β c d h q0 p1 q2 t s * (s' - s) - β ^ t * (c + β * (h + c)) / 2 * (s' - s) ^ 2 := by
  simp only [fringeJ, fringeD, pow_succ]
  ring

/-- LS, (19.5.4), p. 848: for `c > 0`, `β > 0`, with `i_t = q_{t+1} − q_t`, the first-order
condition `D(q_{t+1}) = 0` is `i_t = βi_{t+1} − c⁻¹βhq_{t+1} + c⁻¹β(p_{t+1} − d)`. -/
theorem eq_19_5_4 {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (d h q0 q1 q2 p1 : ℝ) (t : ℕ) :
    fringeD β c d h q0 p1 q2 t q1 = 0 ↔
      q1 - q0 = β * (q2 - q1) - c⁻¹ * β * h * q1 + c⁻¹ * β * (p1 - d) := by
  have hβt : 0 < β ^ t := pow_pos hβ t
  have e : fringeD β c d h q0 p1 q2 t q1 = β ^ t * c *
      (β * (q2 - q1) - c⁻¹ * β * h * q1 + c⁻¹ * β * (p1 - d) - (q1 - q0)) := by
    simp only [fringeD, pow_succ]
    field_simp
    ring
  rw [e, mul_eq_zero, sub_eq_zero, or_iff_right (mul_pos hβt hc).ne', eq_comm]

/-- LS, (19.5.4), p. 848: for `c, h > 0`, `β > 0`, the first-order condition (19.5.4) makes
`q_{t+1}` maximise the fringe's objective. -/
theorem eq_19_5_4_max {β c h : ℝ} (hβ : 0 < β) (hc : 0 < c) (hh : 0 < h) (d p0 p1 q0 q1 q2 : ℝ)
    (t : ℕ) (hfoc : q1 - q0 = β * (q2 - q1) - c⁻¹ * β * h * q1 + c⁻¹ * β * (p1 - d))
    (s : ℝ) : fringeJ β c d h p0 p1 q0 q2 t s ≤ fringeJ β c d h p0 p1 q0 q2 t q1 := by
  rw [fringe_quadratic β c d h p0 p1 q0 q2 t q1 s, (eq_19_5_4 hβ hc d h q0 q1 q2 p1 t).2 hfoc]
  have : 0 ≤ β ^ t * (c + β * (h + c)) / 2 * (s - q1) ^ 2 := by positivity
  linarith

/-- LS, (19.5.5), p. 848: substituting the inverse demand curve
`p_{t+1} = A₀ − A₁(Q_{t+1} + q̄_{t+1}) + v_{t+1}` (19.5.1) into (19.5.4) with `q = q̄`. -/
theorem eq_19_5_5 (β c d h A0 A1 i1 q1 Q1 v1 : ℝ) :
    β * i1 - c⁻¹ * β * h * q1 + c⁻¹ * β * ((A0 - A1 * (Q1 + q1) + v1) - d) =
      β * i1 - c⁻¹ * β * h * q1 + c⁻¹ * β * (A0 - d) - c⁻¹ * β * A1 * q1 -
        c⁻¹ * β * A1 * Q1 + c⁻¹ * β * v1 := by
  ring

/-! ### The large firm's transition law -/

/-- LS, (19.5.6), p. 849: the left matrix, whose last row carries the implementability
constraint. -/
def fringeL (A0 A1 c d h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; A0 - d, 1, -A1, -A1 - h, c]

/-- LS, (19.5.6), p. 849: the right matrix. -/
noncomputable def fringeAhat (β c ρ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, ρ, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, c / β]

/-- LS, (19.5.6), p. 849: the control loading, `u_t = Q_{t+1} − Q_t`. -/
def fringeBhat : Matrix (Fin 5) (Fin 1) ℝ :=
  !![0; 0; 1; 0; 0]

/-- LS, (19.5.6), p. 849: with `y = (1, v, Q, q̄, i)`, system (19.5.6) says
`v' = ρv`, `Q' = Q + u`, `q̄' = q̄ + i` and the last row
`(A₀ − d) + v' − A₁Q' − (A₁ + h)q̄' + ci' = (c/β)i`. -/
theorem eq_19_5_6 (A0 A1 c d h β ρ v Q q i v' Q' q' i' u : ℝ) :
    fringeL A0 A1 c d h *ᵥ ![1, v', Q', q', i'] =
        fringeAhat β c ρ *ᵥ ![1, v, Q, q, i] + fringeBhat *ᵥ ![u] ↔
      v' = ρ * v ∧ Q' = Q + u ∧ q' = q + i ∧
        (A0 - d) + v' - A1 * Q' - (A1 + h) * q' + c * i' = c / β * i := by
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, fringeL, fringeAhat, fringeBhat]
  simp only [mulVec, dotProduct, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
    cons_val_zero, Fin.sum_univ_five, mul_one, cons_val_one, zero_mul, add_zero, cons_val,
    mulVec_cons, Nat.succ_eq_add_one, Nat.reduceAdd, one_smul, mulVec_empty, Pi.add_apply,
    Function.comp_apply, head_cons, Pi.smul_apply, tail_cons, smul_eq_mul, mul_zero,
    Fin.succ_zero_eq_one, one_mul, zero_add, Fin.succ_one_eq_two, Fin.reduceSucc, neg_mul,
    and_true, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- LS, (19.5.5)–(19.5.6), p. 849: "the last row portrays the implementability constraints":
for `c ≠ 0`, `β ≠ 0` it is (19.5.5) multiplied by `c/β`. -/
theorem eq_19_5_6_row {β c : ℝ} (hβ : β ≠ 0) (hc : c ≠ 0) (A0 A1 d h i i' q' Q' v' : ℝ) :
    (A0 - d) + v' - A1 * Q' - (A1 + h) * q' + c * i' = c / β * i ↔
      i = β * i' - c⁻¹ * β * h * q' + c⁻¹ * β * (A0 - d) - c⁻¹ * β * A1 * q' -
        c⁻¹ * β * A1 * Q' + c⁻¹ * β * v' := by
  constructor
  · intro h1
    field_simp
    field_simp at h1
    linarith
  · intro h1
    rw [h1]
    field_simp
    ring

/-- LS, (19.5.7), p. 849: the transition matrix `A = L⁻¹Â`, written out. -/
noncomputable def fringeA (A0 A1 c d h β ρ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, ρ, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1;
    -(A0 - d) / c, -ρ / c, A1 / c, (A1 + h) / c, 1 / β + (A1 + h) / c]

/-- LS, (19.5.7), p. 849: the control matrix `B = L⁻¹B̂`, written out. -/
noncomputable def fringeB (A1 c : ℝ) : Matrix (Fin 5) (Fin 1) ℝ :=
  !![0; 0; 1; 0; A1 / c]

/-- LS, (19.5.6)–(19.5.7), p. 849: for `c ≠ 0`, `β ≠ 0`, (19.5.6) is equivalent to
`y_{t+1} = Ay_t + Bu_t` with the explicit `A`, `B` of `fringeA`, `fringeB`. -/
theorem eq_19_5_7 {β c : ℝ} (hβ : β ≠ 0) (hc : c ≠ 0) (A0 A1 d h ρ v Q q i v' Q' q' i' u : ℝ) :
    fringeL A0 A1 c d h *ᵥ ![1, v', Q', q', i'] =
        fringeAhat β c ρ *ᵥ ![1, v, Q, q, i] + fringeBhat *ᵥ ![u] ↔
      ![1, v', Q', q', i'] =
        fringeA A0 A1 c d h β ρ *ᵥ ![1, v, Q, q, i] + fringeB A1 c *ᵥ ![u] := by
  rw [eq_19_5_6]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, fringeA, neg_sub, one_div, mulVec_cons, one_smul,
    mulVec_empty, add_zero, fringeB, funext_iff, Pi.add_apply, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, Fin.forall_fin_succ, Fin.isValue, cons_val_zero, head_cons, tail_cons, mul_zero,
    cons_val_succ, zero_add, mul_one, cons_val_fin_one, forall_const, true_and]
  constructor
  · rintro ⟨rfl, rfl, rfl, h4⟩
    refine ⟨by ring, by ring, by ring, ?_⟩
    field_simp
    field_simp at h4
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    subst h1 h2 h3
    rw [h4]
    field_simp
    ring

/-! ### The large firm's objective -/

/-- LS, (19.5.9), p. 850: the printed `R`. -/
noncomputable def fringeR (A0 A1 e g : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  -!![0, 0, (A0 - e) / 2, 0, 0; 0, 0, 1 / 2, 0, 0; (A0 - e) / 2, 1 / 2, -A1 - g / 2, -A1 / 2, 0;
    0, 0, -A1 / 2, 0, 0; 0, 0, 0, 0, 0]

/-- LS, (19.5.8)–(19.5.9), p. 850: the large firm's period return
`(A₀ − A₁(q̄_t + Q_t) + v_t)Q_t − eQ_t − ½gQ_t² − ½cu_t²` equals `−(y_t'Ry_t + u_t'Qu_t)` with the
printed `R` and `Q = c/2`. -/
theorem eq_19_5_9 (A0 A1 c e g v Q q i u : ℝ) :
    (A0 - A1 * (q + Q) + v) * Q - e * Q - g / 2 * Q ^ 2 - c / 2 * u ^ 2 =
      -(![1, v, Q, q, i] ⬝ᵥ (fringeR A0 A1 e g *ᵥ ![1, v, Q, q, i]) +
        ![u] ⬝ᵥ (!![c / 2] *ᵥ ![u])) := by
  simp [fringeR, mulVec, dotProduct, Fin.sum_univ_five]
  ring

/-- LS, (19.5.9), p. 850: the printed `R` is indefinite when `A₀ ≠ e`: some `y` has
`y'Ry < 0`. So LS Chapter 5's assumption `R ⪰ 0` fails for the large firm's problem. -/
theorem fringe_R_not_posSemidef {A0 e : ℝ} (hA : A0 ≠ e) (A1 g : ℝ) :
    ∃ y : Fin 5 → ℝ, y ⬝ᵥ (fringeR A0 A1 e g *ᵥ y) < 0 ∧ ¬ (fringeR A0 A1 e g).PosSemidef := by
  have hA' : A0 - e ≠ 0 := sub_ne_zero.2 hA
  have hy : ![(A1 + g / 2 + 1) / (A0 - e), 0, 1, 0, 0] ⬝ᵥ
      (fringeR A0 A1 e g *ᵥ ![(A1 + g / 2 + 1) / (A0 - e), 0, 1, 0, 0]) = -1 := by
    simp [fringeR, mulVec, dotProduct, Fin.sum_univ_five]
    field_simp
    ring
  refine ⟨_, by rw [hy]; norm_num, fun hR => ?_⟩
  have := (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hR).2
    ![(A1 + g / 2 + 1) / (A0 - e), 0, 1, 0, 0]
  rw [hy] at this
  norm_num at this

/-! ### The fringe's forward solution -/

/-- LS, p. 848: the characteristic polynomial of the second-order difference equation obtained
from (19.5.5) and `i_t = q̄_{t+1} − q̄_t`. -/
def fringeChar (β c h A1 lam : ℝ) : ℝ :=
  β * c * lam ^ 2 - (c * (1 + β) + β * (h + A1)) * lam + c

/-- LS, p. 848: (19.5.5) with `i_t = q̄_{t+1} − q̄_t` is the second-order difference equation
`βc q̄_{t+2} − (c(1 + β) + β(h + A₁))q̄_{t+1} + c q̄_t = −β(A₀ − d − A₁Q_{t+1} + v_{t+1})`. -/
theorem fringe_second_order {β c : ℝ} (hc : c ≠ 0) (A0 A1 d h q0 q1 q2 Q1 v1 : ℝ)
    (hE : q1 - q0 = β * (q2 - q1) - c⁻¹ * β * h * q1 + c⁻¹ * β * (A0 - d) -
      c⁻¹ * β * A1 * q1 - c⁻¹ * β * A1 * Q1 + c⁻¹ * β * v1) :
    β * c * q2 - (c * (1 + β) + β * (h + A1)) * q1 + c * q0 =
      -(β * (A0 - d - A1 * Q1 + v1)) := by
  field_simp at hE
  linarith

/-- LS, p. 848: the characteristic polynomial has a root `λ ∈ (0, 1)` (for `c > 0`, `β > 0`,
`h + A₁ > 0`): it is `c > 0` at `0` and `−β(h + A₁) < 0` at `1`. -/
theorem fringe_lambda_exists {β c h A1 : ℝ} (hβ : 0 < β) (hc : 0 < c) (hk : 0 < h + A1) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ fringeChar β c h A1 lam = 0 := by
  have hcont : ContinuousOn (fringeChar β c h A1) (Set.Icc 0 1) := by
    unfold fringeChar
    fun_prop
  have h0 : fringeChar β c h A1 0 = c := by simp [fringeChar]
  have h1 : fringeChar β c h A1 1 = -(β * (h + A1)) := by simp [fringeChar]; ring
  obtain ⟨lam, ⟨hl0, hl1⟩, hl⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Set.Icc (fringeChar β c h A1 1) (fringeChar β c h A1 0) by
      rw [h0, h1]
      constructor <;> nlinarith)
  refine ⟨lam, lt_of_le_of_ne hl0 ?_, lt_of_le_of_ne hl1 ?_, hl⟩
  · rintro rfl
    rw [h0] at hl
    linarith
  · rintro rfl
    rw [h1] at hl
    nlinarith

/-- LS, p. 848: the roots come in pairs `λ`, `1/(βλ)`: `fringeChar(1/(βλ)) = fringeChar(λ)/(βλ²)`.
-/
theorem fringe_root_reciprocal {β c h A1 lam : ℝ} (hβ : β ≠ 0) (hl : lam ≠ 0) :
    fringeChar β c h A1 (1 / (β * lam)) = fringeChar β c h A1 lam / (β * lam ^ 2) := by
  simp only [fringeChar]
  field_simp
  ring

/-- LS, p. 848: the root in `(0, 1)` is unique (for `β ∈ (0, 1]`, `c > 0`): two roots `λ₁ ∈ (0, 1)`,
`λ₂ < 1` coincide, since distinct roots have product `1/β ≥ 1`. -/
theorem fringe_lambda_unique {β c h A1 : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {l1 l2 : ℝ} (h1 : 0 < l1) (h1' : l1 < 1) (h2' : l2 < 1)
    (e1 : fringeChar β c h A1 l1 = 0) (e2 : fringeChar β c h A1 l2 = 0) : l1 = l2 := by
  by_contra hne
  have hsub : β * c * (l1 + l2) - (c * (1 + β) + β * (h + A1)) = 0 := by
    have : (l1 - l2) * (β * c * (l1 + l2) - (c * (1 + β) + β * (h + A1))) = 0 := by
      unfold fringeChar at e1 e2
      linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · exact h
  -- Vieta: l1 * l2 = 1/β ≥ 1, impossible for l1, l2 ∈ (0, 1).
  have hprod : β * c * (l1 * l2) = c := by
    unfold fringeChar at e1
    have : (c * (1 + β) + β * (h + A1)) = β * c * (l1 + l2) := by linarith
    rw [this] at e1
    linarith
  have hl : l1 * l2 < 1 := by nlinarith
  have : β * c * (l1 * l2) < c := by
    have := mul_lt_mul_of_pos_left hl (mul_pos hβ0 hc)
    nlinarith
  linarith

/-- The scalar operator `x ↦ ax` as a continuous linear map on `ℝ`. -/
theorem fringe_pow_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    ((a • (1 : ℝ →L[ℝ] ℝ)) ^ n) x = a ^ n * x := by
  rw [smul_pow, one_pow, _root_.smul_apply, one_apply_eq_self, smul_eq_mul]

/-- LS, p. 848, the fringe's forward solution. Let `c > 0`, `β > 0`, `λ ∈ (0, 1)` a root of the
characteristic polynomial, and let bounded sequences `q̄`, `Q`, `v` satisfy (19.5.5) with
`i_t = q̄_{t+1} − q̄_t` for all `t`. Then
`q̄_{t+1} = λq̄_t + k₀ + k₁∑ⱼ(βλ)ʲQ_{t+j+1} + k₂∑ⱼ(βλ)ʲv_{t+j+1}` with
`k₀ = βλ(A₀ − d)/(c(1 − βλ))`, `k₁ = −βλA₁/c`, `k₂ = βλ/c`. -/
theorem fringe_forward {β c lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hl0 : 0 < lam)
    (hl1 : lam < 1) {h A0 A1 d : ℝ} (hroot : fringeChar β c h A1 lam = 0)
    {q Q v : ℕ → ℝ} {C : ℝ} (hq : ∀ t, |q t| ≤ C) (hQ : ∀ t, |Q t| ≤ C) (hv : ∀ t, |v t| ≤ C)
    (hE : ∀ t, q (t + 1) - q t = β * (q (t + 2) - q (t + 1)) - c⁻¹ * β * h * q (t + 1) +
      c⁻¹ * β * (A0 - d) - c⁻¹ * β * A1 * q (t + 1) - c⁻¹ * β * A1 * Q (t + 1) +
      c⁻¹ * β * v (t + 1)) (t : ℕ) :
    q (t + 1) = lam * q t + β * lam * (A0 - d) / (c * (1 - β * lam)) +
      (-(β * lam * A1 / c)) * ∑' j, (β * lam) ^ j * Q (t + j + 1) +
      β * lam / c * ∑' j, (β * lam) ^ j * v (t + j + 1) := by
  set a := β * lam with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    have : β * lam < 1 * 1 := mul_lt_mul'' hβ1 hl1 hβ0.le hl0.le
    simpa using this
  have hc' : c ≠ 0 := hc.ne'
  set g : ℕ → ℝ := fun t => A0 - d - A1 * Q (t + 1) + v (t + 1)
  set e : ℕ → ℝ := fun t => q (t + 1) - lam * q t
  set w : ℕ → ℝ := fun t => a / c * g t
  have hrec : ∀ t, e t = w t + (a • (1 : ℝ →L[ℝ] ℝ)) (e (t + 1)) := fun t => by
    have h2 := fringe_second_order hc' A0 A1 d h (q t) (q (t + 1)) (q (t + 2)) (Q (t + 1))
      (v (t + 1)) (hE t)
    simp only [e, w, g, ha, _root_.smul_apply, one_apply_eq_self, smul_eq_mul]
    unfold fringeChar at hroot
    field_simp
    linear_combination (-lam) * h2 + (q (t + 1)) * hroot
  have hC : 0 ≤ C := (abs_nonneg _).trans (hq 0)
  have hT : ∀ n x, ‖((a • (1 : ℝ →L[ℝ] ℝ)) ^ n) x‖ ≤ 1 * a ^ n * ‖x‖ := fun n x => by
    rw [fringe_pow_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha0 n)]
    simp
  have hab : a * 1 < 1 := by simpa using ha1
  have hgb : ∀ t, |g t| ≤ |A0 - d| + |A1| * C + C := fun t => by
    calc |g t| ≤ |A0 - d| + |A1 * Q (t + 1)| + |v (t + 1)| := by
          simp only [g]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _) |>.trans (by
            rw [add_assoc])
      _ ≤ |A0 - d| + |A1| * C + C := by
          rw [abs_mul]
          gcongr
          · exact hQ _
          · exact hv _
  have hw : ∀ t, ‖w t‖ ≤ (a / c * (|A0 - d| + |A1| * C + C)) * 1 ^ t := fun t => by
    rw [one_pow, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hgb t) (by positivity)
  have he : ∀ t, ‖e t‖ ≤ (C + lam * C) * 1 ^ t := fun t => by
    rw [one_pow, mul_one, Real.norm_eq_abs]
    calc |q (t + 1) - lam * q t| ≤ |q (t + 1)| + |lam * q t| := abs_sub _ _
      _ ≤ C + lam * C := by
          rw [abs_mul, abs_of_pos hl0]
          gcongr
          · exact hq _
          · exact hq _
  have hs := fwd_hasSum (a • (1 : ℝ →L[ℝ] ℝ)) zero_le_one ha0 zero_le_one hab hT hw he hrec t
  simp only [fringe_pow_apply] at hs
  -- split the forward sum into its constant, `Q` and `v` parts
  have hgeo := (hasSum_geometric_of_lt_one ha0 ha1).mul_left (a / c * (A0 - d))
  have hsQ : Summable fun j => a ^ j * Q (t + j + 1) := by
    refine Summable.of_norm_bounded (g := fun j => C * a ^ j)
      ((summable_geometric_of_lt_one ha0 ha1).mul_left C) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 j), mul_comm]
    exact mul_le_mul_of_nonneg_right (hQ _) (pow_nonneg ha0 j)
  have hsv : Summable fun j => a ^ j * v (t + j + 1) := by
    refine Summable.of_norm_bounded (g := fun j => C * a ^ j)
      ((summable_geometric_of_lt_one ha0 ha1).mul_left C) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 j), mul_comm]
    exact mul_le_mul_of_nonneg_right (hv _) (pow_nonneg ha0 j)
  have hsum := (hgeo.add ((hsQ.hasSum).mul_left (-(a * A1 / c)))).add
    ((hsv.hasSum).mul_left (a / c))
  have hfun : (fun j => a ^ j * w (t + j)) = fun j => a / c * (A0 - d) * a ^ j +
      -(a * A1 / c) * (a ^ j * Q (t + j + 1)) + a / c * (a ^ j * v (t + j + 1)) := by
    funext j
    simp only [w, g, show t + j + 1 = t + (j + 1) by ring]
    ring
  rw [hfun] at hs
  have huniq := hs.unique hsum
  simp only [e] at huniq
  have h1a : (1 - a) ≠ 0 := by linarith
  rw [show β * lam * (A0 - d) / (c * (1 - β * lam)) = a / c * (A0 - d) * (1 - a)⁻¹ by
    rw [← ha]; field_simp]
  linarith

end LS.DynamicStackelberg

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 19.1–19.3

Ljungqvist and Sargent (LS), Chapter 19, Exercises, pp. 852–855.

**Exercise 19.1** (Cagan money demand, a Stackelberg monetary authority).
* (a) `m_t − p_t = −α(p_{t+1} − p_t)` iff `p_t = (1 − λ)m_t + λp_{t+1}`, `λ = α/(1 + α) ∈ (0, 1)`
  (`exercise_19_1_a`); for square-summable `m`, every bounded solution is
  `p_t = (1 − λ)∑ⱼλʲm_{t+j}` (`exercise_19_1_a_forward`).
* (b) the "technical" term `.00001m_t²` makes `R` positive definite, which LS Chapter 5's theorems
  need (`exercise_19_1_b`).
* (c) the problem as §19.4 with `z = m`, `x = p`: transition (`exercise_19_1_c`), loss
  (`exercise_19_1_c_loss`), stabilizability (`exercise_19_1_stabilizable`).
* (e), (g) the recursive representation: the Riccati solution `P` is positive definite and
  `p₀ = −P₂₂⁻¹P₂₁m₀`, `u_t = −Fy_t` is the optimal plan (`exercise_19_1_e`); along it the price
  is the forward sum `p_t = (1 − λ)∑ⱼλʲm_{t+j}` when `λ < β^{1/2}` (`exercise_19_1_forward`).
* (f) "A continuation of an optimal plan is an optimal plan" is false: for `m₀ ≠ 0` the
  multiplier `μ_{p1} ≠ 0`, so the continuation from date 1 is not optimal (`exercise_19_1_f`).

**Exercise 19.2** (Markov perfect policy makers).
* (a) `h = (1 − λ)/(1 − λ(1 + g))` solves `p_t = (1 − λ)m_t + λp_{t+1}` (`exercise_19_2_a`).
* (b) `w(m) = −Wm²` with `W = (h² + g² + ε)/(1 − β(1 + g)²)` (`exercise_19_2_b`).
* (c) the price belief `p₀ = λh(m₀ + u₀) + (1 − λ)m₀` (`exercise_19_2_c_price`) and the unique
  maximiser `u₀ = Γm₀` of the right side of (3) (`exercise_19_2_c`).
* (d) a Markov perfect equilibrium is a fixed point `g = Γ(g)`; one exists in `(−1, 0)`
  (`exercise_19_2_d`).
* (f) a continuation of a Markov perfect equilibrium is one (`exercise_19_2_f`).

**Exercise 19.3** (duopoly).
* (a) the follower's Euler equation; unlike (19.5.4) the follower internalises its effect on the
  price, so the coefficient on its own output is `2A₁ + g` (`exercise_19_3_a`,
  `exercise_19_3_a_max`).
* (b) the leader's transition law is (19.5.6) with `(d, h) = (e, g + A₁)` (`exercise_19_3_b`);
  its return is (19.5.9) (`eq_19_5_9`).
* (c) the merged monopolist's return as a regulator loss (`exercise_19_3_c`).

The numerical parts (19.1(g), 19.2(e), 19.3(c)'s numbers) are computational.
-/

namespace LS.DynamicStackelberg

open Matrix Filter Topology
open Miao.LinearQuadratic

/-! ### Exercise 19.1 -/

/-- LS, Exercise 19.1(a), p. 852: for `α > 0`, `m_t − p_t = −α(p_{t+1} − p_t)` iff
`p_t = (1 − λ)m_t + λp_{t+1}` with `λ = α/(1 + α)`, and `λ ∈ (0, 1)`. -/
theorem exercise_19_1_a {α : ℝ} (hα : 0 < α) (m p p' : ℝ) :
    (m - p = -α * (p' - p) ↔ p = (1 - α / (1 + α)) * m + α / (1 + α) * p') ∧
      0 < α / (1 + α) ∧ α / (1 + α) < 1 := by
  have h1 : (1 + α) ≠ 0 := by linarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  · field_simp
    linarith
  · field_simp at h
    linarith

/-- LS, Exercise 19.1(a), p. 852, solved forward: if `∑ m_t² < ∞`, `λ ∈ (0, 1)`, and a bounded
`p` satisfies `p_t = (1 − λ)m_t + λp_{t+1}` for all `t`, then `p_t = ∑ⱼ (1 − λ)λʲm_{t+j}`. -/
theorem exercise_19_1_a_forward {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {m p : ℕ → ℝ}
    (hm : Summable fun t => m t ^ 2) {C : ℝ} (hp : ∀ t, |p t| ≤ C)
    (heq : ∀ t, p t = (1 - lam) * m t + lam * p (t + 1)) (t : ℕ) :
    HasSum (fun j => (1 - lam) * lam ^ j * m (t + j)) (p t) := by
  have hmb : ∀ t, |m t| ≤ Real.sqrt (∑' s, m s ^ 2) := fun t =>
    Real.abs_le_sqrt (hm.le_tsum t fun s _ => sq_nonneg (m s))
  have hT : ∀ n x, ‖((lam • (1 : ℝ →L[ℝ] ℝ)) ^ n) x‖ ≤ 1 * lam ^ n * ‖x‖ := fun n x => by
    rw [fringe_pow_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl0.le n)]
    simp
  have hw : ∀ t, ‖(1 - lam) * m t‖ ≤ ((1 - lam) * Real.sqrt (∑' s, m s ^ 2)) * 1 ^ t :=
    fun t => by
      rw [one_pow, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left (hmb t) (by linarith)
  have h := fwd_hasSum (lam • (1 : ℝ →L[ℝ] ℝ)) zero_le_one hl0.le zero_le_one
    (by simpa using hl1) hT hw (Cx := C) (fun t => by rw [one_pow, mul_one]; exact hp t)
    (fun t => by
      rw [_root_.smul_apply, one_apply_eq_self, smul_eq_mul]
      exact heq t) t
  simp only [fringe_pow_apply] at h
  convert h using 2 with j
  ring

/-- Exercise 19.1: the state `y = (m, p)` on `Fin 1 ⊕ Fin 1`. -/
def cagY (m p : ℝ) : Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ => m) (fun _ => p)

/-- Exercise 19.1(c): the transition matrix on `(m, p)`, from `m_{t+1} = m_t + u_t` and
`p_{t+1} = (p_t − (1 − λ)m_t)/λ`. -/
noncomputable def cagA (lam : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks 1 0 (of fun _ _ => -(1 - lam) / lam) (of fun _ _ => 1 / lam)

/-- Exercise 19.1(c): the control matrix. -/
def cagB : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
  of fun i _ => Sum.elim (fun _ => 1) (fun _ => 0) i

/-- Exercise 19.1(b)–(c): the loss matrix `R = diag(ε, 1)` (the book has `ε = .00001`). -/
def cagR (ε : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks (of fun _ _ => ε) 0 0 1

/-- The transition of Exercise 19.1 applied to `(m, p)` and `u`. -/
theorem cag_step (lam m p : ℝ) (u : Fin 1 → ℝ) :
    cagA lam *ᵥ cagY m p + cagB *ᵥ u = cagY (m + u 0) (-(1 - lam) / lam * m + 1 / lam * p) := by
  funext i
  rcases i with i | i <;>
    simp [cagA, cagB, cagY, fromBlocks_mulVec, mulVec, dotProduct, Fin.fin_one_eq_zero i]

/-- LS, Exercise 19.1(c), p. 852: for `λ ≠ 0`, `y_{t+1} = Ay_t + Bu_t` on `y = (m, p)` iff
`m_{t+1} = m_t + u_t` (equation (1)) and `p_t = (1 − λ)m_t + λp_{t+1}` (equation (2), the
implementability constraint). -/
theorem exercise_19_1_c {lam : ℝ} (hl : lam ≠ 0) (m p m' p' : ℝ) (u : Fin 1 → ℝ) :
    cagY m' p' = cagA lam *ᵥ cagY m p + cagB *ᵥ u ↔
      m' = m + u 0 ∧ p = (1 - lam) * m + lam * p' := by
  rw [cag_step]
  constructor
  · intro h
    have h1 := congrFun h (Sum.inl 0)
    have h2 := congrFun h (Sum.inr 0)
    simp only [cagY, Sum.elim_inl, Sum.elim_inr] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    field_simp
    ring
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | i
    · simp [cagY, h1]
    · simp only [cagY, Sum.elim_inr, h2]
      field_simp
      ring

/-- LS, Exercise 19.1(b)–(c), p. 852: the authority's period loss `p_t² + u_t² + εm_t²` is
`y'Ry + u'Qu` with `R = diag(ε, 1)` and `Q = 1`. -/
theorem exercise_19_1_c_loss (ε m p : ℝ) (u : Fin 1 → ℝ) :
    cagY m p ⬝ᵥ (cagR ε *ᵥ cagY m p) + u ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u) =
      p ^ 2 + u 0 ^ 2 + ε * m ^ 2 := by
  simp [cagR, cagY, mulVec, dotProduct, Fintype.sum_sum_type]
  ring

/-- LS, Exercise 19.1(b), p. 852, the "technical reasons" for `.00001m_t²`: `R = diag(ε, 1)` is
positive definite iff `ε > 0`, which is LS Chapter 5's assumption A.1 (`R ≻ 0`); with `ε = 0`
it fails. -/
theorem exercise_19_1_b (ε : ℝ) : (cagR ε).PosDef ↔ 0 < ε := by
  have hq : ∀ y : Fin 1 ⊕ Fin 1 → ℝ, y ⬝ᵥ (cagR ε *ᵥ y) =
      ε * y (Sum.inl 0) ^ 2 + y (Sum.inr 0) ^ 2 := fun y => by
    simp [cagR, mulVec, dotProduct, Fintype.sum_sum_type]
    ring
  have hs : (cagR ε)ᵀ = cagR ε := by
    rw [cagR, fromBlocks_transpose]
    simp only [transpose_zero, transpose_one]
    congr 1
  rw [SS.LQProblem.posDef_iff_real]
  constructor
  · rintro ⟨-, h⟩
    have := h (x := cagY 1 0) (fun h0 => by simpa [cagY] using congrFun h0 (Sum.inl 0))
    rw [hq] at this
    simpa [cagY] using this
  · intro hε
    refine ⟨hs, fun y hy => ?_⟩
    rw [hq]
    by_cases h1 : y (Sum.inl 0) = 0
    · have h2 : y (Sum.inr 0) ≠ 0 := by
        intro h2
        apply hy
        funext i
        rcases i with i | i <;> simp [Fin.fin_one_eq_zero i, h1, h2]
      positivity
    · positivity

/-- LS, Exercise 19.1(c), p. 852: for `λ ∈ (0, 1)` the pair `(√βA, √βB)` is stabilizable:
the feedback `u = Hy`, `H = (−1 − 1/λ, 1/(λ(1 − λ)))`, makes `A + BH` nilpotent. -/
theorem exercise_19_1_stabilizable {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (β : ℝ) :
    ls_Stabilizable (Real.sqrt β • cagA lam) (Real.sqrt β • cagB) := by
  have hl : lam ≠ 0 := hl0.ne'
  have h1l : 1 - lam ≠ 0 := by linarith
  set H : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    of fun _ j => Sum.elim (fun _ => -1 - 1 / lam) (fun _ => 1 / (lam * (1 - lam))) j
  refine ⟨H, ?_⟩
  set N := Real.sqrt β • cagA lam + Real.sqrt β • cagB * H
  have hN : N * N = 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [N, H, cagA, cagB, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks,
        Fin.fin_one_eq_zero] <;> field_simp <;> ring
  rw [ls_stable_iff_tendsto]
  intro v
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  rw [pow_add, sq, hN, Matrix.mul_zero, zero_mulVec]

/-- LS, Exercise 19.1(c), (e), (g), pp. 852–853: for `β > 0`, `λ ∈ (0, 1)` and `ε > 0` (the book
has `β = .95`, `ε = .00001`), the Riccati equation (19.4.5) has a positive definite solution `P`,
and the recursive plan `p₀ = −P₂₂⁻¹P₂₁m₀`, `u_t = −Fy_t` is optimal: every feasible path from
`m₀` with any `p₀` loses at least `m₀'(P₁₁ − P₁₂P₂₂⁻¹P₂₁)m₀`, which the plan attains. -/
theorem exercise_19_1_e {β lam ε : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hl1 : lam < 1) (hε : 0 < ε) :
    ∃ P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, P.PosDef ∧
      LinearQuadraticDP.ric β (cagA lam) cagB (cagR ε) 1 P = P ∧ ∀ z0 : Fin 1 → ℝ,
      (∀ (x0 : Fin 1 → ℝ) (y : ℕ → Fin 1 ⊕ Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ),
          y 0 = Sum.elim z0 x0 → (∀ t, y (t + 1) = cagA lam *ᵥ y t + cagB *ᵥ u t) →
          Summable (stackLoss β (cagR ε) 1 y u) →
          z0 ⬝ᵥ (stackSchur P *ᵥ z0) ≤ ∑' t, stackLoss β (cagR ε) 1 y u t) ∧
        ∀ y : ℕ → Fin 1 ⊕ Fin 1 → ℝ, y 0 = Sum.elim z0 (stackX0 P z0) →
          (∀ t, y (t + 1) = (cagA lam - cagB * LinearQuadraticDP.gainF β (cagA lam) cagB 1 P) *ᵥ
            y t) →
          HasSum (stackLoss β (cagR ε) 1 y
            fun t => -(LinearQuadraticDP.gainF β (cagA lam) cagB 1 P *ᵥ y t))
            (z0 ⬝ᵥ (stackSchur P *ᵥ z0)) := by
  have hR := (exercise_19_1_b ε).2 hε
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hstab := exercise_19_1_stabilizable hl0 hl1 β
  obtain ⟨P, hP, hfix, -⟩ := LinearQuadraticDP.eq_5_2_9 β hβ.le _ _ hR hQ hstab
  exact ⟨P, stack_P_posDef hβ.le _ _ hR hQ hP hfix, hfix,
    stackelberg_plan hβ _ _ hR hQ hstab hP hfix⟩

/-- LS, Exercise 19.1(f), p. 853: "a continuation of an optimal plan is an optimal plan" is
false. Let `P` solve the Riccati equation, let `y` follow the optimal plan from `m₀ ≠ 0`
(`p₀ = −P₂₂⁻¹P₂₁m₀`, `y_{t+1} = (A − BF)y_t`). Then `μ_{p1} ≠ 0`, and the continuation from
date 1 is not optimal for a leader starting at `m₁`. The proof: the shadow prices satisfy
`μ_{p0} = p₀ + (β/λ)μ_{p1}` and `μ_{p0} = 0`; if `μ_{p1} = 0` then `p₀ = 0`, so `P₂₁ = 0`, so
`p₁ = 0`, and the money demand equation forces `m₀ = 0`. -/
theorem exercise_19_1_f {β lam ε : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hl1 : lam < 1) (hε : 0 < ε)
    {P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hP : P.PosSemidef)
    (hfix : LinearQuadraticDP.ric β (cagA lam) cagB (cagR ε) 1 P = P) {m0 : ℝ} (hm : m0 ≠ 0)
    {y : ℕ → Fin 1 ⊕ Fin 1 → ℝ} (h0 : y 0 = Sum.elim (fun _ => m0) (stackX0 P fun _ => m0))
    (hy : ∀ t, y (t + 1) =
      (cagA lam - cagB * LinearQuadraticDP.gainF β (cagA lam) cagB 1 P) *ᵥ y t) :
    (fun i => (P *ᵥ y 1) (Sum.inr i)) ≠ 0 ∧
      ¬ (∀ (x' : Fin 1 → ℝ) (y' : ℕ → Fin 1 ⊕ Fin 1 → ℝ) (u' : ℕ → Fin 1 → ℝ),
          y' 0 = Sum.elim (fun i => y 1 (Sum.inl i)) x' →
          (∀ s, y' (s + 1) = cagA lam *ᵥ y' s + cagB *ᵥ u' s) →
          Summable (stackLoss β (cagR ε) 1 y' u') →
          y 1 ⬝ᵥ (P *ᵥ y 1) ≤ ∑' s, stackLoss β (cagR ε) 1 y' u' s) := by
  have hl : lam ≠ 0 := hl0.ne'
  have hR := (exercise_19_1_b ε).2 hε
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hstab := exercise_19_1_stabilizable hl0 hl1 β
  have hPD := stack_P_posDef hβ.le _ _ hR hQ hP hfix
  have h22 := stack_P22_posDef hPD
  have hu22 := (isUnit_iff_isUnit_det _).1 h22.isUnit
  set F := LinearQuadraticDP.gainF β (cagA lam) cagB 1 P
  set p0 := stackX0 P (fun _ => m0) 0
  have hy0 : y 0 = cagY m0 p0 := by
    rw [h0]
    funext i
    rcases i with i | i <;> simp [cagY, p0, Fin.fin_one_eq_zero i]
  -- `μ_{x0} = 0`
  have hmu0 := (eq_19_4_11 hu22 (fun _ => m0) (stackX0 P fun _ => m0)).1 rfl
  have hmu0' : P (Sum.inr 0) (Sum.inl 0) * m0 + P (Sum.inr 0) (Sum.inr 0) * p0 = 0 := by
    have := congrFun hmu0 0
    rw [← h0, hy0] at this
    simpa [cagY, mulVec, dotProduct, Fintype.sum_sum_type] using this
  -- `y₁ = Ay₀ + Bu₀`
  set u0 : Fin 1 → ℝ := -(F *ᵥ y 0)
  have hy1 : y 1 = cagY (m0 + u0 0) (-(1 - lam) / lam * m0 + 1 / lam * p0) := by
    rw [hy 0, stack_closed_loop_feasible, hy0, cag_step]
    simp only [u0, hy0]
  -- the costate at date 0
  have hG : IsUnit (1 + β • (cagBᵀ * P * cagB)).det :=
    (isUnit_iff_isUnit_det _).1
      ((LinearQuadraticDP.lqp β (cagA lam) cagB (0 : Matrix _ Unit ℝ) (cagR ε) 1).G_posDef hQ
        hP hβ.le).isUnit
  have hcs := (stack_costate_path (cagA lam) cagB (cagR ε) 1 hG hfix (y 0)).1
  rw [← hy 0] at hcs
  have hcs' := congrFun hcs (Sum.inr 0)
  set μ1 := P *ᵥ y 1
  have hmu1 : μ1 (Sum.inr 0) = P (Sum.inr 0) (Sum.inl 0) * (m0 + u0 0) +
      P (Sum.inr 0) (Sum.inr 0) * (-(1 - lam) / lam * m0 + 1 / lam * p0) := by
    simp [μ1, hy1, cagY, mulVec, dotProduct, Fintype.sum_sum_type]
  have hkey : 0 = p0 + β / lam * μ1 (Sum.inr 0) := by
    rw [hy0] at hcs'
    have e1 : (P *ᵥ cagY m0 p0) (Sum.inr 0) = 0 := by
      simpa [cagY, mulVec, dotProduct, Fintype.sum_sum_type] using hmu0'
    rw [e1] at hcs'
    simp only [cagR, fromBlocks, Fin.fin_one_eq_zero, Fin.isValue, cagY, cagA, neg_sub, one_div,
      Pi.add_apply, mulVec, dotProduct, of_apply, Sum.elim_inr, Fintype.sum_sum_type,
      Finset.univ_unique, Sum.elim_inl, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      one_apply_eq, one_mul, Finset.sum_const, Finset.card_singleton, one_smul, zero_add,
      Pi.smul_apply, transpose_apply, smul_eq_mul] at hcs'
    rw [hcs']
    field_simp
  have hpd := (SS.LQProblem.posDef_iff_real.1 hPD).2
    (x := Pi.single (Sum.inr 0) 1) (by simp)
  have hP22 : 0 < P (Sum.inr 0) (Sum.inr 0) := by
    simpa [mulVec, dotProduct, Pi.single_apply] using hpd
  have hne : (fun i => (P *ᵥ y 1) (Sum.inr i)) ≠ 0 := by
    intro hz
    have hz0 : μ1 (Sum.inr 0) = 0 := congrFun hz 0
    have hp0 : p0 = 0 := by rw [hz0, mul_zero, add_zero] at hkey; exact hkey.symm
    rw [hp0, mul_zero, add_zero] at hmu0'
    have hP21 : P (Sum.inr 0) (Sum.inl 0) = 0 := by
      rcases mul_eq_zero.1 hmu0' with h | h
      · exact h
      · exact absurd h hm
    have hz1 : P (Sum.inr 0) (Sum.inr 0) * ((1 - lam) * m0) = 0 := by
      have e := hmu1
      rw [hz0, hP21, hp0] at e
      field_simp at e
      linarith
    rcases mul_eq_zero.1 hz1 with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h' | h'
      · linarith
      · exact hm h'
  refine ⟨hne, fun hopt => hne ?_⟩
  exact ((time_inconsistency hβ _ _ hR hQ hstab hP hfix hy 1).2).1 hopt

/-- LS, Exercise 19.1(a), (e), with (19.2.7): along the optimal plan the price is the forward sum
`p_t = ∑ⱼ λʲ(1 − λ)m_{t+j}`, provided `λ < β^{1/2}` (the plan's closed loop is only
`√β`-stable; see the correction of footnote 6). -/
theorem exercise_19_1_forward {β lam ε : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hlβ : lam < Real.sqrt β) (hε : 0 < ε)
    {P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hP : P.PosSemidef)
    (hfix : LinearQuadraticDP.ric β (cagA lam) cagB (cagR ε) 1 P = P)
    {y : ℕ → Fin 1 ⊕ Fin 1 → ℝ}
    (hy : ∀ t, y (t + 1) =
      (cagA lam - cagB * LinearQuadraticDP.gainF β (cagA lam) cagB 1 P) *ᵥ y t) (t : ℕ) :
    HasSum (fun j => ((lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ j) *ᵥ
        (((1 - lam) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (fun i => y (t + j) (Sum.inl i)) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun i => y (t + j + 1) (Sum.inl i)) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            (-(LinearQuadraticDP.gainF β (cagA lam) cagB 1 P *ᵥ y (t + j)))))
      (fun i => y t (Sum.inr i)) := by
  have hl : lam ≠ 0 := hl0.ne'
  have hR := (exercise_19_1_b ε).2 hε
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hstab := exercise_19_1_stabilizable hl0 hl1 β
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hA : ls_Stable ((Real.sqrt β)⁻¹ • lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [ls_stable_iff_tendsto]
    intro v
    have hr0 : 0 ≤ (Real.sqrt β)⁻¹ * lam := by positivity
    have hr1 : (Real.sqrt β)⁻¹ * lam < 1 := by
      rw [inv_mul_lt_iff₀ hs, mul_one]
      exact hlβ
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).smul_const v
    rw [zero_smul] at h
    refine h.congr fun n => ?_
    rw [smul_smul, smul_pow, one_pow, smul_mulVec, one_mulVec]
  refine stack_forward hβ (cagA lam) cagB hR hQ hstab hP hfix hA
    ((1 - lam) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 hy (fun s => ?_) t
  have h1 := hy s
  rw [stack_closed_loop_feasible] at h1
  have hys : y s = cagY (y s (Sum.inl 0)) (y s (Sum.inr 0)) := by
    funext i
    rcases i with i | i <;> simp [cagY, Fin.fin_one_eq_zero i]
  have hys1 : y (s + 1) = cagY (y (s + 1) (Sum.inl 0)) (y (s + 1) (Sum.inr 0)) := by
    funext i
    rcases i with i | i <;> simp [cagY, Fin.fin_one_eq_zero i]
  rw [hys, hys1] at h1
  have h2 := ((exercise_19_1_c hl _ _ _ _ _).1 h1).2
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [Pi.add_apply, zero_mulVec, add_zero, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul]
  exact h2


/-! ### Exercise 19.2 -/

/-- LS, Exercise 19.2(a), p. 854: if `λ(1 + g) ≠ 1` and `h = (1 − λ)/(1 − λ(1 + g))`, then
`p_t = hm_t` with `m_{t+1} = (1 + g)m_t` solves `p_t = (1 − λ)m_t + λp_{t+1}`. -/
theorem exercise_19_2_a {lam g : ℝ} (hg : 1 - lam * (1 + g) ≠ 0) (m : ℝ) :
    (1 - lam) / (1 - lam * (1 + g)) * m =
      (1 - lam) * m + lam * ((1 - lam) / (1 - lam * (1 + g)) * ((1 + g) * m)) := by
  field_simp
  ring

/-- LS, Exercise 19.2(b), p. 854: under the rules `u = gm`, `p = hm`, the money supply is
`m_j = (1 + g)ʲm` and, if `β(1 + g)² < 1`,
`∑ⱼ βʲ(p_j² + u_j² + εm_j²) = (h² + g² + ε)m²/(1 − β(1 + g)²)`, so `w(m) = −Wm²`. -/
theorem exercise_19_2_b {β g : ℝ} (hβ : 0 ≤ β) (hg : β * (1 + g) ^ 2 < 1) (h ε m : ℝ) :
    HasSum (fun j : ℕ => β ^ j * ((h * ((1 + g) ^ j * m)) ^ 2 + (g * ((1 + g) ^ j * m)) ^ 2 +
        ε * ((1 + g) ^ j * m) ^ 2))
      ((h ^ 2 + g ^ 2 + ε) / (1 - β * (1 + g) ^ 2) * m ^ 2) := by
  have hr : 0 ≤ β * (1 + g) ^ 2 := by positivity
  have h1 := (hasSum_geometric_of_lt_one hr hg).mul_left ((h ^ 2 + g ^ 2 + ε) * m ^ 2)
  convert h1 using 1
  · funext j
    have e : ((1 + g) ^ 2) ^ j = ((1 + g) ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_pow β, e]
    ring
  · rw [div_eq_mul_inv]
    ring

/-- LS, Exercise 19.2(c), p. 854: the money holders' belief `p₀ = λh(m₀ + u₀) + (1 − λ)m₀` is
the money demand equation `p₀ = (1 − λ)m₀ + λp₁` with `p₁ = hm₁`, `m₁ = m₀ + u₀`. -/
theorem exercise_19_2_c_price (lam h m0 u0 : ℝ) :
    lam * h * (m0 + u0) + (1 - lam) * m0 = (1 - lam) * m0 + lam * (h * (m0 + u0)) := by
  ring

/-- Exercise 19.2(c): the right side of (3), `−L(p₀, m₀, u₀) + βw(m₁)` with `w(m) = −Wm²`. -/
def mpeObj (β lam h W ε m0 u : ℝ) : ℝ :=
  -((lam * h * (m0 + u) + (1 - lam) * m0) ^ 2 + u ^ 2 + ε * m0 ^ 2) - β * W * (m0 + u) ^ 2

/-- Exercise 19.2(c)–(d): the best-response coefficient
`Γ = −(λh(λh + 1 − λ) + βW)/(λ²h² + 1 + βW)`. -/
noncomputable def mpeGamma (β lam h W : ℝ) : ℝ :=
  -(lam * h * (lam * h + 1 - lam) + β * W) / (lam ^ 2 * h ^ 2 + 1 + β * W)

/-- LS, Exercise 19.2(c), p. 854: if `βW ≥ 0`, the right side of (3) is a strictly concave
quadratic in `u₀`, uniquely maximised at `u₀ = Γm₀`. -/
theorem exercise_19_2_c {β lam h W : ℝ} (hW : 0 ≤ β * W) (ε m0 : ℝ) :
    (∀ u, mpeObj β lam h W ε m0 u ≤ mpeObj β lam h W ε m0 (mpeGamma β lam h W * m0)) ∧
      ∀ u, mpeObj β lam h W ε m0 u = mpeObj β lam h W ε m0 (mpeGamma β lam h W * m0) ↔
        u = mpeGamma β lam h W * m0 := by
  set κ := lam ^ 2 * h ^ 2 + 1 + β * W with hκ
  have hκ0 : 0 < κ := by positivity
  have key : ∀ u, mpeObj β lam h W ε m0 u =
      mpeObj β lam h W ε m0 (mpeGamma β lam h W * m0) - κ * (u - mpeGamma β lam h W * m0) ^ 2 :=
    fun u => by
      simp only [mpeObj, mpeGamma, ← hκ]
      field_simp
      ring
  refine ⟨fun u => ?_, fun u => ?_⟩
  · rw [key u]
    nlinarith [sq_nonneg (u - mpeGamma β lam h W * m0)]
  · rw [key u]
    constructor
    · intro he
      have : κ * (u - mpeGamma β lam h W * m0) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · intro he
      rw [he, sub_self]
      ring

/-- Exercise 19.2(d): the map `g ↦ Γ(g)` whose fixed points are the Markov perfect equilibria,
with `h(g) = (1 − λ)/(1 − λ(1 + g))` and `W(g) = (h² + g² + ε)/(1 − β(1 + g)²)`. -/
noncomputable def mpeMap (β lam ε g : ℝ) : ℝ :=
  mpeGamma β lam ((1 - lam) / (1 - lam * (1 + g)))
    ((((1 - lam) / (1 - lam * (1 + g))) ^ 2 + g ^ 2 + ε) / (1 - β * (1 + g) ^ 2))

/-- LS, Exercise 19.2(d), p. 854: a Markov perfect equilibrium is a `g` with `Γ(g) = g` (the
time-0 authority's best response to successors using `u = gm` and money holders using `p = hm`
is again `u = gm`). For `β, λ ∈ (0, 1)` and `ε > 0` one exists in `(−1, 0)`: the map
`g ↦ Γ(g) − g` is continuous on `[−1, 0]`, positive at `−1` (it equals
`(1 − λ(1 − λ)²)/(λ²(1 − λ)² + 1 + βW) > 0`) and negative at `0`. -/
theorem exercise_19_2_d {β lam ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hε : 0 < ε) :
    ∃ g : ℝ, -1 < g ∧ g < 0 ∧ mpeMap β lam ε g = g := by
  have hd1 : ∀ g ∈ Set.Icc (-1 : ℝ) 0, 1 - lam * (1 + g) ≠ 0 := fun g hg => by
    have : lam * (1 + g) ≤ lam * 1 := mul_le_mul_of_nonneg_left (by linarith [hg.2]) hl0.le
    linarith
  have hd2 : ∀ g ∈ Set.Icc (-1 : ℝ) 0, 1 - β * (1 + g) ^ 2 ≠ 0 := fun g hg => by
    have h0 : 0 ≤ 1 + g := by linarith [hg.1]
    have : (1 + g) ^ 2 ≤ 1 := by nlinarith [hg.2]
    have : β * (1 + g) ^ 2 ≤ β := by nlinarith
    linarith
  have hpos : ∀ g ∈ Set.Icc (-1 : ℝ) 0,
      0 < 1 - lam * (1 + g) ∧ 0 < 1 - β * (1 + g) ^ 2 := fun g hg => by
    have h0 : 0 ≤ 1 + g := by linarith [hg.1]
    have h1 : lam * (1 + g) ≤ lam * 1 := mul_le_mul_of_nonneg_left (by linarith [hg.2]) hl0.le
    have : (1 + g) ^ 2 ≤ 1 := by nlinarith [hg.2]
    have : β * (1 + g) ^ 2 ≤ β := by nlinarith
    constructor <;> linarith
  have hden : ∀ g ∈ Set.Icc (-1 : ℝ) 0, (lam ^ 2 * ((1 - lam) / (1 - lam * (1 + g))) ^ 2 + 1 +
      β * ((((1 - lam) / (1 - lam * (1 + g))) ^ 2 + g ^ 2 + ε) / (1 - β * (1 + g) ^ 2))) ≠ 0 :=
    fun g hg => by
      have := hpos g hg
      have : 0 ≤ β * ((((1 - lam) / (1 - lam * (1 + g))) ^ 2 + g ^ 2 + ε) /
          (1 - β * (1 + g) ^ 2)) := by
        have : 0 ≤ (((1 - lam) / (1 - lam * (1 + g))) ^ 2 + g ^ 2 + ε) /
            (1 - β * (1 + g) ^ 2) := div_nonneg (by positivity) this.2.le
        positivity
      positivity
  have hcont : ContinuousOn (fun g => mpeMap β lam ε g - g) (Set.Icc (-1) 0) := by
    unfold mpeMap mpeGamma
    refine ContinuousOn.sub (ContinuousOn.div (by fun_prop (disch := assumption)) ?_ hden)
      continuousOn_id
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.div (by
      refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.pow
        (ContinuousOn.div continuousOn_const (by fun_prop) hd1) 2) (by fun_prop))
        continuousOn_const) (by fun_prop) hd2
  have h1l : 1 - lam ≠ 0 := by linarith
  have hm1 : 0 < mpeMap β lam ε (-1) - (-1) := by
    have e : mpeMap β lam ε (-1) = mpeGamma β lam (1 - lam) ((1 - lam) ^ 2 + 1 + ε) := by
      simp [mpeMap]
    have hD : 0 < lam ^ 2 * (1 - lam) ^ 2 + 1 + β * ((1 - lam) ^ 2 + 1 + ε) := by positivity
    rw [e, mpeGamma, sub_neg_eq_add, neg_div, neg_add_eq_sub, sub_pos,
      div_lt_one hD]
    have h3 : lam * (1 - lam) ^ 2 < 1 := by
      have : (1 - lam) ^ 2 < 1 := by nlinarith
      nlinarith
    nlinarith
  have h0 : mpeMap β lam ε 0 - 0 < 0 := by
    have e : mpeMap β lam ε 0 = mpeGamma β lam 1 ((1 + ε) / (1 - β)) := by
      simp only [mpeMap, add_zero, mul_one, div_self h1l, one_pow, zero_pow two_ne_zero]
    have hW : 0 < (1 + ε) / (1 - β) := div_pos (by linarith) (by linarith)
    rw [e, mpeGamma, sub_zero, neg_div]
    have hN : 0 < lam * 1 * (lam * 1 + 1 - lam) + β * ((1 + ε) / (1 - β)) := by
      have e2 : lam * 1 * (lam * 1 + 1 - lam) = lam := by ring
      rw [e2]
      positivity
    exact neg_neg_of_pos (div_pos hN (by positivity))
  obtain ⟨g, ⟨hg1, hg2⟩, hg⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hcont
    ⟨h0.le, hm1.le⟩
  refine ⟨g, lt_of_le_of_ne hg1 ?_, lt_of_le_of_ne hg2 ?_, by linarith [hg]⟩
  · rintro rfl
    simp only at hg
    linarith
  · rintro rfl
    simp only at hg
    linarith

/-- LS, Exercise 19.2(f), p. 855: a continuation of a Markov perfect equilibrium is a Markov
perfect equilibrium: if `Γ(g) = g` (with `βW ≥ 0`), then along the equilibrium path
`m_{t+1} = (1 + g)m_t`, at every date `t` the rule `u_t = gm_t` is the unique best response of
the authority in office, facing the same successors and money holders. -/
theorem exercise_19_2_f {β lam h W g : ℝ} (hW : 0 ≤ β * W) (hfix : mpeGamma β lam h W = g)
    (ε : ℝ) (m : ℕ → ℝ) (t : ℕ) :
    (∀ u, mpeObj β lam h W ε (m t) u ≤ mpeObj β lam h W ε (m t) (g * m t)) ∧
      ∀ u, mpeObj β lam h W ε (m t) u = mpeObj β lam h W ε (m t) (g * m t) ↔ u = g * m t := by
  rw [← hfix]
  exact exercise_19_2_c hW ε (m t)

/-! ### Exercise 19.3 -/

/-- LS, Exercise 19.3(a), p. 855: the two terms of the follower's (firm 2's) profit that involve
`Q_{2,t+1} = s`, with the price `p = A₀ − A₁(Q₁ + Q₂) + v` depending on `s`. -/
noncomputable def duoJ (β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  β ^ t * ((A0 - A1 * (Q1t + Q2t) + vt) * Q2t -
      (e * Q2t + g / 2 * Q2t ^ 2 + c / 2 * (s - Q2t) ^ 2)) +
    β ^ (t + 1) * ((A0 - A1 * (Q1t1 + s) + vt1) * s -
      (e * s + g / 2 * s ^ 2 + c / 2 * (Q2t2 - s) ^ 2))

/-- LS, Exercise 19.3(a), p. 855: the follower's objective is the fringe objective of (19.5.3)
with cost slope `e`, curvature `g + 2A₁` and prices `A₀ − A₁Q₁ + v`. -/
theorem duo_eq_fringe (β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 : ℝ) (t : ℕ) (s : ℝ) :
    duoJ β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t s =
      fringeJ β c e (g + 2 * A1) (A0 - A1 * Q1t + vt) (A0 - A1 * Q1t1 + vt1) Q2t Q2t2 t s := by
  simp only [duoJ, fringeJ]
  ring

/-- LS, Exercise 19.3(a), p. 855: the follower's Euler equation. For `c > 0`, `β > 0`, with
`i₂ₜ = Q_{2,t+1} − Q_{2t}`, the first-order condition in `Q_{2,t+1}` is
`i₂ₜ = βi₂,ₜ₊₁ − c⁻¹β(g + 2A₁)Q_{2,t+1} + c⁻¹β(A₀ − e − A₁Q_{1,t+1} + v_{t+1})`. The coefficient
`2A₁ + g` (not `A₁ + h` as in (19.5.5)) reflects that the follower is not a price taker. -/
theorem exercise_19_3_a {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (e g A0 A1 Q1t Q2t Q2t1 vt Q1t1 vt1
    Q2t2 : ℝ) (t : ℕ) :
    HasDerivAt (duoJ β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t)
        (fringeD β c e (g + 2 * A1) Q2t (A0 - A1 * Q1t1 + vt1) Q2t2 t Q2t1) Q2t1 ∧
      (fringeD β c e (g + 2 * A1) Q2t (A0 - A1 * Q1t1 + vt1) Q2t2 t Q2t1 = 0 ↔
        Q2t1 - Q2t = β * (Q2t2 - Q2t1) - c⁻¹ * β * (g + 2 * A1) * Q2t1 +
          c⁻¹ * β * (A0 - e - A1 * Q1t1 + vt1)) := by
  refine ⟨?_, ?_⟩
  · have := fringe_deriv β c e (g + 2 * A1) (A0 - A1 * Q1t + vt) (A0 - A1 * Q1t1 + vt1) Q2t
      Q2t2 t Q2t1
    convert this using 1
    funext s
    exact duo_eq_fringe β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t s
  · rw [eq_19_5_4 hβ hc]
    constructor <;> intro h <;> linarith

/-- LS, Exercise 19.3(a), p. 855: for `g + 2A₁ > 0` the Euler equation makes `Q_{2,t+1}` the
follower's best choice. -/
theorem exercise_19_3_a_max {β c g A1 : ℝ} (hβ : 0 < β) (hc : 0 < c) (hg : 0 < g + 2 * A1)
    (e A0 Q1t Q2t Q2t1 vt Q1t1 vt1 Q2t2 : ℝ) (t : ℕ)
    (hfoc : Q2t1 - Q2t = β * (Q2t2 - Q2t1) - c⁻¹ * β * (g + 2 * A1) * Q2t1 +
      c⁻¹ * β * (A0 - e - A1 * Q1t1 + vt1)) (s : ℝ) :
    duoJ β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t s ≤
      duoJ β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t Q2t1 := by
  rw [duo_eq_fringe, duo_eq_fringe]
  exact eq_19_5_4_max hβ hc hg e _ _ Q2t Q2t1 Q2t2 t (by linarith) s

/-- LS, Exercise 19.3(b), p. 855: the leader's transition law is (19.5.6) with `d = e` and
`h = g + A₁`: with `y = (1, v, Q₁, Q₂, i₂)` it says `v' = ρv`, `Q₁' = Q₁ + u`, `Q₂' = Q₂ + i₂` and
the follower's Euler equation of `exercise_19_3_a` (for `c, β ≠ 0`). -/
theorem exercise_19_3_b {β c : ℝ} (hβ : β ≠ 0) (hc : c ≠ 0) (A0 A1 e g ρ v Q1 Q2 i v' Q1' Q2' i'
    u : ℝ) :
    fringeL A0 A1 c e (g + A1) *ᵥ ![1, v', Q1', Q2', i'] =
        fringeAhat β c ρ *ᵥ ![1, v, Q1, Q2, i] + fringeBhat *ᵥ ![u] ↔
      v' = ρ * v ∧ Q1' = Q1 + u ∧ Q2' = Q2 + i ∧
        i = β * i' - c⁻¹ * β * (g + 2 * A1) * Q2' + c⁻¹ * β * (A0 - e - A1 * Q1' + v') := by
  rw [eq_19_5_6, eq_19_5_6_row hβ hc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [h4]; ring⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [h4]; ring⟩

/-- LS, Exercise 19.3(c), p. 855: the loss matrix of the merged monopolist on
`y = (1, v, Q₁, Q₂)`. -/
noncomputable def duoRm (A0 A1 e g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -!![0, 0, (A0 - e) / 2, (A0 - e) / 2; 0, 0, 1 / 2, 1 / 2;
    (A0 - e) / 2, 1 / 2, -A1 - g / 2, -A1; (A0 - e) / 2, 1 / 2, -A1, -A1 - g / 2]

/-- LS, Exercise 19.3(c), p. 855: if firm 2 buys firm 1 and acts as a monopolist, its period
return `p(Q₁ + Q₂) − C₁ − C₂` is `−(y'R_my + u'Q_mu)` with `y = (1, v, Q₁, Q₂)`, `u = (u₁, u₂)`,
the matrix `R_m` of `duoRm` and `Q_m = (c/2)I`; the monopolist solves an ordinary regulator, and
the price firm 2 would pay is the monopoly value minus its follower value at `(Q₁₀, Q₂₀)`. -/
theorem exercise_19_3_c (A0 A1 c e g v Q1 Q2 u1 u2 : ℝ) :
    (A0 - A1 * (Q1 + Q2) + v) * (Q1 + Q2) - (e * Q1 + g / 2 * Q1 ^ 2 + c / 2 * u1 ^ 2) -
        (e * Q2 + g / 2 * Q2 ^ 2 + c / 2 * u2 ^ 2) =
      -(![1, v, Q1, Q2] ⬝ᵥ (duoRm A0 A1 e g *ᵥ ![1, v, Q1, Q2]) +
        ![u1, u2] ⬝ᵥ ((c / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u1, u2])) := by
  simp [duoRm, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

end LS.DynamicStackelberg

set_option linter.style.longLine false
#print axioms LS.DynamicStackelberg.model_lhs_det
#print axioms LS.DynamicStackelberg.model_lhs_isUnit
#print axioms LS.DynamicStackelberg.eq_19_2_3
#print axioms LS.DynamicStackelberg.eq_19_2_4
#print axioms LS.DynamicStackelberg.eq_19_2_6
#print axioms LS.DynamicStackelberg.fwd_partial
#print axioms LS.DynamicStackelberg.fwd_summable
#print axioms LS.DynamicStackelberg.fwd_hasSum
#print axioms LS.DynamicStackelberg.fwd_unique
#print axioms LS.DynamicStackelberg.fwdSol
#print axioms LS.DynamicStackelberg.fwd_sol_eq
#print axioms LS.DynamicStackelberg.fwd_sol_norm_le
#print axioms LS.DynamicStackelberg.fwdCLM
#print axioms LS.DynamicStackelberg.fwdCLM_apply
#print axioms LS.DynamicStackelberg.fwdCLM_pow_apply
#print axioms LS.DynamicStackelberg.fwd_matrix_decay
#print axioms LS.DynamicStackelberg.fwd_matrix_decay_scaled
#print axioms LS.DynamicStackelberg.fwd_closed_loop_growth
#print axioms LS.DynamicStackelberg.fwd_norm_inr_le
#print axioms LS.DynamicStackelberg.fwd_norm_inl_le
#print axioms LS.DynamicStackelberg.fwd_forcing_bound
#print axioms LS.DynamicStackelberg.fwd_matrix_hasSum
#print axioms LS.DynamicStackelberg.eq_19_2_7
#print axioms LS.DynamicStackelberg.eq_19_2_7_unique
#print axioms LS.DynamicStackelberg.eq_19_2_7_exists
#print axioms LS.DynamicStackelberg.footnote_19_6_exists
#print axioms LS.DynamicStackelberg.footnote_19_6_false
#print axioms LS.DynamicStackelberg.footnote_19_6_corrected
#print axioms LS.DynamicStackelberg.eq_19_4_3
#print axioms LS.DynamicStackelberg.eq_19_4_7
#print axioms LS.DynamicStackelberg.eq_19_4_5
#print axioms LS.DynamicStackelberg.stackX0
#print axioms LS.DynamicStackelberg.stackSchur
#print axioms LS.DynamicStackelberg.stack_P12
#print axioms LS.DynamicStackelberg.stack_P22_symm
#print axioms LS.DynamicStackelberg.eq_19_4_8
#print axioms LS.DynamicStackelberg.eq_19_4_9_variation
#print axioms LS.DynamicStackelberg.stack_foc
#print axioms LS.DynamicStackelberg.stack_complete_square
#print axioms LS.DynamicStackelberg.eq_19_4_9
#print axioms LS.DynamicStackelberg.eq_19_4_2_value
#print axioms LS.DynamicStackelberg.eq_19_4_10
#print axioms LS.DynamicStackelberg.eq_19_4_11
#print axioms LS.DynamicStackelberg.stackLoss
#print axioms LS.DynamicStackelberg.stack_value
#print axioms LS.DynamicStackelberg.stack_closed_loop_stable
#print axioms LS.DynamicStackelberg.stack_P_posDef
#print axioms LS.DynamicStackelberg.stack_P22_posDef
#print axioms LS.DynamicStackelberg.stackelberg_plan
#print axioms LS.DynamicStackelberg.stack_closed_loop_feasible
#print axioms LS.DynamicStackelberg.time_inconsistency
#print axioms LS.DynamicStackelberg.stack_costate
#print axioms LS.DynamicStackelberg.stack_costate_path
#print axioms LS.DynamicStackelberg.footnote_19_9_zero
#print axioms LS.DynamicStackelberg.stack_forward
#print axioms LS.DynamicStackelberg.fringeJ
#print axioms LS.DynamicStackelberg.fringeD
#print axioms LS.DynamicStackelberg.fringe_deriv
#print axioms LS.DynamicStackelberg.fringe_quadratic
#print axioms LS.DynamicStackelberg.eq_19_5_4
#print axioms LS.DynamicStackelberg.eq_19_5_4_max
#print axioms LS.DynamicStackelberg.eq_19_5_5
#print axioms LS.DynamicStackelberg.fringeL
#print axioms LS.DynamicStackelberg.fringeAhat
#print axioms LS.DynamicStackelberg.fringeBhat
#print axioms LS.DynamicStackelberg.eq_19_5_6
#print axioms LS.DynamicStackelberg.eq_19_5_6_row
#print axioms LS.DynamicStackelberg.fringeA
#print axioms LS.DynamicStackelberg.fringeB
#print axioms LS.DynamicStackelberg.eq_19_5_7
#print axioms LS.DynamicStackelberg.fringeR
#print axioms LS.DynamicStackelberg.eq_19_5_9
#print axioms LS.DynamicStackelberg.fringe_R_not_posSemidef
#print axioms LS.DynamicStackelberg.fringeChar
#print axioms LS.DynamicStackelberg.fringe_second_order
#print axioms LS.DynamicStackelberg.fringe_lambda_exists
#print axioms LS.DynamicStackelberg.fringe_root_reciprocal
#print axioms LS.DynamicStackelberg.fringe_lambda_unique
#print axioms LS.DynamicStackelberg.fringe_pow_apply
#print axioms LS.DynamicStackelberg.fringe_forward
#print axioms LS.DynamicStackelberg.exercise_19_1_a
#print axioms LS.DynamicStackelberg.exercise_19_1_a_forward
#print axioms LS.DynamicStackelberg.cagY
#print axioms LS.DynamicStackelberg.cagA
#print axioms LS.DynamicStackelberg.cagB
#print axioms LS.DynamicStackelberg.cagR
#print axioms LS.DynamicStackelberg.cag_step
#print axioms LS.DynamicStackelberg.exercise_19_1_c
#print axioms LS.DynamicStackelberg.exercise_19_1_c_loss
#print axioms LS.DynamicStackelberg.exercise_19_1_b
#print axioms LS.DynamicStackelberg.exercise_19_1_stabilizable
#print axioms LS.DynamicStackelberg.exercise_19_1_e
#print axioms LS.DynamicStackelberg.exercise_19_1_f
#print axioms LS.DynamicStackelberg.exercise_19_1_forward
#print axioms LS.DynamicStackelberg.exercise_19_2_a
#print axioms LS.DynamicStackelberg.exercise_19_2_b
#print axioms LS.DynamicStackelberg.exercise_19_2_c_price
#print axioms LS.DynamicStackelberg.mpeObj
#print axioms LS.DynamicStackelberg.mpeGamma
#print axioms LS.DynamicStackelberg.exercise_19_2_c
#print axioms LS.DynamicStackelberg.mpeMap
#print axioms LS.DynamicStackelberg.exercise_19_2_d
#print axioms LS.DynamicStackelberg.exercise_19_2_f
#print axioms LS.DynamicStackelberg.duoJ
#print axioms LS.DynamicStackelberg.duo_eq_fringe
#print axioms LS.DynamicStackelberg.exercise_19_3_a
#print axioms LS.DynamicStackelberg.exercise_19_3_a_max
#print axioms LS.DynamicStackelberg.exercise_19_3_b
#print axioms LS.DynamicStackelberg.duoRm
#print axioms LS.DynamicStackelberg.exercise_19_3_c
