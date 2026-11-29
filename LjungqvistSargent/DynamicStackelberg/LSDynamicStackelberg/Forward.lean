/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LinearQuadratic.LSStability
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module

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
