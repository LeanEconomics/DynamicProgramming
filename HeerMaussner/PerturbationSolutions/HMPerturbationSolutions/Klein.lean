/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.SpecificLimits.Normed
import HMPerturbationSolutions.Sylvester

/-!
# The BA model and Klein's QZ solution

HM, §3.2.1–§3.2.2, (3.1)–(3.6), pp. 120–122, and the Schur variant (3.10)–(3.13), pp. 124–125.

The linearised canonical model is `B E_t[w̄_{t+1}; ȳ_{t+1}] = A[w̄_t; ȳ_t]` (3.2). A first-order
solution `w̄_{t+1} = h^w_w w̄_t`, `ȳ_t = h^y_w w̄_t` solves it iff `B X h^w_w = A X` with
`X = [I; h^y_w]` (`ba_policy_iff`). Variables `w` and `y` are indexed by finite linear orders `W`,
`Y`; matrices on `W ⊕ Y` are split with `fromBlocks`. The QZ factorisation (3.3) enters through
`P = Uᴴ` and `V` with `PBV = [[S_ww, S_wy], [0, S_yy]]`, `PAV = [[T_ww, T_wy], [0, T_yy]]`.

* (3.2) from the linearised equations and the VAR (`eq_3_2`); the `z`-rows of `h^w_w` are
  `[0 R]`, so its first `n(x)` rows are `h^x_w` (`ba_z_rows`).
* Existence (3.6): if `V_ww` and `S_ww` are invertible, `h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹` and
  `h^y_w = V_ywV_ww⁻¹` solve the model (`eq_3_6`).
* Footnote 2: `|sᵢᵢ| > |tᵢᵢ|` on the `w`-block makes `S_ww` invertible (`fn_2`); then `h^w_w` is
  stable (`klein_stable`).
* Footnote 3: a scalar `y_{t+1} = λy_t` with `|λ| > 1` has only the bounded solution `0`
  (`fn_3`).
* Uniqueness and nonexistence (pp. 122, beyond the text: Heiberger et al. 2015): if the
  `y`-block has `|tᵢᵢ| > |sᵢᵢ|` (unstable or infinite eigenvalues), every stable solution has
  `V_ww` invertible and equals the formulas (`klein_unique`); so if `V_ww` is singular there is
  no stable solution (`klein_no_solution`), and two QZ factorisations give the same solution
  (`klein_qz_independent`).
* Schur variant (3.10)–(3.13) for `E_t[w̄_{t+1}; v̄_{t+1}] = W[w̄_t; v̄_t]`:
  `h^w_w = T_wwS_wwT_ww⁻¹`,
  `h^v_w = T_vwT_ww⁻¹` (`eq_3_13`).
-/

namespace HM.PerturbationSolutions

open Matrix

variable {W Y Rw : Type*} [Fintype W] [DecidableEq W] [LinearOrder W] [Fintype Y]
  [DecidableEq Y] [LinearOrder Y] [Fintype Rw]

omit [LinearOrder W] [DecidableEq Y] [LinearOrder Y] [Fintype Rw] in
/-- HM, (3.1)–(3.2), pp. 120–121: the linear policy `w̄_{t+1} = h^w_w w̄_t`, `ȳ_t = h^y_w w̄_t`
solves `B[w̄_{t+1}; ȳ_{t+1}] = A[w̄_t; ȳ_t]` for every `w̄_t` iff
`B[I; h^y_w]h^w_w = A[I; h^y_w]`. -/
theorem ba_policy_iff (A B : Matrix Rw (W ⊕ Y) ℂ) (h : Matrix W W ℂ) (hy : Matrix Y W ℂ) :
    (∀ w : W → ℂ, B *ᵥ Sum.elim (h *ᵥ w) (hy *ᵥ (h *ᵥ w)) = A *ᵥ Sum.elim w (hy *ᵥ w)) ↔
      B * fromRows (1 : Matrix W W ℂ) hy * h = A * fromRows (1 : Matrix W W ℂ) hy := by
  have key : ∀ (M : Matrix Rw (W ⊕ Y) ℂ) (v : W → ℂ),
      M *ᵥ Sum.elim v (hy *ᵥ v) = (M * fromRows (1 : Matrix W W ℂ) hy) *ᵥ v := fun M v => by
    rw [← mulVec_mulVec, fromRows_mulVec, one_mulVec]
  constructor
  · intro hall
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    simp only [Matrix.toLin'_apply]
    rw [← mulVec_mulVec, ← key, ← key]
    exact hall w
  · intro heq w
    rw [key, key, mulVec_mulVec, heq]

omit [Fintype W] [DecidableEq W] [LinearOrder W] [Fintype Y] [DecidableEq Y] [LinearOrder Y]
  [Fintype Rw] in
/-- Two `Sum.elim` functions agree iff both parts agree. -/
theorem ba_sum_elim_eq {α β γ : Type*} (a c : α → γ) (b d : β → γ) :
    Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d :=
  ⟨fun h => ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩,
    fun h => by rw [h.1, h.2]⟩

omit [DecidableEq W] [LinearOrder W] [DecidableEq Y] [LinearOrder Y] in
/-- **HM, (3.2)**, p. 121: with `w = (x, z)`, the BA model
`B[x'; z'; y'] = A[x; z; y]`, `A = [[−g_x, −g_z, −g_y], [0, R, 0]]`,
`B = [[g_x', g_z', g_y'], [0, I, 0]]`, holds iff the linearised equations
`g_x'x' + g_z'z' + g_y'y' + g_x x + g_z z + g_y y = 0` hold and `z' = Rz` (`z' = E_t z_{t+1}`). -/
theorem eq_3_2 {X Z E : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]
    (gx' gx : Matrix E X ℂ) (gz' gz : Matrix E Z ℂ) (gy' gy : Matrix E Y ℂ) (R : Matrix Z Z ℂ)
    (x' x : X → ℂ) (z' z : Z → ℂ) (y' y : Y → ℂ) :
    fromBlocks (fromCols gx' gz') gy' (fromCols 0 (1 : Matrix Z Z ℂ)) 0 *ᵥ
        Sum.elim (Sum.elim x' z') y' =
        fromBlocks (fromCols (-gx) (-gz)) (-gy) (fromCols 0 R) 0 *ᵥ Sum.elim (Sum.elim x z) y ↔
      gx' *ᵥ x' + gz' *ᵥ z' + gy' *ᵥ y' + gx *ᵥ x + gz *ᵥ z + gy *ᵥ y = 0 ∧ z' = R *ᵥ z := by
  rw [fromBlocks_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, zero_mulVec,
    one_mulVec, zero_add, add_zero, neg_mulVec, ba_sum_elim_eq]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h1
    rw [h1]
    abel
  · intro h1
    rw [← sub_eq_zero, ← h1]
    abel

omit [DecidableEq W] [LinearOrder W] [DecidableEq Y] [LinearOrder Y] in
/-- HM, p. 122: in a solution of the BA model the `z`-rows of `h^w_w` are `[0 R]`, since the
second part of `w̄_{t+1}` is `E_tz_{t+1} = Rz_t`; the first `n(x)` rows form `h^x_w`. -/
theorem ba_z_rows {X Z E : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (gx' gx : Matrix E X ℂ) (gz' gz : Matrix E Z ℂ) (gy' gy : Matrix E Y ℂ) (R : Matrix Z Z ℂ)
    (h : Matrix (X ⊕ Z) (X ⊕ Z) ℂ) (hy : Matrix Y (X ⊕ Z) ℂ)
    (hsol : fromBlocks (fromCols gx' gz') gy' (fromCols 0 (1 : Matrix Z Z ℂ)) 0 *
      fromRows (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℂ) hy * h =
      fromBlocks (fromCols (-gx) (-gz)) (-gy) (fromCols 0 R) 0 *
        fromRows (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℂ) hy) :
    h.toRows₂ = fromCols 0 R := by
  have h2 := congrArg toRows₂ hsol
  rw [fromBlocks_mul_fromRows, fromBlocks_mul_fromRows, fromRows_mul] at h2
  simp only [toRows₂_fromRows, Matrix.zero_mul, add_zero] at h2
  have e1 : (fromCols (0 : Matrix Z X ℂ) (1 : Matrix Z Z ℂ)) * (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℂ) *
      h = h.toRows₂ := by
    rw [Matrix.mul_one]
    ext i j
    simp [mul_apply, Fintype.sum_sum_type, toRows₂, fromCols, one_apply]
  rw [e1] at h2
  rw [h2, Matrix.mul_one]

omit [LinearOrder W] [DecidableEq Y] [LinearOrder Y] in
/-- **HM, (3.4)–(3.6)**, pp. 121–122 (Klein 2000): let `P` have a left inverse (`P = Uᴴ`) and
`PBV`, `PAV` be block upper triangular. If `V_ww` and `S_ww` are invertible, then
`h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹` and `h^y_w = V_ywV_ww⁻¹` solve `B[I; h^y_w]h^w_w = A[I; h^y_w]`. -/
theorem eq_3_6 [DecidableEq Rw] {A B : Matrix Rw (W ⊕ Y) ℂ} {P : Matrix (W ⊕ Y) Rw ℂ}
    {Pl : Matrix Rw (W ⊕ Y) ℂ}
    {V : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 T11 : Matrix W W ℂ} {S12 T12 : Matrix W Y ℂ}
    {S22 T22 : Matrix Y Y ℂ} (hPl : Pl * P = 1) (hS : P * B * V = fromBlocks S11 S12 0 S22)
    (hT : P * A * V = fromBlocks T11 T12 0 T22) (hV11 : IsUnit V.toBlocks₁₁.det)
    (hS11 : IsUnit S11.det) :
    B * fromRows (1 : Matrix W W ℂ) (V.toBlocks₂₁ * V.toBlocks₁₁⁻¹) *
        (V.toBlocks₁₁ * S11⁻¹ * T11 * V.toBlocks₁₁⁻¹) =
      A * fromRows (1 : Matrix W W ℂ) (V.toBlocks₂₁ * V.toBlocks₁₁⁻¹) := by
  set V11 := V.toBlocks₁₁
  have hX : fromRows (1 : Matrix W W ℂ) (V.toBlocks₂₁ * V11⁻¹) =
      V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) := by
    conv_rhs => rw [← fromBlocks_toBlocks V]
    rw [fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero,
      mul_nonsing_inv _ hV11]
  have hcancel : ∀ M N : Matrix Rw W ℂ, P * M = P * N → M = N := fun M N h => by
    rw [← Matrix.one_mul M, ← Matrix.one_mul N, ← hPl, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have hBY : P * B * V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) = fromRows (S11 * V11⁻¹) 0 := by
    rw [hS, fromBlocks_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
  have hAY : P * A * V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) = fromRows (T11 * V11⁻¹) 0 := by
    rw [hT, fromBlocks_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
  refine hcancel _ _ ?_
  rw [hX]
  have e1 : P * (B * (V * fromRows V11⁻¹ (0 : Matrix Y W ℂ)) *
      (V11 * S11⁻¹ * T11 * V11⁻¹)) =
      P * B * V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) * (V11 * S11⁻¹ * T11 * V11⁻¹) := by
    simp only [Matrix.mul_assoc]
  have e2 : P * (A * (V * fromRows V11⁻¹ (0 : Matrix Y W ℂ))) =
      P * A * V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) := by
    simp only [Matrix.mul_assoc]
  rw [e1, e2, hBY, hAY, fromRows_mul, Matrix.zero_mul]
  congr 1
  rw [show S11 * V11⁻¹ * (V11 * S11⁻¹ * T11 * V11⁻¹) =
      S11 * (V11⁻¹ * V11) * S11⁻¹ * T11 * V11⁻¹ by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ hV11, Matrix.mul_one, mul_nonsing_inv _ hS11, Matrix.one_mul]

/-- **HM, footnote 2**, p. 122: if `|sᵢᵢ| > |tᵢᵢ|` for every diagonal entry of the upper
triangular `S_ww`, then `|S_ww| ≠ 0`. -/
theorem fn_2 {S T : Matrix W W ℂ} (hS : S.IsUpperTriangular)
    (hdiag : ∀ i, ‖T i i‖ < ‖S i i‖) : IsUnit S.det := by
  rw [det_of_isUpperTriangular hS, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _ h0
  have := hdiag i
  rw [h0, norm_zero] at this
  exact (norm_nonneg _).not_gt this

/-- **HM, p. 122**: with `S_ww`, `T_ww` upper triangular and `|tᵢᵢ| < |sᵢᵢ|`, the solution
`h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹` is stable: its eigenvalues `tᵢᵢ/sᵢᵢ` lie inside the unit
circle. -/
theorem klein_stable {S T V11 : Matrix W W ℂ} (hS : S.IsUpperTriangular)
    (hT : T.IsUpperTriangular) (hdiag : ∀ i, ‖T i i‖ < ‖S i i‖) (hV : IsUnit V11.det) :
    IsStableMat (V11 * S⁻¹ * T * V11⁻¹) := by
  intro μ hμ
  have hSd := fn_2 hS hdiag
  have h1 : μ • (1 : Matrix W W ℂ) - V11 * S⁻¹ * T * V11⁻¹ =
      V11 * (S⁻¹ * (μ • S - T)) * V11⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_smul, nonsing_inv_mul _ hSd, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_nonsing_inv _ hV, ← Matrix.mul_assoc]
  have htri : (μ • S - T).IsUpperTriangular := fun a b hab => by
    simp [Matrix.sub_apply, hS hab, hT hab]
  rw [h1, det_conj ((isUnit_iff_isUnit_det V11).2 hV), det_mul,
    det_of_isUpperTriangular htri] at hμ
  rcases mul_eq_zero.1 hμ with h | h
  · exact absurd h (isUnit_iff_ne_zero.1 (isUnit_nonsing_inv_det S hSd))
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_zero] at hi
    have hs : S i i ≠ 0 := fun h0 => by
      have := hdiag i
      rw [h0, norm_zero] at this
      exact (norm_nonneg _).not_gt this
    have h2 := hdiag i
    rw [← hi, norm_mul] at h2
    exact (mul_lt_iff_lt_one_left (norm_pos_iff.2 hs)).1 h2

/-- **HM, footnote 3**, p. 122: if `ỹ_{t+1} = λỹ_t` with `|λ| > 1`, the only bounded solution is
`ỹ_t = 0`; this is why the unstable block is set to zero. -/
theorem fn_3 {lam : ℂ} (hlam : 1 < ‖lam‖) {y : ℕ → ℂ} (hy : ∀ t, y (t + 1) = lam * y t)
    {M : ℝ} (hM : ∀ t, ‖y t‖ ≤ M) : ∀ t, y t = 0 := by
  have hyt : ∀ t, y t = lam ^ t * y 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hy, ih, pow_succ]; ring
  intro t0
  by_contra ht0
  have h0 : y 0 ≠ 0 := fun h => ht0 (by rw [hyt, h, mul_zero])
  have hpos : 0 < ‖y 0‖ := norm_pos_iff.2 h0
  obtain ⟨t, ht⟩ := (tendsto_pow_atTop_atTop_of_one_lt hlam).eventually_gt_atTop
    (M / ‖y 0‖) |>.exists
  have h1 := hM t
  rw [hyt, norm_mul, norm_pow] at h1
  rw [div_lt_iff₀ hpos] at ht
  linarith

omit [LinearOrder W] in
/-- **HM, p. 122** (beyond the text: Heiberger, Klarl and Maußner 2015): let `PBV`, `PAV` be
block upper triangular with `V` invertible and the `y`-block upper triangular with
`|tᵢᵢ| > |sᵢᵢ|` (unstable or infinite eigenvalues). Then every solution `(h, h^y)` of
`B[I; h^y]h = A[I; h^y]` with `h` stable has `V_ww` invertible, `h^y = V_ywV_ww⁻¹`, and, if
`S_ww` is invertible, `h = V_wwS_ww⁻¹T_wwV_ww⁻¹`. -/
theorem klein_unique {A B : Matrix Rw (W ⊕ Y) ℂ} {P : Matrix (W ⊕ Y) Rw ℂ}
    {V : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 T11 : Matrix W W ℂ} {S12 T12 : Matrix W Y ℂ}
    {S22 T22 : Matrix Y Y ℂ} (hS : P * B * V = fromBlocks S11 S12 0 S22)
    (hT : P * A * V = fromBlocks T11 T12 0 T22) (hV : IsUnit V.det)
    (hS22 : S22.IsUpperTriangular) (hT22 : T22.IsUpperTriangular)
    (hdiag : ∀ i, ‖S22 i i‖ < ‖T22 i i‖) {h : Matrix W W ℂ} {hy : Matrix Y W ℂ}
    (hsol : B * fromRows (1 : Matrix W W ℂ) hy * h = A * fromRows (1 : Matrix W W ℂ) hy)
    (hstab : IsStableMat h) :
    IsUnit V.toBlocks₁₁.det ∧ hy = V.toBlocks₂₁ * V.toBlocks₁₁⁻¹ ∧
      (IsUnit S11.det → h = V.toBlocks₁₁ * S11⁻¹ * T11 * V.toBlocks₁₁⁻¹) := by
  set X := fromRows (1 : Matrix W W ℂ) hy
  set Yt := V⁻¹ * X
  have hXY : X = V * Yt := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hV, Matrix.one_mul]
  have hYt : Yt = fromRows Yt.toRows₁ Yt.toRows₂ := (fromRows_toRows Yt).symm
  have heq : fromBlocks S11 S12 0 S22 * Yt * h = fromBlocks T11 T12 0 T22 * Yt := by
    rw [← hS, ← hT]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Yt h, ← hXY, ← Matrix.mul_assoc B X h, hsol]
  rw [hYt, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows, fromRows_mul] at heq
  obtain ⟨e1, e2⟩ := fromRows_inj heq
  simp only [Matrix.zero_mul, zero_add] at e2
  have hY2 : Yt.toRows₂ = 0 := by
    refine gsyl_homog hS22 hT22 (fun i => gsyl_unit_of_stable hstab (hdiag i)) ?_
    rw [e2, sub_self]
  rw [hY2] at e1
  simp only [Matrix.mul_zero, add_zero] at e1
  have hX2 : X = fromRows (V.toBlocks₁₁ * Yt.toRows₁) (V.toBlocks₂₁ * Yt.toRows₁) := by
    rw [hXY, hYt, hY2]
    conv_lhs => rw [← fromBlocks_toBlocks V]
    rw [fromBlocks_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_zero, add_zero,
      toRows₁_fromRows]
  obtain ⟨f1, f2⟩ := fromRows_inj hX2
  have hinvR : V.toBlocks₁₁ * Yt.toRows₁ = 1 := f1.symm
  have hV11 : IsUnit V.toBlocks₁₁.det := isUnit_det_of_right_inverse hinvR
  have hY1 : V.toBlocks₁₁⁻¹ = Yt.toRows₁ := inv_eq_right_inv hinvR
  refine ⟨hV11, by rw [f2, hY1], fun hS11 => ?_⟩
  rw [hY1]
  have hinvL : Yt.toRows₁ * V.toBlocks₁₁ = 1 := mul_eq_one_comm.1 hinvR
  calc h = V.toBlocks₁₁ * S11⁻¹ * (S11 * Yt.toRows₁ * h) * V.toBlocks₁₁ * Yt.toRows₁ := by
        simp only [Matrix.mul_assoc]
        rw [hinvR, Matrix.mul_one, ← Matrix.mul_assoc S11⁻¹, nonsing_inv_mul _ hS11,
          Matrix.one_mul, ← Matrix.mul_assoc, hinvR, Matrix.one_mul]
    _ = V.toBlocks₁₁ * S11⁻¹ * T11 * Yt.toRows₁ := by
        rw [e1]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Yt.toRows₁, hinvL, Matrix.one_mul]

omit [LinearOrder W] in
/-- **HM, p. 122**: "this solution requires that `V_ww` be invertible. Otherwise no solution
exists": if `V_ww` is singular, the model has no solution with a stable `h^w_w`. -/
theorem klein_no_solution {A B : Matrix Rw (W ⊕ Y) ℂ} {P : Matrix (W ⊕ Y) Rw ℂ}
    {V : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 T11 : Matrix W W ℂ} {S12 T12 : Matrix W Y ℂ}
    {S22 T22 : Matrix Y Y ℂ} (hS : P * B * V = fromBlocks S11 S12 0 S22)
    (hT : P * A * V = fromBlocks T11 T12 0 T22) (hV : IsUnit V.det)
    (hS22 : S22.IsUpperTriangular) (hT22 : T22.IsUpperTriangular)
    (hdiag : ∀ i, ‖S22 i i‖ < ‖T22 i i‖) (hV11 : V.toBlocks₁₁.det = 0) :
    ¬ ∃ (h : Matrix W W ℂ) (hy : Matrix Y W ℂ),
      B * fromRows (1 : Matrix W W ℂ) hy * h = A * fromRows (1 : Matrix W W ℂ) hy ∧
        IsStableMat h := by
  rintro ⟨h, hy, hsol, hstab⟩
  have := (klein_unique hS hT hV hS22 hT22 hdiag hsol hstab).1
  rw [hV11] at this
  exact not_isUnit_zero this

omit [LinearOrder W] in
/-- **HM, p. 122** ("if a solution does exist, it is unique, despite that the QZ factorization is
not unique"): two stable solutions coincide, whatever factorisation produced them. -/
theorem klein_qz_independent {A B : Matrix Rw (W ⊕ Y) ℂ} {P : Matrix (W ⊕ Y) Rw ℂ}
    {V : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 T11 : Matrix W W ℂ} {S12 T12 : Matrix W Y ℂ}
    {S22 T22 : Matrix Y Y ℂ} (hS : P * B * V = fromBlocks S11 S12 0 S22)
    (hT : P * A * V = fromBlocks T11 T12 0 T22) (hV : IsUnit V.det)
    (hS22 : S22.IsUpperTriangular) (hT22 : T22.IsUpperTriangular)
    (hdiag : ∀ i, ‖S22 i i‖ < ‖T22 i i‖) (hS11 : IsUnit S11.det) {h h' : Matrix W W ℂ}
    {hy hy' : Matrix Y W ℂ}
    (hsol : B * fromRows (1 : Matrix W W ℂ) hy * h = A * fromRows (1 : Matrix W W ℂ) hy)
    (hstab : IsStableMat h)
    (hsol' : B * fromRows (1 : Matrix W W ℂ) hy' * h' = A * fromRows (1 : Matrix W W ℂ) hy')
    (hstab' : IsStableMat h') : h = h' ∧ hy = hy' := by
  obtain ⟨-, e1, e2⟩ := klein_unique hS hT hV hS22 hT22 hdiag hsol hstab
  obtain ⟨-, f1, f2⟩ := klein_unique hS hT hV hS22 hT22 hdiag hsol' hstab'
  exact ⟨(e2 hS11).trans (f2 hS11).symm, e1.trans f1.symm⟩

omit [LinearOrder W] [LinearOrder Y] in
/-- **HM, (3.10)–(3.13)**, pp. 124–125 (Schur factorisation): if `TᴴWT = [[S_ww, S_wv], [0, S_vv]]`
with `T` unitary and `T_ww` invertible, then `h^w_w = T_wwS_wwT_ww⁻¹` and `h^v_w = T_vwT_ww⁻¹`
solve `E_t[w̄_{t+1}; v̄_{t+1}] = W[w̄_t; v̄_t]`, i.e. `[I; h^v_w]h^w_w = W[I; h^v_w]`. -/
theorem eq_3_13 {Wm T : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 : Matrix W W ℂ} {S12 : Matrix W Y ℂ}
    {S22 : Matrix Y Y ℂ} (hT : Tᴴ * T = 1) (hS : Tᴴ * Wm * T = fromBlocks S11 S12 0 S22)
    (hT11 : IsUnit T.toBlocks₁₁.det) :
    fromRows (1 : Matrix W W ℂ) (T.toBlocks₂₁ * T.toBlocks₁₁⁻¹) *
        (T.toBlocks₁₁ * S11 * T.toBlocks₁₁⁻¹) =
      Wm * fromRows (1 : Matrix W W ℂ) (T.toBlocks₂₁ * T.toBlocks₁₁⁻¹) := by
  have hB : Tᴴ * (1 : Matrix (W ⊕ Y) (W ⊕ Y) ℂ) * T = fromBlocks 1 0 0 1 := by
    rw [Matrix.mul_one, hT, fromBlocks_one]
  have h := eq_3_6 (Pl := T) (mul_eq_one_comm.1 hT) hB hS hT11
    (by rw [det_one]; exact isUnit_one)
  rw [inv_one, Matrix.mul_one, Matrix.one_mul] at h
  exact h

end HM.PerturbationSolutions
