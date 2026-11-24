/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationSolutions.SecondOrder

/-!
# Third order: state-dependent uncertainty

HM, §3.4.3, (3.60), pp. 142–143, and Appendix A.5, (A.5.1)–(A.5.16), pp. 146–151. Vectors with
entries indexed by `(variable, w-coordinate)` pairs are functions on `· × W`; `I_{n(w)}`-Kronecker
products act on them by `mulVec`.

* `soPlace a b c`: the vector `f_σσw = (h^x_σσw, 0, H, 0, 0, h^y_σσw)` of (A.5.9).
* The last display of A.5: `(g_s ⊗ I)f_σσw = (g_x' ⊗ I)h^x_σσw + (g_y' ⊗ I)H + (g_y ⊗ I)h^y_σσw`
  (`eq_A_5_split`).
* (A.5.12): `H₁ = (h^y_u ⊗ I)u_σσw = (h^y_x ⊗ I)h^x_σσw`, since only the `x`-rows of `u_σσw` are
  nonzero (`eq_A_5_12`).
* (3.60a): substituting (A.5.16), `E H = (h^y_x ⊗ I)h^x_σσw + V₁ + Uh^y_σσw + V₂`, into (A.5.1)
  and collecting terms gives `−A = B₁h^y_σσw + B₂h^x_σσw` (`eq_3_60`).

The expectations (A.5.7), (A.5.8) and `E(H₄)` are block-trace identities `E[(I ⊗ ηᵀ)Xη] =
trm(XΩΩᵀ)`, `trm_expect` in `SigmaOrder.lean`.
-/

namespace HM.PerturbationSolutions

open Matrix
open scoped Kronecker

variable {X Z Y E W : Type*} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] [DecidableEq W]

/-- **HM, (A.5.9)**, p. 148: the vector `f_σσw = (h^x_σσw, 0, H, 0, 0, h^y_σσw)`, entries indexed
by `(s, w)` pairs. -/
def soPlace (a : X × W → ℝ) (b c : Y × W → ℝ) : soState X Z Y × W → ℝ :=
  fun p => Sum.elim (Sum.elim (fun x => a (x, p.2)) (Sum.elim 0 fun y => b (y, p.2)))
    (Sum.elim 0 (Sum.elim 0 fun y => c (y, p.2))) p.1

/-- **HM, p. 150** (the last display of A.5): `(g_s ⊗ I)f_σσw = (g_x' ⊗ I)h^x_σσw + (g_y' ⊗ I)H +
(g_y ⊗ I)h^y_σσw`. -/
theorem eq_A_5_split (gs : Matrix E (soState X Z Y) ℝ) (a : X × W → ℝ) (b c : Y × W → ℝ) :
    (gs ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ soPlace a b c =
      (gs.submatrix id (fun i => Sum.inl (Sum.inl i)) ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ a +
        (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ b +
        (gs.submatrix id (fun i => Sum.inr (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ c := by
  funext ⟨e, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, kronecker_apply,
    one_apply, soPlace, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.add_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
    zero_add, submatrix_apply, id, ite_mul, zero_mul]

omit [Fintype Y] in
/-- **HM, (A.5.12)**, p. 149: `H₁ = (h^y_u ⊗ I)u_σσw = (h^y_x ⊗ I)h^x_σσw`, because
`u_σσw = (h^x_σσw, 0, 0)`. -/
theorem eq_A_5_12 (hyu : Matrix Y (X ⊕ (Z ⊕ Unit)) ℝ) (a : X × W → ℝ) :
    (hyu ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ (fun p => Sum.elim (fun x => a (x, p.2)) 0 p.1) =
      (hyu.submatrix id Sum.inl ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ a := by
  funext ⟨y, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, kronecker_apply,
    one_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, submatrix_apply, id]

/-- **HM, (3.60a)**, p. 142, from (A.5.1) and (A.5.16): if
`0 = (g_s ⊗ I)E f_σσw + A₁ + A₂ + A₃` with `E f_σσw = (h^x_σσw, 0, E H, 0, 0, h^y_σσw)` and
`E H = (h^y_x ⊗ I)h^x_σσw + V₁ + Uh^y_σσw + V₂` (`V₁ = (I ⊗ u_wᵀ)h^y_wxh^x_σσ`,
`U = I ⊗ u_wᵀ`, `V₂` the `trm` term), then `−A = B₁h^y_σσw + B₂h^x_σσw` with
`A = A₁ + A₂ + A₃ + (g_y' ⊗ I)V₁ + (g_y' ⊗ I)V₂`, `B₁ = g_y ⊗ I + (g_y' ⊗ I)U`,
`B₂ = g_x' ⊗ I + (g_y' ⊗ I)(h^y_x ⊗ I)`. -/
theorem eq_3_60 (gs : Matrix E (soState X Z Y) ℝ) (hyx : Matrix Y X ℝ)
    (U : Matrix (Y × W) (Y × W) ℝ) (hxw : X × W → ℝ) (hyw EH V1 V2 : Y × W → ℝ)
    (A123 : E × W → ℝ)
    (hA51 : (gs ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ soPlace hxw EH hyw + A123 = 0)
    (hH : EH = (hyx ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ hxw + V1 + U *ᵥ hyw + V2) :
    -(A123 + (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ
          (1 : Matrix W W ℝ)) *ᵥ V1 +
        (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ
          (1 : Matrix W W ℝ)) *ᵥ V2) =
      ((gs.submatrix id (fun i => Sum.inr (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) +
          (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) *
            U) *ᵥ hyw +
        ((gs.submatrix id (fun i => Sum.inl (Sum.inl i)) ⊗ₖ (1 : Matrix W W ℝ)) +
          (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) *
            (hyx ⊗ₖ (1 : Matrix W W ℝ))) *ᵥ hxw := by
  rw [eq_A_5_split, hH] at hA51
  simp only [add_mulVec, mulVec_add, ← mulVec_mulVec] at hA51 ⊢
  funext p
  have h := congrFun hA51 p
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h ⊢
  linarith

end HM.PerturbationSolutions
