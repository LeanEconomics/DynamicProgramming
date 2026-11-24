/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationSolutions.SigmaOrder

/-!
# Third order: the linear systems and the role of the third moments

HM, §3.4, (3.54)–(3.61), pp. 139–143, and Appendix A.6, pp. 152–154.

* (3.58)–(3.59): the system (3.55a) for `h^y_www`, `h^x_www` has the structure of (3.42); its vec
  form and its generalised Sylvester form are those of (3.43) and (3.45) with `n(w)²` in place of
  `n(w)` (`eq_3_58`, `eq_3_59`); the sizes `m₁`, `m₂` of (3.59b) (`eq_3_59_sizes`).
* (A.6.2): `E[(ηᵀ ⊗ ηᵀ)Mη] = tr(MS)` with `S = E[η(ηᵀ ⊗ ηᵀ)]` (2.21e) (`thirdMoment`,
  `eq_A_6_2_expect`); the book applies it to `M = (Nᵀ ⊗ Nᵀ)gⁱ_sssN` after (12.19c)
  (`HM.LinearAlgebra.eq_12_19c`).
* (A.6.6): `E[u_σᵀh^{yᵢ}_uuu_σσ] = 0` because `E η = 0` and `h^y_σx = 0` (`eq_A_6_6_zero`).
* (3.61): every term of `A` is linear in `S`; if `S = 0` the system is homogeneous and, when its
  coefficient matrix is nonsingular, `h_σσσ = 0` (`eq_3_61_S_zero`); symmetric innovations give
  `S = 0` (`HM.PerturbationTools.eq_2_22_third_moments_zero`).
-/

namespace HM.PerturbationSolutions

open Matrix HM.PerturbationTools
open scoped Kronecker

/-- **HM, (3.58)**, p. 141: the vec form of (3.55a),
`−vec(∑Pᵢ) = [I ⊗ Q₃ + R₂ᵀ ⊗ Q₂R₁, I ⊗ (Q₁ + Q₂R₃)][vec h^y_www; vec h^x_www]`
(with `R₁, R₂, R₃` the `S₁, S₂, S₃` of (3.55e)–(3.55g)). -/
theorem eq_3_58 {P Q Qx Wd : Type*} [Fintype Q] [Fintype Qx] [Fintype Wd] [DecidableEq Wd]
    (Q3 Q2R1 : Matrix P Q ℝ) (Q1Q2R3 : Matrix P Qx ℝ) (Psum : Matrix P Wd ℝ)
    (Hy : Matrix Q Wd ℝ) (Hx : Matrix Qx Wd ℝ) (R2 : Matrix Wd Wd ℝ)
    (h : -Psum = Q3 * Hy + Q2R1 * Hy * R2 + Q1Q2R3 * Hx) :
    -vec Psum = fromCols ((1 : Matrix Wd Wd ℝ) ⊗ₖ Q3 + R2ᵀ ⊗ₖ Q2R1)
      ((1 : Matrix Wd Wd ℝ) ⊗ₖ Q1Q2R3) *ᵥ Sum.elim (vec Hy) (vec Hx) := by
  rw [← eq_3_43, ← h]
  rfl

/-- **HM, (3.59)**, pp. 141–142: (3.55a) is the generalised Sylvester equation `AR − LB = C`,
`DR − LE = F` with `A = [Q₃, Q₁ + Q₂R₃]`, `R = [h^y_www; h^x_www]`, `B = −R₂`, `C = −∑Pᵢ`,
`D = [Q₂R₁, 0]`, `E = I`, `F = 0`. -/
theorem eq_3_59 {P Q Qx Wd : Type*} [Fintype Q] [Fintype Qx] [Fintype Wd] [DecidableEq Wd]
    (Q3 Q2R1 : Matrix P Q ℝ) (Q1Q2R3 : Matrix P Qx ℝ) (Psum : Matrix P Wd ℝ)
    (Hy : Matrix Q Wd ℝ) (Hx : Matrix Qx Wd ℝ) (R2 : Matrix Wd Wd ℝ) :
    -Psum = Q3 * Hy + Q2R1 * Hy * R2 + Q1Q2R3 * Hx ↔
      ∃ L : Matrix P Wd ℝ, fromCols Q3 Q1Q2R3 * fromRows Hy Hx - L * (-R2) = -Psum ∧
        fromCols Q2R1 (0 : Matrix P Qx ℝ) * fromRows Hy Hx - L * (1 : Matrix Wd Wd ℝ) = 0 :=
  eq_3_45 Q3 Q2R1 Q1Q2R3 Psum Hy Hx R2

/-- HM, (3.59b), p. 142: `m₁ = [n(x) + n(y)]n(w)²` rows and `m₂ = n(x)n(w)²` columns of the zero
block: the row count of `h^x_www`, `h^y_www` stacked. -/
theorem eq_3_59_sizes {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y] :
    Fintype.card ((X ⊕ Y) × (X ⊕ Z) × (X ⊕ Z)) =
        (Fintype.card X + Fintype.card Y) * (Fintype.card X + Fintype.card Z) ^ 2 ∧
      Fintype.card (X × (X ⊕ Z) × (X ⊕ Z)) =
        Fintype.card X * (Fintype.card X + Fintype.card Z) ^ 2 := by
  constructor
  · simp only [Fintype.card_prod, Fintype.card_sum]
    ring
  · simp only [Fintype.card_prod, Fintype.card_sum]
    ring

/-- **HM, (2.21e)**, p. 94: the third-moment matrix `S = E[η(ηᵀ ⊗ ηᵀ)]` of a finitely supported
`η` (value `η k` with probability `p k`): row `c`, column `(a, b)` holds `E[η_cη_aη_b]`. -/
def thirdMoment {K : ℕ} {Z : Type*} (p : Fin K → ℝ) (η : Fin K → Z → ℝ) : Matrix Z (Z × Z) ℝ :=
  fun c ab => ∑ k, p k * (η k c * η k ab.1 * η k ab.2)

/-- **HM, (A.6.2)**, p. 152: `E[(ηᵀ ⊗ ηᵀ)Mη] = tr(MS)` (the third and fourth steps of (A.6.2):
(12.17b) and the definition of `S`). -/
theorem eq_A_6_2_expect {K : ℕ} {Z : Type*} [Fintype Z] (p : Fin K → ℝ) (η : Fin K → Z → ℝ)
    (M : Matrix (Z × Z) Z ℝ) :
    ∑ k, p k * ∑ ab : Z × Z, η k ab.1 * η k ab.2 * (M *ᵥ η k) ab =
      (M * thirdMoment p η).trace := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, thirdMoment, mulVec, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring

/-- **HM, (A.6.6)**, p. 154: with `u_σ = (0, η, 1)`, `u_σσ = (h^x_σσ, 0, 0)` and `h^{yᵢ}_σx = 0`
((2.32)), `E[u_σᵀh^{yᵢ}_uuu_σσ] = 0` since `E η = 0`. -/
theorem eq_A_6_6_zero {K : ℕ} {X Z : Type*} [Fintype X] [Fintype Z] (p : Fin K → ℝ)
    (η : Fin K → Z → ℝ) (hmean : ∑ k, p k • η k = 0) (H : Matrix (X ⊕ Z ⊕ Unit) (X ⊕ Z ⊕ Unit) ℝ)
    (hσx : ∀ i, H (Sum.inr (Sum.inr ())) (Sum.inl i) = 0) (hxss : X → ℝ) :
    ∑ k, p k * (Sum.elim 0 (Sum.elim (η k) (fun _ => 1)) ⬝ᵥ (H *ᵥ Sum.elim hxss 0)) = 0 := by
  set c : Z → ℝ := fun z => ∑ x, H (Sum.inr (Sum.inl z)) (Sum.inl x) * hxss x with hc
  have hval : ∀ k, Sum.elim 0 (Sum.elim (η k) (fun _ => 1)) ⬝ᵥ (H *ᵥ Sum.elim hxss 0) =
      ∑ z, η k z * c z := fun k => by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, mul_zero, add_zero, hσx, hc]
  have h1 : ∀ z, ∑ k, p k * η k z = 0 := fun z => by
    have := congrFun hmean z
    simpa [Finset.sum_apply] using this
  simp_rw [hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [show ∑ k, p k * (η k z * c z) = (∑ k, p k * η k z) * c z by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring, h1 z, zero_mul]

/-- **HM, (3.61)**, p. 143: the right-hand side `A` of (3.61) is a sum of terms linear in the
third-moment matrix `S`. If `S = 0` (e.g. symmetric independent innovations, (2.22)), the system
`−A = Ch_σσσ` is homogeneous, and if `C = [g_y + g_y', g_x' + g_y'h^y_x]` is nonsingular its
solution is `h_σσσ = 0`. -/
theorem eq_3_61_S_zero {E Y Z V : Type*} [Fintype Y] [Fintype Z] [DecidableEq Y] [Fintype V]
    {M1 M2 : Matrix (E × (Z × Z)) Z ℝ} {gy' : Matrix E Y ℝ}
    {hzzz : Matrix (Y × (Z × Z)) Z ℝ} {C : Matrix E V ℝ} {S : Matrix Z (Z × Z) ℝ}
    {v : V → ℝ}
    (hsys : -(trm (M1 * S) + (3 : ℝ) • trm (M2 * S) +
      gy' *ᵥ trm (((1 : Matrix Y Y ℝ) ⊗ₖ S) * hzzz)) = C *ᵥ v)
    (hS : S = 0) (hC : Function.Injective C.mulVec) : v = 0 := by
  subst hS
  refine hC ?_
  rw [← hsys, mulVec_zero]
  have hE : trm (0 : Matrix (E × (Z × Z)) (Z × Z) ℝ) = 0 := funext fun i => by simp [trm]
  have hY : trm (0 : Matrix (Y × Z) Z ℝ) = 0 := funext fun i => by simp [trm]
  simp [Matrix.mul_zero, hE, hY]

end HM.PerturbationSolutions
