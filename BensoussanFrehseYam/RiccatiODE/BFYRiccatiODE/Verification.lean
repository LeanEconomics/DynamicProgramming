/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import BFYRiccatiODE.Basic

/-!
# The linear–quadratic verification theorem (completion of squares)

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013). In the LQ chapters (Ch. 6, (6.6)–(6.14), pp. 46–47; Ch. 8,
(8.70)–(8.73), pp. 83–84) the value function is the quadratic `½ xᵀP(t)x + xᵀr(t) + s(t)` with
`P` the Riccati solution and `r`, `s` solutions of linear companion equations. This module
proves the deterministic form of that statement by completing the square.

For the dynamics `ẏ = A y + B v + c(t)` and the cost
`∫ₜ₀ᵀ (½ yᵀQy + ½ vᵀRv + q(t)ᵀy + k(t)) dt + ½ y(T)ᵀQ_T y(T) + q_Tᵀ y(T) + k_T`
(`ric_cost`), if `P` solves `dP/dt + PA + AᵀP - P N P + Q = 0` with `N = B R⁻¹ Bᵀ`,
`P(T) = Q_T`, and `-dr/dt = (A - N P)ᵀ r + P c + q`, `r(T) = q_T`,
`-ds/dt = rᵀc - ½ rᵀN r + k`, `s(T) = k_T`, then (`ric_verification`)

`cost(v) = ½ y(t₀)ᵀP(t₀)y(t₀) + y(t₀)ᵀr(t₀) + s(t₀) + ∫ ½ wᵀR w`,
`w = v + R⁻¹Bᵀ(P y + r)`.

Consequences: for `R ≻ 0` every control costs at least the quadratic value
(`ric_value_le_cost`), the feedback `v = -R⁻¹Bᵀ(P y + r)` attains it (`ric_cost_feedback`), and
the closed loop has a solution (`ric_closedLoop_exists`), so the value is attained
(`ric_value_attained`). With `Q, Q_T ⪰ 0` the Riccati solution is positive semidefinite
(`ric_posSemidef`). The pointwise identity behind all this is `ric_square`.

Departures: the book's (6.14) and (8.73) carry the diffusion term `tr(a P)` in `ds/dt`; this
module is deterministic (`σ = 0`), and a constant term in `s` changes nothing else.
-/

namespace BFY.RiccatiODE

open Set Matrix MeasureTheory intervalIntegral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- A symmetric matrix moves across the dot product. -/
theorem ric_dot_mulVec_symm {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (a b : ι → ℝ) :
    a ⬝ᵥ (P *ᵥ b) = (P *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP]

omit [DecidableEq κ] in
/-- A rectangular matrix moves across the dot product as its transpose. -/
theorem ric_dot_mulVec_rect (B : Matrix ι κ ℝ) (a : ι → ℝ) (v : κ → ℝ) :
    a ⬝ᵥ (B *ᵥ v) = (Bᵀ *ᵥ a) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

omit [Fintype κ] [DecidableEq κ] in
/-- A transpose moves across the dot product. -/
theorem ric_dot_transpose (M : Matrix ι ι ℝ) (a b : ι → ℝ) :
    a ⬝ᵥ (Mᵀ *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- **Completing the square** (pointwise form). With `N = B R⁻¹ Bᵀ`, `P` and `R` symmetric
and `R` invertible, the running cost plus the derivative of `½ yᵀPy + yᵀr + s` along
`ẏ = A y + B v + c` (with `Ṗ`, `ṙ`, `ṡ` given by the Riccati and companion equations) is
`½ wᵀR w`, `w = v + R⁻¹Bᵀ(P y + r)`. -/
theorem ric_square (A Q P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (hP : Pᵀ = P)
    (hR : Rᵀ = R) (hRu : IsUnit R.det)
    (y c q r : ι → ℝ) (v : κ → ℝ) (k : ℝ) :
    (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) + q ⬝ᵥ y + k
      + ((1 / 2 : ℝ) * ((A *ᵥ y + B *ᵥ v + c) ⬝ᵥ (P *ᵥ y)
          + y ⬝ᵥ (ric_field A A (B * R⁻¹ * Bᵀ) Q P *ᵥ y + P *ᵥ (A *ᵥ y + B *ᵥ v + c)))
        + ((A *ᵥ y + B *ᵥ v + c) ⬝ᵥ r
          + y ⬝ᵥ (-((A - B * R⁻¹ * Bᵀ * P)ᵀ *ᵥ r + P *ᵥ c + q)))
        + -(r ⬝ᵥ c - (1 / 2 : ℝ) * (r ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r)) + k))
    = (1 / 2 : ℝ) * ((v + R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ y + r))) ⬝ᵥ
        (R *ᵥ (v + R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ y + r))))) := by
  set G := R⁻¹ with hGdef
  have hG : Gᵀ = G := by rw [hGdef, transpose_nonsing_inv, hR]
  have hRG : ∀ z, R *ᵥ (G *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, hGdef, mul_nonsing_inv _ hRu, one_mulVec]
  set a1 := Bᵀ *ᵥ (P *ᵥ y) with ha1
  set a2 := Bᵀ *ᵥ r with ha2
  have hN : ∀ z, (B * G * Bᵀ) *ᵥ z = B *ᵥ (G *ᵥ (Bᵀ *ᵥ z)) := fun z => by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hRHS : (1 / 2 : ℝ) * ((v + G *ᵥ (Bᵀ *ᵥ (P *ᵥ y + r))) ⬝ᵥ
        (R *ᵥ (v + G *ᵥ (Bᵀ *ᵥ (P *ᵥ y + r))))) = (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) + a1 ⬝ᵥ v
        + a2 ⬝ᵥ v + (1 / 2 : ℝ) * (a1 ⬝ᵥ (G *ᵥ a1)) + a1 ⬝ᵥ (G *ᵥ a2)
        + (1 / 2 : ℝ) * (a2 ⬝ᵥ (G *ᵥ a2)) := by
    rw [show Bᵀ *ᵥ (P *ᵥ y + r) = a1 + a2 from mulVec_add _ _ _]
    have u1 : ∀ a, (G *ᵥ a) ⬝ᵥ (R *ᵥ v) = a ⬝ᵥ v := fun a => by
      rw [ric_dot_mulVec_symm hR, hRG]
    have u2 : (G *ᵥ a1) ⬝ᵥ a2 = a1 ⬝ᵥ (G *ᵥ a2) := by
      rw [dotProduct_comm, ric_dot_mulVec_symm hG]
      exact dotProduct_comm _ _
    simp only [mulVec_add, hRG, dotProduct_add, add_dotProduct, u1, u2]
    rw [dotProduct_comm v a1, dotProduct_comm v a2, dotProduct_comm (G *ᵥ a1) a1,
      dotProduct_comm (G *ᵥ a2) a2, dotProduct_comm (G *ᵥ a2) a1]
    ring
  have hF : y ⬝ᵥ (ric_field A A (B * G * Bᵀ) Q P *ᵥ y) =
      -(2 * ((A *ᵥ y) ⬝ᵥ (P *ᵥ y)) - a1 ⬝ᵥ (G *ᵥ a1) + y ⬝ᵥ (Q *ᵥ y)) := by
    unfold ric_field
    simp only [neg_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, dotProduct_neg,
      dotProduct_add, dotProduct_sub, hN]
    have t1 : y ⬝ᵥ P *ᵥ (A *ᵥ y) = (A *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
      rw [ric_dot_mulVec_symm hP, dotProduct_comm]
    have t2 : y ⬝ᵥ Aᵀ *ᵥ (P *ᵥ y) = (A *ᵥ y) ⬝ᵥ (P *ᵥ y) := ric_dot_transpose _ _ _
    have t3 : y ⬝ᵥ P *ᵥ (B *ᵥ (G *ᵥ (Bᵀ *ᵥ (P *ᵥ y)))) = a1 ⬝ᵥ (G *ᵥ a1) := by
      rw [ric_dot_mulVec_symm hP, ric_dot_mulVec_rect]
    rw [t1, t2, t3]
    ring
  have hPe : ∀ z, y ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ y) := fun z => by
    rw [ric_dot_mulVec_symm hP, dotProduct_comm]
  have hBv : ∀ z, (B *ᵥ v) ⬝ᵥ z = (Bᵀ *ᵥ z) ⬝ᵥ v := fun z => by
    rw [dotProduct_comm, ric_dot_mulVec_rect]
  have hT : y ⬝ᵥ ((A - B * G * Bᵀ * P)ᵀ *ᵥ r) = (A *ᵥ y) ⬝ᵥ r - a1 ⬝ᵥ (G *ᵥ a2) := by
    rw [ric_dot_transpose, sub_mulVec, sub_dotProduct, ← mulVec_mulVec, hN,
      dotProduct_comm (B *ᵥ (G *ᵥ (Bᵀ *ᵥ (P *ᵥ y)))) r, ric_dot_mulVec_rect B r, ← ha2, ← ha1,
      ric_dot_mulVec_symm hG, dotProduct_comm (G *ᵥ a2) a1]
  have hNr : r ⬝ᵥ ((B * G * Bᵀ) *ᵥ r) = a2 ⬝ᵥ (G *ᵥ a2) := by
    rw [hN, ric_dot_mulVec_rect]
  rw [hRHS, dotProduct_add y, hF, hPe, dotProduct_neg, dotProduct_add, dotProduct_add, hT, hNr,
    hPe c, add_dotProduct, add_dotProduct, add_dotProduct, add_dotProduct, hBv, hBv, ← ha1,
    ← ha2, dotProduct_comm y q, dotProduct_comm r c]
  ring
/-- Continuity of `τ ↦ M y(τ)` for a constant (possibly rectangular) matrix `M`. -/
theorem ric_continuousOn_const_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {y : ℝ → n → ℝ} {S : Set ℝ} (hy : ContinuousOn y S) : ContinuousOn (fun τ => M *ᵥ y τ) S := by
  refine continuousOn_pi.2 fun i => ?_
  simp only [mulVec, dotProduct]
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_pi.1 hy j)

omit [Fintype κ] [DecidableEq κ] in
/-- Continuity of `τ ↦ M P(τ)` (entrywise) for a constant matrix `M`. -/
theorem ric_continuousOn_const_mul (M : Matrix ι ι ℝ) {P : ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hP : ContinuousOn (fun τ => ric_vec (P τ)) S) :
    ContinuousOn (fun τ => ric_vec (M * P τ)) S := by
  refine continuousOn_pi.2 fun p => ?_
  simp only [ric_vec, Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_pi.1 hP (j, p.2))

omit [DecidableEq κ] in
/-- The LQ cost of the pair `(y, v)` on `[t₀, T]`: running cost
`½ yᵀQy + ½ vᵀRv + qᵀy + k` and terminal cost `½ yᵀQ_T y + q_Tᵀy + k_T`. -/
noncomputable def ric_cost (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (QT : Matrix ι ι ℝ)
    (q : ℝ → ι → ℝ) (k : ℝ → ℝ) (qT : ι → ℝ) (kT t₀ T : ℝ) (y : ℝ → ι → ℝ)
    (v : ℝ → κ → ℝ) : ℝ :=
  (∫ τ in t₀..T, ((1 / 2 : ℝ) * (y τ ⬝ᵥ (Q *ᵥ y τ)) + (1 / 2 : ℝ) * (v τ ⬝ᵥ (R *ᵥ v τ))
      + q τ ⬝ᵥ y τ + k τ))
    + ((1 / 2 : ℝ) * (y T ⬝ᵥ (QT *ᵥ y T)) + qT ⬝ᵥ y T + kT)

omit [Fintype ι] in
/-- `N = B R⁻¹ Bᵀ` is symmetric when `R` is. -/
theorem ric_N_symm {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ} (hR : Rᵀ = R) :
    (B * R⁻¹ * Bᵀ)ᵀ = B * R⁻¹ * Bᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hR,
    Matrix.mul_assoc]

/-- BFY, (6.6)–(6.14), pp. 46–47, and (8.70)–(8.73), pp. 83–84, deterministic form [level (a)]: **LQ
verification theorem** (completion of squares). If `P` solves the Riccati equation with `P(T) =
Q_T`, and `r`, `s` solve the companion equations, then along any trajectory of `ẏ = A y + B v + c`
the cost equals the quadratic value at `(t₀, y(t₀))` plus `∫ ½ wᵀR w`, `w = v + R⁻¹Bᵀ(P y + r)`. -/
theorem ric_verification {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hQT : QTᵀ = QT) (hR : Rᵀ = R) (hRu : IsUnit R.det)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} {qT : ι → ℝ} {kT t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT)
    {r : ℝ → ι → ℝ} (hr : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc t₀ T) τ) (hrT : r T = qT)
    {s : ℝ → ℝ} (hs : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt s
      (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc t₀ T) τ)
    (hsT : s T = kT) {y : ℝ → ι → ℝ} {v : ℝ → κ → ℝ}
    (hy : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (A *ᵥ y τ + B *ᵥ v τ + c τ) (Icc t₀ T) τ)
    (hv : ContinuousOn v (Icc t₀ T)) (hq : ContinuousOn q (Icc t₀ T))
    (hk : ContinuousOn k (Icc t₀ T)) :
    ric_cost Q R QT q k qT kT t₀ T y v =
      (1 / 2 : ℝ) * (y t₀ ⬝ᵥ (P t₀ *ᵥ y t₀)) + y t₀ ⬝ᵥ r t₀ + s t₀ +
        ∫ τ in t₀..T, (1 / 2 : ℝ) * ((v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) ⬝ᵥ
          (R *ᵥ (v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))))) := by
  have hPsym : ∀ τ ∈ Icc t₀ T, (P τ)ᵀ = P τ := ric_symm (ric_N_symm hR) hQ hQT hP hPT
  set L : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * (y τ ⬝ᵥ (Q *ᵥ y τ)) + (1 / 2 : ℝ) * (v τ ⬝ᵥ (R *ᵥ v τ))
      + q τ ⬝ᵥ y τ + k τ with hL
  set sq : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * ((v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) ⬝ᵥ
      (R *ᵥ (v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))))) with hsq
  set φ : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * (y τ ⬝ᵥ (P τ *ᵥ y τ)) + y τ ⬝ᵥ r τ + s τ with hφdef
  have hyc : ContinuousOn y (Icc t₀ T) := fun τ hτ => (hy τ hτ).continuousWithinAt
  have hrc : ContinuousOn r (Icc t₀ T) := fun τ hτ => (hr τ hτ).continuousWithinAt
  have hLc : ContinuousOn L (Icc t₀ T) :=
    (((continuousOn_const.mul (ric_continuousOn_dot hyc (ric_continuousOn_const_mulVec Q hyc))).add
      (continuousOn_const.mul (ric_continuousOn_dot hv (ric_continuousOn_const_mulVec R hv)))).add
      (ric_continuousOn_dot hq hyc)).add hk
  have hw : ContinuousOn (fun τ => v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) (Icc t₀ T) :=
    hv.add (ric_continuousOn_const_mulVec _ (ric_continuousOn_const_mulVec _
      ((ric_continuousOn_mulVec hP.continuousOn hyc).add hrc)))
  have hsqc : ContinuousOn sq (Icc t₀ T) :=
    continuousOn_const.mul (ric_continuousOn_dot hw (ric_continuousOn_const_mulVec R hw))
  have hφ : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt φ (sq τ - L τ) (Icc t₀ T) τ := fun τ hτ => by
    have h1 := ric_hasDerivWithinAt_dot (hy τ hτ) (ric_hasDerivWithinAt_mulVec (hP τ hτ) (hy τ hτ))
    have h2 := ric_hasDerivWithinAt_dot (hy τ hτ) (hr τ hτ)
    have h := ((h1.const_mul (1 / 2 : ℝ)).add h2).add (hs τ hτ)
    refine h.congr_deriv ?_
    have := ric_square A Q (P τ) B R (hPsym τ hτ) hR hRu (y τ) (c τ) (q τ) (r τ) (v τ) (k τ)
    rw [hsq, hL]
    linarith
  have hφc : ContinuousOn φ (Icc t₀ T) := fun τ hτ => (hφ τ hτ).continuousWithinAt
  have hint := integral_eq_sub_of_hasDeriv_right_of_le ht₀ hφc
    (fun τ hτ => ((hφ τ (Ioo_subset_Icc_self hτ)).hasDerivAt
      (Icc_mem_nhds hτ.1 hτ.2)).hasDerivWithinAt)
    ((hsqc.sub hLc).intervalIntegrable_of_Icc ht₀)
  rw [integral_sub (hsqc.intervalIntegrable_of_Icc ht₀) (hLc.intervalIntegrable_of_Icc ht₀)]
    at hint
  simp only [hφdef, hPT, hrT, hsT] at hint
  unfold ric_cost
  rw [dotProduct_comm qT (y T)]
  linarith

omit [Fintype ι] in
/-- A real Hermitian matrix is symmetric. -/
theorem ric_transpose_of_isHermitian {M : Matrix ι ι ℝ} (h : M.IsHermitian) : Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.eq

/-- A positive definite matrix has a unit determinant. -/
theorem ric_isUnit_det {R : Matrix κ κ ℝ} (hR : R.PosDef) : IsUnit R.det :=
  (isUnit_iff_isUnit_det R).1 hR.isUnit

/-- **Every control costs at least the quadratic value** (`R ≻ 0`). Under the hypotheses of
`ric_verification`, `cost(v) ≥ ½ y(t₀)ᵀP(t₀)y(t₀) + y(t₀)ᵀr(t₀) + s(t₀)`. -/
theorem ric_value_le_cost {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hQT : QTᵀ = QT) (hR : R.PosDef)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} {qT : ι → ℝ} {kT t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT)
    {r : ℝ → ι → ℝ} (hr : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc t₀ T) τ) (hrT : r T = qT)
    {s : ℝ → ℝ} (hs : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt s
      (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc t₀ T) τ)
    (hsT : s T = kT) {y : ℝ → ι → ℝ} {v : ℝ → κ → ℝ}
    (hy : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (A *ᵥ y τ + B *ᵥ v τ + c τ) (Icc t₀ T) τ)
    (hv : ContinuousOn v (Icc t₀ T)) (hq : ContinuousOn q (Icc t₀ T))
    (hk : ContinuousOn k (Icc t₀ T)) :
    (1 / 2 : ℝ) * (y t₀ ⬝ᵥ (P t₀ *ᵥ y t₀)) + y t₀ ⬝ᵥ r t₀ + s t₀ ≤
      ric_cost Q R QT q k qT kT t₀ T y v := by
  rw [ric_verification hQ hQT (ric_transpose_of_isHermitian hR.isHermitian) (ric_isUnit_det hR)
    ht₀ hP hPT hr hrT hs hsT hy hv hq hk]
  refine le_add_of_nonneg_right (integral_nonneg ht₀ fun τ _ => ?_)
  have := hR.posSemidef.dotProduct_mulVec_nonneg
    (v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ)))
  rw [star_trivial] at this
  positivity

/-- **The feedback attains the value.** Along a trajectory driven by the feedback
`v = -R⁻¹Bᵀ(P y + r)` the cost equals `½ y(t₀)ᵀP(t₀)y(t₀) + y(t₀)ᵀr(t₀) + s(t₀)`. -/
theorem ric_cost_feedback {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hQT : QTᵀ = QT) (hR : Rᵀ = R) (hRu : IsUnit R.det)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} {qT : ι → ℝ} {kT t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT)
    {r : ℝ → ι → ℝ} (hr : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc t₀ T) τ) (hrT : r T = qT)
    {s : ℝ → ℝ} (hs : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt s
      (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc t₀ T) τ)
    (hsT : s T = kT) {y : ℝ → ι → ℝ} {v : ℝ → κ → ℝ}
    (hy : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (A *ᵥ y τ + B *ᵥ v τ + c τ) (Icc t₀ T) τ)
    (hv : ContinuousOn v (Icc t₀ T)) (hq : ContinuousOn q (Icc t₀ T))
    (hk : ContinuousOn k (Icc t₀ T))
    (hfb : ∀ τ ∈ Icc t₀ T, v τ = -(R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ)))) :
    ric_cost Q R QT q k qT kT t₀ T y v =
      (1 / 2 : ℝ) * (y t₀ ⬝ᵥ (P t₀ *ᵥ y t₀)) + y t₀ ⬝ᵥ r t₀ + s t₀ := by
  rw [ric_verification hQ hQT hR hRu ht₀ hP hPT hr hrT hs hsT hy hv hq hk]
  have h0 : ∫ τ in t₀..T, (1 / 2 : ℝ) * ((v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) ⬝ᵥ
      (R *ᵥ (v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))))) = ∫ _τ in t₀..T, (0 : ℝ) := by
    refine integral_congr fun τ hτ => ?_
    rw [uIcc_of_le ht₀] at hτ
    simp only [hfb τ hτ, neg_add_cancel, zero_dotProduct, mul_zero]
  rw [h0, intervalIntegral.integral_zero, add_zero]

/-- **The closed loop exists.** If `P` solves the Riccati equation and `r`, `c` are continuous
on `[t₀, T]`, the closed-loop equation `ẏ = A y + B v + c` with `v = -R⁻¹Bᵀ(P y + r)` has a
solution from any `y(t₀) = x`. -/
theorem ric_closedLoop_exists {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {t₀ T : ℝ} (ht₀ : t₀ ≤ T) {P : ℝ → Matrix ι ι ℝ}
    (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) {r c : ℝ → ι → ℝ}
    (hr : ContinuousOn r (Icc t₀ T)) (hc : ContinuousOn c (Icc t₀ T)) (x : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, y t₀ = x ∧ ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y
      (A *ᵥ y τ + B *ᵥ (-(R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ)))) + c τ) (Icc t₀ T) τ := by
  have hM : ContinuousOn (fun τ => ric_vec (A - B * R⁻¹ * Bᵀ * P τ)) (Icc t₀ T) := by
    simp only [ric_vec_sub]
    exact continuousOn_const.sub (ric_continuousOn_const_mul _ hP.continuousOn)
  have hf : ContinuousOn (fun τ => c τ - (B * R⁻¹ * Bᵀ) *ᵥ r τ) (Icc t₀ T) :=
    hc.sub (ric_continuousOn_const_mulVec _ hr)
  obtain ⟨y, hy0, hy⟩ := ric_linear_exists ht₀ hM hf x
  refine ⟨y, hy0, fun τ hτ => (hy τ hτ).congr_deriv ?_⟩
  simp only [sub_mulVec, mulVec_neg, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc]
  abel

/-- **The value is attained**: from any `(t₀, x)` the feedback `v = -R⁻¹Bᵀ(P y + r)` gives an
admissible (continuous) control whose cost is `½ xᵀP(t₀)x + xᵀr(t₀) + s(t₀)`. -/
theorem ric_value_attained {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hQT : QTᵀ = QT) (hR : Rᵀ = R) (hRu : IsUnit R.det)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} {qT : ι → ℝ} {kT t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT)
    {r : ℝ → ι → ℝ} (hr : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc t₀ T) τ) (hrT : r T = qT)
    {s : ℝ → ℝ} (hs : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt s
      (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc t₀ T) τ)
    (hsT : s T = kT) (hc : ContinuousOn c (Icc t₀ T)) (hq : ContinuousOn q (Icc t₀ T))
    (hk : ContinuousOn k (Icc t₀ T)) (x : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, ∃ v : ℝ → κ → ℝ, y t₀ = x ∧
      (∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (A *ᵥ y τ + B *ᵥ v τ + c τ) (Icc t₀ T) τ) ∧
      ContinuousOn v (Icc t₀ T) ∧
      ric_cost Q R QT q k qT kT t₀ T y v = (1 / 2 : ℝ) * (x ⬝ᵥ (P t₀ *ᵥ x)) + x ⬝ᵥ r t₀ + s t₀ := by
  have hrc : ContinuousOn r (Icc t₀ T) := fun τ hτ => (hr τ hτ).continuousWithinAt
  obtain ⟨y, hy0, hy⟩ := ric_closedLoop_exists ht₀ hP hrc hc x
  set v : ℝ → κ → ℝ := fun τ => -(R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) with hvdef
  have hyc : ContinuousOn y (Icc t₀ T) := fun τ hτ => (hy τ hτ).continuousWithinAt
  have hv : ContinuousOn v (Icc t₀ T) :=
    (ric_continuousOn_const_mulVec _ (ric_continuousOn_const_mulVec _
      ((ric_continuousOn_mulVec hP.continuousOn hyc).add hrc))).neg
  refine ⟨y, v, hy0, hy, hv, ?_⟩
  rw [← hy0]
  exact ric_cost_feedback hQ hQT hR hRu ht₀ hP hPT hr hrT hs hsT hy hv hq hk fun _ _ => rfl

/-- The homogeneous companion solutions: `r = 0`, `s = 0` when `c = q = 0`, `k = 0`. -/
theorem ric_companion_zero {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} {t₀ T : ℝ} :
    (∀ τ ∈ Icc t₀ T, HasDerivWithinAt (fun _ => (0 : ι → ℝ))
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ (fun _ => (0 : ι → ℝ)) τ
        + P τ *ᵥ (fun _ => (0 : ι → ℝ)) τ + (fun _ => (0 : ι → ℝ)) τ)) (Icc t₀ T) τ) ∧
    (∀ τ ∈ Icc t₀ T, HasDerivWithinAt (fun _ => (0 : ℝ))
      (-((fun _ => (0 : ι → ℝ)) τ ⬝ᵥ (fun _ => (0 : ι → ℝ)) τ - (1 / 2 : ℝ) *
        ((fun _ => (0 : ι → ℝ)) τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ (fun _ => (0 : ι → ℝ)) τ))
          + (fun _ => (0 : ℝ)) τ)) (Icc t₀ T) τ) := by
  refine ⟨fun τ _ => ?_, fun τ _ => ?_⟩
  · simpa only [mulVec_zero, add_zero, neg_zero] using hasDerivWithinAt_const τ _ (0 : ι → ℝ)
  · simpa only [zero_dotProduct, mul_zero, sub_zero, add_zero, neg_zero] using
      hasDerivWithinAt_const τ _ (0 : ℝ)

/-- **Positive semidefiniteness.** If `Q, Q_T ⪰ 0` and `R ≻ 0`, the solution of the
symmetric Riccati equation with `P(T) = Q_T` is positive semidefinite on `[t₀, T]`:
`½ xᵀP(t)x` is the cost of the optimal closed loop from `(t, x)`, which is `≥ 0`. -/
theorem ric_posSemidef {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {t₀ T : ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT) :
    ∀ t ∈ Icc t₀ T, (P t).PosSemidef := by
  intro t ht
  have hQs : Qᵀ = Q := ric_transpose_of_isHermitian hQ.isHermitian
  have hQTs : QTᵀ = QT := ric_transpose_of_isHermitian hQT.isHermitian
  have hPt := hP.mono ht.1
  have hRs : Rᵀ = R := ric_transpose_of_isHermitian hR.isHermitian
  have hsym := ric_symm (ric_N_symm hRs) hQs hQTs hP hPT t ht
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x => ?_
  rw [star_trivial]
  obtain ⟨hr, hs⟩ := ric_companion_zero (A := A) (B := B) (R := R) (P := P) (t₀ := t) (T := T)
  obtain ⟨y, v, hy0, hy, hv, hcost⟩ :=
    ric_value_attained hQs hQTs hRs (ric_isUnit_det hR) ht.2 hPt hPT hr rfl hs rfl
      continuousOn_const continuousOn_const continuousOn_const x
  simp only [dotProduct_zero, add_zero] at hcost
  have hnn : 0 ≤ ric_cost Q R QT (fun _ => 0) (fun _ => 0) 0 0 t T y v := by
    unfold ric_cost
    refine add_nonneg (integral_nonneg ht.2 fun τ _ => ?_) ?_
    · have h1 := hQ.dotProduct_mulVec_nonneg (y τ)
      have h2 := hR.posSemidef.dotProduct_mulVec_nonneg (v τ)
      rw [star_trivial] at h1 h2
      simp only [zero_dotProduct, add_zero]
      positivity
    · have h1 := hQT.dotProduct_mulVec_nonneg (y T)
      rw [star_trivial] at h1
      simp only [zero_dotProduct, add_zero]
      positivity
  linarith

end BFY.RiccatiODE
