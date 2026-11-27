/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSLinearQuadraticDP.Regulator
import LSDynamicStackelberg.Forward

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
