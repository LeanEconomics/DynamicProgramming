/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LinearQuadratic.LSInfiniteLimits

/-!
# The optimal linear regulator

Ljungqvist and Sargent (LS), §5.2–§5.2.2, pp. 130–132.

The regulator maximises `−∑ βᵗ(x_t'Rx_t + u_t'Qu_t)` subject to `x_{t+1} = Ax_t + Bu_t`
(`R ⪰ 0` the state cost, `Q ≻ 0` the control cost; `β = 1` is the undiscounted problem (5.2.1)).
It is Miao's `LSProblem` with the roles of the letters `Q`, `R` exchanged and no cross term
(`lqp`), and everything is proved by importing Miao's Chapter 9 (`Miao.LinearQuadratic`).

* The Riccati operator `ric` of (5.2.6)/(5.2.9) and the gain `gainF` of (5.2.5) and p. 132 are
  Miao's `T` and `F` (`reg_T_eq`, `reg_F_eq`).
* The Bellman equation (5.2.2) with the quadratic guess: the maximum over `u` is
  `−x' ric(P) x`, attained exactly at `u = −Fx` (`eq_5_2_2`), the first-order condition
  (5.2.3)–(5.2.5) (`eq_5_2_3`), and `−x'Px` solves (5.2.2) iff `P` solves the algebraic Riccati
  equation (5.2.6) (`eq_5_2_6`).
* Value function iteration (§5.2.1): from `P₀ = 0` the iterates (5.2.7a) converge to the unique
  positive semidefinite solution, and the policies (5.2.7b) converge, under assumption A.1 and
  stabilizability (`eq_5_2_7`), under detectability (`eq_5_2_7_detectable`), and under the
  condition of footnote 2 that `A` is stable (`footnote_5_2`).
* Discounting (§5.2.2): (5.2.9) is (5.2.6) for `(√βA, √βB)` (`eq_5_2_9_scaling`,
  `reg_discount_rescale`); the discounted iteration converges (`eq_5_2_9`); `V(x₀) = −x₀'Px₀`
  and `u = −Fx` is optimal (`reg_optimal`).

**Departures.** "Under particular conditions" (p. 131) is made precise as Miao's Propositions
9.3.1–9.3.2. In footnote 2, stability of `A` is used with the discount: `√βA` stable.
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology
open Miao.LinearQuadratic

variable {X U E : Type*} [Fintype X] [Fintype U]

/-- The regulator of LS §5.2 as Miao's `LSProblem`: Miao's state cost is LS's `R`, Miao's control
cost is LS's `Q`, and there is no cross term. -/
def lqp (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (C : Matrix X E ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) : LSProblem X U E where
  A := A
  B := B
  C := C
  Q := R
  R := Q
  S := 0
  β := β

variable [DecidableEq U]

/-- LS, (5.2.9), p. 131 (and (5.2.6) for `β = 1`): the Riccati operator
`P ↦ R + βA'PA − β²A'PB(Q + βB'PB)⁻¹B'PA`. -/
noncomputable def ric (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (P : Matrix X X ℝ) : Matrix X X ℝ :=
  R + β • (Aᵀ * P * A) - β ^ 2 • (Aᵀ * P * B * (Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A)

/-- LS, (5.2.5), p. 130 and p. 132: the gain `F = β(Q + βB'PB)⁻¹B'PA`. -/
noncomputable def gainF (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ)
    (P : Matrix X X ℝ) : Matrix U X ℝ :=
  β • ((Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A)

/-- LS, (5.2.9), p. 131: the Riccati operator is Miao's `T` for `lqp`. -/
theorem reg_T_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (C : Matrix X E ℝ)
    (R : Matrix X X ℝ) (Q : Matrix U U ℝ) (P : Matrix X X ℝ) :
    (lqp β A B C R Q).T P = ric β A B R Q P := by
  simp only [LSProblem.T, LSProblem.G, LSProblem.N, lqp, ric, zero_add, transpose_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, sq]

/-- LS, (5.2.5), p. 130: the gain is Miao's `F` for `lqp`. -/
theorem reg_F_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (C : Matrix X E ℝ)
    (R : Matrix X X ℝ) (Q : Matrix U U ℝ) (P : Matrix X X ℝ) :
    (lqp β A B C R Q).F P = gainF β A B Q P := by
  simp only [LSProblem.F, LSProblem.G, LSProblem.N, lqp, gainF, zero_add, transpose_zero,
    Matrix.mul_smul, Matrix.mul_assoc]

/-- The regulator's Riccati operator as a function equals Miao's `T`. -/
theorem reg_T_fun (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (C : Matrix X E ℝ)
    (R : Matrix X X ℝ) (Q : Matrix U U ℝ) : (lqp β A B C R Q).T = ric β A B R Q :=
  funext (reg_T_eq β A B C R Q)

omit [DecidableEq U] in
/-- The regulator's loss: Miao's `loss` for `lqp` is `x'Rx + u'Qu`. -/
theorem reg_loss_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (C : Matrix X E ℝ)
    (R : Matrix X X ℝ) (Q : Matrix U U ℝ) (x : X → ℝ) (u : U → ℝ) :
    (lqp β A B C R Q).loss x u = x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) := by
  simp [LSProblem.loss, lqp]

/-- LS, (5.2.2)–(5.2.4), p. 130 (and the discounted analogue): for `Q ≻ 0`, `P ⪰ 0`, `β ≥ 0`
the right side of the Bellman equation (5.2.2),
`max_u {−x'Rx − u'Qu − β(Ax + Bu)'P(Ax + Bu)}`, equals `−x' ric(P) x` and is attained exactly at
`u = −Fx`, `F = β(Q + βB'PB)⁻¹B'PA`. -/
theorem eq_5_2_2 (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (R : Matrix X X ℝ) {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix X X ℝ}
    (hP : P.PosSemidef) (x : X → ℝ) :
    IsGreatest (Set.range fun u : U → ℝ => -(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) -
        β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))))
        (-(x ⬝ᵥ (ric β A B R Q P *ᵥ x))) ∧
      ∀ u : U → ℝ, -(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) -
          β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) =
          -(x ⬝ᵥ (ric β A B R Q P *ᵥ x)) ↔ u = -(gainF β A B Q P *ᵥ x) := by
  set L := lqp β A B (0 : Matrix X Unit ℝ) R Q
  have hPs := (SS.LQProblem.posSemidef_iff_real.1 hP).1
  have hQs := (SS.LQProblem.posDef_iff_real.1 hQ).1
  have hG : (L.G P).PosDef := L.G_posDef hQ hP hβ
  have hu := (isUnit_iff_isUnit_det _).1 hG.isUnit
  have hG' := SS.LQProblem.posDef_iff_real.1 hG
  have hq : ∀ v, 0 ≤ v ⬝ᵥ (L.G P *ᵥ v) := (SS.LQProblem.posSemidef_iff_real.1 hG.posSemidef).2
  have key : ∀ u : U → ℝ, -(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) -
      β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) =
      -(x ⬝ᵥ (ric β A B R Q P *ᵥ x)) -
        (u + gainF β A B Q P *ᵥ x) ⬝ᵥ (L.G P *ᵥ (u + gainF β A B Q P *ᵥ x)) := by
    intro u
    have h := L.loss_add_cont hQs hPs hu x u
    rw [reg_loss_eq, reg_T_eq, reg_F_eq] at h
    change (x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u)) + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ
      (P *ᵥ (A *ᵥ x + B *ᵥ u))) = _ at h
    linarith
  refine ⟨⟨⟨-(gainF β A B Q P *ᵥ x), ?_⟩, ?_⟩, fun u => ?_⟩
  · simp only
    rw [key, neg_add_cancel, mulVec_zero, dotProduct_zero, sub_zero]
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [key]
    linarith [hq (u + gainF β A B Q P *ᵥ x)]
  · rw [key, sub_eq_self]
    constructor
    · intro h
      by_contra hne
      have : u + gainF β A B Q P *ᵥ x ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
      linarith [hG'.2 this]
    · rintro rfl
      rw [neg_add_cancel, mulVec_zero, dotProduct_zero]

/-- LS, (5.2.3)–(5.2.5), p. 130 (discounted: p. 134): the first-order condition
`(Q + βB'PB)u = −βB'PAx` holds iff `u = −Fx`, `F = β(Q + βB'PB)⁻¹B'PA`, whenever
`Q + βB'PB` is invertible. -/
theorem eq_5_2_3 (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ)
    {P : Matrix X X ℝ} (hu : IsUnit (Q + β • (Bᵀ * P * B)).det) (x : X → ℝ) (u : U → ℝ) :
    (Q + β • (Bᵀ * P * B)) *ᵥ u = -((β • (Bᵀ * P * A)) *ᵥ x) ↔
      u = -(gainF β A B Q P *ᵥ x) := by
  have h := (lqp β A B (0 : Matrix X Unit ℝ) 0 Q).ls_foc hu x u
  rw [reg_F_eq] at h
  simpa [LSProblem.G, LSProblem.N, lqp] using h

omit [Fintype U] [DecidableEq U] in
/-- Symmetric matrices with equal quadratic forms are equal. -/
theorem reg_eq_of_quad {P P' : Matrix X X ℝ} (hP : Pᵀ = P) (hP' : P'ᵀ = P')
    (h : ∀ x, x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P' *ᵥ x)) : P = P' := by
  classical
  exact SS.LQProblem.eq_of_dotProduct_mulVec_eq hP hP' h

/-- The Riccati operator maps symmetric matrices to symmetric matrices. -/
theorem reg_ric_transpose (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : Rᵀ = R) {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) {P : Matrix X X ℝ} (hP : Pᵀ = P) :
    (ric β A B R Q P)ᵀ = ric β A B R Q P := by
  rw [← reg_T_eq β A B (0 : Matrix X Unit ℝ)]
  exact LSProblem.T_transpose _ hR hQ hP

/-- LS, (5.2.6), p. 130: for `Q ≻ 0`, symmetric `R`, `β ≥ 0` and `P ⪰ 0`, the quadratic guess
`V(x) = −x'Px` solves the Bellman equation (5.2.2) (discounted: (5.2.9)) at every `x` iff `P`
solves the algebraic matrix Riccati equation `P = ric(P)`. -/
theorem eq_5_2_6 (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : Rᵀ = R) {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix X X ℝ}
    (hP : P.PosSemidef) :
    (∀ x, IsGreatest (Set.range fun u : U → ℝ => -(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) -
        β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)))) (-(x ⬝ᵥ (P *ᵥ x)))) ↔
      P = ric β A B R Q P := by
  have hPs := (SS.LQProblem.posSemidef_iff_real.1 hP).1
  have hQs := (SS.LQProblem.posDef_iff_real.1 hQ).1
  constructor
  · intro h
    refine reg_eq_of_quad hPs (reg_ric_transpose β A B hR hQs hPs) fun x => ?_
    have := (h x).unique (eq_5_2_2 β hβ A B R hQ hP x).1
    linarith
  · intro h x
    have := (eq_5_2_2 β hβ A B R hQ hP x).1
    rwa [← h] at this

/-- The regulator's undiscounted Sargent–Stachurski problem `(R, Q, √βA, √βB)`. -/
theorem reg_toSS_riccati (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (C : Matrix X E ℝ) {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ}
    (hQ : Q.PosDef) (P : Matrix X X ℝ) :
    ((lqp β A B C R Q).toSS hR hQ).riccati P = ric β A B R Q P := by
  exact ((lqp β A B C R Q).toSS_riccati rfl hβ hR hQ P).trans (reg_T_eq β A B C R Q P)

/-- LS, (5.2.9), p. 131: `ric` maps positive semidefinite matrices to positive semidefinite
matrices (for `R ⪰ 0`, `Q ≻ 0`, `β ≥ 0`). -/
theorem reg_ric_posSemidef (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    {P : Matrix X X ℝ} (hP : P.PosSemidef) : (ric β A B R Q P).PosSemidef := by
  rw [← reg_toSS_riccati β hβ A B (0 : Matrix X Unit ℝ) hR hQ]
  exact SS.LQProblem.riccati_posSemidef _ hP

/-- LS, §5.2.2, p. 131, removing the discount: `ric β A B = ric 1 (√βA) (√βB)` and
`gainF β A B = gainF 1 (√βA) (√βB)`, so the discounted Riccati equation (5.2.9) is the
undiscounted equation (5.2.6) for `(√βA, √βB)`. -/
theorem eq_5_2_9_scaling (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (R : Matrix X X ℝ) (Q : Matrix U U ℝ) (P : Matrix X X ℝ) :
    ric β A B R Q P = ric 1 (Real.sqrt β • A) (Real.sqrt β • B) R Q P ∧
      gainF β A B Q P = gainF 1 (Real.sqrt β • A) (Real.sqrt β • B) Q P := by
  have hb := Real.mul_self_sqrt hβ
  refine ⟨?_, ?_⟩
  · simp only [ric, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_pow,
      Matrix.mul_assoc, hb, one_mul]
    rw [← mul_assoc (Real.sqrt β), hb, sq]
  · simp only [gainF, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc, hb, one_mul]

omit [DecidableEq U] in
/-- LS, §5.2.2, p. 131: with `x̂_t = β^{t/2}x_t` and `û_t = β^{t/2}u_t`, the transition
`x_{t+1} = Ax_t + Bu_t` becomes `x̂_{t+1} = √βAx̂_t + √βBû_t` and the discounted period loss
`βᵗ(x_t'Rx_t + u_t'Qu_t)` becomes the undiscounted loss `x̂_t'Rx̂_t + û_t'Qû_t`. -/
theorem reg_discount_rescale (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (R : Matrix X X ℝ) (Q : Matrix U U ℝ) {x : ℕ → X → ℝ} {u : ℕ → U → ℝ}
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) (t : ℕ) :
    Real.sqrt β ^ (t + 1) • x (t + 1) =
        (Real.sqrt β • A) *ᵥ (Real.sqrt β ^ t • x t) +
          (Real.sqrt β • B) *ᵥ (Real.sqrt β ^ t • u t) ∧
      β ^ t * (x t ⬝ᵥ (R *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t)) =
        (Real.sqrt β ^ t • x t) ⬝ᵥ (R *ᵥ (Real.sqrt β ^ t • x t)) +
          (Real.sqrt β ^ t • u t) ⬝ᵥ (Q *ᵥ (Real.sqrt β ^ t • u t)) := by
  have h := (lqp β A B (0 : Matrix X Unit ℝ) R Q).ls_discount_rescale hβ hx t
  rw [reg_loss_eq, reg_loss_eq] at h
  exact h

/-- LS, (5.2.9), p. 131 and Miao's Proposition 9.3.1: if `R ≻ 0` (assumption A.1), `Q ≻ 0`,
`β ≥ 0` and `(√βA, √βB)` is stabilizable, the discounted Riccati equation `P = ric(P)` has a
unique positive semidefinite solution `P`; the iterates `P_{j+1} = ric(P_j)` from `P₀ = 0`
converge to `P`, the policies `F_{j+1} = F(P_j)` converge to `F = F(P)`, and `√β(A − BF)` is
stable. -/
theorem eq_5_2_9 [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B)) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric β A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric β A B R Q P' = P' → P' = P) ∧
      Tendsto (fun j => (ric β A B R Q)^[j] 0) atTop (𝓝 P) ∧
      Tendsto (fun j => gainF β A B Q ((ric β A B R Q)^[j] 0)) atTop
        (𝓝 (gainF β A B Q P)) ∧
      ls_Stable (Real.sqrt β • (A - B * gainF β A B Q P)) := by
  set L := lqp β A B (0 : Matrix X Unit ℝ) R Q
  obtain ⟨P, hP, hfix, huniq, hconv, hst, -⟩ := L.ls_discounted_main rfl hβ hR.posSemidef hQ
    (Or.inr hstab) fun F => ls_detects_of_posDef (L.toSS hR.posSemidef hQ) hR F
  have hT := reg_T_fun β A B (0 : Matrix X Unit ℝ) R Q
  have hlim := hconv 0 PosSemidef.zero
  rw [hT] at hlim
  have hF := L.ls_F_tendsto hQ hβ hP hlim
  have hFeq : L.F = gainF β A B Q := funext (reg_F_eq β A B _ R Q)
  rw [hFeq] at hF hst
  refine ⟨P, hP, by rw [← reg_T_eq β A B (0 : Matrix X Unit ℝ)]; exact hfix,
    fun P' hP' h => huniq P' hP' (by rw [reg_T_eq]; exact h), hlim, hF, hst⟩

/-- LS, (5.2.7), p. 131 (undiscounted): under assumption A.1 (`R ≻ 0`), `Q ≻ 0` and `(A, B)`
stabilizable, the algebraic Riccati equation (5.2.6) has a unique positive semidefinite solution
`P`, approached by the iterates (5.2.7a) from `P₀ = 0`; the policies (5.2.7b) converge to the
gain (5.2.5), and `A − BF` is stable. -/
theorem eq_5_2_7 [Nonempty X] [DecidableEq X] (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ls_Stabilizable A B) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric 1 A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric 1 A B R Q P' = P' → P' = P) ∧
      Tendsto (fun j => (ric 1 A B R Q)^[j] 0) atTop (𝓝 P) ∧
      Tendsto (fun j => gainF 1 A B Q ((ric 1 A B R Q)^[j] 0)) atTop
        (𝓝 (gainF 1 A B Q P)) ∧
      ls_Stable (A - B * gainF 1 A B Q P) := by
  have h := eq_5_2_9 1 zero_le_one A B hR hQ (by simpa using hstab)
  simpa using h

/-- LS, (5.2.7), p. 131 with Miao's Proposition 9.3.2: the conclusion of `eq_5_2_9` holds with
`R ≻ 0` weakened to `R = L'L` with `(√βA, L)` detectable. -/
theorem eq_5_2_7_detectable [Nonempty X] [DecidableEq X] {Y : Type*} [Fintype Y] (β : ℝ)
    (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ) {Lm : Matrix Y X ℝ} {Q : Matrix U U ℝ}
    (hQ : Q.PosDef) (hdet : ls_Detectable (Real.sqrt β • A) Lm)
    (hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B)) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric β A B (Lmᵀ * Lm) Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric β A B (Lmᵀ * Lm) Q P' = P' → P' = P) ∧
      ∀ P₀ : Matrix X X ℝ, P₀.PosSemidef →
        Tendsto (fun j => (ric β A B (Lmᵀ * Lm) Q)^[j] P₀) atTop (𝓝 P) := by
  set L := lqp β A B (0 : Matrix X Unit ℝ) (Lmᵀ * Lm) Q
  obtain ⟨P, ⟨hP, hfix⟩, huniq, hconv⟩ := L.proposition_9_3_2 rfl (Lm := Lm) rfl (Or.inr hdet)
    hQ hβ (Or.inr hstab)
  have hT := reg_T_fun β A B (0 : Matrix X Unit ℝ) (Lmᵀ * Lm) Q
  refine ⟨P, hP, by rw [← reg_T_eq β A B (0 : Matrix X Unit ℝ)]; exact hfix,
    fun P' hP' h => huniq P' hP' (by rw [reg_T_eq]; exact h), fun P₀ hP₀ => ?_⟩
  have := hconv P₀ hP₀
  rwa [hT] at this

/-- LS, footnote 2, p. 131: if `√βA` is stable ("the eigenvalues of `A` are bounded in modulus
below unity", with the discount), then for every `R ⪰ 0` and `Q ≻ 0` the Riccati equation has a
unique positive semidefinite solution, approached from `P₀ = 0` (indeed from every `P₀ ⪰ 0`),
and `√β(A − BF)` is stable. -/
theorem footnote_5_2 [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) {A : Matrix X X ℝ}
    (hA : ls_Stable (Real.sqrt β • A)) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric β A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric β A B R Q P' = P' → P' = P) ∧
      (∀ P₀ : Matrix X X ℝ, P₀.PosSemidef →
        Tendsto (fun j => (ric β A B R Q)^[j] P₀) atTop (𝓝 P)) ∧
      ls_Stable (Real.sqrt β • (A - B * gainF β A B Q P)) := by
  set L := lqp β A B (0 : Matrix X Unit ℝ) R Q
  have hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B) :=
    ⟨0, by simpa using hA⟩
  have hD : ∀ F, ls_Detects (L.toSS hR hQ) F := by
    intro F x hx _ hF
    refine ls_tendsto_zero_of_stable_input hA (w := fun t => (Real.sqrt β • B) *ᵥ (F *ᵥ x t))
      (fun t => ?_) ?_
    · rw [hx t]
      simp only [SS.LQProblem.closedLoop, LSProblem.toSS, L, lqp, add_mulVec, mulVec_mulVec]
    · have := (ls_tendsto_mulVec_zero (Real.sqrt β • B) hF)
      exact this
  obtain ⟨P, hP, hfix, huniq, hconv, hst, -⟩ := L.ls_discounted_main rfl hβ hR hQ
    (Or.inr hstab) hD
  have hT := reg_T_fun β A B (0 : Matrix X Unit ℝ) R Q
  have hFeq : L.F = gainF β A B Q := funext (reg_F_eq β A B _ R Q)
  rw [hFeq] at hst
  refine ⟨P, hP, by rw [← reg_T_eq β A B (0 : Matrix X Unit ℝ)]; exact hfix,
    fun P' hP' h => huniq P' hP' (by rw [reg_T_eq]; exact h), fun P₀ hP₀ => ?_, hst⟩
  have := hconv P₀ hP₀
  rwa [hT] at this

/-- LS, §5.2.2, p. 131: under the hypotheses of `eq_5_2_9` and `β > 0`, the value function of
the discounted regulator is `V(x₀) = −x₀'Px₀` and `u_t = −Fx_t` is optimal: every path
`x_{t+1} = Ax_t + Bu_t` from `x₀` with summable losses has
`∑ βᵗ(x_t'Rx_t + u_t'Qu_t) ≥ x₀'Px₀`, and the rule `u_t = −Fx_t` attains `x₀'Px₀`. -/
theorem reg_optimal [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 < β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ls_Stabilizable (Real.sqrt β • A) (Real.sqrt β • B)) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric β A B R Q P = P ∧ ∀ x₀ : X → ℝ,
      (∀ (x : ℕ → X → ℝ) (u : ℕ → U → ℝ), x 0 = x₀ →
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
        Summable (fun t => β ^ t * (x t ⬝ᵥ (R *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t))) →
        x₀ ⬝ᵥ (P *ᵥ x₀) ≤ ∑' t, β ^ t * (x t ⬝ᵥ (R *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t))) ∧
      ∀ x : ℕ → X → ℝ, x 0 = x₀ → (∀ t, x (t + 1) = (A - B * gainF β A B Q P) *ᵥ x t) →
        HasSum (fun t => β ^ t * (x t ⬝ᵥ (R *ᵥ x t) +
          (-(gainF β A B Q P *ᵥ x t)) ⬝ᵥ (Q *ᵥ (-(gainF β A B Q P *ᵥ x t)))))
          (x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  set L := lqp β A B (0 : Matrix X Unit ℝ) R Q
  obtain ⟨P, hP, hfix, -, hconv, hst, -⟩ := L.ls_discounted_main rfl hβ.le hR.posSemidef hQ
    (Or.inr hstab) fun F => ls_detects_of_posDef (L.toSS hR.posSemidef hQ) hR F
  have hval := L.ls_infinite_value rfl hβ hR.posSemidef hQ hP hfix (hconv 0 PosSemidef.zero)
    hst
  rw [reg_T_eq] at hfix
  have hFeq : L.F = gainF β A B Q := funext (reg_F_eq β A B _ R Q)
  have hLeq : L.loss = fun x u => x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) :=
    funext fun x => funext fun u => reg_loss_eq β A B _ R Q x u
  simp only [hFeq, hLeq] at hval
  refine ⟨P, hP, hfix, fun x₀ => ⟨fun x u hx0 hx hs => ((hval x₀).1 x u hx0 hx).2 hs,
    fun x hx0 hx => (hval x₀).2 x hx0 hx⟩⟩

end LS.LinearQuadraticDP
