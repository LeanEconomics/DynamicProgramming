import LinearQuadratic.LSInfiniteLimits
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.SymplecticGroup
import LSTimeSeries.KalmanFilter
import HMLinearAlgebra.QuadraticForms
import HMPerturbationSolutions.Sylvester
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The policy improvement algorithm for the linear regulator

Ljungqvist and Sargent (LS), §5.2.3, p. 132, and Exercise 5.2, p. 145.

Starting from `F₀` with `√β(A − BF₀)` stable, the algorithm alternates the policy evaluation
(5.2.10) `P_j = R + F_j'QF_j + β(A − BF_j)'P_j(A − BF_j)` and the improvement (5.2.11)
`F_{j+1} = β(Q + βB'P_jB)⁻¹B'P_jA`.

* Policy evaluation: `pval` is the book's series `∑ βᵏ((A − BF)ᵏ)'(R + F'QF)(A − BF)ᵏ`; when
  `√β(A − BF)` is stable it converges (`pval_hasSum`), solves (5.2.10) uniquely (`eq_5_2_10`),
  and `x₀'P_Fx₀` is the discounted cost of following `u_t = −Fx_t` forever
  (`eq_5_2_10_value`).
* Policy improvement: (5.2.11) solves the two-period problem with continuation value
  `−x*'P_jx*` (`eq_5_2_11`).
* Convergence (beyond the text, decision 5): for `R ≻ 0`, `Q ≻ 0` the iteration is well defined
  (every `√β(A − BF_j)` stays stable), `P_{j+1} ⪯ P_j`, `P ⪯ P_j`, and `P_j → P`, `F_j → F`,
  where `P` is the unique positive semidefinite solution of (5.2.9) (`policy_iteration`). The
  undiscounted core is `pi_converges` (Hewer's argument: the improved policy satisfies a
  Lyapunov inequality, hence is stable, and its cost is lower).
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology
open Miao.LinearQuadratic
open scoped MatrixOrder

/-! ### The undiscounted core in Sargent–Stachurski form -/

variable {K U : Type*} [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U]

omit [DecidableEq K] in
/-- The improvement step: at a fixed point `T_F P = P` of a policy, the greedy policy
`F(P)` satisfies `T_{F(P)} P ⪯ P`. -/
theorem pi_TF_gain_le (L : SS.LQProblem K U) {F : Matrix U K ℝ} {P : Matrix K K ℝ}
    (hP : P.PosSemidef) (hfix : L.TF F P = P) : L.TF (L.gain P) P ≤ P := by
  have h := (L.gain_iff_TF_le hP (L.gain P)).1 rfl F
  rwa [hfix] at h

omit [DecidableEq K] [DecidableEq U] in
/-- A Lyapunov inequality gives stability: if `Q ≻ 0`, `P ⪰ 0` and `T_G P ⪯ P`, then
`A + BG` is stable. -/
theorem pi_stable_of_le [Nonempty K] (L : SS.LQProblem K U) (hQ : L.Q.PosDef)
    {G : Matrix U K ℝ} {P : Matrix K K ℝ} (hP : P.PosSemidef) (hle : L.TF G P ≤ P) :
    L.IsStable G := by
  classical
  rw [SS.LQProblem.IsStable, ← ls_stable_iff_specRad, ls_stable_iff_tendsto]
  intro v
  set x : ℕ → K → ℝ := fun t => (L.closedLoop G ^ t) *ᵥ v
  have hx : ∀ t, x (t + 1) = L.closedLoop G *ᵥ x t := fun t => by
    simp only [x]
    rw [pow_succ', mulVec_mulVec]
  have hPq := (SS.LQProblem.posSemidef_iff_real.1 hP).2
  have hRq := (SS.LQProblem.posSemidef_iff_real.1 L.R_pd.posSemidef).2
  have hQq := (SS.LQProblem.posSemidef_iff_real.1 L.Q_psd).2
  have hdq := (SS.LQProblem.posSemidef_iff_real.1 (le_iff.1 hle)).2
  have hstep : ∀ t, x t ⬝ᵥ (L.costMat G *ᵥ x t) + x (t + 1) ⬝ᵥ (P *ᵥ x (t + 1)) ≤
      x t ⬝ᵥ (P *ᵥ x t) := by
    intro t
    have h := hdq (x t)
    rw [sub_mulVec, dotProduct_sub, SS.LQProblem.TF_eq, add_mulVec, dotProduct_add,
      SS.LQProblem.dotProduct_transpose_mul_mul, ← hx t] at h
    linarith
  have hsum : ∀ n, ∑ t ∈ Finset.range n, x t ⬝ᵥ (L.costMat G *ᵥ x t) ≤
      x 0 ⬝ᵥ (P *ᵥ x 0) - x n ⬝ᵥ (P *ᵥ x n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hstep n]
  have hsplit : ∀ t, x t ⬝ᵥ (L.costMat G *ᵥ x t) =
      (G *ᵥ x t) ⬝ᵥ (L.R *ᵥ (G *ᵥ x t)) + x t ⬝ᵥ (L.Q *ᵥ x t) := by
    intro t
    rw [SS.LQProblem.costMat, add_mulVec, dotProduct_add,
      SS.LQProblem.dotProduct_transpose_mul_mul]
  have hnn : ∀ t, 0 ≤ x t ⬝ᵥ (L.costMat G *ᵥ x t) := fun t => by
    rw [hsplit]; exact add_nonneg (hRq _) (hQq _)
  have hs : Summable fun t => x t ⬝ᵥ (L.costMat G *ᵥ x t) :=
    summable_of_sum_range_le hnn fun n => (hsum n).trans (by linarith [hPq (x n)])
  have h0 := hs.tendsto_atTop_zero
  refine ls_tendsto_zero_of_quad_posDef hQ ?_
  refine squeeze_zero (fun t => hQq _) (fun t => ?_) h0
  rw [hsplit]
  linarith [hRq (G *ᵥ x t)]

omit [Fintype K] [DecidableEq K] [DecidableEq U] in
/-- The Loewner order is closed: a limit of matrices `⪯ P` is `⪯ P`. -/
theorem pi_le_of_tendsto {M : ℕ → Matrix K K ℝ} {M₀ P : Matrix K K ℝ}
    (h : Tendsto M atTop (𝓝 M₀)) (hle : ∀ᶠ n in atTop, M n ≤ P) : M₀ ≤ P := by
  rw [le_iff]
  refine posSemidef_is_closed.mem_of_tendsto (tendsto_const_nhds.sub h) ?_
  filter_upwards [hle] with n hn
  exact le_iff.1 hn

omit [Fintype K] [DecidableEq K] [DecidableEq U] in
/-- The Loewner order is closed: a limit of matrices `⪰ P` is `⪰ P`. -/
theorem pi_ge_of_tendsto {M : ℕ → Matrix K K ℝ} {M₀ P : Matrix K K ℝ}
    (h : Tendsto M atTop (𝓝 M₀)) (hle : ∀ᶠ n in atTop, P ≤ M n) : P ≤ M₀ := by
  rw [le_iff]
  refine posSemidef_is_closed.mem_of_tendsto (h.sub tendsto_const_nhds) ?_
  filter_upwards [hle] with n hn
  exact le_iff.1 hn

omit [DecidableEq U] in
/-- The cost of a stable policy `G` with `T_G P ⪯ P` is at most `P`: `P_G ⪯ P`. -/
theorem pi_PF_le [Nonempty K] (L : SS.LQProblem K U) {G : Matrix U K ℝ} (hG : L.IsStable G)
    {P : Matrix K K ℝ} (hle : L.TF G P ≤ P) : L.PF G ≤ P := by
  have hit : ∀ n, (L.TF G)^[n] P ≤ P := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (L.TF_mono G ih).trans hle
  have hlim : Tendsto (fun n => (L.TF G)^[n] P) atTop (𝓝 (L.PF G)) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hG.tendsto_TF_iterate P a b
  exact pi_le_of_tendsto hlim (Eventually.of_forall hit)

/-- The policy iteration sequence (Howard): `F₀` given, `F_{j+1} = F(P_{F_j})`. -/
noncomputable def piSeq (L : SS.LQProblem K U) (F₀ : Matrix U K ℝ) : ℕ → Matrix U K ℝ
  | 0 => F₀
  | j + 1 => L.gain (L.PF (piSeq L F₀ j))

/-- One policy-improvement step (beyond the text): if `Q ≻ 0` and `F` is stable, the improved
policy `F(P_F)` is stable and costs less, `P_{F(P_F)} ⪯ P_F`. -/
theorem pi_step [Nonempty K] (L : SS.LQProblem K U) (hQ : L.Q.PosDef) {F : Matrix U K ℝ}
    (hF : L.IsStable F) :
    L.IsStable (L.gain (L.PF F)) ∧ L.PF (L.gain (L.PF F)) ≤ L.PF F := by
  have hP := hF.PF_posSemidef
  have hle := pi_TF_gain_le L hP hF.TF_PF
  have hst := pi_stable_of_le L hQ hP hle
  exact ⟨hst, pi_PF_le L hst hle⟩

omit [DecidableEq K] [DecidableEq U] in
/-- The policy-iteration matrix `T_F(P)` is continuous jointly in `(F, P)`. -/
theorem pi_tendsto_TF (L : SS.LQProblem K U) {F : ℕ → Matrix U K ℝ} {F₀ : Matrix U K ℝ}
    {P : ℕ → Matrix K K ℝ} {P₀ : Matrix K K ℝ} (hF : Tendsto F atTop (𝓝 F₀))
    (hP : Tendsto P atTop (𝓝 P₀)) :
    Tendsto (fun j => L.TF (F j) (P j)) atTop (𝓝 (L.TF F₀ P₀)) := by
  have hcl : Tendsto (fun j => L.A + L.B * F j) atTop (𝓝 (L.A + L.B * F₀)) :=
    tendsto_const_nhds.add (ls_tendsto_mul tendsto_const_nhds hF)
  have hFT : Tendsto (fun j => (F j)ᵀ) atTop (𝓝 F₀ᵀ) :=
    (continuous_id.matrix_transpose.tendsto _).comp hF
  have hclT : Tendsto (fun j => (L.A + L.B * F j)ᵀ) atTop (𝓝 (L.A + L.B * F₀)ᵀ) :=
    (continuous_id.matrix_transpose.tendsto _).comp hcl
  exact (tendsto_const_nhds.add (ls_tendsto_mul (ls_tendsto_mul hFT tendsto_const_nhds) hF)).add
    (ls_tendsto_mul (ls_tendsto_mul hclT hP) hcl)

/-- **Convergence of policy iteration** (beyond the text, decision 5; Hewer 1971): for an
undiscounted problem with `Q ≻ 0` and a stable initial policy `F₀`, every policy `F_j` of the
iteration is stable, the costs decrease, `P_{F_{j+1}} ⪯ P_{F_j}`, they stay above the unique
positive semidefinite Riccati fixed point `P`, and `P_{F_j} → P`, `F_j → F(P)`. -/
theorem pi_converges [Nonempty K] (L : SS.LQProblem K U) (hQ : L.Q.PosDef)
    {F₀ : Matrix U K ℝ} (hF₀ : L.IsStable F₀) :
    ∃ P : Matrix K K ℝ, P.PosSemidef ∧ L.riccati P = P ∧
      (∀ P' : Matrix K K ℝ, P'.PosSemidef → L.riccati P' = P' → P' = P) ∧
      (∀ j, L.IsStable (piSeq L F₀ j)) ∧
      (∀ j, L.PF (piSeq L F₀ (j + 1)) ≤ L.PF (piSeq L F₀ j)) ∧
      (∀ j, P ≤ L.PF (piSeq L F₀ j)) ∧
      Tendsto (fun j => L.PF (piSeq L F₀ j)) atTop (𝓝 P) ∧
      Tendsto (piSeq L F₀) atTop (𝓝 (L.gain P)) := by
  set Fs := piSeq L F₀
  set Ps := fun j => L.PF (Fs j)
  have hstab : ∀ j, L.IsStable (Fs j) := by
    intro j
    induction j with
    | zero => exact hF₀
    | succ j ih => exact (pi_step L hQ ih).1
  have hmono : ∀ j, Ps (j + 1) ≤ Ps j := fun j => (pi_step L hQ (hstab j)).2
  have hpsd : ∀ j, (Ps j).PosSemidef := fun j => (hstab j).PF_posSemidef
  have hanti : Antitone Ps := antitone_nat_of_succ_le hmono
  have hsym : ∀ j, (Ps j)ᵀ = Ps j := fun j => (SS.LQProblem.posSemidef_iff_real.1 (hpsd j)).1
  have hq : ∀ v : K → ℝ, ∃ c, Tendsto (fun j => v ⬝ᵥ (Ps j *ᵥ v)) atTop (𝓝 c) := by
    intro v
    have hanti' : Antitone fun j => v ⬝ᵥ (Ps j *ᵥ v) := fun i j hij => ls_quad_le (hanti hij) v
    exact ⟨_, tendsto_atTop_ciInf hanti' ⟨0, by
      rintro _ ⟨j, rfl⟩; exact (SS.LQProblem.posSemidef_iff_real.1 (hpsd j)).2 v⟩⟩
  obtain ⟨Pl, -, hlim⟩ := ls_exists_tendsto_of_quad hsym hq
  have hPl : Pl.PosSemidef :=
    posSemidef_is_closed.mem_of_tendsto hlim (Eventually.of_forall hpsd)
  have hFlim : Tendsto (fun j => Fs (j + 1)) atTop (𝓝 (L.gain Pl)) :=
    ls_tendsto_gain L hPl hlim
  have hFlim' : Tendsto Fs atTop (𝓝 (L.gain Pl)) := (tendsto_add_atTop_iff_nat 1).1 hFlim
  have hPlim' : Tendsto (fun j => Ps (j + 1)) atTop (𝓝 Pl) := (tendsto_add_atTop_iff_nat 1).2 hlim
  have hTF : Tendsto (fun j => L.TF (Fs (j + 1)) (Ps (j + 1))) atTop
      (𝓝 (L.TF (L.gain Pl) Pl)) := pi_tendsto_TF L hFlim hPlim'
  have hTFeq : (fun j => L.TF (Fs (j + 1)) (Ps (j + 1))) = fun j => Ps (j + 1) :=
    funext fun j => (hstab (j + 1)).TF_PF
  rw [hTFeq] at hTF
  have hfix : L.riccati Pl = Pl := by
    rw [L.riccati_eq_TF hPl]
    exact tendsto_nhds_unique hTF hPlim'
  obtain ⟨P, -, -, -, -, -, huniq⟩ := ls_riccati_main L (Or.inl ⟨F₀, hF₀⟩)
    fun F => ls_detects_of_posDef L hQ F
  have hPe : Pl = P := huniq Pl hPl hfix
  subst hPe
  refine ⟨Pl, hPl, hfix, huniq, hstab, hmono, fun j => ?_, hlim, hFlim'⟩
  refine pi_le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  exact hanti hn

/-! ### Policy evaluation and improvement in LS notation -/

variable {X : Type*} [Fintype X]

/-- LS, p. 132: the value matrix of following `u_t = −Fx_t` forever, the series
`P_F = ∑ₖ βᵏ((A − BF)ᵏ)'(R + F'QF)(A − BF)ᵏ` (entrywise). -/
noncomputable def pval [DecidableEq X] (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (R : Matrix X X ℝ) (Q : Matrix U U ℝ) (F : Matrix U X ℝ) : Matrix X X ℝ :=
  Matrix.of fun a b => ∑' k : ℕ,
    (β ^ k • (((A - B * F) ^ k)ᵀ * (R + Fᵀ * Q * F) * (A - B * F) ^ k)) a b

omit [DecidableEq K] [DecidableEq U] in
/-- The Sargent–Stachurski closed loop of `−F` is `√β(A − BF)`. -/
theorem pi_toSS_closedLoop (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (F : Matrix U X ℝ) :
    ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ).closedLoop (-F) =
      Real.sqrt β • (A - B * F) :=
  LSProblem.toSS_closedLoop _ hR hQ F

omit [DecidableEq K] [DecidableEq U] in
/-- The Sargent–Stachurski cost matrix of `−F` is `R + F'QF`. -/
theorem pi_toSS_costMat (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (F : Matrix U X ℝ) :
    ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ).costMat (-F) = R + Fᵀ * Q * F :=
  LSProblem.toSS_costMat _ hR hQ F

omit [DecidableEq K] in
/-- The Sargent–Stachurski gain is minus the LS gain. -/
theorem pi_toSS_gain (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (P : Matrix X X ℝ) :
    ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ).gain P = -gainF β A B Q P :=
  (LSProblem.toSS_gain _ rfl hβ hR hQ P).trans (by rw [reg_F_eq])

omit [DecidableEq K] [DecidableEq U] in
/-- The undiscounted cost matrix of `pval` is the Sargent–Stachurski `P_{−F}`. -/
theorem pval_eq_PF [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (F : Matrix U X ℝ) :
    pval β A B R Q F = ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ).PF (-F) := by
  ext a b
  simp only [pval, SS.LQProblem.PF, of_apply, SS.LQProblem.discCost,
    pi_toSS_closedLoop β A B hR hQ, pi_toSS_costMat β A B hR hQ, LSProblem.ls_sqrt_sandwich hβ]

omit [DecidableEq K] [DecidableEq U] in
/-- LS, p. 132: if the eigenvalues of `A − BF` are bounded in modulus by `1/√β` (`√β(A − BF)`
stable), the series `∑ βᵏ((A − BF)ᵏ)'(R + F'QF)(A − BF)ᵏ` converges to `P_F`. -/
theorem pval_hasSum [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ}
    (hQ : Q.PosDef) {F : Matrix U X ℝ} (hst : ls_Stable (Real.sqrt β • (A - B * F))) :
    HasSum (fun k : ℕ => β ^ k • (((A - B * F) ^ k)ᵀ * (R + Fᵀ * Q * F) * (A - B * F) ^ k))
      (pval β A B R Q F) := by
  set L := (lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ
  have hst' : L.IsStable (-F) := by
    rw [SS.LQProblem.IsStable, pi_toSS_closedLoop β A B hR hQ F]
    exact ls_specRad_lt_of_stable hst
  rw [pval_eq_PF β hβ A B hR hQ]
  refine Pi.hasSum.2 fun a => Pi.hasSum.2 fun b => ?_
  refine (hst'.hasSum_PF a b).congr_fun fun k => ?_
  simp only [L, SS.LQProblem.discCost, pi_toSS_closedLoop β A B hR hQ,
    pi_toSS_costMat β A B hR hQ, LSProblem.ls_sqrt_sandwich hβ]

omit [DecidableEq K] [DecidableEq U] in
/-- LS, (5.2.10), p. 132: for `√β(A − BF)` stable, `P_F` solves the discrete Lyapunov equation
`P = R + F'QF + β(A − BF)'P(A − BF)`, and it is its only solution. -/
theorem eq_5_2_10 [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ}
    (hQ : Q.PosDef) {F : Matrix U X ℝ} (hst : ls_Stable (Real.sqrt β • (A - B * F))) :
    pval β A B R Q F = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * pval β A B R Q F * (A - B * F)) ∧
      ∀ P' : Matrix X X ℝ, P' = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P' * (A - B * F)) →
        P' = pval β A B R Q F := by
  set L := (lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ
  have hst' : L.IsStable (-F) := by
    rw [SS.LQProblem.IsStable, pi_toSS_closedLoop β A B hR hQ F]
    exact ls_specRad_lt_of_stable hst
  have hTF : ∀ P, L.TF (-F) P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F)) := by
    intro P
    rw [SS.LQProblem.TF_eq, pi_toSS_closedLoop β A B hR hQ F, pi_toSS_costMat β A B hR hQ F]
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hβ]
  rw [pval_eq_PF β hβ A B hR hQ]
  refine ⟨by rw [← hTF, hst'.TF_PF], fun P' hP' => hst'.eq_PF (by rw [hTF]; exact hP'.symm)⟩

omit [DecidableEq K] [DecidableEq U] in
/-- LS, p. 132: `x₀'P_Fx₀` is the discounted cost of using `u_t = −Fx_t` forever:
along `x_{t+1} = (A − BF)x_t`, `∑ βᵗ(x_t'Rx_t + u_t'Qu_t) = x₀'P_Fx₀`. -/
theorem eq_5_2_10_value [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ}
    (hQ : Q.PosDef) {F : Matrix U X ℝ} (hst : ls_Stable (Real.sqrt β • (A - B * F)))
    {x : ℕ → X → ℝ} (hx : ∀ t, x (t + 1) = (A - B * F) *ᵥ x t) :
    HasSum (fun t => β ^ t * (x t ⬝ᵥ (R *ᵥ x t) + (-(F *ᵥ x t)) ⬝ᵥ (Q *ᵥ (-(F *ᵥ x t)))))
      (x 0 ⬝ᵥ (pval β A B R Q F *ᵥ x 0)) := by
  have hs := pval_hasSum β hβ A B hR hQ hst
  have hxt : ∀ t, x t = ((A - B * F) ^ t) *ᵥ x 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hx, ih, mulVec_mulVec, pow_succ']
  have h : HasSum (fun k : ℕ => x 0 ⬝ᵥ ((β ^ k • (((A - B * F) ^ k)ᵀ * (R + Fᵀ * Q * F) *
      (A - B * F) ^ k)) *ᵥ x 0)) (x 0 ⬝ᵥ (pval β A B R Q F *ᵥ x 0)) := by
    have hl : ∀ M : Matrix X X ℝ, x 0 ⬝ᵥ (M *ᵥ x 0) = ∑ a, ∑ b, x 0 a * M a b * x 0 b := by
      intro M
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [hl]
    exact hasSum_sum fun a _ => hasSum_sum fun b _ =>
      (((Pi.hasSum.1 ((Pi.hasSum.1 hs) a)) b).mul_left (x 0 a)).mul_right (x 0 b)
  refine h.congr_fun fun t => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, SS.LQProblem.dotProduct_transpose_mul_mul,
    ← hxt t, add_mulVec, dotProduct_add, SS.LQProblem.dotProduct_transpose_mul_mul]
  simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

omit [DecidableEq K] in
/-- LS, (5.2.11), p. 132: `F_{j+1} = β(Q + βB'P_jB)⁻¹B'P_jA` is the optimal first-period rule of
the two-period problem with second-period value `−x*'P_jx*`: for `Q ≻ 0`, `P_j ⪰ 0`,
`u'Qu + β(Ax + Bu)'P_j(Ax + Bu)` is minimised exactly at `u = −F_{j+1}x`. -/
theorem eq_5_2_11 (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix X X ℝ} (hP : P.PosSemidef) (x : X → ℝ) :
    (∀ u : U → ℝ, (-(gainF β A B Q P *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(gainF β A B Q P *ᵥ x))) +
        β * ((A *ᵥ x + B *ᵥ (-(gainF β A B Q P *ᵥ x))) ⬝ᵥ
          (P *ᵥ (A *ᵥ x + B *ᵥ (-(gainF β A B Q P *ᵥ x))))) ≤
        u ⬝ᵥ (Q *ᵥ u) + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)))) ∧
      ∀ u : U → ℝ, (u ⬝ᵥ (Q *ᵥ u) + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) =
        (-(gainF β A B Q P *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(gainF β A B Q P *ᵥ x))) +
          β * ((A *ᵥ x + B *ᵥ (-(gainF β A B Q P *ᵥ x))) ⬝ᵥ
            (P *ᵥ (A *ᵥ x + B *ᵥ (-(gainF β A B Q P *ᵥ x)))))) ↔
        u = -(gainF β A B Q P *ᵥ x) := by
  obtain ⟨⟨hmem, hub⟩, hiff⟩ := eq_5_2_2 β hβ A B (0 : Matrix X X ℝ) hQ hP x
  obtain ⟨u₀, hu₀⟩ := hmem
  have hu₀' := (hiff u₀).1 hu₀
  subst hu₀'
  simp only [zero_mulVec, dotProduct_zero, neg_zero, zero_sub] at hu₀ hub hiff
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := hub ⟨u, rfl⟩
    linarith
  · rw [← hiff u]
    constructor <;> intro h <;> linarith

/-! ### Policy iteration for the discounted regulator -/

variable [DecidableEq X]

/-- LS, (5.2.10)–(5.2.11), p. 132: the policy iteration sequence `F₀` given,
`F_{j+1} = β(Q + βB'P_jB)⁻¹B'P_jA` with `P_j = P_{F_j}`. -/
noncomputable def piF (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (F₀ : Matrix U X ℝ) : ℕ → Matrix U X ℝ
  | 0 => F₀
  | j + 1 => gainF β A B Q (pval β A B R Q (piF β A B R Q F₀ j))

omit [DecidableEq K] in
/-- The LS policy iteration is the Sargent–Stachurski one for `(R, Q, √βA, √βB)` with the sign
of the gains reversed. -/
theorem piF_eq_piSeq (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (F₀ : Matrix U X ℝ) (j : ℕ) :
    piSeq ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ) (-F₀) j = -piF β A B R Q F₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [piSeq, piF, ih, ← pval_eq_PF β hβ A B hR hQ]
    exact pi_toSS_gain β hβ A B hR hQ _

omit [DecidableEq K] in
/-- **Policy iteration for the discounted regulator** (LS, §5.2.3, p. 132; convergence beyond
the text, decision 5). Let `R ≻ 0`, `Q ≻ 0`, `β ≥ 0` and `√β(A − BF₀)` stable. Then every
`√β(A − BF_j)` is stable (so (5.2.10) is solvable at every step), `P_{j+1} ⪯ P_j`, `P ⪯ P_j`,
`P_j → P` and `F_j → F = β(Q + βB'PB)⁻¹B'PA`, where `P` is the unique positive semidefinite
solution of the discounted Riccati equation (5.2.9). -/
theorem policy_iteration [Nonempty X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    {F₀ : Matrix U X ℝ} (hF₀ : ls_Stable (Real.sqrt β • (A - B * F₀))) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric β A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric β A B R Q P' = P' → P' = P) ∧
      (∀ j, ls_Stable (Real.sqrt β • (A - B * piF β A B R Q F₀ j))) ∧
      (∀ j, pval β A B R Q (piF β A B R Q F₀ (j + 1)) ≤ pval β A B R Q (piF β A B R Q F₀ j)) ∧
      (∀ j, P ≤ pval β A B R Q (piF β A B R Q F₀ j)) ∧
      Tendsto (fun j => pval β A B R Q (piF β A B R Q F₀ j)) atTop (𝓝 P) ∧
      Tendsto (piF β A B R Q F₀) atTop (𝓝 (gainF β A B Q P)) := by
  set L := (lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR.posSemidef hQ
  have hcl : ∀ F, L.closedLoop (-F) = Real.sqrt β • (A - B * F) :=
    pi_toSS_closedLoop β A B hR.posSemidef hQ
  have hF₀' : L.IsStable (-F₀) := by
    rw [SS.LQProblem.IsStable, hcl]
    exact ls_specRad_lt_of_stable hF₀
  obtain ⟨P, hP, hfix, huniq, hst, hmono, hlow, hlim, hFlim⟩ :=
    pi_converges L hR hF₀'
  have hseq : ∀ j, piSeq L (-F₀) j = -piF β A B R Q F₀ j :=
    piF_eq_piSeq β hβ A B hR.posSemidef hQ F₀
  have hpv : ∀ j, L.PF (piSeq L (-F₀) j) = pval β A B R Q (piF β A B R Q F₀ j) := fun j => by
    rw [hseq, pval_eq_PF β hβ A B hR.posSemidef hQ]
  have hric : ∀ P', L.riccati P' = ric β A B R Q P' :=
    reg_toSS_riccati β hβ A B (0 : Matrix X Unit ℝ) hR.posSemidef hQ
  refine ⟨P, hP, by rw [← hric]; exact hfix, fun P' hP' h => huniq P' hP' (by rw [hric]; exact h),
    fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · have := ls_stable_of_specRad (hst j)
    rwa [hseq, hcl] at this
  · have := hmono j
    rwa [hpv, hpv] at this
  · have := hlow j
    rwa [hpv] at this
  · simpa only [hpv] using hlim
  · have hg : L.gain P = -gainF β A B Q P := pi_toSS_gain β hβ A B hR.posSemidef hQ P
    have h := hFlim.neg
    simp only [hseq, hg, neg_neg] at h
    exact h

end LS.LinearQuadraticDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The stochastic optimal linear regulator and certainty equivalence

Ljungqvist and Sargent (LS), §5.3–§5.3.1, pp. 133–135.

The law of motion is `x_{t+1} = Ax_t + Bu_t + Cε_{t+1}` (5.2.2) with `Eε = 0`, `Eεε' = I`
(5.3.3). The shock is a probability measure `ν` on `ℝ^E` with these two moments (Miao's
`LSShockLaw`); Gaussianity is not used.

* The expectation step of the proof: `E[ε'C'PCε] = tr(PCC')` (`eq_5_3_trace`) and
  `E[(Ax + Bu + Cε)'P(Ax + Bu + Cε)] = x'A'PAx + 2x'A'PBu + u'B'PBu + tr(PCC')`
  (`eq_5_3_expectation`).
* The value function (5.3.4) `v(x) = −x'Px − d` with `d = β(1 − β)⁻¹tr(PCC')` (5.3.5) solves
  the Bellman equation, the maximum being attained exactly at `u = −Fx` with `F` of (5.3.6)
  (`eq_5_3_4`, `eq_5_3_6`).
* **Certainty equivalence principle** (p. 133): the maximisers of the stochastic Bellman
  equation are those of the nonstochastic one, for every loading `C`, and the two value
  functions differ by the constant `d` (`certainty_equivalence_5_3`).

**Corrections.** p. 134 prints `trace(PCC)'` for `trace(PCC')` (`eq_5_3_trace`); "the objective
function (5.3.3)" (p. 134) should be the value function (5.3.4) (equation (5.3.3) is
`Eεε' = I`); (5.3.6) prints `B'P'B`, harmless since `P` is symmetric (`eq_5_3_6`).
-/

namespace LS.LinearQuadraticDP

open Matrix MeasureTheory
open Miao.LinearQuadratic

variable {X U E : Type*} [Fintype X] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]

omit [Fintype U] [DecidableEq U] in
/-- LS, p. 134: `E[ε'C'PCε] = trace(PCC')` (printed `trace(PCC)'`) when `Eε = 0`, `Eεε' = I`. -/
theorem eq_5_3_trace {ν : Measure (E → ℝ)} (hν : LSShockLaw ν) (C : Matrix X E ℝ)
    (P : Matrix X X ℝ) : ∫ e, (C *ᵥ e) ⬝ᵥ (P *ᵥ (C *ᵥ e)) ∂ν = trace (P * C * Cᵀ) := by
  have h := (ls_integral_quad hν 0 C P).2
  simpa using h

omit [DecidableEq U] in
/-- LS, p. 134: evaluating the expectation in the Bellman equation, for symmetric `P`,
`E[(Ax + Bu + Cε)'P(Ax + Bu + Cε)] = x'A'PAx + 2x'A'PBu + u'B'PBu + tr(PCC')`. -/
theorem eq_5_3_expectation {ν : Measure (E → ℝ)} (hν : LSShockLaw ν) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) (C : Matrix X E ℝ) {P : Matrix X X ℝ} (hP : Pᵀ = P) (x : X → ℝ)
    (u : U → ℝ) :
    ∫ e, (A *ᵥ x + B *ᵥ u + C *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u + C *ᵥ e)) ∂ν =
      x ⬝ᵥ ((Aᵀ * P * A) *ᵥ x) + 2 * (x ⬝ᵥ ((Aᵀ * P * B) *ᵥ u)) + u ⬝ᵥ ((Bᵀ * P * B) *ᵥ u) +
        trace (P * C * Cᵀ) := by
  rw [(ls_integral_quad hν (A *ᵥ x + B *ᵥ u) C P).2, SS.LQProblem.quad_add hP,
    ← SS.LQProblem.dotProduct_transpose_mul_mul, ← SS.LQProblem.dotProduct_transpose_mul_mul]
  have e2 : (B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * P * B) *ᵥ u) := by
    rw [SS.LQProblem.dotProduct_mulVec_comm_of_symm hP, SS.LQProblem.mulVec_dotProduct,
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [e2]

omit [DecidableEq U] [DecidableEq E] in
/-- The Bellman objective of the stochastic regulator: Miao's `bellObj` for `lqp` is
`−x'Rx − u'Qu + βE W(Ax + Bu + Cε)`. -/
theorem reg_bellObj_eq (ν : Measure (E → ℝ)) (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (C : Matrix X E ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ) (W : (X → ℝ) → ℝ) (x : X → ℝ)
    (u : U → ℝ) :
    (lqp β A B C R Q).bellObj ν W x u =
      -(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) + β * ∫ e, W (A *ᵥ x + B *ᵥ u + C *ᵥ e) ∂ν := by
  rw [LSProblem.bellObj, reg_loss_eq]
  simp only [lqp]
  ring

/-- LS, (5.3.4)–(5.3.6), p. 133: for `Q ≻ 0`, `0 ≤ β < 1` and `P ⪰ 0` solving the discounted
Riccati equation `P = ric(P)`, the function `v(x) = −x'Px − d` with
`d = β(1 − β)⁻¹tr(PCC')` solves the Bellman equation
`v(x) = max_u {−x'Rx − u'Qu + βE v(Ax + Bu + Cε)}`, and the maximum is attained exactly at
`u = −Fx`, `F = β(Q + βB'PB)⁻¹B'PA`. -/
theorem eq_5_3_4 {ν : Measure (E → ℝ)} (hν : LSShockLaw ν) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (C : Matrix X E ℝ) (R : Matrix X X ℝ)
    {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix X X ℝ} (hP : P.PosSemidef)
    (hfix : ric β A B R Q P = P) (x : X → ℝ) :
    IsGreatest (Set.range fun u : U → ℝ => -(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) +
        β * ∫ e, (-((A *ᵥ x + B *ᵥ u + C *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u + C *ᵥ e))) -
          β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) ∂ν)
        (-(x ⬝ᵥ (P *ᵥ x)) - β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) ∧
      ∀ u : U → ℝ, (-(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) +
        β * ∫ e, (-((A *ᵥ x + B *ᵥ u + C *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u + C *ᵥ e))) -
          β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) ∂ν =
        -(x ⬝ᵥ (P *ᵥ x)) - β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) ↔
        u = -(gainF β A B Q P *ᵥ x) := by
  set L := lqp β A B C R Q
  have hfix' : L.T P = P := by rw [reg_T_eq]; exact hfix
  have h := L.eq_9_16_9_17 hν hQ hβ0 hβ1 hP hfix' x
  have hd : (1 - β)⁻¹ * (β * trace (P * C * Cᵀ)) = β * (1 - β)⁻¹ * trace (P * C * Cᵀ) := by
    ring
  have hobj : ∀ u, L.bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) -
      (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) x u =
      -(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) +
        β * ∫ e, (-((A *ᵥ x + B *ᵥ u + C *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u + C *ᵥ e))) -
          β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) ∂ν := by
    intro u
    rw [reg_bellObj_eq]
    simp only [L, lqp, hd]
  have hrange : (Set.range (L.bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) -
      (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) x)) = Set.range fun u : U → ℝ =>
      -(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) +
        β * ∫ e, (-((A *ᵥ x + B *ᵥ u + C *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u + C *ᵥ e))) -
          β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) ∂ν := by
    rw [show L.bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) -
      (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) x = _ from funext hobj]
  have hF : L.F P = gainF β A B Q P := reg_F_eq β A B C R Q P
  have hval : -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ)) =
      -(x ⬝ᵥ (P *ᵥ x)) - β * (1 - β)⁻¹ * trace (P * C * Cᵀ) := by
    simp only [L, lqp, hd]
  obtain ⟨h1, h2⟩ := h
  rw [hrange, hval] at h1
  refine ⟨h1, fun u => ?_⟩
  have := h2 u
  rw [hobj, hval, hF] at this
  exact this

omit [Fintype E] [DecidableEq E] in
/-- LS, (5.3.6), p. 133: for symmetric `P` the printed `β(Q + βB'P'B)⁻¹B'PA` is the gain `F`. -/
theorem eq_5_3_6 (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ)
    {P : Matrix X X ℝ} (hP : Pᵀ = P) :
    β • ((Q + β • (Bᵀ * Pᵀ * B))⁻¹ * Bᵀ * P * A) = gainF β A B Q P := by
  rw [hP, gainF]

/-- **Certainty equivalence principle** (LS, pp. 133–134): with `P ⪰ 0` solving (5.2.9), for any
two shock loadings `C` and `C'` (in particular the nonstochastic `C' = 0`) the Bellman equations
with `v_C(x) = −x'Px − β(1 − β)⁻¹tr(PCC')` have the same maximisers, namely `u = −Fx` with `F`
independent of `C`; the value functions differ by the constant `β(1 − β)⁻¹tr(P(CC' − C'C'ᵀ))`.
-/
theorem certainty_equivalence_5_3 {ν : Measure (E → ℝ)} (hν : LSShockLaw ν) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (C C' : Matrix X E ℝ)
    (R : Matrix X X ℝ) {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix X X ℝ}
    (hP : P.PosSemidef) (hfix : ric β A B R Q P = P) :
    (∀ x : X → ℝ, ∀ u : U → ℝ, (-(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) +
        β * ∫ e, (-((A *ᵥ x + B *ᵥ u + C *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u + C *ᵥ e))) -
          β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) ∂ν =
        -(x ⬝ᵥ (P *ᵥ x)) - β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) ↔
      (-(x ⬝ᵥ (R *ᵥ x)) - u ⬝ᵥ (Q *ᵥ u) +
        β * ∫ e, (-((A *ᵥ x + B *ᵥ u + C' *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u + C' *ᵥ e))) -
          β * (1 - β)⁻¹ * trace (P * C' * C'ᵀ)) ∂ν =
        -(x ⬝ᵥ (P *ᵥ x)) - β * (1 - β)⁻¹ * trace (P * C' * C'ᵀ))) ∧
      ∀ x : X → ℝ, (-(x ⬝ᵥ (P *ᵥ x)) - β * (1 - β)⁻¹ * trace (P * C * Cᵀ)) -
        (-(x ⬝ᵥ (P *ᵥ x)) - β * (1 - β)⁻¹ * trace (P * C' * C'ᵀ)) =
          -(β * (1 - β)⁻¹ * (trace (P * C * Cᵀ) - trace (P * C' * C'ᵀ))) := by
  refine ⟨fun x u => ?_, fun x => by ring⟩
  rw [(eq_5_3_4 hν β hβ0 hβ1 A B C R hQ hP hfix x).2 u,
    (eq_5_3_4 hν β hβ0 hβ1 A B C' R hQ hP hfix x).2 u]

end LS.LinearQuadraticDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Shadow prices and stability of the linear regulator

Ljungqvist and Sargent (LS), §5.4–§5.4.1, pp. 135–137.

* Shadow prices (5.4.1): the first-order conditions of the Lagrangian with multiplier `2μ_{t+1}`
  (`shadowLag`, whose first variations are computed exactly in `eq_5_4_1_variation`) are
  `Qu + B'μ = 0`, `Px_{t+1} = μ`; with the transition they hold iff `u = −(Q + B'PB)⁻¹B'PAx` and
  `μ_{t+1} = Px_{t+1}` (`eq_5_4_1`).
* The closed loop: `x_t = (A − BF)ᵗx₀` (`stab_closed_loop`); with an eigenvalue decomposition
  `A − BF = DΛD⁻¹`, `x_t = DΛᵗD⁻¹x₀` (`stab_eigen_solution`), and the system is stable for all
  `x₀` iff every eigenvalue is less than one in modulus (`stab_eigen_stable_iff`).
* Proposition 1 (assumption A.1, `R ≻ 0`): a path of finite cost converges to zero
  (`proposition_5_1`); in particular the optimal closed loop is stable whenever the Riccati
  equation has a positive semidefinite solution (`proposition_5_1_closed_loop`).
* Assumption A.2 (`R ⪰ 0`): `R = T'R*T` with `T` orthogonal and `R*` diagonal with nonnegative
  entries (`assumption_A2`), and Proposition 2: along a path of finite cost the coordinates
  `x*_{it} = (Tx_t)_i` with `R*_{ii} > 0` converge to zero (`proposition_5_2`).
* The definition of stabilizability in LS form (`definition_5_4_stabilizable`) and the stability
  theorem: `(A, B)` stabilizable and `R ≻ 0` make `A − BF` stable (`theorem_5_4`).

**Corrections.** p. 137: under A.2 "`R` is similar to a triangular matrix `R*`" — the displayed
`R = T'R*T` with `T` nonsingular is a congruence, and `R*` is block diagonal; with `T`
orthogonal (the spectral theorem) it is also a similarity (`assumption_A2`). Proposition 1's
"if a solution exists" is read as "along a path of finite cost".
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology
open Miao.LinearQuadratic

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq U]

/-! ### Shadow prices (5.4.1) -/

omit [DecidableEq U] in
/-- LS, p. 135: the bracket of the Lagrangian of the Bellman equation, with multiplier
`2μ` on the transition: `x'Rx + u'Qu + y'Py + 2μ'(Ax + Bu − y)` (`y = x_{t+1}`). -/
noncomputable def shadowLag (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (P : Matrix X X ℝ) (x : X → ℝ) (u : U → ℝ) (y μ : X → ℝ) : ℝ :=
  x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) + y ⬝ᵥ (P *ᵥ y) + 2 * (μ ⬝ᵥ (A *ᵥ x + B *ᵥ u - y))

omit [DecidableEq U] in
/-- LS, (5.4.1), p. 135, the first variations of the Lagrangian: for symmetric `Q`, `P`,
`ℒ(u + h) − ℒ(u) = 2h'(Qu + B'μ) + h'Qh` and `ℒ(y + k) − ℒ(y) = 2k'(Py − μ) + k'Pk`; so the
gradients are `2Qu + 2B'μ` and `2Py − 2μ`. -/
theorem eq_5_4_1_variation (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) {P : Matrix X X ℝ} (hP : Pᵀ = P) (x : X → ℝ)
    (u h : U → ℝ) (y k μ : X → ℝ) :
    shadowLag A B R Q P x (u + h) y μ - shadowLag A B R Q P x u y μ =
        2 * (h ⬝ᵥ (Q *ᵥ u + Bᵀ *ᵥ μ)) + h ⬝ᵥ (Q *ᵥ h) ∧
      shadowLag A B R Q P x u (y + k) μ - shadowLag A B R Q P x u y μ =
        2 * (k ⬝ᵥ (P *ᵥ y - μ)) + k ⬝ᵥ (P *ᵥ k) := by
  have hQq := SS.LQProblem.quad_add hQ u h
  have hPq := SS.LQProblem.quad_add hP y k
  have hB : μ ⬝ᵥ (B *ᵥ h) = h ⬝ᵥ (Bᵀ *ᵥ μ) := by
    rw [dotProduct_comm, SS.LQProblem.mulVec_dotProduct]
  have hQs : h ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ h) :=
    SS.LQProblem.dotProduct_mulVec_comm_of_symm hQ h u
  have hPs : k ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ k) :=
    SS.LQProblem.dotProduct_mulVec_comm_of_symm hP k y
  have hB' : μ ⬝ᵥ (A *ᵥ x + B *ᵥ (u + h) - y) =
      μ ⬝ᵥ (A *ᵥ x + B *ᵥ u - y) + μ ⬝ᵥ (B *ᵥ h) := by
    rw [mulVec_add, ← dotProduct_add]
    congr 1
    abel
  have hy' : μ ⬝ᵥ (A *ᵥ x + B *ᵥ u - (y + k)) = μ ⬝ᵥ (A *ᵥ x + B *ᵥ u - y) - μ ⬝ᵥ k := by
    rw [← dotProduct_sub]
    congr 1
    abel
  have hd1 : h ⬝ᵥ (Q *ᵥ u + Bᵀ *ᵥ μ) = h ⬝ᵥ (Q *ᵥ u) + h ⬝ᵥ (Bᵀ *ᵥ μ) := dotProduct_add _ _ _
  have hd2 : k ⬝ᵥ (P *ᵥ y - μ) = k ⬝ᵥ (P *ᵥ y) - k ⬝ᵥ μ := dotProduct_sub _ _ _
  have hc : μ ⬝ᵥ k = k ⬝ᵥ μ := dotProduct_comm μ k
  refine ⟨?_, ?_⟩
  · simp only [shadowLag]
    rw [hQq, hB', hd1]
    linarith
  · simp only [shadowLag]
    rw [hPq, hy', hd2]
    linarith

/-- LS, (5.4.1), p. 135: with `x_{t+1} = Ax_t + Bu_t`, the first-order conditions
`2Qu_t + 2B'μ_{t+1} = 0` and `2Px_{t+1} − 2μ_{t+1} = 0` hold iff
`u_t = −(Q + B'PB)⁻¹B'PAx_t` and `μ_{t+1} = Px_{t+1}` (for `Q + B'PB` invertible). -/
theorem eq_5_4_1 (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ) {P : Matrix X X ℝ}
    (hu : IsUnit (Q + (1 : ℝ) • (Bᵀ * P * B)).det) (x : X → ℝ) (u : U → ℝ) (μ : X → ℝ) :
    ((2 : ℝ) • (Q *ᵥ u) + (2 : ℝ) • (Bᵀ *ᵥ μ) = 0 ∧
        (2 : ℝ) • (P *ᵥ (A *ᵥ x + B *ᵥ u)) - (2 : ℝ) • μ = 0) ↔
      (u = -(gainF 1 A B Q P *ᵥ x) ∧ μ = P *ᵥ (A *ᵥ x + B *ᵥ u)) := by
  have hfoc := eq_5_2_3 1 A B Q hu x u
  have hexp : Q *ᵥ u + Bᵀ *ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
      (Q + (1 : ℝ) • (Bᵀ * P * B)) *ᵥ u + ((1 : ℝ) • (Bᵀ * P * A)) *ᵥ x := by
    simp only [one_smul, add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  have h2' : (2 : ℝ) • (P *ᵥ (A *ᵥ x + B *ᵥ u)) - (2 : ℝ) • μ = 0 ↔
      μ = P *ᵥ (A *ᵥ x + B *ᵥ u) := by
    rw [← smul_sub, smul_eq_zero, sub_eq_zero]
    exact ⟨fun h => (h.resolve_left two_ne_zero).symm, fun h => Or.inr h.symm⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hμ := h2'.1 h2
    subst hμ
    refine ⟨hfoc.1 ?_, rfl⟩
    rw [← smul_add, smul_eq_zero] at h1
    have h1' := h1.resolve_left two_ne_zero
    rw [hexp] at h1'
    exact eq_neg_of_add_eq_zero_left h1'
  · rintro ⟨hu', hμ⟩
    subst hμ
    refine ⟨?_, h2'.2 rfl⟩
    rw [← smul_add, hexp, hfoc.2 hu', neg_add_cancel, smul_zero]

/-! ### The closed loop -/

omit [DecidableEq U] in
/-- LS, p. 136: under `u_t = −Fx_t` the closed loop `x_{t+1} = (A − BF)x_t` has the solution
`x_t = (A − BF)ᵗx₀`. -/
theorem stab_closed_loop [DecidableEq X] (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (F : Matrix U X ℝ) {x : ℕ → X → ℝ} (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (-(F *ᵥ x t)))
    (t : ℕ) : x t = ((A - B * F) ^ t) *ᵥ x 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hx, ih, pow_succ', ← mulVec_mulVec, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel

/-- LS, p. 136: if `M = DΛD⁻¹` with `D` invertible and `Λ` diagonal, then `Mᵗ = DΛᵗD⁻¹`, so the
closed loop `x_{t+1} = Mx_t` has the solution `x_t = DΛᵗD⁻¹x₀`. -/
theorem stab_eigen_solution {𝕜 : Type*} [Field 𝕜] [DecidableEq X] {D : Matrix X X 𝕜}
    (hD : IsUnit D.det) (lam : X → 𝕜) (t : ℕ) :
    (D * diagonal lam * D⁻¹) ^ t = D * diagonal (fun i => lam i ^ t) * D⁻¹ := by
  induction t with
  | zero => simp [mul_nonsing_inv _ hD]
  | succ t ih =>
    rw [pow_succ, ih]
    have : D * diagonal (fun i => lam i ^ t) * D⁻¹ * (D * diagonal lam * D⁻¹) =
        D * (diagonal (fun i => lam i ^ t) * (D⁻¹ * D) * diagonal lam) * D⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [this, nonsing_inv_mul _ hD, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [pow_succ]

/-- LS, p. 136: for `M = DΛD⁻¹` (`D` invertible, `Λ = diag(λ)`, complex), `Mᵗ → 0` (equivalently
`Mᵗx₀ → 0` for every `x₀`) iff every eigenvalue satisfies `|λᵢ| < 1`. -/
theorem stab_eigen_stable_iff [DecidableEq X] {D : Matrix X X ℂ} (hD : IsUnit D.det)
    (lam : X → ℂ) :
    Tendsto (fun t : ℕ => (D * diagonal lam * D⁻¹) ^ t) atTop (𝓝 0) ↔ ∀ i, ‖lam i‖ < 1 := by
  simp only [stab_eigen_solution hD]
  have hconj : ∀ N : Matrix X X ℂ, D⁻¹ * (D * N * D⁻¹) * D = N := fun N => by
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hD, Matrix.one_mul]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hD, Matrix.mul_one]
  have hcont : ∀ (S T : Matrix X X ℂ), Continuous fun N : Matrix X X ℂ => S * N * T :=
    fun S T => (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hdiag : Tendsto (fun t : ℕ => diagonal fun i => lam i ^ t) atTop (𝓝 0) ↔
      ∀ i, ‖lam i‖ < 1 := by
    constructor
    · intro h i
      have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) i
      simp only [diagonal_apply_eq, Matrix.zero_apply] at this
      exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 this
    · intro h
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      by_cases hij : i = j
      · subst hij
        simpa using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.2 (h i)
      · simp [diagonal_apply_ne _ hij]
  rw [← hdiag]
  constructor
  · intro h
    have := ((hcont D⁻¹ D).tendsto 0).comp h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    exact this.congr fun t => hconj _
  · intro h
    have := ((hcont D D⁻¹).tendsto 0).comp h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    exact this

/-! ### Propositions 1 and 2 -/

omit [DecidableEq U] in
/-- **Proposition 1** (LS, p. 136). Under assumption A.1 (`R ≻ 0`) and `Q ⪰ 0`, a path with
finite cost `∑ (x_t'Rx_t + u_t'Qu_t) < ∞` satisfies `x_t → 0` ("if `x_t ↛ 0` then
`∑ x_t'Rx_t = ∞`"). -/
theorem proposition_5_1 {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ}
    (hQ : Q.PosSemidef) {x : ℕ → X → ℝ} {u : ℕ → U → ℝ}
    (hs : Summable fun t => x t ⬝ᵥ (R *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t)) :
    Tendsto x atTop (𝓝 0) := by
  have hRq := (SS.LQProblem.posSemidef_iff_real.1 hR.posSemidef).2
  have hQq := (SS.LQProblem.posSemidef_iff_real.1 hQ).2
  refine ls_tendsto_zero_of_quad_posDef hR ?_
  exact squeeze_zero (fun t => hRq _) (fun t => le_add_of_nonneg_right (hQq _))
    hs.tendsto_atTop_zero

/-- **Proposition 1** for the optimal closed loop (LS, p. 136): under A.1 (`R ≻ 0`) and `Q ≻ 0`,
if `P ⪰ 0` solves the algebraic Riccati equation (5.2.6), the optimal closed loop
`x_{t+1} = (A − BF)x_t` converges to zero from every `x₀`: `A − BF` is stable. -/
theorem proposition_5_1_closed_loop [Nonempty X] [DecidableEq X] (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    {P : Matrix X X ℝ} (hP : P.PosSemidef) (hfix : ric 1 A B R Q P = P) :
    ls_Stable (A - B * gainF 1 A B Q P) := by
  set L := (lqp 1 A B (0 : Matrix X Unit ℝ) R Q).toSS hR.posSemidef hQ
  have hfix' : L.riccati P = P := by
    rw [reg_toSS_riccati 1 zero_le_one A B _ hR.posSemidef hQ]; exact hfix
  have hst := ls_stable_of_fixed L hP hfix' (ls_detects_of_posDef L hR _)
  have h := ls_stable_of_specRad hst
  rw [pi_toSS_gain 1 zero_le_one A B hR.posSemidef hQ, pi_toSS_closedLoop] at h
  simpa using h

/-- **Assumption A.2** (LS, p. 137): a positive semidefinite `R` is `R = T'R*T` with `T`
orthogonal (so this is both a congruence and a similarity, `T' = T⁻¹`) and `R* = diag(d)`,
`dᵢ ≥ 0`; grouping the positive `dᵢ` first gives the book's block form `diag(R*₁₁, 0)` with
`R*₁₁ ≻ 0`. -/
theorem assumption_A2 [DecidableEq X] {R : Matrix X X ℝ} (hR : R.PosSemidef) :
    ∃ (T : Matrix X X ℝ) (d : X → ℝ), Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ (∀ i, 0 ≤ d i) ∧
      R = Tᵀ * diagonal d * T := by
  set Uu := hR.isHermitian.eigenvectorUnitary
  have hs : star (Uu : Matrix X X ℝ) = (Uu : Matrix X X ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(Uu : Matrix X X ℝ)ᵀ, hR.isHermitian.eigenvalues, ?_, ?_, hR.eigenvalues_nonneg, ?_⟩
  · rw [transpose_transpose, ← hs]
    exact Unitary.coe_mul_star_self Uu
  · rw [transpose_transpose, ← hs]
    exact Unitary.coe_star_mul_self Uu
  · have h := hR.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [transpose_transpose, ← hs]
    convert h using 3
    ext i j
    simp [diagonal_apply]

omit [DecidableEq U] in
/-- **Proposition 2** (LS, p. 137). Under assumption A.2, write `R = T'diag(d)T`. Along a path of
finite cost `∑ (x_t'Rx_t + u_t'Qu_t) < ∞` with `Q ⪰ 0`, every coordinate
`x*_{it} = (Tx_t)_i` with `dᵢ > 0` converges to zero: `x*₁ₜ → 0`. -/
theorem proposition_5_2 [DecidableEq X] {T : Matrix X X ℝ} {d : X → ℝ} (hd : ∀ i, 0 ≤ d i)
    {Q : Matrix U U ℝ} (hQ : Q.PosSemidef) {x : ℕ → X → ℝ} {u : ℕ → U → ℝ}
    (hs : Summable fun t => x t ⬝ᵥ ((Tᵀ * diagonal d * T) *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t))
    (i : X) (hi : 0 < d i) : Tendsto (fun t => (T *ᵥ x t) i) atTop (𝓝 0) := by
  have hQq := (SS.LQProblem.posSemidef_iff_real.1 hQ).2
  have hexp : ∀ t, x t ⬝ᵥ ((Tᵀ * diagonal d * T) *ᵥ x t) = ∑ j, d j * (T *ᵥ x t) j ^ 2 := by
    intro t
    rw [SS.LQProblem.dotProduct_transpose_mul_mul]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hle : ∀ t, d i * (T *ᵥ x t) i ^ 2 ≤
      x t ⬝ᵥ ((Tᵀ * diagonal d * T) *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t) := by
    intro t
    rw [hexp]
    refine le_add_of_le_of_nonneg ?_ (hQq _)
    exact Finset.single_le_sum (f := fun j => d j * (T *ᵥ x t) j ^ 2)
      (fun j _ => mul_nonneg (hd j) (sq_nonneg _)) (Finset.mem_univ i)
  have h0 : Tendsto (fun t => d i * (T *ᵥ x t) i ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => mul_nonneg (hd i) (sq_nonneg _)) hle hs.tendsto_atTop_zero
  have h1 : Tendsto (fun t => (T *ᵥ x t) i ^ 2) atTop (𝓝 0) := by
    have := h0.const_mul (d i)⁻¹
    simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hi.ne', one_mul] at this
    exact this
  have h2 : Tendsto (fun t => |(T *ᵥ x t) i|) atTop (𝓝 0) := by
    have := h1.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact this
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

/-! ### Stabilizability and the stability theorem -/

omit [DecidableEq U] in
/-- **Definition** (LS, p. 137): `(A, B)` is stabilizable iff `A − BF` is stable for some `F`
(Miao's form `A + BH` with `H = −F`). -/
theorem definition_5_4_stabilizable [DecidableEq X] (A : Matrix X X ℝ) (B : Matrix X U ℝ) :
    ls_Stabilizable A B ↔ ∃ F : Matrix U X ℝ, ls_Stable (A - B * F) := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨-H, by rwa [Matrix.mul_neg, sub_neg_eq_add]⟩
  · rintro ⟨F, hF⟩
    exact ⟨-F, by rwa [Matrix.mul_neg, ← sub_eq_add_neg]⟩

/-- **Theorem** (LS, p. 137): if `(A, B)` is stabilizable and `R` is positive definite (and
`Q ≻ 0`), then under the optimal rule `F` (the gain of the unique positive semidefinite solution
of (5.2.6)) `A − BF` is a stable matrix. -/
theorem theorem_5_4 [Nonempty X] [DecidableEq X] (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ∃ F : Matrix U X ℝ, ls_Stable (A - B * F)) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric 1 A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric 1 A B R Q P' = P' → P' = P) ∧
      ls_Stable (A - B * gainF 1 A B Q P) := by
  obtain ⟨P, hP, hfix, huniq, -, -, hst⟩ :=
    eq_5_2_7 A B hR hQ ((definition_5_4_stabilizable A B).2 hstab)
  exact ⟨P, hP, hfix, huniq, hst⟩

end LS.LinearQuadraticDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Lagrangian formulation, the symplectic matrix and `P = V₂₁V₁₁⁻¹`

Ljungqvist and Sargent (LS), §5.5, pp. 138–142.

* The first-order conditions (5.5.2) and the envelope condition `μ₀ = Rx₀ + A'μ₁` hold along the
  optimal path with `μ_t = Px_t` (`eq_5_5_2`); the Riccati equation reads
  `P = R + A'P(A − BF)` (`lag_ric_eq`).
* The system `L(x_{t+1}, μ_{t+1}) = N(x_t, μ_t)` (`eq_5_5_3_system`), `L` invertible iff `A` is
  (`lag_det_L`), and `M = L⁻¹N` is the displayed block matrix (5.5.4) (`eq_5_5_4`).
* `M` is symplectic, `MJM' = J` (5.5.5), with Mathlib's `J = [[0, −I], [I, 0]]` and
  `symplecticGroup` (`eq_5_5_5`); for every symplectic `M`: `J⁻¹ = J' = −J`, (5.5.6)
  `M' = J⁻¹M⁻¹J` (`eq_5_5_6`), `M` and `M⁻¹` have the same characteristic polynomial
  (`symp_det_inv`), and the eigenvalues come in reciprocal pairs (`symp_reciprocal`,
  `eq_5_5_reciprocal`).
* The triangularisation (5.5.8)–(5.5.9): `Mᵗ = VWᵗV⁻¹` (`eq_5_5_8`) and the powers of a block
  triangular `W` (`eq_5_5_9`), with the recursion for `W_{12,t}` corrected (`w12`,
  `eq_5_5_9_printed_false`).
* The invariant-subspace solution (beyond the text in the strength proved, decision 5): if
  `MV = VW` with `W` block upper triangular, every eigenvalue of `W₂₂` outside the unit circle and
  `V₁₁` invertible, and `M` maps the graph of `P` into itself with a stable restriction, then
  `P = V₂₁V₁₁⁻¹` and the stable set `{y₀ : Mᵗy₀ → 0}` is the graph of `P`
  (`lag_stable_graph`); the identity `−(V²²)⁻¹V²¹ = V₂₁V₁₁⁻¹` (`eq_5_5_12_identity`); for the
  regulator `M` maps the graph of the Riccati solution into itself with restriction `A − BF`
  (`lag_M_graph`), hence (5.5.13) `P = V₂₁V₁₁⁻¹` (`eq_5_5_13`).

**Corrections.** p. 140: the recursion `W_{12,t} = W₁₁^{t−1}W_{12,t−1} + W_{12,t−1}W₂₂^{t−1}` is
false for `t ≥ 3`; the correct one is `W_{12,t} = W₁₁W_{12,t−1} + W₁₂W₂₂^{t−1}`
(`eq_5_5_9_printed_false`, `eq_5_5_9`). p. 138: the envelope condition is the `t = 0` counterpart
of the second equation of (5.5.2), not of (5.5.1). The stability of `W₁₁` is not needed for
(5.5.13); only the instability of `W₂₂` and the invertibility of `V₁₁` are.
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology
open Miao.LinearQuadratic

variable {X U : Type*} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

/-! ### The first-order conditions (5.5.2) -/

omit [DecidableEq X] in
/-- LS, p. 138: at `F = (Q + B'PB)⁻¹B'PA` the Riccati operator (5.2.6) is
`R + A'P(A − BF)`. -/
theorem lag_ric_eq (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ)
    (P : Matrix X X ℝ) : ric 1 A B R Q P = R + Aᵀ * P * (A - B * gainF 1 A B Q P) := by
  simp only [ric, gainF, one_smul, one_pow, Matrix.mul_sub, Matrix.mul_assoc]
  abel

omit [DecidableEq X] in
/-- LS, (5.5.2), p. 138, and the envelope condition: if `P = ric(P)` (undiscounted) with
`Q + B'PB` invertible, then along the optimal path `x_{t+1} = (A − BF)x_t`, `u_t = −Fx_t`, with
`μ_t = Px_t`, the first-order conditions `Qu_t + B'μ_{t+1} = 0` and `μ_t = Rx_t + A'μ_{t+1}` hold
(at `t = 0` the second is the envelope condition `μ₀ = Rx₀ + A'μ₁`). -/
theorem eq_5_5_2 (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ)
    {P : Matrix X X ℝ} (hu : IsUnit (Q + (1 : ℝ) • (Bᵀ * P * B)).det)
    (hfix : ric 1 A B R Q P = P) (x : X → ℝ) :
    Q *ᵥ (-(gainF 1 A B Q P *ᵥ x)) + Bᵀ *ᵥ (P *ᵥ ((A - B * gainF 1 A B Q P) *ᵥ x)) = 0 ∧
      P *ᵥ x = R *ᵥ x + Aᵀ *ᵥ (P *ᵥ ((A - B * gainF 1 A B Q P) *ᵥ x)) := by
  have hstep : (A - B * gainF 1 A B Q P) *ᵥ x = A *ᵥ x + B *ᵥ (-(gainF 1 A B Q P *ᵥ x)) := by
    rw [sub_mulVec, mulVec_neg, ← mulVec_mulVec, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · have h := ((eq_5_4_1 A B Q hu x (-(gainF 1 A B Q P *ᵥ x))
      (P *ᵥ (A *ᵥ x + B *ᵥ (-(gainF 1 A B Q P *ᵥ x))))).2 ⟨rfl, rfl⟩).1
    rw [← smul_add, smul_eq_zero] at h
    rw [hstep]
    exact h.resolve_left two_ne_zero
  · conv_lhs => rw [← hfix, lag_ric_eq]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

/-! ### The matrices `L`, `N`, `M` -/

/-- LS, p. 139: `L = [[I, BQ⁻¹B'], [0, A']]`. -/
noncomputable def lagL (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ) :
    Matrix (X ⊕ X) (X ⊕ X) ℝ :=
  fromBlocks 1 (B * Q⁻¹ * Bᵀ) 0 Aᵀ

/-- LS, p. 139: `N = [[A, 0], [−R, I]]`. -/
def lagN (A R : Matrix X X ℝ) : Matrix (X ⊕ X) (X ⊕ X) ℝ :=
  fromBlocks A 0 (-R) 1

/-- LS, (5.5.4), p. 139:
`M = [[A + BQ⁻¹B'A'⁻¹R, −BQ⁻¹B'A'⁻¹], [−A'⁻¹R, A'⁻¹]]`. -/
noncomputable def lagM (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) : Matrix (X ⊕ X) (X ⊕ X) ℝ :=
  fromBlocks (A + B * Q⁻¹ * Bᵀ * (Aᵀ)⁻¹ * R) (-(B * Q⁻¹ * Bᵀ * (Aᵀ)⁻¹)) (-((Aᵀ)⁻¹ * R)) (Aᵀ)⁻¹

/-- LS, p. 138: with `Q` invertible, the first equation of (5.5.2) gives `u_t = −Q⁻¹B'μ_{t+1}`;
substituted into the transition, the system (5.5.2) becomes
`L(x_{t+1}, μ_{t+1}) = N(x_t, μ_t)`. -/
theorem eq_5_5_3_system (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    {Q : Matrix U U ℝ} (hQ : IsUnit Q.det) (x x' μ μ' : X → ℝ) (u : U → ℝ)
    (hx : x' = A *ᵥ x + B *ᵥ u) (hu : Q *ᵥ u + Bᵀ *ᵥ μ' = 0) (hμ : μ = R *ᵥ x + Aᵀ *ᵥ μ') :
    lagL A B Q *ᵥ Sum.elim x' μ' = lagN A R *ᵥ Sum.elim x μ := by
  have hu' : u = -((Q⁻¹ * Bᵀ) *ᵥ μ') := by
    have := congrArg (fun v => Q⁻¹ *ᵥ v) hu
    simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec, mulVec_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  simp only [lagL, lagN, fromBlocks_mulVec]
  congr 1
  · funext i
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, one_mulVec, zero_mulVec, add_zero]
    rw [hx, hu']
    simp only [mulVec_neg, ← mulVec_mulVec, Pi.add_apply, Pi.neg_apply]
    ring
  · funext i
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, one_mulVec, zero_mulVec, zero_add]
    rw [hμ]
    simp only [Pi.add_apply, neg_mulVec, Pi.neg_apply]
    ring

/-- LS, p. 139: `det L = det A`, so `L` has full rank iff `A` has. -/
theorem lag_det_L (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ) :
    (lagL A B Q).det = A.det := by
  rw [lagL, det_fromBlocks_zero₂₁, det_one, one_mul, det_transpose]

/-- LS, (5.5.4), p. 139: for invertible `A` and `Q`, `LM = N`, so `M = L⁻¹N`. -/
theorem eq_5_5_4 (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ)
    (hA : IsUnit A.det) :
    lagL A B Q * lagM A B R Q = lagN A R ∧ lagM A B R Q = (lagL A B Q)⁻¹ * lagN A R := by
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hLM : lagL A B Q * lagM A B R Q = lagN A R := by
    simp only [lagL, lagM, lagN, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, zero_add,
      Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hAt,
      mul_nonsing_inv _ hAt, neg_zero]
    congr 1 <;> abel
  refine ⟨hLM, ?_⟩
  have hL : IsUnit (lagL A B Q).det := by rwa [lag_det_L]
  rw [← hLM, nonsing_inv_mul_cancel_left _ _ hL]

/-! ### Symplecticity (5.5.5)–(5.5.6) -/

omit [Fintype X] [DecidableEq X] in
/-- `BQ⁻¹B'` is symmetric when `Q` is. -/
theorem lag_S_symm (B : Matrix X U ℝ) {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) :
    (B * Q⁻¹ * Bᵀ)ᵀ = B * Q⁻¹ * Bᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hQ,
    Matrix.mul_assoc]

/-- LS, (5.5.5), p. 139: for invertible `A`, invertible symmetric `Q` and symmetric `R`, the
matrix `M` of (5.5.4) is symplectic: `MJM' = J` with `J = [[0, −I], [I, 0]]`. -/
theorem eq_5_5_5 (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : Rᵀ = R)
    {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) (hA : IsUnit A.det) :
    lagM A B R Q ∈ symplecticGroup X ℝ := by
  rw [SymplecticGroup.mem_iff]
  have hS := lag_S_symm B hQ
  have hLJL : lagL A B Q * J X ℝ * (lagL A B Q)ᵀ = fromBlocks 0 (-A) Aᵀ 0 := by
    simp only [lagL, J, fromBlocks_transpose, fromBlocks_multiply, hS, transpose_one,
      transpose_zero, transpose_transpose, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, add_neg_cancel,
      neg_zero]
  have hNJN : lagN A R * J X ℝ * (lagN A R)ᵀ = fromBlocks 0 (-A) Aᵀ 0 := by
    simp only [lagN, J, fromBlocks_transpose, fromBlocks_multiply, hR, transpose_one,
      transpose_zero, transpose_neg, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_neg, neg_neg, add_zero, zero_add, neg_add_cancel, neg_zero]
  have hL : IsUnit (lagL A B Q).det := by rwa [lag_det_L]
  have hLt : IsUnit (lagL A B Q)ᵀ.det := by rwa [det_transpose]
  rw [(eq_5_5_4 A B R Q hA).2, transpose_mul, transpose_nonsing_inv]
  calc (lagL A B Q)⁻¹ * lagN A R * J X ℝ * ((lagN A R)ᵀ * ((lagL A B Q)ᵀ)⁻¹)
      = (lagL A B Q)⁻¹ * (lagN A R * J X ℝ * (lagN A R)ᵀ) * ((lagL A B Q)ᵀ)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (lagL A B Q)⁻¹ * (lagL A B Q * J X ℝ * (lagL A B Q)ᵀ) * ((lagL A B Q)ᵀ)⁻¹ := by
        rw [hNJN, hLJL]
    _ = J X ℝ := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv _ hLt, Matrix.mul_one]
        rw [nonsing_inv_mul_cancel_left _ _ hL]

variable {l K : Type*} [Fintype l] [DecidableEq l] [Field K]

omit [Fintype l] in
/-- LS, p. 139: `J⁻¹ = J' = −J`. -/
theorem symp_J_inv [Fintype l] : (J l K)⁻¹ = (J l K)ᵀ ∧ (J l K)ᵀ = -J l K :=
  ⟨by rw [J_inv, J_transpose], J_transpose l K⟩

/-- LS, (5.5.6), p. 139: for a symplectic `M`, `M' = J⁻¹M⁻¹J`. -/
theorem eq_5_5_6 {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ∈ symplecticGroup l K) :
    Mᵀ = (J l K)⁻¹ * M⁻¹ * J l K := by
  rw [SymplecticGroup.inv_eq_symplectic_inv M hM, J_inv]
  have hJ := J_squared l K
  calc Mᵀ = (J l K * J l K) * Mᵀ * (J l K * J l K) := by
        rw [hJ, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    _ = -J l K * (-J l K * Mᵀ * J l K) * J l K := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- LS, p. 139 (`M'` is similar to `M⁻¹`): a symplectic `M` and its inverse have the same
characteristic polynomial, `det(μI − M⁻¹) = det(μI − M)` for every `μ`. -/
theorem symp_det_inv {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ∈ symplecticGroup l K) (μ : K) :
    (μ • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M⁻¹).det = (μ • 1 - M).det := by
  have hJ : IsUnit (J l K) := (isUnit_iff_isUnit_det _).2 (isUnit_det_J l K)
  have hJd : IsUnit (J l K).det := isUnit_det_J l K
  have hMi : M⁻¹ = J l K * Mᵀ * (J l K)⁻¹ := by
    rw [eq_5_5_6 hM]
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hJd, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hJd, Matrix.mul_one]
  have hconj : μ • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M⁻¹ =
      J l K * (μ • 1 - Mᵀ) * (J l K)⁻¹ := by
    rw [hMi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      mul_nonsing_inv _ hJd]
  rw [hconj, det_conj hJ, ← det_transpose, transpose_sub, transpose_transpose, transpose_smul,
    transpose_one]

/-- LS, p. 140: the eigenvalues of a symplectic matrix occur in reciprocal pairs: if
`det(λI − M) = 0` then `λ ≠ 0` and `det(λ⁻¹I − M) = 0`. -/
theorem symp_reciprocal {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ∈ symplecticGroup l K) {lam : K}
    (h : (lam • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M).det = 0) :
    lam ≠ 0 ∧ (lam⁻¹ • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M).det = 0 := by
  have hdet := SymplecticGroup.det_eq_one hM
  have hMd : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have hl : lam ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_sub, det_neg, hdet, mul_one] at h
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h
  refine ⟨hl, ?_⟩
  rw [← symp_det_inv hM]
  have hfac : lam⁻¹ • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M⁻¹ =
      -(lam⁻¹ • M⁻¹) * (lam • 1 - M) := by
    rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hl, one_smul, Matrix.smul_mul, nonsing_inv_mul _ hMd, neg_sub]
  rw [hfac, det_mul, h, mul_zero]

/-- LS, p. 140, for the regulator: with `A` invertible, `Q` invertible symmetric and `R`
symmetric, every (complex) eigenvalue `λ` of `M` is nonzero and `λ⁻¹` is an eigenvalue too. -/
theorem eq_5_5_reciprocal (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : Rᵀ = R) {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) (hA : IsUnit A.det) {lam : ℂ}
    (h : (lam • (1 : Matrix (X ⊕ X) (X ⊕ X) ℂ) - (lagM A B R Q).map Complex.ofRealHom).det =
      0) :
    lam ≠ 0 ∧
      (lam⁻¹ • (1 : Matrix (X ⊕ X) (X ⊕ X) ℂ) - (lagM A B R Q).map Complex.ofRealHom).det = 0 :=
  symp_reciprocal (SymplecticGroup.map_mem (eq_5_5_5 A B hR hQ hA) Complex.ofRealHom) h

/-! ### Triangularisation (5.5.8)–(5.5.9) -/

omit [Fintype X] [DecidableEq X] in
/-- LS, (5.5.8), p. 140: if `V⁻¹MV = W`, i.e. `MV = VW`, then `MᵗV = VWᵗ`, so
`y_t = Mᵗy₀ = VWᵗV⁻¹y₀`. -/
theorem eq_5_5_8 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M V W : Matrix ι ι R} (hMV : M * V = V * W) (t : ℕ) : M ^ t * V = V * W ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Matrix.mul_assoc, hMV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      pow_succ]

/-- LS, p. 140 (corrected): the upper-right blocks `W_{12,t}` of the powers of a block upper
triangular matrix: `W_{12,0} = 0`, `W_{12,t+1} = W₁₁W_{12,t} + W₁₂W₂₂ᵗ`. -/
def w12 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (W11 W12 W22 : Matrix ι ι R) :
    ℕ → Matrix ι ι R
  | 0 => 0
  | t + 1 => W11 * w12 W11 W12 W22 t + W12 * W22 ^ t

omit [Fintype X] [DecidableEq X] in
/-- LS, (5.5.9), p. 140: `[[W₁₁, W₁₂], [0, W₂₂]]ᵗ = [[W₁₁ᵗ, W_{12,t}], [0, W₂₂ᵗ]]`, with
`W_{12,1} = W₁₂` and `W_{12,t} = W₁₁W_{12,t−1} + W₁₂W₂₂^{t−1}`. -/
theorem eq_5_5_9 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (W11 W12 W22 : Matrix ι ι R) (t : ℕ) :
    (fromBlocks W11 W12 0 W22) ^ t = fromBlocks (W11 ^ t) (w12 W11 W12 W22 t) 0 (W22 ^ t) ∧
      w12 W11 W12 W22 1 = W12 := by
  refine ⟨?_, by simp [w12]⟩
  induction t with
  | zero => simp [w12, fromBlocks_one]
  | succ t ih =>
    rw [pow_succ', ih, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, w12, pow_succ']

/-- LS, p. 140: the printed recursion `W_{12,t} = W₁₁^{t−1}W_{12,t−1} + W_{12,t−1}W₂₂^{t−1}` is
false: for the scalar blocks `W₁₁ = 2`, `W₁₂ = 1`, `W₂₂ = 3` it gives `W_{12,3} = 65`, while the
upper-right entry of `W³` is `19`. -/
theorem eq_5_5_9_printed_false :
    let W11 : Matrix (Fin 1) (Fin 1) ℝ := 2
    let W12 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W22 : Matrix (Fin 1) (Fin 1) ℝ := 3
    let b2 := W11 ^ 1 * W12 + W12 * W22 ^ 1
    let b3 := W11 ^ 2 * b2 + b2 * W22 ^ 2
    w12 W11 W12 W22 3 = 19 ∧ b3 = 65 ∧ b3 ≠ w12 W11 W12 W22 3 := by
  intro W11 W12 W22 b2 b3
  have h1 : w12 W11 W12 W22 3 = 19 := by
    simp only [w12, W11, W12, W22]
    norm_num
  have h2 : b3 = 65 := by
    simp only [b3, b2, W11, W12, W22]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.ofNat_apply] at this

/-! ### The invariant-subspace solution (5.5.10)–(5.5.13) -/

omit [DecidableEq X] in
/-- Powers of an unstable block: if `W₂₂⁻¹` is stable and `W₂₂ᵗz_t → 0`... the constant vector
`z` with `W₂₂ᵗz → 0` is zero (an unstable block forces its coordinate to vanish). -/
theorem lag_unstable_zero [DecidableEq X] {W22 : Matrix X X ℝ} (hW : IsUnit W22.det)
    (hWs : ls_Stable W22⁻¹) {z : X → ℝ} (hz : Tendsto (fun t => (W22 ^ t) *ᵥ z) atTop (𝓝 0)) :
    z = 0 := by
  obtain ⟨K, a, ha0, ha1, -, hK⟩ := hasGeomDecay_of_isStableMatrix _ hWs
  have hpow : ∀ t, (W22⁻¹) ^ t * W22 ^ t = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc W22⁻¹, nonsing_inv_mul _ hW,
        Matrix.one_mul, ih]
  have hz' : ∀ t, z = ((W22⁻¹) ^ t) *ᵥ ((W22 ^ t) *ᵥ z) := fun t => by
    rw [mulVec_mulVec, hpow, one_mulVec]
  have hlim : Tendsto (fun t => ((W22⁻¹) ^ t) *ᵥ ((W22 ^ t) *ᵥ z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => hK t _) ?_
    have h1 : Tendsto (fun t : ℕ => K * a ^ t) atTop (𝓝 (K * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul K
    have h2 : Tendsto (fun t => ‖(W22 ^ t) *ᵥ z‖) atTop (𝓝 0) := by
      simpa using hz.norm
    simpa using h1.mul h2
  have hc : Tendsto (fun _ : ℕ => z) atTop (𝓝 0) := hlim.congr fun t => (hz' t).symm
  exact tendsto_nhds_unique tendsto_const_nhds hc

omit [DecidableEq X] in
/-- LS, pp. 140–141, the stability argument: let `MV = VW` with `V = [[V₁₁, V₁₂], [V₂₁, V₂₂]]`
invertible, `W = [[W₁₁, W₁₂], [0, W₂₂]]` and every eigenvalue of `W₂₂` greater than one in
modulus. If `Mᵗy₀ → 0`, then `y*₂₀ = (V⁻¹y₀)₂ = 0`, so `y₀ = [V₁₁; V₂₁]y*₁₀` lies in the column
space of `[V₁₁; V₂₁]`. -/
theorem lag_stable_coord [DecidableEq X] {M : Matrix (X ⊕ X) (X ⊕ X) ℝ}
    {V11 V12 V21 V22 W11 W12 W22 : Matrix X X ℝ}
    (hV : IsUnit (fromBlocks V11 V12 V21 V22).det)
    (hMV : M * fromBlocks V11 V12 V21 V22 =
      fromBlocks V11 V12 V21 V22 * fromBlocks W11 W12 0 W22)
    (hW22 : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (W22.map Complex.ofRealHom)) μ →
      1 < ‖μ‖)
    {y : X ⊕ X → ℝ} (hy : Tendsto (fun t => (M ^ t) *ᵥ y) atTop (𝓝 0)) :
    ∃ z : X → ℝ, y = Sum.elim (V11 *ᵥ z) (V21 *ᵥ z) := by
  set V := fromBlocks V11 V12 V21 V22
  obtain ⟨hWu, hWs⟩ := isStableMatrix_inv W22 hW22
  set zs := V⁻¹ *ᵥ y
  have hconj : ∀ t, V⁻¹ * M ^ t = (fromBlocks W11 W12 0 W22) ^ t * V⁻¹ := by
    intro t
    have h := eq_5_5_8 hMV t
    calc V⁻¹ * M ^ t = V⁻¹ * (M ^ t * V) * V⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hV, Matrix.mul_one]
      _ = (fromBlocks W11 W12 0 W22) ^ t * V⁻¹ := by
          rw [h, nonsing_inv_mul_cancel_left _ _ hV]
  have hcomp : ∀ t, (V⁻¹ *ᵥ ((M ^ t) *ᵥ y)) ∘ Sum.inr = (W22 ^ t) *ᵥ (zs ∘ Sum.inr) := by
    intro t
    rw [mulVec_mulVec, hconj t, ← mulVec_mulVec, (eq_5_5_9 W11 W12 W22 t).1, fromBlocks_mulVec]
    simp only [zero_mulVec, zero_add, Sum.elim_comp_inr]
    rfl
  have hlim : Tendsto (fun t => (V⁻¹ *ᵥ ((M ^ t) *ᵥ y)) ∘ Sum.inr) atTop (𝓝 0) := by
    have h := ls_tendsto_mulVec_zero V⁻¹ hy
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 h (Sum.inr i)
  simp only [hcomp] at hlim
  have h0 := lag_unstable_zero hWu hWs hlim
  refine ⟨zs ∘ Sum.inl, ?_⟩
  have hy' : y = V *ᵥ zs := by rw [mulVec_mulVec, mul_nonsing_inv _ hV, one_mulVec]
  rw [hy', fromBlocks_mulVec, h0]
  simp only [mulVec_zero, add_zero]

omit [DecidableEq X] in
/-- **The invariant-subspace solution** (LS, pp. 140–141, (5.5.10)–(5.5.13); beyond the text in
the strength proved, decision 5). Let `MV = VW` with `V` invertible, `W` block upper
triangular, every eigenvalue of `W₂₂` greater than one in modulus, and `V₁₁` invertible. If `M`
maps the graph of `P` into itself, `M(x, Px) = (Γx, PΓx)` with `Γ` stable, then
`P = V₂₁V₁₁⁻¹`, and the stable set `{y₀ : Mᵗy₀ → 0}` is exactly the graph `{(x, Px)}`. -/
theorem lag_stable_graph [DecidableEq X] {M : Matrix (X ⊕ X) (X ⊕ X) ℝ}
    {V11 V12 V21 V22 W11 W12 W22 : Matrix X X ℝ}
    (hV : IsUnit (fromBlocks V11 V12 V21 V22).det)
    (hMV : M * fromBlocks V11 V12 V21 V22 =
      fromBlocks V11 V12 V21 V22 * fromBlocks W11 W12 0 W22)
    (hW22 : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (W22.map Complex.ofRealHom)) μ →
      1 < ‖μ‖)
    (hV11 : IsUnit V11.det) {P Γ : Matrix X X ℝ} (hΓ : ls_Stable Γ)
    (hinv : ∀ x, M *ᵥ Sum.elim x (P *ᵥ x) = Sum.elim (Γ *ᵥ x) (P *ᵥ (Γ *ᵥ x))) :
    P = V21 * V11⁻¹ ∧ ∀ y : X ⊕ X → ℝ,
      Tendsto (fun t => (M ^ t) *ᵥ y) atTop (𝓝 0) ↔ ∃ x, y = Sum.elim x (P *ᵥ x) := by
  have hpath : ∀ x t, (M ^ t) *ᵥ Sum.elim x (P *ᵥ x) =
      Sum.elim ((Γ ^ t) *ᵥ x) (P *ᵥ ((Γ ^ t) *ᵥ x)) := by
    intro x t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, hinv, mulVec_mulVec, ← pow_succ']
  have hgraph : ∀ x, Tendsto (fun t => (M ^ t) *ᵥ Sum.elim x (P *ᵥ x)) atTop (𝓝 0) := by
    intro x
    simp only [hpath]
    have h1 := (ls_stable_iff_tendsto Γ).1 hΓ x
    have h2 := ls_tendsto_mulVec_zero P h1
    refine tendsto_pi_nhds.2 fun i => ?_
    cases i with
    | inl i => simpa using tendsto_pi_nhds.1 h1 i
    | inr i => simpa using tendsto_pi_nhds.1 h2 i
  have hP : P = V21 * V11⁻¹ := by
    have hx : ∀ x, P *ᵥ x = (V21 * V11⁻¹) *ᵥ x := by
      intro x
      obtain ⟨z, hz⟩ := lag_stable_coord hV hMV hW22 (hgraph x)
      have h1 : x = V11 *ᵥ z := funext fun i => by simpa using congrFun hz (Sum.inl i)
      have h2 : P *ᵥ x = V21 *ᵥ z := by
        have := congrFun hz
        exact funext fun i => by simpa using this (Sum.inr i)
      rw [h2, h1, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hV11, Matrix.mul_one]
    ext i j
    have := congrFun (hx (Pi.single j 1)) i
    simpa [mulVec_single_one] using this
  refine ⟨hP, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := lag_stable_coord hV hMV hW22 hy
    refine ⟨V11 *ᵥ z, ?_⟩
    rw [hP, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hV11, Matrix.mul_one]
  · rintro ⟨x, rfl⟩
    exact hgraph x

omit [DecidableEq X] in
/-- LS, (5.5.10)–(5.5.12), p. 141: write `V⁻¹ = [[V¹¹, V¹²], [V²¹, V²²]]`. Since
`V²¹V₁₁ + V²²V₂₁ = 0` (the second row block of `V⁻¹V = I`), for invertible `V²²` and `V₁₁`:
`−(V²²)⁻¹V²¹ = V₂₁V₁₁⁻¹`, and `y*₂₀ = V²¹x₀ + V²²μ₀ = 0` iff `μ₀ = V₂₁V₁₁⁻¹x₀`. -/
theorem eq_5_5_12_identity [DecidableEq X] {V11 V12 V21 V22 Vi11 Vi12 Vi21 Vi22 : Matrix X X ℝ}
    (hVV : fromBlocks Vi11 Vi12 Vi21 Vi22 * fromBlocks V11 V12 V21 V22 = 1)
    (hV11 : IsUnit V11.det) (hVi22 : IsUnit Vi22.det) :
    -(Vi22⁻¹ * Vi21) = V21 * V11⁻¹ ∧
      ∀ x μ : X → ℝ, Vi21 *ᵥ x + Vi22 *ᵥ μ = 0 ↔ μ = (V21 * V11⁻¹) *ᵥ x := by
  have h21 : Vi21 * V11 + Vi22 * V21 = 0 := by
    have := congrArg Matrix.toBlocks₂₁ hVV
    rwa [fromBlocks_multiply, toBlocks_fromBlocks₂₁, ← fromBlocks_one, toBlocks_fromBlocks₂₁]
      at this
  have hid : -(Vi22⁻¹ * Vi21) = V21 * V11⁻¹ := by
    have e : Vi21 = -(Vi22 * V21) * V11⁻¹ := by
      rw [← eq_neg_of_add_eq_zero_left h21, Matrix.mul_assoc, mul_nonsing_inv _ hV11,
        Matrix.mul_one]
    rw [e, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hVi22, Matrix.one_mul]
  refine ⟨hid, fun x μ => ?_⟩
  rw [← hid]
  constructor
  · intro h
    have := congrArg (fun v => Vi22⁻¹ *ᵥ v) h
    simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hVi22, one_mulVec,
      mulVec_zero] at this
    rw [neg_mulVec]
    exact eq_neg_of_add_eq_zero_right this
  · intro h
    rw [h, mulVec_mulVec, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv _ hVi22,
      Matrix.one_mul, neg_mulVec, add_neg_cancel]

/-- LS, p. 141, for the regulator: if `P = ric(P)` (undiscounted) with `Q ≻ 0`, `P ⪰ 0` and `A`
invertible, `M` maps the graph of `P` into itself with restriction the optimal closed loop:
`M(x, Px) = ((A − BF)x, P(A − BF)x)`. -/
theorem lag_M_graph (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix X X ℝ} (hP : P.PosSemidef)
    (hA : IsUnit A.det) (hfix : ric 1 A B R Q P = P) (x : X → ℝ) :
    lagM A B R Q *ᵥ Sum.elim x (P *ᵥ x) =
      Sum.elim ((A - B * gainF 1 A B Q P) *ᵥ x) (P *ᵥ ((A - B * gainF 1 A B Q P) *ᵥ x)) := by
  set F := gainF 1 A B Q P
  have hQu : IsUnit Q.det := (isUnit_iff_isUnit_det _).1 hQ.isUnit
  have hG : IsUnit (Q + (1 : ℝ) • (Bᵀ * P * B)).det := by
    have := (lqp 1 A B (0 : Matrix X Unit ℝ) R Q).G_posDef hQ hP zero_le_one
    exact (isUnit_iff_isUnit_det _).1 this.isUnit
  have hG1 : IsUnit (Q + Bᵀ * P * B).det := by simpa only [one_smul] using hG
  have hGF : (Q + (1 : ℝ) • (Bᵀ * P * B)) * F = Bᵀ * P * A := by
    simp only [F, gainF, one_smul]
    rw [show (Q + Bᵀ * P * B)⁻¹ * Bᵀ * P * A = (Q + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) by
      simp only [Matrix.mul_assoc], mul_nonsing_inv_cancel_left _ _ hG1]
  have hBPA : Bᵀ * P * A = Q * F + Bᵀ * P * B * F := by
    rw [← hGF, one_smul, Matrix.add_mul]
  have hfirst : (A - B * F) + B * Q⁻¹ * Bᵀ * P * (A - B * F) = A := by
    have e : B * Q⁻¹ * Bᵀ * P * (A - B * F) = B * F := by
      rw [Matrix.mul_sub]
      have : B * Q⁻¹ * Bᵀ * P * A = B * F + B * Q⁻¹ * Bᵀ * P * B * F := by
        rw [show B * Q⁻¹ * Bᵀ * P * A = B * Q⁻¹ * (Bᵀ * P * A) by simp only [Matrix.mul_assoc],
          hBPA, Matrix.mul_add, ← Matrix.mul_assoc (B * Q⁻¹) Q, Matrix.mul_assoc B Q⁻¹ Q,
          nonsing_inv_mul _ hQu, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      rw [this]
      simp only [Matrix.mul_assoc]
      abel
    rw [e]
    abel
  have hsecond : Aᵀ * P * (A - B * F) = P - R := by
    have h := lag_ric_eq A B R Q P
    rw [hfix] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact h.symm
  have hLy : lagL A B Q *ᵥ Sum.elim ((A - B * F) *ᵥ x) (P *ᵥ ((A - B * F) *ᵥ x)) =
      lagN A R *ᵥ Sum.elim x (P *ᵥ x) := by
    simp only [lagL, lagN, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      one_mulVec, zero_mulVec, zero_add, add_zero]
    congr 1
    · rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hfirst]
    · rw [mulVec_mulVec, mulVec_mulVec, hsecond, sub_mulVec, neg_mulVec]
      abel
  have hL : IsUnit (lagL A B Q).det := by rwa [lag_det_L]
  calc lagM A B R Q *ᵥ Sum.elim x (P *ᵥ x)
      = ((lagL A B Q)⁻¹ * lagN A R) *ᵥ Sum.elim x (P *ᵥ x) := by
        rw [← (eq_5_5_4 A B R Q hA).2]
    _ = (lagL A B Q)⁻¹ *ᵥ (lagL A B Q *ᵥ
          Sum.elim ((A - B * F) *ᵥ x) (P *ᵥ ((A - B * F) *ᵥ x))) := by
        rw [← mulVec_mulVec, hLy]
    _ = _ := by rw [mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec]

/-- LS, (5.5.13), p. 141: for the undiscounted regulator with `A` invertible, `R ≻ 0`, `Q ≻ 0`
and `(A, B)` stabilizable, let `MV = VW` be a triangularisation of `M` with `W` block upper
triangular, every eigenvalue of `W₂₂` outside the unit circle and `V₁₁` invertible (the Schur
or eigenvalue decompositions). Then the unique positive semidefinite solution of the Riccati
equation (5.2.6) is `P = V₂₁V₁₁⁻¹`, and the stable solutions of (5.5.3) are exactly those with
`μ_t = Px_t`. -/
theorem eq_5_5_13 [Nonempty X] (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (hA : IsUnit A.det)
    (hstab : ls_Stabilizable A B) {V11 V12 V21 V22 W11 W12 W22 : Matrix X X ℝ}
    (hV : IsUnit (fromBlocks V11 V12 V21 V22).det)
    (hMV : lagM A B R Q * fromBlocks V11 V12 V21 V22 =
      fromBlocks V11 V12 V21 V22 * fromBlocks W11 W12 0 W22)
    (hW22 : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (W22.map Complex.ofRealHom)) μ →
      1 < ‖μ‖)
    (hV11 : IsUnit V11.det) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric 1 A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric 1 A B R Q P' = P' → P' = P) ∧
      P = V21 * V11⁻¹ ∧ ∀ y : X ⊕ X → ℝ,
        Tendsto (fun t => (lagM A B R Q ^ t) *ᵥ y) atTop (𝓝 0) ↔
          ∃ x, y = Sum.elim x (P *ᵥ x) := by
  obtain ⟨P, hP, hfix, huniq, -, -, hst⟩ := eq_5_2_7 A B hR hQ hstab
  obtain ⟨hPV, hset⟩ := lag_stable_graph hV hMV hW22 hV11 hst
    (lag_M_graph A B R hQ hP hA hfix)
  exact ⟨P, hP, hfix, huniq, hPV, hset⟩

/-- A `1 × 1` real matrix `c • 1` has the single eigenvalue `c` (complexified). -/
theorem lag_eigen_scalar {c : ℝ} {μ : ℂ}
    (h : Module.End.HasEigenvalue (Matrix.toLin'
      ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofRealHom)) μ) : μ = c := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv.2
    funext i
    fin_cases i
    exact h0
  have := congrFun (Module.End.mem_eigenspace_iff.1 hv.1) 0
  simp [Matrix.toLin'_apply, mulVec, dotProduct] at this
  exact (this.resolve_right hv0).symm

/-- **The scalar instance** of (5.5.13) (LS, §5.5): for `A = B = Q = R = 1` (`n = k = 1`),
`M = [[2, −1], [−1, 1]]`, its eigenvalues are `φ⁻²` and `φ²` (`φ` the golden ratio), and with
`V = [[1, 1], [φ, −φ⁻¹]]`, `W₁₁ = 2 − φ = φ⁻²`, `W₂₂ = φ + 1 = φ²`, every hypothesis of
`eq_5_5_13` holds; the Riccati solution is `P = V₂₁V₁₁⁻¹ = φ`. -/
theorem lag_example :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsUnit (fromBlocks I1 I1 (φ • I1) (-(φ⁻¹) • I1)).det ∧
      lagM I1 I1 I1 I1 * fromBlocks I1 I1 (φ • I1) (-(φ⁻¹) • I1) =
        fromBlocks I1 I1 (φ • I1) (-(φ⁻¹) • I1) * fromBlocks ((2 - φ) • I1) 0 0 ((φ + 1) • I1) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' (((φ + 1) • I1).map Complex.ofRealHom)) μ → 1 < ‖μ‖) ∧
      ls_Stabilizable I1 I1 ∧ ric 1 I1 I1 I1 I1 (φ • I1) = φ • I1 := by
  intro φ I1
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ : φ ^ 2 = φ + 1 := by simp only [φ]; nlinarith
  have hφ1 : 1 < φ := by simp only [φ]; linarith
  have hφ0 : φ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero, det_fromBlocks_one₁₁]
    simp [I1]
    field_simp
    nlinarith
  · simp only [lagM, I1, transpose_one, inv_one, fromBlocks_multiply]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> nlinarith
  · intro μ hμ
    rw [lag_eigen_scalar hμ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  · refine ⟨-1, ?_⟩
    rw [ls_Stable]
    intro μ hμ
    have h0 : (I1 + I1 * -1) = (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [I1]
    rw [h0] at hμ
    rw [lag_eigen_scalar hμ]
    simp
  · simp only [ric, I1, one_smul, one_pow, transpose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    fin_cases i
    fin_cases j
    have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + φ • 1)⁻¹ = (1 + φ)⁻¹ • 1 := by
      apply Matrix.inv_eq_left_inv
      ext i j
      fin_cases i
      fin_cases j
      simp
      field_simp
    simp [hinv]
    field_simp
    nlinarith

end LS.LinearQuadraticDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Kalman filter again

Ljungqvist and Sargent (LS), §5.6, pp. 142–143.

The filter of Chapter 2 (`LS.TimeSeries`: `kal_gain`, `kal_joseph`, `kal_Sigma`, and the
stacked system `kal_sys` with `R = DD'`) is restated in the notation of §5.6 and matched with the
regulator's Riccati recursion (5.2.7).

* (5.6.2) and (5.6.4): `x̂_{t+1} = (A − K_tG)x̂_t + K_ty_t = Ax̂_t + K_ta_t`, `y_t = Gx̂_t + a_t`
  (`eq_5_6_2`, `eq_5_6_4`).
* (5.6.3): the gain and the Riccati equation for `Σ_t` (`eq_5_6_3a`, `eq_5_6_3b`); the
  innovation `a_t = G(x_t − x̂_t) + v_t` (`eq_5_6_innov`) and its covariance (5.6.5)
  `Ea_ta_t' = GΣ_tG' + R` (`eq_5_6_5`).
* Duality (p. 143): (5.6.3b) is the regulator recursion (5.2.7a) with
  `(A, B, R, Q) ↦ (A', G', CC', R)`, and the Kalman gain is the transposed regulator gain
  (`kalman_dual`); hence `Σ_t = ric_{A',G',CC',R}ᵗ(Σ₀)` (`kalman_dual_iterate`).

**Corrections.** (5.6.3b) prints the last factor as `GΣ_tA`; it is `GΣ_tA'` (the printed form is
not even conformable unless `n = m`, and then it is a different matrix:
`eq_5_6_3b_printed_false`).
-/

namespace LS.LinearQuadraticDP

open Matrix MeasureTheory
open Miao.PartialInformation LS.TimeSeries

variable {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ω : Type*}

omit [DecidableEq p] [DecidableEq q] in
/-- LS, (5.6.2) and (5.6.4a), p. 142: the filter `x̂_{t+1} = E[x_{t+1} | yᵗ]` of the stacked
system satisfies `x̂_{t+1} = (A − K_tG)x̂_t + K_ty_t` with the gain (5.6.3a). -/
theorem eq_5_6_2 (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef) (hR : (D * Dᵀ).PosDef)
    (y : ℕ → Ω → m → ℝ) (u : ℕ → Ω → Empty → ℝ) (t : ℕ) (ω : Ω) :
    (kal_sys A C G D xh0 S0).xpred y 0 u (t + 1) ω =
      (A - kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t) * G) *ᵥ
          (kal_sys A C G D xh0 S0).xpred y 0 u t ω +
        kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t) *ᵥ y t ω := by
  obtain ⟨h1, h2⟩ := eq_2_8_1 A C G D xh0 hS0 hR y u t
  have e1 := congrFun h1 ω
  have e2 := congrFun h2 ω
  simp only [kf_app, Pi.add_apply] at e1 e2
  rw [e1, e2, sub_mulVec, mulVec_add, ← mulVec_mulVec]
  abel

omit [DecidableEq p] [DecidableEq q] in
/-- LS, (5.6.4), p. 143: the innovation representation `x̂_{t+1} = Ax̂_t + K_ta_t`,
`y_t = Gx̂_t + a_t`, with `a_t = y_t − Gx̂_t`. -/
theorem eq_5_6_4 (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef) (hR : (D * Dᵀ).PosDef)
    (y : ℕ → Ω → m → ℝ) (u : ℕ → Ω → Empty → ℝ) (t : ℕ) :
    (kal_sys A C G D xh0 S0).xpred y 0 u (t + 1) =
        kf_app A ((kal_sys A C G D xh0 S0).xpred y 0 u t) +
          kf_app (kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t))
            ((kal_sys A C G D xh0 S0).innov y 0 u t) ∧
      y t = kf_app G ((kal_sys A C G D xh0 S0).xpred y 0 u t) +
        (kal_sys A C G D xh0 S0).innov y 0 u t :=
  eq_2_8_1 A C G D xh0 hS0 hR y u t

omit [DecidableEq n] in
/-- LS, (5.6.3a), p. 143: the Kalman gain `K_t = AΣ_tG'(GΣ_tG' + R)⁻¹`. -/
theorem eq_5_6_3a (A : Matrix n n ℝ) (G : Matrix m n ℝ) (R S : Matrix _ _ ℝ) :
    kal_gain A G R S = A * S * Gᵀ * (G * S * Gᵀ + R)⁻¹ := rfl

omit [DecidableEq n] [DecidableEq p] [DecidableEq q] in
/-- LS, (5.6.3b), p. 143 (corrected): at the Kalman gain the covariance recursion is the Riccati
equation `Σ_{t+1} = AΣ_tA' + CC' − AΣ_tG'(GΣ_tG' + R)⁻¹GΣ_tA'`, for `R` positive definite and
`Σ₀` positive semidefinite. -/
theorem eq_5_6_3b (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    {R S0 : Matrix _ _ ℝ} (hS0 : S0.PosSemidef) (hR : R.PosDef) (t : ℕ) :
    kal_Sigma A C G R S0 (t + 1) =
      A * kal_Sigma A C G R S0 t * Aᵀ + C * Cᵀ -
        A * kal_Sigma A C G R S0 t * Gᵀ * (G * kal_Sigma A C G R S0 t * Gᵀ + R)⁻¹ * G *
          kal_Sigma A C G R S0 t * Aᵀ := by
  have hS := kal_Sigma_posSemidef A C G hS0 hR.posSemidef t
  have hSs : (kal_Sigma A C G R S0 t)ᵀ = kal_Sigma A C G R S0 t := by
    exact (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hS).1
  have hRs : Rᵀ = R :=
    (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hR).1
  have hOm := (isUnit_iff_isUnit_det _).1 (kal_Om_posDef A C G hS0 hR t).isUnit
  exact eq_2_7_15 hSs hRs hOm

/-- LS, (5.6.3b), p. 143: the printed last factor `GΣ_tA` (in place of `GΣ_tA'`) is wrong even
when it is conformable: for `n = m = 2`, `A = [[0, 1], [0, 0]]`, `Σ = G = I`, `R = 0`, the
printed correction term `AΣG'(GΣG' + R)⁻¹GΣA = A²` differs from `AΣG'(GΣG' + R)⁻¹GΣA' = AA'`. -/
theorem eq_5_6_3b_printed_false :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 0
    A * S * Gᵀ * (G * S * Gᵀ + R)⁻¹ * G * S * A ≠ A * S * Gᵀ * (G * S * Gᵀ + R)⁻¹ * G * S * Aᵀ := by
  intro A S G R
  simp only [A, S, G, R, transpose_one, Matrix.mul_one, add_zero, inv_one]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- LS, p. 143: subtracting (5.6.4b) from (5.6.1b), `a_t = y_t − Gx̂_t = G(x_t − x̂_t) + v_t`. -/
theorem eq_5_6_innov (G : Matrix m n ℝ) (x xh : n → ℝ) (v : m → ℝ) :
    (G *ᵥ x + v) - G *ᵥ xh = G *ᵥ (x - xh) + v := by
  rw [mulVec_sub]
  abel

/-- LS, (5.6.5), p. 143: under the assumptions of §5.6 (second-moment form: `x₀` has mean `x̂₀`
and covariance `Σ₀`, the shocks `(w_t, ṽ_t)` are white noise uncorrelated with `x₀`,
`R = DD' ≻ 0`), the innovation covariance is `Ea_ta_t' = GΣ_tG' + R`. -/
theorem eq_5_6_5 {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix n n ℝ} {C : Matrix n p ℝ} {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ}
    {S0 : Matrix n n ℝ} {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ}
    (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) (t : ℕ) :
    var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t) ((kal_sys A C G D xh0 S0).innov y 0 u t) =
      G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ :=
  (kal_innov_orth u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR).2 t

omit [DecidableEq n] [DecidableEq p] [DecidableEq q] in
/-- **Duality** (LS, p. 143): with the transposition `(A, B, R, Q) ↦ (A', G', CC', R)` the
Riccati recursion (5.6.3b) is the regulator recursion (5.2.7a):
`AΣA' + CC' − AΣG'(GΣG' + R)⁻¹GΣA' = ric_{A',G',CC',R}(Σ)`, and for symmetric `Σ`, `R` the
Kalman gain (5.6.3a) is the transposed regulator gain, `K = (F_{A',G',R}(Σ))'`. -/
theorem kalman_dual (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    {R S : Matrix _ _ ℝ} (hS : Sᵀ = S) (hR : Rᵀ = R) :
    A * S * Aᵀ + C * Cᵀ - A * S * Gᵀ * (G * S * Gᵀ + R)⁻¹ * G * S * Aᵀ =
        ric 1 Aᵀ Gᵀ (C * Cᵀ) R S ∧
      kal_gain A G R S = (gainF 1 Aᵀ Gᵀ R S)ᵀ := by
  have hadd : R + G * S * Gᵀ = G * S * Gᵀ + R := add_comm _ _
  refine ⟨?_, ?_⟩
  · simp only [ric, one_smul, one_pow, transpose_transpose, hadd]
    abel
  · simp only [gainF, one_smul, transpose_transpose, transpose_mul, transpose_nonsing_inv,
      transpose_add, hS, hR, Matrix.mul_assoc]
    rw [kal_gain, add_comm R]
    simp only [Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq p] [DecidableEq q] in
/-- LS, p. 143 ("with the judicious use of matrix transposition"): for `R ≻ 0` and `Σ₀ ⪰ 0`
the filter covariances are the regulator iterates of the dual problem:
`Σ_t = (ric_{A',G',CC',R})ᵗ(Σ₀)`. -/
theorem kalman_dual_iterate (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    {R S0 : Matrix _ _ ℝ} (hS0 : S0.PosSemidef) (hR : R.PosDef) (t : ℕ) :
    kal_Sigma A C G R S0 t = (ric 1 Aᵀ Gᵀ (C * Cᵀ) R)^[t] S0 := by
  have hRs : Rᵀ = R :=
    (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hR).1
  induction t with
  | zero => rfl
  | succ t ih =>
    have hS := kal_Sigma_posSemidef A C G hS0 hR.posSemidef t
    have hSs : (kal_Sigma A C G R S0 t)ᵀ = kal_Sigma A C G R S0 t := by
      exact (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hS).1
    rw [Function.iterate_succ_apply', ← ih, eq_5_6_3b A C G hS0 hR t,
      (kalman_dual A C G hSs hRs).1]

end LS.LinearQuadraticDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Matrix formulas (Appendix A of Chapter 5)

Ljungqvist and Sargent (LS), Chapter 5, Appendix A, p. 144, and footnote 1, p. 130.

* The differentiation rules: `∂(a'x)/∂x = a`, `∂(x'Ax)/∂x = (A + A')x`, `∂(y'Bz)/∂y = Bz`,
  `∂(y'Bz)/∂z = B'y` (through Heer and Maußner's gradients, `appA_grad_linear`,
  `appA_grad_quad`, `appA_grad_bilinear_y`, `appA_grad_bilinear_z`); the Hessian
  `∂²(x'Ax)/∂x∂x' = A + A'` (`appA_hessian`); and the matrix derivatives `∂(x'Ax)/∂A = xx'`,
  `∂(y'Bz)/∂B = yz'`, entry by entry (`appA_deriv_A`, `appA_deriv_B`).
* The discrete Sylvester equation `A'VD + C = V` has a unique solution for every `C` iff
  `λᵢδⱼ ≠ 1` for all eigenvalues `λᵢ` of `A` and `δⱼ` of `D` (`appA_sylvester`, through Heer and
  Maußner's spectral solvability theorem), and so does the discrete Lyapunov equation
  `A'VA + C = V` iff `λᵢλⱼ ≠ 1` (`appA_lyapunov`).

**Departure.** The Sylvester criterion is proved for invertible `D` (and the Lyapunov one for
invertible `A`), over `ℂ` (the eigenvalues of real matrices are complex in general).
-/

namespace LS.LinearQuadraticDP

open Matrix

/-! ### Differentiation rules -/

/-- LS, Appendix A, p. 144: `∂(a'x)/∂x = a`. -/
theorem appA_grad_linear {n : ℕ} (a x : Fin n → ℝ) :
    HasFDerivAt (fun x => a ⬝ᵥ x) (HM.LinearAlgebra.gradCLM a) x :=
  HM.LinearAlgebra.eq_12_23 a x

/-- LS, Appendix A, p. 144 and footnote 1, p. 130: `∂(x'Ax)/∂x = (A + A')x`. -/
theorem appA_grad_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x => x ⬝ᵥ (A *ᵥ x)) (HM.LinearAlgebra.gradCLM ((A + Aᵀ) *ᵥ x)) x :=
  (HM.LinearAlgebra.eq_12_27 A x).1

/-- LS, Appendix A, p. 144 and footnote 1, p. 130: `∂(y'Bz)/∂y = Bz`. -/
theorem appA_grad_bilinear_y {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (z : Fin n → ℝ) :
    HasFDerivAt (fun y => y ⬝ᵥ (B *ᵥ z)) (HM.LinearAlgebra.gradCLM (B *ᵥ z)) y :=
  HM.LinearAlgebra.eq_12_25b y B z

/-- LS, Appendix A, p. 144 and footnote 1, p. 130: `∂(y'Bz)/∂z = B'y`. -/
theorem appA_grad_bilinear_z {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (z : Fin n → ℝ) :
    HasFDerivAt (fun z => y ⬝ᵥ (B *ᵥ z)) (HM.LinearAlgebra.gradCLM (Bᵀ *ᵥ y)) z :=
  HM.LinearAlgebra.eq_12_25a y B z

/-- LS, Appendix A, p. 144: `∂²(x'Ax)/∂x∂x' = A + A'`: the gradient map `x ↦ (A + A')x` has
derivative `A + A'` everywhere. -/
theorem appA_hessian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x => (A + Aᵀ) *ᵥ x)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A + Aᵀ))) x :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A + Aᵀ))).hasFDerivAt

/-- LS, Appendix A, p. 144: `∂(x'Ax)/∂A = xx'`, entry by entry: the derivative of
`s ↦ x'(A + sEᵢⱼ)x` is `xᵢxⱼ`. -/
theorem appA_deriv_A {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => x ⬝ᵥ ((A + s • Matrix.single i j 1) *ᵥ x)) (x i * x j) 0 := by
  have h : (fun s : ℝ => x ⬝ᵥ ((A + s • Matrix.single i j 1) *ᵥ x)) =
      fun s => x ⬝ᵥ (A *ᵥ x) + s * (x i * x j) := by
    funext s
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x i * x j)).const_add (x ⬝ᵥ (A *ᵥ x))

/-- LS, Appendix A, p. 144: `∂(y'Bz)/∂B = yz'`, entry by entry: the derivative of
`s ↦ y'(B + sEᵢⱼ)z` is `yᵢzⱼ`. -/
theorem appA_deriv_B {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (z : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s : ℝ => y ⬝ᵥ ((B + s • Matrix.single i j 1) *ᵥ z)) (y i * z j) 0 := by
  have h : (fun s : ℝ => y ⬝ᵥ ((B + s • Matrix.single i j 1) *ᵥ z)) =
      fun s => y ⬝ᵥ (B *ᵥ z) + s * (y i * z j) := by
    funext s
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y i * z j)).const_add (y ⬝ᵥ (B *ᵥ z))

/-! ### Discrete Lyapunov and Sylvester equations -/

/-- The eigenvalues of `D⁻¹` are the inverses of those of `D`: for invertible `D` and `μ ≠ 0`,
`det(μI − D⁻¹) = 0` iff `det(μ⁻¹I − D) = 0`; and `0` is not an eigenvalue of `D⁻¹`. -/
theorem appA_inv_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {D : Matrix ι ι K} (hD : IsUnit D.det) (μ : K) :
    (μ • (1 : Matrix ι ι K) - D⁻¹).det = 0 ↔ μ ≠ 0 ∧ (μ⁻¹ • (1 : Matrix ι ι K) - D).det = 0 := by
  have hDi : IsUnit D⁻¹.det := by rw [det_nonsing_inv]; exact hD.ringInverse
  by_cases hμ : μ = 0
  · subst hμ
    simp only [zero_smul, zero_sub, det_neg, ne_eq, not_true_eq_false, false_and, iff_false]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hDi.ne_zero
  · have hfac : μ • (1 : Matrix ι ι K) - D⁻¹ = -(μ • D⁻¹) * (μ⁻¹ • 1 - D) := by
      rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, mul_inv_cancel₀ hμ, one_smul, Matrix.smul_mul, nonsing_inv_mul _ hD, neg_sub]
    have hne : (-(μ • D⁻¹)).det ≠ 0 := by
      rw [det_neg, det_smul]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (mul_ne_zero (pow_ne_zero _ hμ) hDi.ne_zero)
    rw [hfac, det_mul]
    simp only [mul_eq_zero, hne, false_or, ne_eq, hμ, not_false_eq_true, true_and]

/-- LS, Appendix A, p. 144: the discrete Sylvester equation `A'VD + C = V` has a unique solution
`V` for every `C` iff the eigenvalues `λᵢ` of `A` and `δⱼ` of `D` satisfy `λᵢδⱼ ≠ 1` (for
invertible `D`; complex matrices). -/
theorem appA_sylvester {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {D : Matrix (Fin k) (Fin k) ℂ}
    (hD : IsUnit D.det) :
    Function.Bijective (fun V : Matrix (Fin n) (Fin k) ℂ => V - Aᵀ * V * D) ↔
      ∀ lam del : ℂ, (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 →
        (del • (1 : Matrix (Fin k) (Fin k) ℂ) - D).det = 0 → lam * del ≠ 1 := by
  have hcomp : (HM.PerturbationSolutions.sylOp Aᵀ D⁻¹ : Matrix (Fin n) (Fin k) ℂ → _) =
      (fun W => W * D⁻¹) ∘ fun V => V - Aᵀ * V * D := by
    funext V
    change V * D⁻¹ - Aᵀ * V = (V - Aᵀ * V * D) * D⁻¹
    rw [Matrix.sub_mul, Matrix.mul_assoc (Aᵀ * V), mul_nonsing_inv _ hD, Matrix.mul_one]
  have hright : Function.Bijective fun W : Matrix (Fin n) (Fin k) ℂ => W * D⁻¹ := by
    refine ⟨fun W W' h => ?_, fun W => ⟨W * D, ?_⟩⟩
    · have := congrArg (· * D) h
      simpa only [Matrix.mul_assoc, nonsing_inv_mul _ hD, Matrix.mul_one] using this
    · simp only [Matrix.mul_assoc, mul_nonsing_inv _ hD, Matrix.mul_one]
  rw [← hright.of_comp_iff', ← hcomp, HM.PerturbationSolutions.sylvester_bijective_iff]
  have hT : ∀ μ : ℂ, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᵀ).det =
      (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det := fun μ => by
    rw [← det_transpose, transpose_sub, transpose_transpose, transpose_smul, transpose_one]
  constructor
  · intro h lam del hl hd hld
    have hdel : del ≠ 0 := by
      rintro rfl
      simp at hld
    have hlam : lam = del⁻¹ := by
      field_simp
      exact hld
    refine h lam (by rw [hT]; exact hl) ?_
    rw [appA_inv_eigen hD, hlam, inv_inv]
    exact ⟨inv_ne_zero hdel, hd⟩
  · intro h μ hμA hμD
    rw [appA_inv_eigen hD] at hμD
    refine h μ μ⁻¹ (by rw [← hT]; exact hμA) hμD.2 ?_
    exact mul_inv_cancel₀ hμD.1

/-- LS, Appendix A, p. 144: for invertible `A`, the discrete Lyapunov equation `A'VA + C = V` has
a unique solution for every `C` iff `λᵢλⱼ ≠ 1` for all eigenvalues of `A`. -/
theorem appA_lyapunov {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A.det) :
    (∀ C : Matrix (Fin n) (Fin n) ℂ, ∃! V : Matrix (Fin n) (Fin n) ℂ, Aᵀ * V * A + C = V) ↔
      ∀ lam del : ℂ, (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 →
        (del • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 → lam * del ≠ 1 := by
  rw [← appA_sylvester A hA]
  have heq : ∀ C V : Matrix (Fin n) (Fin n) ℂ, Aᵀ * V * A + C = V ↔ V - Aᵀ * V * A = C :=
    fun C V => by rw [sub_eq_iff_eq_add', eq_comm]
  simp only [heq]
  constructor
  · intro h
    refine ⟨fun V W hVW => ?_, fun C => (h C).exists⟩
    exact (h (V - Aᵀ * V * A)).unique rfl hVW.symm
  · intro h C
    obtain ⟨V, hV⟩ := h.2 C
    exact ⟨V, hV, fun W hW => h.1 (hW.trans hV.symm)⟩

end LS.LinearQuadraticDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 5

Ljungqvist and Sargent (LS), Exercises 5.1–5.14, pp. 145–155: the analytic parts. The Matlab
parts (5.1b, 5.3b, 5.4b–c, 5.5a–b, 5.7a, 5.11b, 5.12b, 5.13b–d, 5.14b–d) and the econometric
parts (5.8c–e, 5.9 Part II) are listed in the source map.

* 5.1: the regulator with a cross term `2u'Hx`: the Bellman maximum, the policy
  `u = −(Q + βB'PB)⁻¹(βB'PA + H)x` and the Riccati equation (1) (`exercise_5_1_a`,
  `exercise_5_1_a_riccati`).
* 5.2: (5.2.10)–(5.2.11) is Howard's policy improvement (`exercise_5_2`).
* 5.3, 5.4: the household problems as linear regulators (`exercise_5_3_a`, `exercise_5_4_a`).
* 5.5: the ARMA(2,1) state, the forecast decomposition and
  `∑ βʲE_ty_{t+j} = [(I − βA)⁻¹x_t]₁` (`exercise_5_5_state`, `exercise_5_5_decomp`,
  `exercise_5_5`).
* 5.6: the state `(1, d_t, d_{t−1})`, the recursion for `v₀` (a Lyapunov equation and a constant)
  and the finiteness condition on the roots (`exercise_5_6_state`, `exq_bellman`,
  `exercise_5_6_a`, `exercise_5_6_b`).
* 5.7 (dynamic Laffer curves), 5.8–5.14: below.
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology MeasureTheory
open Miao.LinearQuadratic
open scoped MatrixOrder

variable {X U E : Type*} [Fintype X] [Fintype U] [DecidableEq U]

/-! ### Exercise 5.1: the cross term -/

/-- LS, Exercise 5.1, p. 145: the regulator with cross term as Miao's `LSProblem` (`S = H'`). -/
def lqpH (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ)
    (H : Matrix U X ℝ) : LSProblem X U Unit where
  A := A
  B := B
  C := 0
  Q := R
  R := Q
  S := Hᵀ
  β := β

/-- LS, Exercise 5.1 (1), p. 145: the Riccati operator with cross term,
`R + βA'PA − (βA'PB + H')(Q + βB'PB)⁻¹(βB'PA + H)`. -/
noncomputable def ricH (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (H : Matrix U X ℝ) (P : Matrix X X ℝ) : Matrix X X ℝ :=
  R + β • (Aᵀ * P * A) - (β • (Aᵀ * P * B) + Hᵀ) * (Q + β • (Bᵀ * P * B))⁻¹ *
    (β • (Bᵀ * P * A) + H)

/-- LS, Exercise 5.1, p. 145: the gain `(Q + βB'PB)⁻¹(βB'PA + H)`. -/
noncomputable def gainH (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ)
    (H : Matrix U X ℝ) (P : Matrix X X ℝ) : Matrix U X ℝ :=
  (Q + β • (Bᵀ * P * B))⁻¹ * (β • (Bᵀ * P * A) + H)

theorem exq_T_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (H : Matrix U X ℝ) (P : Matrix X X ℝ) :
    (lqpH β A B R Q H).T P = ricH β A B R Q H P := by
  simp only [LSProblem.T, LSProblem.G, LSProblem.N, lqpH, ricH, transpose_transpose,
    add_comm Hᵀ, add_comm H]

theorem exq_F_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (H : Matrix U X ℝ) (P : Matrix X X ℝ) :
    (lqpH β A B R Q H).F P = gainH β A B Q H P := by
  simp only [LSProblem.F, LSProblem.G, LSProblem.N, lqpH, gainH, transpose_transpose,
    add_comm H]

omit [DecidableEq U] in
theorem exq_loss_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (H : Matrix U X ℝ) (x : X → ℝ) (u : U → ℝ) :
    (lqpH β A B R Q H).loss x u = x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (H *ᵥ x)) := by
  simp only [LSProblem.loss, lqpH]
  rw [show x ⬝ᵥ (Hᵀ *ᵥ u) = u ⬝ᵥ (H *ᵥ x) by
    rw [← SS.LQProblem.mulVec_dotProduct, dotProduct_comm]]

/-- **Exercise 5.1(a)** (LS, p. 145): for `Q ≻ 0`, `P ⪰ 0` and `β ≥ 0`,
`max_u {−(x'Rx + u'Qu + 2u'Hx) − β(Ax + Bu)'P(Ax + Bu)} = −x' ricH(P) x`, attained exactly at
`u = −(Q + βB'PB)⁻¹(βB'PA + H)x`. -/
theorem exercise_5_1_a (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (R : Matrix X X ℝ) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (H : Matrix U X ℝ) {P : Matrix X X ℝ}
    (hP : P.PosSemidef) (x : X → ℝ) :
    IsGreatest (Set.range fun u : U → ℝ => -(x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) +
        2 * (u ⬝ᵥ (H *ᵥ x))) - β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))))
        (-(x ⬝ᵥ (ricH β A B R Q H P *ᵥ x))) ∧
      ∀ u : U → ℝ, -(x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (H *ᵥ x))) -
          β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) =
          -(x ⬝ᵥ (ricH β A B R Q H P *ᵥ x)) ↔ u = -(gainH β A B Q H P *ᵥ x) := by
  set L := lqpH β A B R Q H
  have hPs := (SS.LQProblem.posSemidef_iff_real.1 hP).1
  have hQs := (SS.LQProblem.posDef_iff_real.1 hQ).1
  have hG : (L.G P).PosDef := L.G_posDef hQ hP hβ
  have hu := (isUnit_iff_isUnit_det _).1 hG.isUnit
  have hG' := SS.LQProblem.posDef_iff_real.1 hG
  have hq : ∀ v, 0 ≤ v ⬝ᵥ (L.G P *ᵥ v) := (SS.LQProblem.posSemidef_iff_real.1 hG.posSemidef).2
  have key : ∀ u : U → ℝ, -(x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (H *ᵥ x))) -
      β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) =
      -(x ⬝ᵥ (ricH β A B R Q H P *ᵥ x)) -
        (u + gainH β A B Q H P *ᵥ x) ⬝ᵥ (L.G P *ᵥ (u + gainH β A B Q H P *ᵥ x)) := by
    intro u
    have h := L.loss_add_cont hQs hPs hu x u
    rw [exq_loss_eq, exq_T_eq, exq_F_eq] at h
    change _ + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) = _ at h
    linarith
  refine ⟨⟨⟨-(gainH β A B Q H P *ᵥ x), ?_⟩, ?_⟩, fun u => ?_⟩
  · simp only
    rw [key, neg_add_cancel, mulVec_zero, dotProduct_zero, sub_zero]
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [key]
    linarith [hq (u + gainH β A B Q H P *ᵥ x)]
  · rw [key, sub_eq_self]
    constructor
    · intro h
      by_contra hne
      have : u + gainH β A B Q H P *ᵥ x ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
      linarith [hG'.2 this]
    · rintro rfl
      rw [neg_add_cancel, mulVec_zero, dotProduct_zero]

/-- **Exercise 5.1(a)** (LS, p. 145): for symmetric `R`, `Q ≻ 0`, `P ⪰ 0`, `β ≥ 0`, the value
function `−x'Px` solves the Bellman equation of the cross-term problem iff `P` solves the
Riccati equation (1), `P = R + βA'PA − (βA'PB + H')(Q + βB'PB)⁻¹(βB'PA + H)`; the optimal
policy is then `u = −(Q + βB'PB)⁻¹(βB'PA + H)x`. -/
theorem exercise_5_1_a_riccati (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : Rᵀ = R) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (H : Matrix U X ℝ)
    {P : Matrix X X ℝ} (hP : P.PosSemidef) :
    (∀ x, IsGreatest (Set.range fun u : U → ℝ => -(x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) +
        2 * (u ⬝ᵥ (H *ᵥ x))) - β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))))
        (-(x ⬝ᵥ (P *ᵥ x)))) ↔ P = ricH β A B R Q H P := by
  have hPs := (SS.LQProblem.posSemidef_iff_real.1 hP).1
  have hQs := (SS.LQProblem.posDef_iff_real.1 hQ).1
  have hsym : (ricH β A B R Q H P)ᵀ = ricH β A B R Q H P := by
    rw [← exq_T_eq]
    exact LSProblem.T_transpose _ hR hQs hPs
  constructor
  · intro h
    refine reg_eq_of_quad hPs hsym fun x => ?_
    have := (h x).unique (exercise_5_1_a β hβ A B R hQ H hP x).1
    linarith
  · intro h x
    have := (exercise_5_1_a β hβ A B R hQ H hP x).1
    rwa [← h] at this

/-! ### Exercise 5.2 -/

/-- **Exercise 5.2** (LS, p. 145): (5.2.10)–(5.2.11) implement the policy improvement algorithm.
For `R ≻ 0`, `Q ≻ 0`, `β ≥ 0` and `√β(A − BF)` stable: `P_F` solves (5.2.10) and is the value
of using `F` forever; `F' = β(Q + βB'P_FB)⁻¹B'P_FA` is greedy for `P_F` (it solves the
two-period problem); `F'` is again admissible (`√β(A − BF')` stable) and improves on `F`,
`P_{F'} ⪯ P_F`. -/
theorem exercise_5_2 [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    {F : Matrix U X ℝ} (hst : ls_Stable (Real.sqrt β • (A - B * F))) :
    pval β A B R Q F = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * pval β A B R Q F * (A - B * F)) ∧
      (∀ x : ℕ → X → ℝ, (∀ t, x (t + 1) = (A - B * F) *ᵥ x t) →
        HasSum (fun t => β ^ t * (x t ⬝ᵥ (R *ᵥ x t) + (-(F *ᵥ x t)) ⬝ᵥ (Q *ᵥ (-(F *ᵥ x t)))))
          (x 0 ⬝ᵥ (pval β A B R Q F *ᵥ x 0))) ∧
      (∀ (x : X → ℝ) (u : U → ℝ),
        (-(gainF β A B Q (pval β A B R Q F) *ᵥ x)) ⬝ᵥ
            (Q *ᵥ (-(gainF β A B Q (pval β A B R Q F) *ᵥ x))) +
          β * ((A *ᵥ x + B *ᵥ (-(gainF β A B Q (pval β A B R Q F) *ᵥ x))) ⬝ᵥ
            (pval β A B R Q F *ᵥ (A *ᵥ x + B *ᵥ (-(gainF β A B Q (pval β A B R Q F) *ᵥ x))))) ≤
        u ⬝ᵥ (Q *ᵥ u) + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (pval β A B R Q F *ᵥ (A *ᵥ x + B *ᵥ u)))) ∧
      ls_Stable (Real.sqrt β • (A - B * gainF β A B Q (pval β A B R Q F))) ∧
      pval β A B R Q (gainF β A B Q (pval β A B R Q F)) ≤ pval β A B R Q F := by
  obtain ⟨-, -, -, -, hstj, hmono, -, -, -⟩ := policy_iteration β hβ A B hR hQ hst
  have hP : (pval β A B R Q F).PosSemidef := by
    rw [pval_eq_PF β hβ A B hR.posSemidef hQ]
    have hst' : ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR.posSemidef hQ).IsStable (-F) := by
      rw [SS.LQProblem.IsStable, pi_toSS_closedLoop β A B hR.posSemidef hQ F]
      exact ls_specRad_lt_of_stable hst
    exact hst'.PF_posSemidef
  exact ⟨(eq_5_2_10 β hβ A B hR.posSemidef hQ hst).1,
    fun x hx => eq_5_2_10_value β hβ A B hR.posSemidef hQ hst hx,
    fun x u => (eq_5_2_11 β hβ A B hQ hP x).1 u, hstj 1, hmono 0⟩

/-! ### Exercises 5.3 and 5.4: household problems as regulators -/

/-- LS, Exercise 5.3(a): the transition matrix on the state `(a_t, y_t, y_{t−1}, 1)`. -/
def ex53A (ρ1 ρ2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, ρ1, ρ2, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- LS, Exercise 5.3(a): the control matrix for the control `i_t`. -/
def ex53B : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]

/-- LS, Exercise 5.3(a): `c_t − b = h'x_t − i_t` with `h = (r, 1, 0, −b)`. -/
def ex53h (r b : ℝ) : Fin 4 → ℝ := ![r, 1, 0, -b]

/-- **Exercise 5.3(a)** (LS, p. 145): with state `x_t = (a_t, y_t, y_{t−1}, 1)` and control
`u_t = i_t`, the constraints are `x_{t+1} = Ax_t + Bu_t` and the period loss
`(c_t − b)² + γi_t²` (with `c_t = ra_t + y_t − i_t`) is `x'Rx + u'Qu + 2u'Hx` with `R = hh'`,
`Q = 1 + γ`, `H = −h'`: a regulator with a cross term (Exercise 5.1). -/
theorem exercise_5_3_a (r b γ ρ1 ρ2 a y y1 i : ℝ) :
    ex53A ρ1 ρ2 *ᵥ ![a, y, y1, 1] + ex53B *ᵥ ![i] = ![a + i, ρ1 * y + ρ2 * y1, y, 1] ∧
      (r * a + y - i - b) ^ 2 + γ * i ^ 2 =
        ![a, y, y1, 1] ⬝ᵥ (vecMulVec (ex53h r b) (ex53h r b) *ᵥ ![a, y, y1, 1]) +
          ![i] ⬝ᵥ (((1 + γ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![i]) +
          2 * (![i] ⬝ᵥ ((Matrix.of fun _ j => -ex53h r b j) *ᵥ ![a, y, y1, 1])) := by
  constructor
  · ext k
    fin_cases k <;> simp [ex53A, ex53B]
    all_goals ring
  · simp [ex53h, mulVec, dotProduct, Fin.sum_univ_four, vecMulVec_apply]
    ring

/-- LS, Exercise 5.4(a): the transition on `(a_t, y_t, y_{t−1}, h_t, 1)`,
`h_{t+1} = δh_t + θc_t`. -/
def ex54A (r ρ1 ρ2 δ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, ρ1, ρ2, 0, 0; 0, 1, 0, 0, 0; θ * r, θ, 0, δ, 0; 0, 0, 0, 0, 1]

/-- LS, Exercise 5.4(a): the control matrix for `i_t`. -/
def ex54B (θ : ℝ) : Matrix (Fin 5) (Fin 1) ℝ := !![1; 0; 0; -θ; 0]

/-- LS, Exercise 5.4(a): `s_t − b = g'x_t − πi_t` with `g = (πr, π, 0, λ, −b)`. -/
def ex54g (r lam ps b : ℝ) : Fin 5 → ℝ := ![ps * r, ps, 0, lam, -b]

/-- **Exercise 5.4(a)** (LS, p. 146): with the durable/habit stock `h_t` in the state
`x_t = (a_t, y_t, y_{t−1}, h_t, 1)`, `s_t = λh_t + πc_t`, `h_{t+1} = δh_t + θc_t`, the problem is a
regulator: `x_{t+1} = Ax_t + Bi_t` and `(s_t − b)² + γi_t² = x'gg'x + (π² + γ)i_t² − 2πi_tg'x`
(here `ps` is the book's `π`). -/
theorem exercise_5_4_a (r b γ ρ1 ρ2 lam ps δ θ a y y1 h i : ℝ) :
    ex54A r ρ1 ρ2 δ θ *ᵥ ![a, y, y1, h, 1] + ex54B θ *ᵥ ![i] =
        ![a + i, ρ1 * y + ρ2 * y1, y, δ * h + θ * (r * a + y - i), 1] ∧
      (lam * h + ps * (r * a + y - i) - b) ^ 2 + γ * i ^ 2 =
        ![a, y, y1, h, 1] ⬝ᵥ (vecMulVec (ex54g r lam ps b) (ex54g r lam ps b) *ᵥ
          ![a, y, y1, h, 1]) +
          ![i] ⬝ᵥ (((ps ^ 2 + γ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![i]) +
          2 * (![i] ⬝ᵥ ((Matrix.of fun _ j => -ps * ex54g r lam ps b j) *ᵥ
            ![a, y, y1, h, 1])) := by
  constructor
  · ext k
    fin_cases k <;> simp [ex54A, ex54B]
    all_goals ring
  · simp [ex54g, mulVec, dotProduct, Fin.sum_univ_five, vecMulVec_apply]
    ring

/-! ### Exercise 5.5 -/

/-- LS, Exercise 5.5: the transition of the state `x_t = (y_t, y_{t−1}, w_t)`. -/
def ex55A (ρ1 ρ2 γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![ρ1, ρ2, γ; 1, 0, 0; 0, 0, 0]

/-- LS, Exercise 5.5: the loading of `w_{t+1}`. -/
def ex55C : Fin 3 → ℝ := ![1, 0, 1]

/-- LS, Exercise 5.5, p. 146: `y_{t+1} = ρ₁y_t + ρ₂y_{t−1} + w_{t+1} + γw_t` is
`x_{t+1} = Ax_t + Cw_{t+1}` on `x_t = (y_t, y_{t−1}, w_t)`. -/
theorem exercise_5_5_state (ρ1 ρ2 γ y y1 w w' : ℝ) :
    ex55A ρ1 ρ2 γ *ᵥ ![y, y1, w] + w' • ex55C = ![ρ1 * y + ρ2 * y1 + w' + γ * w, y, w'] := by
  ext k
  fin_cases k <;> simp [ex55A, ex55C]
  all_goals ring

omit [Fintype U] [DecidableEq U] in
/-- LS, Exercise 5.5: along `x_{s+1} = Ax_s + w_{s+1}C`,
`x_{t+j} = Aʲx_t + ∑_{k<j} w_{t+k+1}A^{j−1−k}C`; since `w` is a martingale difference sequence,
`E[x_{t+j} | yᵗ, wᵗ] = Aʲx_t`. -/
theorem exercise_5_5_decomp [DecidableEq X] (A : Matrix X X ℝ) (C : X → ℝ) {x : ℕ → X → ℝ}
    {w : ℕ → ℝ} (hx : ∀ s, x (s + 1) = A *ᵥ x s + w (s + 1) • C) (t j : ℕ) :
    x (t + j) = (A ^ j) *ᵥ x t +
      ∑ k ∈ Finset.range j, w (t + k + 1) • ((A ^ (j - 1 - k)) *ᵥ C) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, hx, ih, mulVec_add, mulVec_sum, Finset.sum_range_succ, pow_succ',
      ← mulVec_mulVec]
    simp only [mulVec_smul, mulVec_mulVec, ← pow_succ']
    rw [show j + 1 - 1 - j = 0 by omega, pow_zero, one_mulVec, ← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show j + 1 - 1 - k = j - 1 - k + 1 by omega]

/-- **Exercise 5.5** (LS, pp. 146–147): if `ρ(βA) < 1`, then with `E_tx_{t+j} = Aʲx_t`,
`E[∑ βʲy_{t+j} | yᵗ, wᵗ] = ∑ βʲ(Aʲx_t)₁ = [(I − βA)⁻¹x_t]₁`. -/
theorem exercise_5_5 [Nonempty X] [DecidableEq X] (A : Matrix X X ℝ) (β : ℝ)
    (hρ : SS.specRad (β • A) < 1) (x : X → ℝ) (i : X) :
    HasSum (fun j : ℕ => β ^ j * ((A ^ j) *ᵥ x) i) (((1 - β • A)⁻¹ *ᵥ x) i) := by
  obtain ⟨-, hinv⟩ := SS.neumann_series (β • A) hρ
  have hs := (SS.summable_pow (β • A) hρ).hasSum
  rw [← hinv] at hs
  have hent : ∀ a b, HasSum (fun k : ℕ => ((β • A) ^ k) a b) ((1 - β • A)⁻¹ a b) := fun a b =>
    (Pi.hasSum.1 ((Pi.hasSum.1 hs) a)) b
  have h := hasSum_sum (s := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
    (hent i b).mul_right (x b)
  refine h.congr_fun fun j => ?_
  simp only [mulVec, dotProduct, smul_pow, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-! ### Exercise 5.6: finding the state -/

omit [Fintype U] [DecidableEq U] in
/-- The recursion for the value of a quadratic payoff of a linear stochastic system (LS,
Exercise 5.6(a) and Exercise 5.10(a)): if `V = H + βA'VA` with `V` symmetric and `β ≠ 1`, then
`v(z) = z'Vz + β(1 − β)⁻¹tr(VCC')` satisfies `v(z) = z'Hz + βE v(Az + Cε)`. -/
theorem exq_bellman [Fintype E] [DecidableEq E] {ν : Measure (E → ℝ)} (hν : LSShockLaw ν)
    (β : ℝ) (hβ : β ≠ 1) (A : Matrix X X ℝ) (C : Matrix X E ℝ) (H : Matrix X X ℝ)
    {V : Matrix X X ℝ} (hfix : V = H + β • (Aᵀ * V * A)) (z : X → ℝ) :
    z ⬝ᵥ (V *ᵥ z) + β * (1 - β)⁻¹ * trace (V * C * Cᵀ) =
      z ⬝ᵥ (H *ᵥ z) + β * ∫ e, ((A *ᵥ z + C *ᵥ e) ⬝ᵥ (V *ᵥ (A *ᵥ z + C *ᵥ e)) +
        β * (1 - β)⁻¹ * trace (V * C * Cᵀ)) ∂ν := by
  have := hν.prob
  obtain ⟨hint, heq⟩ := ls_integral_quad hν (A *ᵥ z) C V
  rw [integral_add hint (integrable_const _), heq, integral_const, probReal_univ, one_smul]
  have h1 : z ⬝ᵥ (V *ᵥ z) = z ⬝ᵥ (H *ᵥ z) + β * ((A *ᵥ z) ⬝ᵥ (V *ᵥ (A *ᵥ z))) := by
    conv_lhs => rw [hfix]
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
      SS.LQProblem.dotProduct_transpose_mul_mul]
  have h2 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [h1]
  field_simp
  ring

/-- LS, Exercise 5.6: the transition on `z_t = (1, d_t, d_{t−1})`. -/
def ex56A (ρ0 ρ1 ρ2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; ρ0, ρ1, ρ2; 0, 1, 0]

/-- LS, Exercise 5.6: the shock loading. -/
def ex56C (σ : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := !![0; σ; 0]

/-- LS, Exercise 5.6: the payoff matrix, `z'Hz = (b₀ − b₁d)d`. -/
noncomputable def ex56H (b0 b1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, b0 / 2, 0; b0 / 2, -b1, 0; 0, 0, 0]

/-- LS, Exercise 5.6, p. 147 ("finding the state is an art"): on `z_t = (1, d_t, d_{t−1})` the
endowment process is `z_{t+1} = Az_t + Cε_{t+1}`, and `s_td_t = βᵗ(b₀ − b₁d_t)d_t = βᵗz_t'Hz_t`. -/
theorem exercise_5_6_state (ρ0 ρ1 ρ2 σ b0 b1 d d1 e : ℝ) :
    ex56A ρ0 ρ1 ρ2 *ᵥ ![1, d, d1] + ex56C σ *ᵥ ![e] = ![1, ρ0 + ρ1 * d + ρ2 * d1 + σ * e, d] ∧
      ![1, d, d1] ⬝ᵥ (ex56H b0 b1 *ᵥ ![1, d, d1]) = (b0 - b1 * d) * d := by
  constructor
  · ext k
    fin_cases k <;> simp [ex56A, ex56C]
    all_goals ring
  · simp [ex56H, mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- **Exercise 5.6(a)** (LS, p. 147): a recursive algorithm for `v₀`. If `√βA` is stable, the
Lyapunov equation `V = H + βA'VA` has a unique solution `V`, and `v(z) = z'Vz + d` with
`d = β(1 − β)⁻¹tr(VCC')` solves the recursion `v(z) = z'Hz + βE v(Az + Cε)`, so
`v₀ = v(z₀)`. -/
theorem exercise_5_6_a {ν : Measure (Fin 1 → ℝ)} (hν : LSShockLaw ν) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (ρ0 ρ1 ρ2 σ b0 b1 : ℝ) (hst : ls_Stable (Real.sqrt β • ex56A ρ0 ρ1 ρ2)) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ, V = ex56H b0 b1 + β • ((ex56A ρ0 ρ1 ρ2)ᵀ * V * ex56A ρ0 ρ1 ρ2) ∧
      (∀ V', V' = ex56H b0 b1 + β • ((ex56A ρ0 ρ1 ρ2)ᵀ * V' * ex56A ρ0 ρ1 ρ2) → V' = V) ∧
      ∀ z, z ⬝ᵥ (V *ᵥ z) + β * (1 - β)⁻¹ * trace (V * ex56C σ * (ex56C σ)ᵀ) =
        z ⬝ᵥ (ex56H b0 b1 *ᵥ z) + β * ∫ e, ((ex56A ρ0 ρ1 ρ2 *ᵥ z + ex56C σ *ᵥ e) ⬝ᵥ
          (V *ᵥ (ex56A ρ0 ρ1 ρ2 *ᵥ z + ex56C σ *ᵥ e)) +
            β * (1 - β)⁻¹ * trace (V * ex56C σ * (ex56C σ)ᵀ)) ∂ν := by
  set L : LSProblem (Fin 3) (Fin 1) (Fin 1) :=
    ⟨ex56A ρ0 ρ1 ρ2, 0, ex56C σ, ex56H b0 b1, 0, 0, β⟩
  obtain ⟨V, hV, huniq⟩ := L.ls_policy_lyapunov hβ0 0 (by simpa [L] using hst)
  simp only [L, Matrix.mul_zero, sub_zero, add_zero, transpose_zero]
    at hV huniq
  refine ⟨V, hV, huniq, fun z => ?_⟩
  exact exq_bellman hν β hβ1.ne (ex56A ρ0 ρ1 ρ2) (ex56C σ) (ex56H b0 b1) hV z

/-- **Exercise 5.6(b)** (LS, p. 147): a sufficient condition for `v₀ < ∞`. If `0 < β < 1` and
every root `μ` of `μ² − √βρ₁μ − βρ₂ = 0` has `|μ| < 1` (equivalently the roots of
`1 − ρ₁z − ρ₂z² = 0` exceed `√β` in modulus), then `√βA` is stable (its eigenvalues are `√β` and
those roots), so the Lyapunov series of Exercise 5.6(a) converges. -/
theorem exercise_5_6_b (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (ρ0 ρ1 ρ2 : ℝ)
    (hroots : ∀ μ : ℂ, μ ^ 2 - (Real.sqrt β * ρ1 : ℝ) * μ - (β * ρ2 : ℝ) = 0 → ‖μ‖ < 1) :
    ls_Stable (Real.sqrt β • ex56A ρ0 ρ1 ρ2) := by
  rw [ls_Stable, isStableMatrix_iff_roots]
  intro μ hμ
  rw [← charpoly_map, Polynomial.IsRoot, eval_charpoly] at hμ
  have hdet : (Matrix.scalar (Fin 3) μ - (Real.sqrt β • ex56A ρ0 ρ1 ρ2).map Complex.ofRealHom).det =
      (μ - (Real.sqrt β : ℝ)) *
        (μ ^ 2 - (Real.sqrt β * ρ1 : ℝ) * μ - ((Real.sqrt β : ℝ) : ℂ) ^ 2 * (ρ2 : ℂ)) := by
    rw [det_fin_three]
    simp [ex56A, Matrix.scalar_apply, Matrix.sub_apply, Matrix.map_apply]
    ring
  have hβc : ((β * ρ2 : ℝ) : ℂ) = ((Real.sqrt β : ℝ) : ℂ) ^ 2 * (ρ2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hβ0.le, Complex.ofReal_mul]
  rw [hdet, mul_eq_zero] at hμ
  rcases hμ with h | h
  · rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt' one_pos).2 (by simpa using hβ1)
  · exact hroots μ (by rw [hβc]; exact h)

/-! ### Exercise 5.7: dynamic Laffer curves -/

/-- LS, Exercise 5.7, p. 147: an equilibrium of the Cagan economy: positive `p_t`, `M_t` with
`M_t/p_t = γ₁ − γ₂p_{t+1}/p_t` (1) and `(M_t − M_{t−1})/p_t = g` (2), `M_{−1} = M₀` given. -/
def caganEq (γ1 γ2 g M0 : ℝ) (p M : ℕ → ℝ) : Prop :=
  (∀ t, 0 < p t) ∧ (∀ t, 0 < M t) ∧ (∀ t, M t / p t = γ1 - γ2 * (p (t + 1) / p t)) ∧
    (M 0 - M0) / p 0 = g ∧ ∀ t, (M (t + 1) - M t) / p (t + 1) = g

/-- The discriminant `(γ₁ + γ₂ − g)² − 4γ₁γ₂` of the stationary-inflation quadratic. -/
def caganDisc (γ1 γ2 g : ℝ) : ℝ := (γ1 + γ2 - g) ^ 2 - 4 * γ1 * γ2

/-- The lower stationary gross inflation rate (the smaller root of
`γ₂π² − (γ₁ + γ₂ − g)π + γ₁ = 0`). -/
noncomputable def caganLo (γ1 γ2 g : ℝ) : ℝ :=
  (γ1 + γ2 - g - Real.sqrt (caganDisc γ1 γ2 g)) / (2 * γ2)

/-- The higher stationary gross inflation rate (the larger root). -/
noncomputable def caganHi (γ1 γ2 g : ℝ) : ℝ :=
  (γ1 + γ2 - g + Real.sqrt (caganDisc γ1 γ2 g)) / (2 * γ2)

/-- **Exercise 5.7(c)–(d)** (LS, p. 148), the stationary rates: a path with constant gross
inflation `π > 0`, `p_t = p₀πᵗ`, and money `M_t = (γ₁ − γ₂π)p_t` satisfies the budget constraint
(2) for `t ≥ 1` iff `γ₂π² − (γ₁ + γ₂ − g)π + γ₁ = 0`. -/
theorem exercise_5_7_stationary (γ1 γ2 g p0 π' : ℝ) (hp0 : 0 < p0) (hπ : 0 < π') :
    (∀ t : ℕ, ((γ1 - γ2 * π') * (p0 * π' ^ (t + 1)) - (γ1 - γ2 * π') * (p0 * π' ^ t)) /
        (p0 * π' ^ (t + 1)) = g) ↔ γ2 * π' ^ 2 - (γ1 + γ2 - g) * π' + γ1 = 0 := by
  have hk : ∀ t : ℕ, ((γ1 - γ2 * π') * (p0 * π' ^ (t + 1)) - (γ1 - γ2 * π') * (p0 * π' ^ t)) /
      (p0 * π' ^ (t + 1)) = (γ1 - γ2 * π') * (π' - 1) / π' := by
    intro t
    have h1 : p0 * π' ^ t ≠ 0 := (mul_pos hp0 (pow_pos hπ t)).ne'
    rw [pow_succ]
    field_simp
  simp only [hk]
  constructor
  · intro h
    have := h 0
    field_simp at this
    linarith
  · intro h _
    field_simp
    linarith

/-- The roots: `γ₂λ² − (γ₁ + γ₂ − g)λ + γ₁ = 0` for `λ = caganLo, caganHi`; their sum is
`(γ₁ + γ₂ − g)/γ₂` and their product `γ₁/γ₂`; and under `0 < γ₂`, `0 < g`, `γ₂ + g < γ₁` and a
positive discriminant, `1 < λ₁ < λ₂ < γ₁/γ₂`. -/
theorem cagan_roots {γ1 γ2 g : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) :
    γ2 * caganLo γ1 γ2 g ^ 2 - (γ1 + γ2 - g) * caganLo γ1 γ2 g + γ1 = 0 ∧
      γ2 * caganHi γ1 γ2 g ^ 2 - (γ1 + γ2 - g) * caganHi γ1 γ2 g + γ1 = 0 ∧
      caganLo γ1 γ2 g + caganHi γ1 γ2 g = (γ1 + γ2 - g) / γ2 ∧
      caganLo γ1 γ2 g * caganHi γ1 γ2 g = γ1 / γ2 ∧
      1 < caganLo γ1 γ2 g ∧ caganLo γ1 γ2 g < caganHi γ1 γ2 g ∧
      caganHi γ1 γ2 g < γ1 / γ2 := by
  set D := caganDisc γ1 γ2 g
  set r := Real.sqrt D
  have hr : r ^ 2 = D := Real.sq_sqrt hD.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hD
  have hDe : D = (γ1 + γ2 - g) ^ 2 - 4 * γ1 * γ2 := rfl
  have hγ2' : γ2 ≠ 0 := hγ2.ne'
  have hlo : caganLo γ1 γ2 g = (γ1 + γ2 - g - r) / (2 * γ2) := rfl
  have hhi : caganHi γ1 γ2 g = (γ1 + γ2 - g + r) / (2 * γ2) := rfl
  have hr1 : r < γ1 + γ2 - g - 2 * γ2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hsum : caganLo γ1 γ2 g + caganHi γ1 γ2 g = (γ1 + γ2 - g) / γ2 := by
    rw [hlo, hhi]; field_simp; ring
  have hprod : caganLo γ1 γ2 g * caganHi γ1 γ2 g = γ1 / γ2 := by
    rw [hlo, hhi]; field_simp; nlinarith
  have hlo1 : 1 < caganLo γ1 γ2 g := by
    rw [hlo, lt_div_iff₀ (by linarith)]; linarith
  have hlohi : caganLo γ1 γ2 g < caganHi γ1 γ2 g := by
    rw [hlo, hhi]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  refine ⟨?_, ?_, hsum, hprod, hlo1, hlohi, ?_⟩
  · rw [hlo]; field_simp; nlinarith
  · rw [hhi]; field_simp; nlinarith
  · rw [← hprod]
    have hpos : 0 < caganHi γ1 γ2 g := by linarith
    nlinarith

/-- Each `c₁λ₁ᵗ + c₂λ₂ᵗ` solves the price recursion
`γ₂p_{t+2} = (γ₁ + γ₂ − g)p_{t+1} − γ₁p_t`. -/
theorem cagan_char {γ1 γ2 g : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) (c1 c2 : ℝ) (t : ℕ) :
    γ2 * (c1 * caganLo γ1 γ2 g ^ (t + 2) + c2 * caganHi γ1 γ2 g ^ (t + 2)) =
      (γ1 + γ2 - g) * (c1 * caganLo γ1 γ2 g ^ (t + 1) + c2 * caganHi γ1 γ2 g ^ (t + 1)) -
        γ1 * (c1 * caganLo γ1 γ2 g ^ t + c2 * caganHi γ1 γ2 g ^ t) := by
  obtain ⟨hlo, hhi, -⟩ := cagan_roots hγ2 hg hgap hD
  simp only [pow_succ]
  linear_combination (c1 * caganLo γ1 γ2 g ^ t) * hlo + (c2 * caganHi γ1 γ2 g ^ t) * hhi

/-- The constants of the general solution `p_t = c₁λ₁ᵗ + c₂λ₂ᵗ` given `p₀`:
`c₂ = ((λ₂ − 1)p₀ − M₀/γ₂)/(λ₂ − λ₁)`. -/
noncomputable def caganC2 (γ1 γ2 g M0 p0 : ℝ) : ℝ :=
  ((caganHi γ1 γ2 g - 1) * p0 - M0 / γ2) / (caganHi γ1 γ2 g - caganLo γ1 γ2 g)

/-- The candidate price path `p_t = (p₀ − c₂)λ₁ᵗ + c₂λ₂ᵗ`. -/
noncomputable def caganP (γ1 γ2 g M0 p0 : ℝ) (t : ℕ) : ℝ :=
  (p0 - caganC2 γ1 γ2 g M0 p0) * caganLo γ1 γ2 g ^ t + caganC2 γ1 γ2 g M0 p0 * caganHi γ1 γ2 g ^ t

/-- LS, Exercise 5.7(b) (hint: the method of §5.5): in any equilibrium
`M_t = γ₁p_t − γ₂p_{t+1}`, the price level obeys
`γ₂p_{t+2} = (γ₁ + γ₂ − g)p_{t+1} − γ₁p_t`, `γ₂p₁ = (γ₁ − g)p₀ − M₀`, and therefore
`p_t = (p₀ − c₂)λ₁ᵗ + c₂λ₂ᵗ`. -/
theorem exercise_5_7_solution {γ1 γ2 g M0 : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) {p M : ℕ → ℝ} (he : caganEq γ1 γ2 g M0 p M) :
    (∀ t, M t = γ1 * p t - γ2 * p (t + 1)) ∧
      (∀ t, γ2 * p (t + 2) = (γ1 + γ2 - g) * p (t + 1) - γ1 * p t) ∧
      γ2 * p 1 = (γ1 - g) * p 0 - M0 ∧ ∀ t, p t = caganP γ1 γ2 g M0 (p 0) t := by
  obtain ⟨hp, -, h1, h20, h2⟩ := he
  obtain ⟨hlo, hhi, hsum, -, hlo1, hlohi, -⟩ := cagan_roots hγ2 hg hgap hD
  have hM : ∀ t, M t = γ1 * p t - γ2 * p (t + 1) := by
    intro t
    have := h1 t
    have hpt := (hp t).ne'
    field_simp at this
    linarith
  have hrec : ∀ t, γ2 * p (t + 2) = (γ1 + γ2 - g) * p (t + 1) - γ1 * p t := by
    intro t
    have := h2 t
    have hpt := (hp (t + 1)).ne'
    field_simp at this
    rw [hM, hM] at this
    linarith
  have hp1 : γ2 * p 1 = (γ1 - g) * p 0 - M0 := by
    have := h20
    have hpt := (hp 0).ne'
    field_simp at this
    rw [hM] at this
    linarith
  refine ⟨hM, hrec, hp1, ?_⟩
  set l1 := caganLo γ1 γ2 g
  set l2 := caganHi γ1 γ2 g
  set c2 := caganC2 γ1 γ2 g M0 (p 0)
  have hd : l2 - l1 ≠ 0 := by linarith
  have hc2 : c2 * (l2 - l1) = (l2 - 1) * p 0 - M0 / γ2 := div_mul_cancel₀ _ hd
  have hp1' : p 1 = ((γ1 - g) * p 0 - M0) / γ2 := by rw [eq_div_iff hγ2.ne']; linarith
  have e2 : p 1 = p 0 * (l1 + l2 - 1) - M0 / γ2 := by
    rw [hp1', hsum]; field_simp; ring
  have key : ∀ t, p t = caganP γ1 γ2 g M0 (p 0) t ∧
      p (t + 1) = caganP γ1 γ2 g M0 (p 0) (t + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp [caganP], ?_⟩
      change p 1 = (p 0 - c2) * l1 ^ 1 + c2 * l2 ^ 1
      rw [pow_one, pow_one, e2]
      linear_combination -hc2
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      have h1 : γ2 * p (t + 2) = (γ1 + γ2 - g) * caganP γ1 γ2 g M0 (p 0) (t + 1) -
          γ1 * caganP γ1 γ2 g M0 (p 0) t := by rw [← ih.1, ← ih.2]; exact hrec t
      have h2 := cagan_char hγ2 hg hgap hD (p 0 - c2) c2 t
      exact mul_left_cancel₀ hγ2.ne' (h1.trans h2.symm)
  exact fun t => (key t).1

/-- **Exercise 5.7(b)** (LS, p. 148): there is a continuum of equilibria, one for each initial
price level `p₀ ≥ p₀_min = M₀/(γ₂(λ₂ − 1))`, and none with `p₀ < p₀_min`; `p₀_min > 0` is the
lowest initial price level of an equilibrium (`0 < γ₂`, `0 < g`, `γ₂ + g < γ₁`, `M₀ > 0`, positive
discriminant). -/
theorem exercise_5_7_b {γ1 γ2 g M0 : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) (hM0 : 0 < M0) (p0 : ℝ) (hp0 : 0 < p0) :
    (∃ p M : ℕ → ℝ, p 0 = p0 ∧ caganEq γ1 γ2 g M0 p M) ↔
      M0 / (γ2 * (caganHi γ1 γ2 g - 1)) ≤ p0 := by
  obtain ⟨hlo, hhi, hsum, -, hlo1, hlohi, -⟩ := cagan_roots hγ2 hg hgap hD
  set l1 := caganLo γ1 γ2 g
  set l2 := caganHi γ1 γ2 g
  have hd : 0 < l2 - l1 := by linarith
  have hl2 : 0 < l2 - 1 := by linarith
  have hc2iff : 0 ≤ caganC2 γ1 γ2 g M0 p0 ↔ M0 / (γ2 * (l2 - 1)) ≤ p0 := by
    rw [caganC2, div_nonneg_iff, div_le_iff₀ (mul_pos hγ2 hl2)]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rw [sub_nonneg, div_le_iff₀ hγ2] at h; linarith
      · linarith
    · intro h
      left
      refine ⟨?_, hd.le⟩
      rw [sub_nonneg, div_le_iff₀ hγ2]; linarith
  rw [← hc2iff]
  constructor
  · rintro ⟨p, M, rfl, he⟩
    by_contra hneg0
    have hneg := lt_of_not_ge hneg0
    obtain ⟨-, -, -, hcl⟩ := exercise_5_7_solution hγ2 hg hgap hD he
    set c2 := caganC2 γ1 γ2 g M0 (p 0)
    have hr0 : 0 < l1 / l2 := div_pos (by linarith) (by linarith)
    have hr1 : l1 / l2 < 1 := (div_lt_one (by linarith)).2 hlohi
    have hlim : Tendsto (fun t : ℕ => (p 0 - c2) * (l1 / l2) ^ t + c2) atTop (𝓝 c2) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (p 0 - c2)).add_const
        c2
      simpa using this
    have hev := (hlim.eventually (gt_mem_nhds hneg))
    obtain ⟨t, ht⟩ := hev.exists
    have hpt := (he.1 t)
    rw [hcl t, caganP] at hpt
    have hl2t : 0 < l2 ^ t := pow_pos (by linarith) t
    have hfac : (p 0 - c2) * l1 ^ t + c2 * l2 ^ t = l2 ^ t * ((p 0 - c2) * (l1 / l2) ^ t + c2) := by
      rw [div_pow]; field_simp
    rw [hfac] at hpt
    nlinarith
  · intro hc2
    set c2 := caganC2 γ1 γ2 g M0 p0
    set p := caganP γ1 γ2 g M0 p0
    have hppos : ∀ t, 0 < p t := by
      intro t
      have h1 : l1 ^ t ≤ l2 ^ t := pow_le_pow_left₀ (by linarith) hlohi.le t
      have h2 : 0 < l1 ^ t := pow_pos (by linarith) t
      have : p0 * l1 ^ t ≤ p t := by
        simp only [p, caganP]; nlinarith
      nlinarith [mul_pos hp0 h2]
    have hchar : ∀ t, γ2 * p (t + 2) = (γ1 + γ2 - g) * p (t + 1) - γ1 * p t :=
      fun t => cagan_char hγ2 hg hgap hD (p0 - c2) c2 t
    have hp1 : γ2 * p 1 = (γ1 - g) * p 0 - M0 := by
      have hc : c2 * (l2 - l1) = (l2 - 1) * p0 - M0 / γ2 := div_mul_cancel₀ _ hd.ne'
      have e1 : p 1 = p0 * (l1 + l2 - 1) - M0 / γ2 := by
        change (p0 - c2) * l1 ^ 1 + c2 * l2 ^ 1 = _
        rw [pow_one, pow_one]
        linear_combination hc
      have e0 : p 0 = p0 := by simp [p, caganP]
      rw [e1, e0, hsum]
      field_simp
      ring
    set M : ℕ → ℝ := fun t => γ1 * p t - γ2 * p (t + 1)
    have hbud : ∀ t, M (t + 1) - M t = g * p (t + 1) := by
      intro t; simp only [M]; linarith [hchar t]
    have hbud0 : M 0 - M0 = g * p 0 := by simp only [M]; linarith
    have hMpos : ∀ t, 0 < M t := by
      intro t
      induction t with
      | zero => nlinarith [hppos 0]
      | succ t ih => nlinarith [hbud t, hppos (t + 1)]
    refine ⟨p, M, by simp [p, caganP], hppos, hMpos, fun t => ?_, ?_, fun t => ?_⟩
    · have := (hppos t).ne'
      simp only [M]
      field_simp
    · rw [hbud0, mul_div_assoc, div_self (hppos 0).ne', mul_one]
    · rw [hbud t, mul_div_assoc, div_self (hppos (t + 1)).ne', mul_one]

/-- **Exercise 5.7(c)** (LS, p. 148): in every equilibrium other than the one with the minimal
`p₀`, the gross inflation rate `p_{t+1}/p_t` and the gross money growth rate `M_{t+1}/M_t` both
converge to the higher stationary rate `λ₂`. -/
theorem exercise_5_7_c {γ1 γ2 g M0 : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) {p M : ℕ → ℝ} (he : caganEq γ1 γ2 g M0 p M)
    (hmin : M0 / (γ2 * (caganHi γ1 γ2 g - 1)) < p 0) :
    Tendsto (fun t => p (t + 1) / p t) atTop (𝓝 (caganHi γ1 γ2 g)) ∧
      Tendsto (fun t => M (t + 1) / M t) atTop (𝓝 (caganHi γ1 γ2 g)) := by
  obtain ⟨hM, -, -, hcl⟩ := exercise_5_7_solution hγ2 hg hgap hD he
  obtain ⟨-, -, -, -, hlo1, hlohi, hhig⟩ := cagan_roots hγ2 hg hgap hD
  set l1 := caganLo γ1 γ2 g
  set l2 := caganHi γ1 γ2 g
  set c2 := caganC2 γ1 γ2 g M0 (p 0)
  have hd : 0 < l2 - l1 := by linarith
  have hl2 : 0 < l2 - 1 := by linarith
  have hc2 : 0 < c2 := by
    simp only [c2, caganC2]
    refine div_pos ?_ hd
    rw [div_lt_iff₀ (mul_pos hγ2 hl2)] at hmin
    rw [sub_pos, div_lt_iff₀ hγ2]; linarith
  have hr0 : 0 < l1 / l2 := div_pos (by linarith) (by linarith)
  have hr1 : l1 / l2 < 1 := (div_lt_one (by linarith)).2 hlohi
  have hrt := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have hπ : ∀ t, p (t + 1) / p t =
      ((p 0 - c2) * l1 * (l1 / l2) ^ t + c2 * l2) / ((p 0 - c2) * (l1 / l2) ^ t + c2) := by
    intro t
    rw [hcl (t + 1), hcl t, caganP, caganP]
    have hl2t : l2 ^ t ≠ 0 := pow_ne_zero _ (by linarith)
    have hl2' : l2 ≠ 0 := by linarith
    rw [div_pow, pow_succ, pow_succ]
    field_simp
    ring
  have hlimπ : Tendsto (fun t => p (t + 1) / p t) atTop (𝓝 l2) := by
    simp only [hπ]
    have hnum : Tendsto (fun t : ℕ => (p 0 - c2) * l1 * (l1 / l2) ^ t + c2 * l2) atTop
        (𝓝 (c2 * l2)) := by simpa using (hrt.const_mul ((p 0 - c2) * l1)).add_const (c2 * l2)
    have hden : Tendsto (fun t : ℕ => (p 0 - c2) * (l1 / l2) ^ t + c2) atTop (𝓝 c2) := by
      simpa using (hrt.const_mul (p 0 - c2)).add_const c2
    have := hnum.div hden hc2.ne'
    rwa [mul_div_cancel_left₀ _ hc2.ne'] at this
  refine ⟨hlimπ, ?_⟩
  have hp := he.1
  have hgr : γ1 - γ2 * l2 ≠ 0 := by
    have := (lt_div_iff₀ hγ2).1 hhig
    linarith
  have hMg : ∀ t, M (t + 1) / M t =
      (p (t + 1) / p t) * ((γ1 - γ2 * (p (t + 2) / p (t + 1))) /
        (γ1 - γ2 * (p (t + 1) / p t))) := by
    intro t
    rw [hM, hM]
    have h0 := (hp t).ne'
    have h1 := (hp (t + 1)).ne'
    have hMt : γ1 * p t - γ2 * p (t + 1) ≠ 0 := by rw [← hM]; exact (he.2.1 t).ne'
    have hMt' : γ1 - γ2 * (p (t + 1) / p t) ≠ 0 := by
      intro h; apply hMt; field_simp at h; linarith
    field_simp
  simp only [hMg]
  have h2 : Tendsto (fun t => p (t + 2) / p (t + 1)) atTop (𝓝 l2) :=
    (tendsto_add_atTop_iff_nat 1).2 hlimπ
  have hA : Tendsto (fun t => γ1 - γ2 * (p (t + 2) / p (t + 1))) atTop (𝓝 (γ1 - γ2 * l2)) :=
    tendsto_const_nhds.sub (h2.const_mul γ2)
  have hB : Tendsto (fun t => γ1 - γ2 * (p (t + 1) / p t)) atTop (𝓝 (γ1 - γ2 * l2)) :=
    tendsto_const_nhds.sub (hlimπ.const_mul γ2)
  have := hlimπ.mul (hA.div hB hgr)
  rwa [div_self hgr, mul_one] at this

/-- **Exercise 5.7(b), (d)** (LS, p. 148): the equilibrium with the minimal initial price level
`p₀ = M₀/(γ₂(λ₂ − 1))` has constant gross inflation (and money growth) equal to the lower
stationary rate `λ₁`; it is the unique equilibrium whose inflation rate converges to a limit
below `λ₂` (the book's "lower than the one you computed in part b" means part c). -/
theorem exercise_5_7_d {γ1 γ2 g M0 : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) (hM0 : 0 < M0) {p M : ℕ → ℝ} (he : caganEq γ1 γ2 g M0 p M) :
    (p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) → ∀ t, p (t + 1) / p t = caganLo γ1 γ2 g) ∧
      ∀ π' : ℝ, Tendsto (fun t => p (t + 1) / p t) atTop (𝓝 π') → π' < caganHi γ1 γ2 g →
        p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) ∧ π' = caganLo γ1 γ2 g := by
  obtain ⟨-, -, -, hcl⟩ := exercise_5_7_solution hγ2 hg hgap hD he
  obtain ⟨-, -, -, -, hlo1, hlohi, -⟩ := cagan_roots hγ2 hg hgap hD
  have hl2 : 0 < caganHi γ1 γ2 g - 1 := by linarith
  have hd : caganHi γ1 γ2 g - caganLo γ1 γ2 g ≠ 0 := by linarith
  have hmin_iff : p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) ↔ caganC2 γ1 γ2 g M0 (p 0) = 0 := by
    rw [caganC2, div_eq_zero_iff, or_iff_left hd, sub_eq_zero, eq_div_iff hγ2.ne',
      eq_div_iff (mul_pos hγ2 hl2).ne']
    constructor <;> intro h <;> linarith
  have hlow : p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) → ∀ t, p (t + 1) / p t = caganLo γ1 γ2 g := by
    intro h t
    have hc := hmin_iff.1 h
    rw [hcl (t + 1), hcl t, caganP, caganP, hc]
    have hp0 := (he.1 0).ne'
    have hl : caganLo γ1 γ2 g ^ t ≠ 0 := pow_ne_zero _ (by linarith)
    simp only [sub_zero, zero_mul, add_zero, pow_succ]
    field_simp
  refine ⟨hlow, fun π' hπ hlt => ?_⟩
  have hmin : p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) := by
    rcases lt_trichotomy (p 0) (M0 / (γ2 * (caganHi γ1 γ2 g - 1))) with h | h | h
    · exact absurd ((exercise_5_7_b hγ2 hg hgap hD hM0 (p 0) (he.1 0)).1 ⟨p, M, rfl, he⟩)
        (not_le.2 h)
    · exact h
    · have := tendsto_nhds_unique hπ (exercise_5_7_c hγ2 hg hgap hD he h).1
      linarith
  refine ⟨hmin, ?_⟩
  have hc : Tendsto (fun t => p (t + 1) / p t) atTop (𝓝 (caganLo γ1 γ2 g)) := by
    simp only [hlow hmin]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hπ hc

/-- **Exercise 5.7(e)–(f)** (LS, p. 148): comparative statics in the deficit `g` (for admissible
`g < g'`): a larger permanent deficit lowers the higher stationary inflation rate and raises the
lower one; so the "larger permanent deficits cause larger inflation rates" view holds only at
the low-inflation equilibrium (the high one is on the wrong side of the Laffer curve). -/
theorem exercise_5_7_e {γ1 γ2 g g' : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgg : g < g')
    (hgap : γ2 + g' < γ1) (hD' : 0 < caganDisc γ1 γ2 g') :
    caganHi γ1 γ2 g' < caganHi γ1 γ2 g ∧ caganLo γ1 γ2 g < caganLo γ1 γ2 g' := by
  have hD : caganDisc γ1 γ2 g' < caganDisc γ1 γ2 g := by
    simp only [caganDisc]; nlinarith
  have hDg : 0 < caganDisc γ1 γ2 g := hD'.trans hD
  have hsq : Real.sqrt (caganDisc γ1 γ2 g') < Real.sqrt (caganDisc γ1 γ2 g) :=
    Real.sqrt_lt_sqrt hD'.le hD
  have hhi : caganHi γ1 γ2 g' < caganHi γ1 γ2 g := by
    simp only [caganHi]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  refine ⟨hhi, ?_⟩
  obtain ⟨-, -, -, hp, -, -, -⟩ := cagan_roots hγ2 hg (by linarith) hDg
  obtain ⟨-, -, -, hp', -, -, -⟩ := cagan_roots hγ2 (hg.trans hgg) hgap hD'
  obtain ⟨-, -, -, -, h1, h2, -⟩ := cagan_roots hγ2 (hg.trans hgg) hgap hD'
  have hpos : 0 < caganHi γ1 γ2 g' := by linarith
  have hpos2 : 0 < caganHi γ1 γ2 g := hpos.trans hhi
  have e1 : caganLo γ1 γ2 g = γ1 / γ2 / caganHi γ1 γ2 g := by
    rw [← hp, mul_div_cancel_right₀ _ hpos2.ne']
  have e2 : caganLo γ1 γ2 g' = γ1 / γ2 / caganHi γ1 γ2 g' := by
    rw [← hp', mul_div_cancel_right₀ _ hpos.ne']
  rw [e1, e2]
  exact div_lt_div_of_pos_left (div_pos (by linarith) hγ2) hpos hhi

/-- **Exercise 5.7(a)–(e)** (LS, p. 148) at the book's numbers `γ₁ = 100`, `γ₂ = 50`,
`g = 0.05`: the assumptions hold, the stationary rates are `1.001 < λ₁ < 1.0011` and
`1.9979 < λ₂ < 1.9981`; with `g = 0.075` the assumptions still hold. -/
theorem exercise_5_7_numbers :
    caganDisc 100 50 0.05 = 2485.0025 ∧ 1.001 < caganLo 100 50 0.05 ∧
      caganLo 100 50 0.05 < 1.0011 ∧ 1.9979 < caganHi 100 50 0.05 ∧
      caganHi 100 50 0.05 < 1.9981 ∧ 0 < caganDisc 100 50 0.075 := by
  have hD : caganDisc 100 50 0.05 = 2485.0025 := by norm_num [caganDisc]
  have hs1 : (49.84 : ℝ) < Real.sqrt 2485.0025 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2485.0025 < 49.85 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hD, ?_, ?_, ?_, ?_, by norm_num [caganDisc]⟩
  · rw [caganLo, hD, lt_div_iff₀ (by norm_num)]; linarith
  · rw [caganLo, hD, div_lt_iff₀ (by norm_num)]; linarith
  · rw [caganHi, hD, lt_div_iff₀ (by norm_num)]; linarith
  · rw [caganHi, hD, div_lt_iff₀ (by norm_num)]; linarith

/-! ### Certainty equivalence for a general LQ problem (Exercises 5.8, 5.9) -/

omit [Fintype U] [DecidableEq U] in
/-- Certainty equivalence for a general LQ problem (with cross term), used in Exercises 5.8(a)
and 5.9(b): if `P ⪰ 0` solves the Riccati equation, then for any two shock loadings `C`, `C'`
the stochastic Bellman equations with `v_C(z) = −z'Pz − β(1 − β)⁻¹tr(PCC')` have the same
maximisers, `u = −Fx` with `F` independent of the loading. -/
theorem exq_certainty [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
    {ν : Measure (E → ℝ)} (hν : LSShockLaw ν) (L : LSProblem X U E) (C' : Matrix X E ℝ)
    (hR : L.R.PosDef) (hβ0 : 0 ≤ L.β) (hβ1 : L.β < 1) {P : Matrix X X ℝ} (hP : P.PosSemidef)
    (hfix : L.T P = P) (x : X → ℝ) (u : U → ℝ) :
    (L.bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) x u =
        -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ)) ↔ u = -(L.F P *ᵥ x)) ∧
      (({ L with C := C' } : LSProblem X U E).bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) -
          (1 - L.β)⁻¹ * (L.β * trace (P * C' * C'ᵀ))) x u =
        -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * C' * C'ᵀ)) ↔ u = -(L.F P *ᵥ x)) :=
  ⟨(L.eq_9_16_9_17 hν hR hβ0 hβ1 hP hfix x).2 u,
    (({ L with C := C' } : LSProblem X U E).eq_9_16_9_17 hν hR hβ0 hβ1 hP hfix x).2 u⟩

/-! ### Exercise 5.8: tax smoothing -/

/-- LS, Exercise 5.8(a): the transition on `x_t = (b_t, g_{Pt}, g_{Tt}, 1)` with control
`u_t = b_{t+1}`. -/
def ex58A (ρ μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, ρ, (1 - ρ) * μ; 0, 0, 0, 1]

/-- LS, Exercise 5.8(a): the control matrix. -/
def ex58B : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]

/-- LS, Exercise 5.8(a): the shock loadings of `(ε₁, ε₂)`. -/
def ex58C (c1 c2 : ℝ) : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; c1, 0; 0, c2; 0, 0]

/-- **Exercise 5.8(a)** (LS, p. 149): with state `x_t = (b_t, g_{Pt}, g_{Tt}, 1)` and control
`u_t = b_{t+1}`, the laws of motion (2) are `x_{t+1} = Ax_t + Bu_t + Cε_{t+1}`, the budget (4)
gives `T_t = h'x_t + qu_t` with `h = (−1, 1, 1, 0)`, and the loss
`W(T_t) = w₁T_t + w₂T_t²/2` is the quadratic form `x'Rx + u'Qu + 2u'Hx` with
`R = (w₂/2)hh' + (w₁/2)(he' + eh')`, `Q = w₂q²/2`, `H = q((w₂/2)h + (w₁/2)e)'`, `e = (0, 0, 0, 1)`;
so the problem is an LQ problem (with cross term) whose value function is quadratic and whose
decision rule is linear (Exercise 5.1, `exq_certainty`). -/
theorem exercise_5_8_a (ρ μ c1 c2 q w1 w2 b gP gT b' e1 e2 : ℝ) :
    ex58A ρ μ *ᵥ ![b, gP, gT, 1] + ex58B *ᵥ ![b'] + ex58C c1 c2 *ᵥ ![e1, e2] =
        ![b', gP + c1 * e1, (1 - ρ) * μ + ρ * gT + c2 * e2, 1] ∧
      w1 * (gT + gP + q * b' - b) + w2 / 2 * (gT + gP + q * b' - b) ^ 2 =
        ![b, gP, gT, 1] ⬝ᵥ (((w2 / 2) • vecMulVec ![-1, 1, 1, 0] ![-1, 1, 1, 0] +
            (w1 / 2) • (vecMulVec ![-1, 1, 1, 0] ![0, 0, 0, 1] +
              vecMulVec ![0, 0, 0, 1] ![-1, 1, 1, 0])) *ᵥ ![b, gP, gT, 1]) +
          ![b'] ⬝ᵥ ((w2 / 2 * q ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![b']) +
          2 * (![b'] ⬝ᵥ ((Matrix.of fun _ j => q * (w2 / 2 * ![-1, 1, 1, 0] j +
            w1 / 2 * ![0, 0, 0, 1] j)) *ᵥ ![b, gP, gT, 1])) := by
  constructor
  · ext k
    fin_cases k <;> simp [ex58A, ex58B, ex58C]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- **Exercise 5.8(b)** (LS, p. 150): under a linear tax rule, i.e. the decision rule
`b_{t+1} = −Fx_t`, the joint law of motion is the linear state-space system
`x_{t+1} = (A − BF)x_t + Cε_{t+1}`, with taxes `T_t = (h − qF')'x_t` linear in the state. -/
theorem exercise_5_8_b (ρ μ c1 c2 q : ℝ) (F : Matrix (Fin 1) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (ε : Fin 2 → ℝ) :
    ex58A ρ μ *ᵥ x + ex58B *ᵥ (-(F *ᵥ x)) + ex58C c1 c2 *ᵥ ε =
        (ex58A ρ μ - ex58B * F) *ᵥ x + ex58C c1 c2 *ᵥ ε ∧
      ![-1, 1, 1, 0] ⬝ᵥ x + q * (-(F *ᵥ x)) 0 = (![-1, 1, 1, 0] - q • fun j => F 0 j) ⬝ᵥ x := by
  constructor
  · rw [sub_mulVec, mulVec_neg, ← mulVec_mulVec, sub_eq_add_neg]
  · simp [dotProduct, mulVec, Fin.sum_univ_four]
    ring

/-! ### Exercise 5.9: a permanent income planner -/

/-- LS, Exercise 5.9 Part I(a): the transition on `x_t = (k_t, b_t, d_t, 1)` with control `c_t`
(`k_{t+1} = (γ + 1 − δ)k_t + d_t − c_t`). -/
def ex59A (γ δ ρb ρd μb μd : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![γ + 1 - δ, 0, 1, 0; 0, ρb, 0, μb * (1 - ρb); 0, 0, ρd, μd * (1 - ρd); 0, 0, 0, 1]

/-- LS, Exercise 5.9: the control matrix. -/
def ex59B : Matrix (Fin 4) (Fin 1) ℝ := !![-1; 0; 0; 0]

/-- LS, Exercise 5.9: the shock loadings `(σ_b, σ_d)`. -/
def ex59C (σb σd : ℝ) : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; σb, 0; 0, σd; 0, 0]

/-- **Exercise 5.9 Part I(a)** (LS, pp. 150–151): with state `x_t = (k_t, b_t, d_t, 1)` and
control `c_t` (so `i_t = γk_t + d_t − c_t`), the technology and shock processes are
`x_{t+1} = Ax_t + Bc_t + Cε_{t+1}`, and the loss `.5[(c_t − b_t)² + ei_t²]` is
`x'Rx + c'Qc + 2c'Hx` with `R = .5(mm' + enn')`, `Q = .5(1 + e)`, `H = .5(m − en)'`,
`m = (0, −1, 0, 0)`, `n = (γ, 0, 1, 0)`. -/
theorem exercise_5_9_a (γ δ ρb ρd μb μd σb σd e k b d c eb ed : ℝ) :
    ex59A γ δ ρb ρd μb μd *ᵥ ![k, b, d, 1] + ex59B *ᵥ ![c] + ex59C σb σd *ᵥ ![eb, ed] =
        ![(1 - δ) * k + (γ * k + d - c), μb * (1 - ρb) + ρb * b + σb * eb,
          μd * (1 - ρd) + ρd * d + σd * ed, 1] ∧
      (1 / 2 : ℝ) * ((c - b) ^ 2 + e * (γ * k + d - c) ^ 2) =
        ![k, b, d, 1] ⬝ᵥ (((1 / 2 : ℝ) • (vecMulVec ![0, -1, 0, 0] ![0, -1, 0, 0] +
            e • vecMulVec ![γ, 0, 1, 0] ![γ, 0, 1, 0])) *ᵥ ![k, b, d, 1]) +
          ![c] ⬝ᵥ (((1 + e) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![c]) +
          2 * (![c] ⬝ᵥ ((Matrix.of fun _ j => (1 / 2 : ℝ) * (![0, -1, 0, 0] j -
            e * ![γ, 0, 1, 0] j)) *ᵥ ![k, b, d, 1])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex59A, ex59B, ex59C]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- **Exercise 5.9 Part I(b)** (LS, p. 151): by certainty equivalence the decision rule does not
depend on `σ_b`, `σ_d`: the stochastic Bellman equations for the problem's loading
`C = C(σ_b, σ_d)` and any other `C(σ_b', σ_d')` have the same maximisers `c = −Fx` (`F` is the
same matrix for every `σ`'s). -/
theorem exercise_5_9_b {ν : Measure (Fin 2 → ℝ)} (hν : LSShockLaw ν) (L : LSProblem (Fin 4)
    (Fin 1) (Fin 2)) (σb' σd' : ℝ) (hR : L.R.PosDef)
    (hβ0 : 0 ≤ L.β) (hβ1 : L.β < 1) {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.PosSemidef)
    (hfix : L.T P = P) (x : Fin 4 → ℝ) (u : Fin 1 → ℝ) :
    (L.bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) x u =
        -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) ↔
      (({ L with C := ex59C σb' σd' } : LSProblem (Fin 4) (Fin 1) (Fin 2)).bellObj ν
          (fun z => -(z ⬝ᵥ (P *ᵥ z)) -
            (1 - L.β)⁻¹ * (L.β * trace (P * ex59C σb' σd' * (ex59C σb' σd')ᵀ))) x u =
        -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * ex59C σb' σd' * (ex59C σb' σd')ᵀ))) := by
  have h := exq_certainty hν L (ex59C σb' σd') hR hβ0 hβ1 hP hfix x u
  rw [h.1, h.2]

/-- LS, Exercise 5.9, p. 151 (correction): the gross return on capital is `γ + 1 − δ` (one unit
of consumption forgone at `t` raises `k_{t+1}` by one and the resources of `t + 1` by
`γ + 1 − δ`), so the Hall–Friedman condition is `β(γ + 1 − δ) = 1`; the printed `βγ(1 − δ) = 1`
is a different condition: at `β = δ = 1/2`, `γ = 4` it holds while `β(γ + 1 − δ) = 9/4`. -/
theorem exercise_5_9_return (γ δ ρb ρd μb μd : ℝ) :
    ex59A γ δ ρb ρd μb μd 0 0 = γ + 1 - δ ∧
      ((1 / 2 : ℝ) * 4 * (1 - 1 / 2) = 1 ∧ (1 / 2 : ℝ) * (4 + 1 - 1 / 2) ≠ 1) := by
  refine ⟨by simp [ex59A], by norm_num, by norm_num⟩

/-! ### Exercise 5.10: evaluating and improving a fixed rule -/

/-- LS, Exercise 5.10(a): the closed loop on `x_t = (k_t, y_t, y_{t−1}, 1)` under
`c_t = αy_t + (R − 1)k_t`. -/
def ex510A (Rr α ρ1 ρ2 μy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Rr * (2 - Rr), Rr * (1 - α), 0, 0; 0, ρ1, ρ2, μy * (1 - ρ1 - ρ2); 0, 1, 0, 0; 0, 0, 0, 1]

/-- LS, Exercise 5.10: the shock loading. -/
def ex510C (σ : ℝ) : Matrix (Fin 4) (Fin 1) ℝ := !![0; σ; 0; 0]

/-- **Exercise 5.10(a)** (LS, p. 152): under the rule `c_t = αy_t + (R − 1)k_t` the state
`x_t = (k_t, y_t, y_{t−1}, 1)` follows `x_{t+1} = A_cx_t + Cε_{t+1}` and
`(c_t − b)² = x_t'hh'x_t`, `h = (R − 1, α, 0, −b)`; so the value is `−.5(x'Vx + d)` with
`V = hh' + βA_c'VA_c` and `d = β(1 − β)⁻¹tr(VCC')` (`exq_bellman`). -/
theorem exercise_5_10_a (Rr α ρ1 ρ2 μy σ b k y y1 e : ℝ) :
    ex510A Rr α ρ1 ρ2 μy *ᵥ ![k, y, y1, 1] + ex510C σ *ᵥ ![e] =
        ![Rr * (k + y - (α * y + (Rr - 1) * k)),
          μy * (1 - ρ1 - ρ2) + ρ1 * y + ρ2 * y1 + σ * e, y, 1] ∧
      (α * y + (Rr - 1) * k - b) ^ 2 =
        ![k, y, y1, 1] ⬝ᵥ (vecMulVec ![Rr - 1, α, 0, -b] ![Rr - 1, α, 0, -b] *ᵥ
          ![k, y, y1, 1]) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex510A, ex510C]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four, vecMulVec_apply]
    ring

/-- LS, Exercise 5.10(b): the controlled transition, `k_{t+1} = R(k_t + y_t − c_t)`. -/
def ex510Au (Rr ρ1 ρ2 μy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Rr, Rr, 0, 0; 0, ρ1, ρ2, μy * (1 - ρ1 - ρ2); 0, 1, 0, 0; 0, 0, 0, 1]

/-- **Exercise 5.10(b)** (LS, p. 152): for the Howard improvement step, the consumer's problem
with control `c_t` is `x_{t+1} = Ax_t + Bc_t + Cε_{t+1}`, `B = (−R, 0, 0, 0)'`, with loss
`(c − b)² = x'Rx + c'Qc + 2c'Hx`, `R = b²ee'`, `Q = 1`, `H = −be'`, `e = (0, 0, 0, 1)`; the improved
rule is the maximiser of Exercise 5.1 at the value matrix `V` of the old rule
(`exercise_5_1_a`). -/
theorem exercise_5_10_b (Rr ρ1 ρ2 μy σ b k y y1 c e : ℝ) :
    ex510Au Rr ρ1 ρ2 μy *ᵥ ![k, y, y1, 1] + !![-Rr; 0; 0; 0] *ᵥ ![c] + ex510C σ *ᵥ ![e] =
        ![Rr * (k + y - c), μy * (1 - ρ1 - ρ2) + ρ1 * y + ρ2 * y1 + σ * e, y, 1] ∧
      (c - b) ^ 2 = ![k, y, y1, 1] ⬝ᵥ ((b ^ 2 • vecMulVec ![0, 0, 0, 1] ![0, 0, 0, 1]) *ᵥ
          ![k, y, y1, 1]) + ![c] ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![c]) +
        2 * (![c] ⬝ᵥ ((Matrix.of fun _ j => -b * ![0, 0, 0, 1] j) *ᵥ ![k, y, y1, 1])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex510Au, ex510C]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-! ### Exercises 5.11–5.14 -/

/-- LS, Exercise 5.11(a): the transition on `x_t = (y_t, Y_t, 1)` with control
`v_t = y_{t+1} − y_t`. -/
def ex511A (H0 H1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, H1, H0; 0, 0, 1]

/-- LS, Exercise 5.11(a): the return matrix, `(A₀ − A₁Y)y = −x'Rx`. -/
noncomputable def ex511R (A0 A1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, A1 / 2, -A0 / 2; A1 / 2, 0, 0; -A0 / 2, 0, 0]

/-- **Exercise 5.11(a)** (LS, pp. 152–153): the firm's Bellman equation
`v(y, Y) = max_v {(A₀ − A₁Y)y − .5dv² + βv(y + v, H₀ + H₁Y)}` is that of a regulator on
`x = (y, Y, 1)`: `x' = Ax + Bv` and `R_t = −(x'Rx + v'Qv)` with `Q = d/2`. -/
theorem exercise_5_11_a (A0 A1 H0 H1 d y Y v : ℝ) :
    ex511A H0 H1 *ᵥ ![y, Y, 1] + !![1; 0; 0] *ᵥ ![v] = ![y + v, H0 + H1 * Y, 1] ∧
      (A0 - A1 * Y) * y - d / 2 * v ^ 2 =
        -(![y, Y, 1] ⬝ᵥ (ex511R A0 A1 *ᵥ ![y, Y, 1]) +
          ![v] ⬝ᵥ ((d / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![v])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex511A]
    all_goals ring
  · simp [ex511R, mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- LS, Exercise 5.12(a): the transition on `x_t = (y_t, Y_t, 1, u_t)`. -/
def ex512A (H0 H1 H2 ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, H1, H0, H2; 0, 0, 1, 0; 0, 0, 0, ρ]

/-- LS, Exercise 5.12(a): the return matrix, `(A₀ − A₁Y + u)y = −x'Rx`. -/
noncomputable def ex512R (A0 A1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, A1 / 2, -A0 / 2, -1 / 2; A1 / 2, 0, 0, 0; -A0 / 2, 0, 0, 0; -1 / 2, 0, 0, 0]

/-- **Exercise 5.12(a)** (LS, pp. 153–154): with the demand shock in the state
`x = (y, Y, 1, u)`, `x' = Ax + Bv + Cε` and `p_ty_t − .5dv_t² = −(x'Rx + v'Qv)`. -/
theorem exercise_5_12_a (A0 A1 H0 H1 H2 ρ σu d y Y u v e : ℝ) :
    ex512A H0 H1 H2 ρ *ᵥ ![y, Y, 1, u] + !![1; 0; 0; 0] *ᵥ ![v] + !![0; 0; 0; σu] *ᵥ ![e] =
        ![y + v, H0 + H1 * Y + H2 * u, 1, ρ * u + σu * e] ∧
      (A0 - A1 * Y + u) * y - d / 2 * v ^ 2 =
        -(![y, Y, 1, u] ⬝ᵥ (ex512R A0 A1 *ᵥ ![y, Y, 1, u]) +
          ![v] ⬝ᵥ ((d / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![v])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex512A]
    all_goals ring
  · simp [ex512R, mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- LS, Exercise 5.13(a): the transition on `x_t = (a_t, y_t, y_{t−1}, 1)`. -/
def ex513A (Rr ρ1 ρ2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Rr, 1, 0, 0; 0, ρ1, ρ2, 1 - ρ1 - ρ2; 0, 1, 0, 0; 0, 0, 0, 1]

/-- **Exercise 5.13(a)** (LS, p. 154): the household's Bellman equation is that of a stochastic
regulator on `x = (a, y, y_{−1}, 1)` with control `c`: `x' = Ax + Bc + Cε` and
`.5(c − b)² + .5εa² = x'Rx + c'Qc + 2c'Hx` with `R = .5(b²e₄e₄' + εe₁e₁')`, `Q = .5`,
`H = −.5be₄'` (`ε` the asset penalty, here `pen`). -/
theorem exercise_5_13_a (Rr ρ1 ρ2 σy b pen a y y1 c e : ℝ) :
    ex513A Rr ρ1 ρ2 *ᵥ ![a, y, y1, 1] + !![-1; 0; 0; 0] *ᵥ ![c] + !![0; σy; 0; 0] *ᵥ ![e] =
        ![Rr * a + y - c, (1 - ρ1 - ρ2) + ρ1 * y + ρ2 * y1 + σy * e, y, 1] ∧
      (1 / 2 : ℝ) * (c - b) ^ 2 + (1 / 2 : ℝ) * pen * a ^ 2 =
        ![a, y, y1, 1] ⬝ᵥ (((1 / 2 : ℝ) • (b ^ 2 • vecMulVec ![0, 0, 0, 1] ![0, 0, 0, 1] +
            pen • vecMulVec ![1, 0, 0, 0] ![1, 0, 0, 0])) *ᵥ ![a, y, y1, 1]) +
          ![c] ⬝ᵥ ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![c]) +
          2 * (![c] ⬝ᵥ ((Matrix.of fun _ j => -(1 / 2 : ℝ) * b * ![0, 0, 0, 1] j) *ᵥ
            ![a, y, y1, 1])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex513A]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- LS, Exercise 5.14(a): the transition on `x_t = (a_t, y_t, y_{t−1}, y_{t−2}, y_{t−3}, 1)`. -/
def ex514A (Rr ρ1 ρ2 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![Rr, 1, 0, 0, 0, 0; 0, ρ1, 0, 0, ρ2, 1 - ρ1 - ρ2; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1]

/-- **Exercise 5.14(a)** (LS, pp. 154–155): with `y_{t+1} = (1 − ρ₁ − ρ₂) + ρ₁y_t + ρ₂y_{t−3}`
the state is `x = (a, y, y_{−1}, y_{−2}, y_{−3}, 1)` and `x' = Ax + Bc + Cε`; the loss is as in
Exercise 5.13 (`exercise_5_13_a`). -/
theorem exercise_5_14_a (Rr ρ1 ρ2 σy a y y1 y2 y3 c e : ℝ) :
    ex514A Rr ρ1 ρ2 *ᵥ ![a, y, y1, y2, y3, 1] + !![-1; 0; 0; 0; 0; 0] *ᵥ ![c] +
        !![0; σy; 0; 0; 0; 0] *ᵥ ![e] =
      ![Rr * a + y - c, (1 - ρ1 - ρ2) + ρ1 * y + ρ2 * y3 + σy * e, y, y1, y2, 1] := by
  ext i
  fin_cases i <;> simp [ex514A]
  all_goals ring

end LS.LinearQuadraticDP

set_option linter.style.longLine false
#print axioms LS.LinearQuadraticDP.lqp
#print axioms LS.LinearQuadraticDP.ric
#print axioms LS.LinearQuadraticDP.gainF
#print axioms LS.LinearQuadraticDP.reg_T_eq
#print axioms LS.LinearQuadraticDP.reg_F_eq
#print axioms LS.LinearQuadraticDP.reg_T_fun
#print axioms LS.LinearQuadraticDP.reg_loss_eq
#print axioms LS.LinearQuadraticDP.eq_5_2_2
#print axioms LS.LinearQuadraticDP.eq_5_2_3
#print axioms LS.LinearQuadraticDP.reg_eq_of_quad
#print axioms LS.LinearQuadraticDP.reg_ric_transpose
#print axioms LS.LinearQuadraticDP.eq_5_2_6
#print axioms LS.LinearQuadraticDP.reg_toSS_riccati
#print axioms LS.LinearQuadraticDP.reg_ric_posSemidef
#print axioms LS.LinearQuadraticDP.eq_5_2_9_scaling
#print axioms LS.LinearQuadraticDP.reg_discount_rescale
#print axioms LS.LinearQuadraticDP.eq_5_2_9
#print axioms LS.LinearQuadraticDP.eq_5_2_7
#print axioms LS.LinearQuadraticDP.eq_5_2_7_detectable
#print axioms LS.LinearQuadraticDP.footnote_5_2
#print axioms LS.LinearQuadraticDP.reg_optimal
#print axioms LS.LinearQuadraticDP.pi_TF_gain_le
#print axioms LS.LinearQuadraticDP.pi_stable_of_le
#print axioms LS.LinearQuadraticDP.pi_le_of_tendsto
#print axioms LS.LinearQuadraticDP.pi_ge_of_tendsto
#print axioms LS.LinearQuadraticDP.pi_PF_le
#print axioms LS.LinearQuadraticDP.piSeq
#print axioms LS.LinearQuadraticDP.pi_step
#print axioms LS.LinearQuadraticDP.pi_tendsto_TF
#print axioms LS.LinearQuadraticDP.pi_converges
#print axioms LS.LinearQuadraticDP.pval
#print axioms LS.LinearQuadraticDP.pi_toSS_closedLoop
#print axioms LS.LinearQuadraticDP.pi_toSS_costMat
#print axioms LS.LinearQuadraticDP.pi_toSS_gain
#print axioms LS.LinearQuadraticDP.pval_eq_PF
#print axioms LS.LinearQuadraticDP.pval_hasSum
#print axioms LS.LinearQuadraticDP.eq_5_2_10
#print axioms LS.LinearQuadraticDP.eq_5_2_10_value
#print axioms LS.LinearQuadraticDP.eq_5_2_11
#print axioms LS.LinearQuadraticDP.piF
#print axioms LS.LinearQuadraticDP.piF_eq_piSeq
#print axioms LS.LinearQuadraticDP.policy_iteration
#print axioms LS.LinearQuadraticDP.eq_5_3_trace
#print axioms LS.LinearQuadraticDP.eq_5_3_expectation
#print axioms LS.LinearQuadraticDP.reg_bellObj_eq
#print axioms LS.LinearQuadraticDP.eq_5_3_4
#print axioms LS.LinearQuadraticDP.eq_5_3_6
#print axioms LS.LinearQuadraticDP.certainty_equivalence_5_3
#print axioms LS.LinearQuadraticDP.shadowLag
#print axioms LS.LinearQuadraticDP.eq_5_4_1_variation
#print axioms LS.LinearQuadraticDP.eq_5_4_1
#print axioms LS.LinearQuadraticDP.stab_closed_loop
#print axioms LS.LinearQuadraticDP.stab_eigen_solution
#print axioms LS.LinearQuadraticDP.stab_eigen_stable_iff
#print axioms LS.LinearQuadraticDP.proposition_5_1
#print axioms LS.LinearQuadraticDP.proposition_5_1_closed_loop
#print axioms LS.LinearQuadraticDP.assumption_A2
#print axioms LS.LinearQuadraticDP.proposition_5_2
#print axioms LS.LinearQuadraticDP.definition_5_4_stabilizable
#print axioms LS.LinearQuadraticDP.theorem_5_4
#print axioms LS.LinearQuadraticDP.lag_ric_eq
#print axioms LS.LinearQuadraticDP.eq_5_5_2
#print axioms LS.LinearQuadraticDP.lagL
#print axioms LS.LinearQuadraticDP.lagN
#print axioms LS.LinearQuadraticDP.lagM
#print axioms LS.LinearQuadraticDP.eq_5_5_3_system
#print axioms LS.LinearQuadraticDP.lag_det_L
#print axioms LS.LinearQuadraticDP.eq_5_5_4
#print axioms LS.LinearQuadraticDP.lag_S_symm
#print axioms LS.LinearQuadraticDP.eq_5_5_5
#print axioms LS.LinearQuadraticDP.symp_J_inv
#print axioms LS.LinearQuadraticDP.eq_5_5_6
#print axioms LS.LinearQuadraticDP.symp_det_inv
#print axioms LS.LinearQuadraticDP.symp_reciprocal
#print axioms LS.LinearQuadraticDP.eq_5_5_reciprocal
#print axioms LS.LinearQuadraticDP.eq_5_5_8
#print axioms LS.LinearQuadraticDP.w12
#print axioms LS.LinearQuadraticDP.eq_5_5_9
#print axioms LS.LinearQuadraticDP.eq_5_5_9_printed_false
#print axioms LS.LinearQuadraticDP.lag_unstable_zero
#print axioms LS.LinearQuadraticDP.lag_stable_coord
#print axioms LS.LinearQuadraticDP.lag_stable_graph
#print axioms LS.LinearQuadraticDP.eq_5_5_12_identity
#print axioms LS.LinearQuadraticDP.lag_M_graph
#print axioms LS.LinearQuadraticDP.eq_5_5_13
#print axioms LS.LinearQuadraticDP.lag_eigen_scalar
#print axioms LS.LinearQuadraticDP.lag_example
#print axioms LS.LinearQuadraticDP.eq_5_6_2
#print axioms LS.LinearQuadraticDP.eq_5_6_4
#print axioms LS.LinearQuadraticDP.eq_5_6_3a
#print axioms LS.LinearQuadraticDP.eq_5_6_3b
#print axioms LS.LinearQuadraticDP.eq_5_6_3b_printed_false
#print axioms LS.LinearQuadraticDP.eq_5_6_innov
#print axioms LS.LinearQuadraticDP.eq_5_6_5
#print axioms LS.LinearQuadraticDP.kalman_dual
#print axioms LS.LinearQuadraticDP.kalman_dual_iterate
#print axioms LS.LinearQuadraticDP.appA_grad_linear
#print axioms LS.LinearQuadraticDP.appA_grad_quad
#print axioms LS.LinearQuadraticDP.appA_grad_bilinear_y
#print axioms LS.LinearQuadraticDP.appA_grad_bilinear_z
#print axioms LS.LinearQuadraticDP.appA_hessian
#print axioms LS.LinearQuadraticDP.appA_deriv_A
#print axioms LS.LinearQuadraticDP.appA_deriv_B
#print axioms LS.LinearQuadraticDP.appA_inv_eigen
#print axioms LS.LinearQuadraticDP.appA_sylvester
#print axioms LS.LinearQuadraticDP.appA_lyapunov
#print axioms LS.LinearQuadraticDP.lqpH
#print axioms LS.LinearQuadraticDP.ricH
#print axioms LS.LinearQuadraticDP.gainH
#print axioms LS.LinearQuadraticDP.exq_T_eq
#print axioms LS.LinearQuadraticDP.exq_F_eq
#print axioms LS.LinearQuadraticDP.exq_loss_eq
#print axioms LS.LinearQuadraticDP.exercise_5_1_a
#print axioms LS.LinearQuadraticDP.exercise_5_1_a_riccati
#print axioms LS.LinearQuadraticDP.exercise_5_2
#print axioms LS.LinearQuadraticDP.ex53A
#print axioms LS.LinearQuadraticDP.ex53B
#print axioms LS.LinearQuadraticDP.ex53h
#print axioms LS.LinearQuadraticDP.exercise_5_3_a
#print axioms LS.LinearQuadraticDP.ex54A
#print axioms LS.LinearQuadraticDP.ex54B
#print axioms LS.LinearQuadraticDP.ex54g
#print axioms LS.LinearQuadraticDP.exercise_5_4_a
#print axioms LS.LinearQuadraticDP.ex55A
#print axioms LS.LinearQuadraticDP.ex55C
#print axioms LS.LinearQuadraticDP.exercise_5_5_state
#print axioms LS.LinearQuadraticDP.exercise_5_5_decomp
#print axioms LS.LinearQuadraticDP.exercise_5_5
#print axioms LS.LinearQuadraticDP.exq_bellman
#print axioms LS.LinearQuadraticDP.ex56A
#print axioms LS.LinearQuadraticDP.ex56C
#print axioms LS.LinearQuadraticDP.ex56H
#print axioms LS.LinearQuadraticDP.exercise_5_6_state
#print axioms LS.LinearQuadraticDP.exercise_5_6_a
#print axioms LS.LinearQuadraticDP.exercise_5_6_b
#print axioms LS.LinearQuadraticDP.caganEq
#print axioms LS.LinearQuadraticDP.caganDisc
#print axioms LS.LinearQuadraticDP.caganLo
#print axioms LS.LinearQuadraticDP.caganHi
#print axioms LS.LinearQuadraticDP.exercise_5_7_stationary
#print axioms LS.LinearQuadraticDP.cagan_roots
#print axioms LS.LinearQuadraticDP.cagan_char
#print axioms LS.LinearQuadraticDP.caganC2
#print axioms LS.LinearQuadraticDP.caganP
#print axioms LS.LinearQuadraticDP.exercise_5_7_solution
#print axioms LS.LinearQuadraticDP.exercise_5_7_b
#print axioms LS.LinearQuadraticDP.exercise_5_7_c
#print axioms LS.LinearQuadraticDP.exercise_5_7_d
#print axioms LS.LinearQuadraticDP.exercise_5_7_e
#print axioms LS.LinearQuadraticDP.exercise_5_7_numbers
#print axioms LS.LinearQuadraticDP.exq_certainty
#print axioms LS.LinearQuadraticDP.ex58A
#print axioms LS.LinearQuadraticDP.ex58B
#print axioms LS.LinearQuadraticDP.ex58C
#print axioms LS.LinearQuadraticDP.exercise_5_8_a
#print axioms LS.LinearQuadraticDP.exercise_5_8_b
#print axioms LS.LinearQuadraticDP.ex59A
#print axioms LS.LinearQuadraticDP.ex59B
#print axioms LS.LinearQuadraticDP.ex59C
#print axioms LS.LinearQuadraticDP.exercise_5_9_a
#print axioms LS.LinearQuadraticDP.exercise_5_9_b
#print axioms LS.LinearQuadraticDP.exercise_5_9_return
#print axioms LS.LinearQuadraticDP.ex510A
#print axioms LS.LinearQuadraticDP.ex510C
#print axioms LS.LinearQuadraticDP.exercise_5_10_a
#print axioms LS.LinearQuadraticDP.ex510Au
#print axioms LS.LinearQuadraticDP.exercise_5_10_b
#print axioms LS.LinearQuadraticDP.ex511A
#print axioms LS.LinearQuadraticDP.ex511R
#print axioms LS.LinearQuadraticDP.exercise_5_11_a
#print axioms LS.LinearQuadraticDP.ex512A
#print axioms LS.LinearQuadraticDP.ex512R
#print axioms LS.LinearQuadraticDP.exercise_5_12_a
#print axioms LS.LinearQuadraticDP.ex513A
#print axioms LS.LinearQuadraticDP.exercise_5_13_a
#print axioms LS.LinearQuadraticDP.ex514A
#print axioms LS.LinearQuadraticDP.exercise_5_14_a
