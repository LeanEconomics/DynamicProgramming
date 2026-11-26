/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSLinearQuadraticDP.PolicyIteration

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
