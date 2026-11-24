/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LinearQuadratic.LSInfiniteHorizon
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Notation

/-!
# The stochastic linear-quadratic model

HM, §2.4 and Appendix A.3, pp. 88–91 and 111–112. The law of motion (2.12)
`x_{t+1} = Ax_t + Bu_t + ε_{t+1}` with `E ε = 0`, `E εεᵀ = Σ`, and the return (2.14)
`g(x, u) = xᵀQx + 2uᵀSx + uᵀRu` (`S` is `m × n`), discount factor `β`. The book's problem is
Miao's `LSProblem` with `S ↦ Sᵀ` (`LQModel.toLS`); its Riccati operator, gain and
completing-the-square identity are reused (`Miao.LinearQuadratic.LSProblem.loss_add_cont`).

* (2.14): `g(x, u) = [xᵀ, uᵀ][[Q, Sᵀ], [S, R]][x; u]` (`eq_2_14`); concavity requires `Q ≤ 0`
  and `R ≤ 0` (`lq_concave_needs`) but these do not suffice (`lq_concave_not_sufficient`).
* Appendix A.3: `E[(y + ε)ᵀP(y + ε)] = yᵀPy + tr(PΣ)` (`eq_A_3_trace`); hence the expectation
  in (2.16) is (2.17) (`eq_2_17`), with the expansion
  `(Ax + Bu)ᵀP(Ax + Bu) = xᵀAᵀPAx + 2βxᵀAᵀPBu + uᵀBᵀPBu` (`eq_A_3_2`).
* The first-order condition: the right side of (2.17) along `u + tv` is
  `rhs(u) + 2t v·((R + βBᵀPB)u + (S + βBᵀPA)x) + t² vᵀ(R + βBᵀPB)v` (`lq_rhs_line`), its
  derivative at `t = 0` (`lq_rhs_deriv`), and it vanishes iff `u = −Fx` (2.18) (`eq_2_18`).
* (A.3.4) and the DARE (2.19): at `u = −Fx` the right side is
  `xᵀ(Q + βAᵀPA − DᵀC D)x + β tr(PΣ) + βd` with `C = (R + βBᵀPB)⁻¹`, `D = S + βBᵀPA`
  (`eq_A_3_4`); if `P` solves (2.19), `d = β tr(PΣ)/(1 − β)` and `R + βBᵀPB` is negative
  definite, then `v(x) = xᵀPx + d` solves the Bellman equation (2.15)/(2.16) with the unique
  maximiser (2.18) (`eq_2_18_2_19`, `eq_2_15`); the constant `d` is forced (`eq_2_19_d`).
* The Riccati iteration (p. 91): a fixed point is a DARE solution (`lq_riccati_iter_fixed`);
  with `S = 0`, `Q, R` negative definite and `(√βA, √βB)` controllable or stabilisable, the DARE
  has a unique negative semidefinite solution and the iteration converges to it from every
  negative semidefinite `P₀`, e.g. `P₀ = −0.01I` (`lq_riccati_iteration_converges`; the book
  states no conditions).
* The closed loop `x_{t+1} = (A − BF)x_t + ε_{t+1}` (`lq_closed_loop`).
* Certainty equivalence (§2.4.3): `F`, the DARE and the maximiser do not involve `Σ`
  (`lq_certainty_equivalence`).

**Corrections.** (2.17) prints `2uSx` for `2uᵀSx`. Appendix A.3 (p. 112) prints
`P = Q + βAᵀPA + DᵀCᵀD`; the sign is wrong: (A.3.4) gives `P = Q + βAᵀPA − DᵀCᵀD`, which is (2.19)
(`eq_A_3_printed_false`: a scalar model where `P = −2` solves (2.19), and the Bellman equation,
but not the printed equation). The same page writes `xᵀDᵀCᵀ(R + βBᵀPB)CDx = xᵀDᵀCᵀD`, dropping
the trailing `x`.
-/

namespace HM.PerturbationTools

open Matrix Filter Topology MeasureTheory

open scoped MatrixOrder

/-- HM, §2.4.1, p. 89: the stochastic LQ model: law of motion `x' = Ax + Bu + ε` (2.12), return
`xᵀQx + 2uᵀSx + uᵀRu` (2.14) with `S : m × n`, discount factor `β`. -/
structure LQModel (X U : Type*) where
  /-- the state transition matrix -/
  A : Matrix X X ℝ
  /-- the control matrix -/
  B : Matrix X U ℝ
  /-- the state weight -/
  Q : Matrix X X ℝ
  /-- the control weight -/
  R : Matrix U U ℝ
  /-- the cross weight (`m × n`) -/
  S : Matrix U X ℝ
  /-- the discount factor -/
  β : ℝ

namespace LQModel

variable {X U : Type*} [Fintype X] [Fintype U] (M : LQModel X U)

/-- **HM, (2.14)**, p. 89: the current-period return `g(x, u) = xᵀQx + 2uᵀSx + uᵀRu`. -/
def lqReturn (x : X → ℝ) (u : U → ℝ) : ℝ :=
  x ⬝ᵥ (M.Q *ᵥ x) + 2 * (u ⬝ᵥ (M.S *ᵥ x)) + u ⬝ᵥ (M.R *ᵥ u)

/-- The book's problem as Miao's `LSProblem` (`S ↦ Sᵀ`; the shock loading is not used). -/
def toLS : Miao.LinearQuadratic.LSProblem X U X := ⟨M.A, M.B, 0, M.Q, M.R, M.Sᵀ, M.β⟩

/-- HM, (2.18): `R + βBᵀPB` (the inverse of `C` in Appendix A.3). -/
def lqG (P : Matrix X X ℝ) : Matrix U U ℝ := M.R + M.β • (M.Bᵀ * P * M.B)

/-- HM, (2.18): `D = S + βBᵀPA`. -/
def lqD (P : Matrix X X ℝ) : Matrix U X ℝ := M.S + M.β • (M.Bᵀ * P * M.A)

variable [DecidableEq U]

/-- **HM, (2.18)**, p. 90: the feedback matrix `F = (R + βBᵀPB)⁻¹(S + βBᵀPA)`. -/
noncomputable def lqF (P : Matrix X X ℝ) : Matrix U X ℝ := (M.lqG P)⁻¹ * M.lqD P

/-- **HM, (2.19)**, p. 90: the right side of the DARE,
`Q + βAᵀPA − (S + βBᵀPA)ᵀ(R + βBᵀPB)⁻¹(S + βBᵀPA)`. -/
noncomputable def lqRiccati (P : Matrix X X ℝ) : Matrix X X ℝ :=
  M.Q + M.β • (M.Aᵀ * P * M.A) - (M.lqD P)ᵀ * (M.lqG P)⁻¹ * M.lqD P

/-- HM, p. 91: the constant `d = β tr(PΣ)/(1 − β)`. -/
noncomputable def lqConst (P Sig : Matrix X X ℝ) : ℝ := M.β / (1 - M.β) * (P * Sig).trace

/-- **HM, (2.17)**, p. 90: the right side of the Bellman equation after taking expectations,
`g(x, u) + β[(Ax + Bu)ᵀP(Ax + Bu) + tr(PΣ) + d]`. -/
def lqRHS (P Sig : Matrix X X ℝ) (d : ℝ) (x : X → ℝ) (u : U → ℝ) : ℝ :=
  M.lqReturn x u +
    M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)) + (P * Sig).trace + d)

omit [DecidableEq U] in
/-- **HM, (2.14)**, p. 89: `g(x, u) = [xᵀ, uᵀ] [[Q, Sᵀ], [S, R]] [x; u]`. -/
theorem eq_2_14 (x : X → ℝ) (u : U → ℝ) :
    Sum.elim x u ⬝ᵥ (fromBlocks M.Q M.Sᵀ M.S M.R *ᵥ Sum.elim x u) = M.lqReturn x u := by
  have h := M.toLS.quad_joint x u
  simp only [toLS, transpose_transpose] at h
  rw [h, Miao.LinearQuadratic.LSProblem.loss, lqReturn]
  simp only
  rw [Miao.LinearQuadratic.LSProblem.dot_S_comm M.Sᵀ x u, transpose_transpose]
  ring

omit [DecidableEq U] in
/-- HM, p. 89: concavity of `g` "requires" `Q` and `R` negative semidefinite: if `g ≤ 0`
everywhere then `xᵀQx ≤ 0` and `uᵀRu ≤ 0`. -/
theorem lq_concave_needs (h : ∀ x u, M.lqReturn x u ≤ 0) :
    (∀ x, x ⬝ᵥ (M.Q *ᵥ x) ≤ 0) ∧ ∀ u, u ⬝ᵥ (M.R *ᵥ u) ≤ 0 := by
  constructor
  · intro x
    simpa [lqReturn] using h x 0
  · intro u
    simpa [lqReturn] using h 0 u

/-- HM, p. 89: negative semidefinite `Q` and `R` do not make `g` concave: with `n = m = 1`,
`Q = R = 0` and `S = 1`, `g(x, u) = 2ux` takes the value `2` at `x = u = 1` and `−2` at
`x = −u = 1`, so the quadratic form is indefinite. -/
theorem lq_concave_not_sufficient :
    let M : LQModel (Fin 1) (Fin 1) := ⟨0, 0, 0, 0, 1, 1⟩
    M.lqReturn 1 1 = 2 ∧ M.lqReturn 1 (-1) = -2 := by
  intro M
  constructor <;> simp [M, lqReturn, dotProduct]

end LQModel

variable {X U : Type*} [Fintype X] [Fintype U]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ε : Ω → X → ℝ) (Sig : Matrix X X ℝ) in
/-- HM, §2.4.1, p. 89: the shock `ε` of (2.12) under the probability measure `μ`: integrable
components and products, `E ε = 0` and `E εεᵀ = Σ`. -/
structure LQShock : Prop where
  prob : IsProbabilityMeasure μ
  int1 : ∀ i, Integrable (fun ω => ε ω i) μ
  int2 : ∀ i j, Integrable (fun ω => ε ω i * ε ω j) μ
  mean : ∀ i, ∫ ω, ε ω i ∂μ = 0
  cov : ∀ i j, ∫ ω, ε ω i * ε ω j ∂μ = Sig i j

omit [Fintype X] in
/-- A concrete `LQShock`: the degenerate shock `ε = 0` (the deterministic problem of
Problem 2.3), with `Σ = 0`. -/
theorem lqShock_zero {Ω : Type*} [MeasurableSpace Ω] (ω₀ : Ω) :
    LQShock (Measure.dirac ω₀) (fun _ => (0 : X → ℝ)) 0 where
  prob := inferInstance
  int1 _ := integrable_const _
  int2 _ _ := by simp
  mean _ := by simp
  cov _ _ := by simp

/-- Pointwise expansion of `(y + e)ᵀP(y + e)`. -/
theorem lq_quad_expand (P : Matrix X X ℝ) (y e : X → ℝ) :
    (y + e) ⬝ᵥ (P *ᵥ (y + e)) = ∑ i, ∑ j, (P i j * (y i * y j) + P i j * y i * e j +
      P i j * y j * e i + P i j * (e i * e j)) := by
  simp only [dotProduct, mulVec, Pi.add_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **HM, Appendix A.3**, p. 111: `E[(y + ε)ᵀP(y + ε)] = yᵀPy + tr(PΣ)`: the linear forms in `ε`
have expectation zero and `E εᵀPε = ∑ᵢⱼ pᵢⱼσᵢⱼ = tr(PΣ)`. Also the integrand is integrable. -/
theorem eq_A_3_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → X → ℝ}
    {Sig : Matrix X X ℝ} (h : LQShock μ ε Sig) (P : Matrix X X ℝ) (y : X → ℝ) :
    Integrable (fun ω => (y + ε ω) ⬝ᵥ (P *ᵥ (y + ε ω))) μ ∧
      ∫ ω, (y + ε ω) ⬝ᵥ (P *ᵥ (y + ε ω)) ∂μ = y ⬝ᵥ (P *ᵥ y) + (P * Sig).trace := by
  have := h.prob
  have hint : ∀ i j, Integrable (fun ω => P i j * (y i * y j) + P i j * y i * ε ω j +
      P i j * y j * ε ω i + P i j * (ε ω i * ε ω j)) μ := fun i j =>
    (((integrable_const _).add ((h.int1 j).const_mul _)).add ((h.int1 i).const_mul _)).add
      ((h.int2 i j).const_mul _)
  have hval : ∀ i j, ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j +
      P i j * y j * ε ω i + P i j * (ε ω i * ε ω j)) ∂μ =
      P i j * (y i * y j) + P i j * Sig i j := by
    intro i j
    have i1 : Integrable (fun ω => P i j * (y i * y j) + P i j * y i * ε ω j) μ :=
      (integrable_const _).add ((h.int1 j).const_mul _)
    have i2 : Integrable (fun ω => P i j * (y i * y j) + P i j * y i * ε ω j +
        P i j * y j * ε ω i) μ := i1.add ((h.int1 i).const_mul _)
    have e1 : ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j + P i j * y j * ε ω i +
        P i j * (ε ω i * ε ω j)) ∂μ = ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j +
        P i j * y j * ε ω i) ∂μ + ∫ ω, P i j * (ε ω i * ε ω j) ∂μ :=
      integral_add i2 ((h.int2 i j).const_mul _)
    have e2 : ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j + P i j * y j * ε ω i) ∂μ =
        ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j) ∂μ + ∫ ω, P i j * y j * ε ω i ∂μ :=
      integral_add i1 ((h.int1 i).const_mul _)
    have e3 : ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j) ∂μ =
        ∫ _ω, P i j * (y i * y j) ∂μ + ∫ ω, P i j * y i * ε ω j ∂μ :=
      integral_add (integrable_const _) ((h.int1 j).const_mul _)
    rw [e1, e2, e3, integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
      h.mean, h.mean, h.cov]
    simp
  have hsym : ∀ i j, Sig i j = Sig j i := fun i j => by
    rw [← h.cov, ← h.cov]
    simp only [mul_comm]
  simp only [lq_quad_expand]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [fun i => integral_finsetSum (μ := μ) Finset.univ fun j _ => hint i j, hval]
  rw [trace, dotProduct]
  simp only [diag, mul_apply, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym i j]
  ring

namespace LQModel

variable (M : LQModel X U)

/-- The book's guess `v(x) = xᵀPx + d` (p. 90). -/
def lqValue (P : Matrix X X ℝ) (d : ℝ) (x : X → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x) + d

/-- **HM, (2.16)–(2.17)**, p. 90: `g(x, u) + βE[v(Ax + Bu + ε)]` with `v(x) = xᵀPx + d` equals
the right side of (2.17). -/
theorem eq_2_17 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → X → ℝ}
    {Sig : Matrix X X ℝ} (h : LQShock μ ε Sig) (P : Matrix X X ℝ) (d : ℝ) (x : X → ℝ)
    (u : U → ℝ) :
    M.lqReturn x u + M.β * ∫ ω, lqValue P d (M.A *ᵥ x + M.B *ᵥ u + ε ω) ∂μ =
      M.lqRHS P Sig d x u := by
  have := h.prob
  obtain ⟨hi, hv⟩ := eq_A_3_trace h P (M.A *ᵥ x + M.B *ᵥ u)
  rw [lqRHS]
  congr 2
  simp only [lqValue]
  rw [integral_add hi (integrable_const d), hv, integral_const]
  simp

/-- **HM, (A.3.2)**, p. 111: for symmetric `P`,
`(Ax + Bu)ᵀP(Ax + Bu) = xᵀAᵀPAx + 2xᵀAᵀPBu + uᵀBᵀPBu`. -/
theorem eq_A_3_2 {P : Matrix X X ℝ} (hP : Pᵀ = P) (x : X → ℝ) (u : U → ℝ) :
    (M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)) =
      x ⬝ᵥ ((M.Aᵀ * P * M.A) *ᵥ x) + 2 * (x ⬝ᵥ ((M.Aᵀ * P * M.B) *ᵥ u)) +
        u ⬝ᵥ ((M.Bᵀ * P * M.B) *ᵥ u) := by
  have e1 := Miao.LinearQuadratic.SS.LQProblem.dotProduct_transpose_mul_mul M.A P x
  have e2 := Miao.LinearQuadratic.SS.LQProblem.dotProduct_transpose_mul_mul M.B P u
  have e3 : (M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x)) = x ⬝ᵥ ((M.Aᵀ * P * M.B) *ᵥ u) := by
    rw [Miao.LinearQuadratic.SS.LQProblem.dotProduct_mulVec_comm_of_symm hP,
      Miao.LinearQuadratic.SS.LQProblem.mulVec_dotProduct, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [Miao.LinearQuadratic.SS.LQProblem.quad_add hP, e1, e2, e3]

/-- HM, Appendix A.3, p. 111: the right side of (2.17) is the quadratic
`xᵀQx + βxᵀAᵀPAx + β tr(PΣ) + βd + 2uᵀDx + uᵀGu` in `u`, with `G = R + βBᵀPB`,
`D = S + βBᵀPA` (`P` symmetric). -/
theorem lq_rhs_quadratic {P : Matrix X X ℝ} (hP : Pᵀ = P) (Sig : Matrix X X ℝ) (d : ℝ)
    (x : X → ℝ) (u : U → ℝ) :
    M.lqRHS P Sig d x u = x ⬝ᵥ (M.Q *ᵥ x) + M.β * (x ⬝ᵥ ((M.Aᵀ * P * M.A) *ᵥ x)) +
      M.β * (P * Sig).trace + M.β * d + 2 * (u ⬝ᵥ (M.lqD P *ᵥ x)) +
        u ⬝ᵥ (M.lqG P *ᵥ u) := by
  have hD : u ⬝ᵥ (M.lqD P *ᵥ x) = u ⬝ᵥ (M.S *ᵥ x) +
      M.β * (u ⬝ᵥ ((M.Bᵀ * P * M.A) *ᵥ x)) := by
    rw [lqD, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hG : u ⬝ᵥ (M.lqG P *ᵥ u) = u ⬝ᵥ (M.R *ᵥ u) +
      M.β * (u ⬝ᵥ ((M.Bᵀ * P * M.B) *ᵥ u)) := by
    rw [lqG, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hc : x ⬝ᵥ ((M.Aᵀ * P * M.B) *ᵥ u) = u ⬝ᵥ ((M.Bᵀ * P * M.A) *ᵥ x) := by
    rw [Miao.LinearQuadratic.LSProblem.dot_S_comm]
    simp [transpose_mul, hP, Matrix.mul_assoc]
  rw [lqRHS, lqReturn, M.eq_A_3_2 hP, hD, hG, hc]
  ring

/-- HM, Appendix A.3, p. 111: along `u + tv` the right side of (2.17) is the quadratic
`rhs(u) + 2t v·(Gu + Dx) + t² vᵀGv`, `G = R + βBᵀPB`, `D = S + βBᵀPA` (`R`, `P` symmetric). -/
theorem lq_rhs_line {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R) (Sig : Matrix X X ℝ)
    (d : ℝ) (x : X → ℝ) (u v : U → ℝ) (t : ℝ) :
    M.lqRHS P Sig d x (u + t • v) = M.lqRHS P Sig d x u +
      2 * t * (v ⬝ᵥ (M.lqG P *ᵥ u + M.lqD P *ᵥ x)) + t ^ 2 * (v ⬝ᵥ (M.lqG P *ᵥ v)) := by
  have hBP : (M.Bᵀ * P * M.B)ᵀ = M.Bᵀ * P * M.B := by
    simp [transpose_mul, hP, Matrix.mul_assoc]
  have hGs : (M.lqG P)ᵀ = M.lqG P := by simp [lqG, hR, hBP]
  rw [M.lq_rhs_quadratic hP, M.lq_rhs_quadratic hP,
    Miao.LinearQuadratic.SS.LQProblem.quad_add hGs]
  simp only [add_dotProduct, smul_dotProduct, mulVec_smul, dotProduct_smul, dotProduct_add,
    smul_eq_mul]
  ring

/-- HM, Appendix A.3, p. 111: the derivative of the right side of (2.17) in the direction `v`
is `2v·((R + βBᵀPB)u + (S + βBᵀPA)x)` (the book's `2Sx + 2Ru + 2β(xᵀAᵀPB)ᵀ + 2βBᵀPBu`). -/
theorem lq_rhs_deriv {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R) (Sig : Matrix X X ℝ)
    (d : ℝ) (x : X → ℝ) (u v : U → ℝ) :
    HasDerivAt (fun t : ℝ => M.lqRHS P Sig d x (u + t • v))
      (2 * (v ⬝ᵥ (M.lqG P *ᵥ u + M.lqD P *ᵥ x))) 0 := by
  have e : (fun t : ℝ => M.lqRHS P Sig d x (u + t • v)) = fun t => M.lqRHS P Sig d x u +
      2 * t * (v ⬝ᵥ (M.lqG P *ᵥ u + M.lqD P *ᵥ x)) + t ^ 2 * (v ⬝ᵥ (M.lqG P *ᵥ v)) :=
    funext fun t => M.lq_rhs_line hP hR Sig d x u v t
  rw [e]
  set c1 := v ⬝ᵥ (M.lqG P *ᵥ u + M.lqD P *ᵥ x)
  set c2 := v ⬝ᵥ (M.lqG P *ᵥ v)
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * c1) (2 * c1) 0 :=
    HasDerivAt.congr_deriv (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const c1) (by ring)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * c2) 0 0 :=
    HasDerivAt.congr_deriv ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2) (by simp)
  exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_add
    (hasDerivAt_const (0 : ℝ) (M.lqRHS P Sig d x u)) h1) h2) (by ring)

variable [DecidableEq U]

/-- **HM, (2.18)**, p. 90: with `R + βBᵀPB` invertible, the first-order condition
`(R + βBᵀPB)u + (S + βBᵀPA)x = 0` holds iff `u = −Fx`. -/
theorem eq_2_18 {P : Matrix X X ℝ} (hG : IsUnit (M.lqG P).det) (x : X → ℝ) (u : U → ℝ) :
    M.lqG P *ᵥ u + M.lqD P *ᵥ x = 0 ↔ u = -(M.lqF P *ᵥ x) := by
  constructor
  · intro h
    have h' : M.lqG P *ᵥ u = -(M.lqD P *ᵥ x) := eq_neg_of_add_eq_zero_left h
    have := congrArg (fun w => (M.lqG P)⁻¹ *ᵥ w) h'
    simp only [mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec, mulVec_neg] at this
    rw [this, lqF]
  · rintro rfl
    rw [mulVec_neg, lqF, ← mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec,
      neg_add_cancel]

/-- The book's Riccati map is Miao's `T` for `toLS` (for symmetric `P`). -/
theorem lq_riccati_eq_T {P : Matrix X X ℝ} (hP : Pᵀ = P) : M.lqRiccati P = M.toLS.T P := by
  simp only [lqRiccati, Miao.LinearQuadratic.LSProblem.T, Miao.LinearQuadratic.LSProblem.G,
    Miao.LinearQuadratic.LSProblem.N, toLS, lqG, lqD, transpose_transpose, transpose_add,
    transpose_smul, transpose_mul, hP, Matrix.mul_assoc]

/-- The book's `F` is Miao's gain `F` for `toLS`. -/
theorem lq_F_eq (P : Matrix X X ℝ) : M.lqF P = M.toLS.F P := by
  simp only [lqF, Miao.LinearQuadratic.LSProblem.F, Miao.LinearQuadratic.LSProblem.G,
    Miao.LinearQuadratic.LSProblem.N, toLS, lqG, lqD, transpose_transpose]

/-- Completing the square for (2.17): `g(x, u) + β(Ax + Bu)ᵀP(Ax + Bu) =
xᵀ(Q + βAᵀPA − DᵀG⁻¹D)x + (u + Fx)ᵀG(u + Fx)` (Miao's `loss_add_cont`). -/
theorem lq_complete_square {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R)
    (hG : IsUnit (M.lqG P).det) (x : X → ℝ) (u : U → ℝ) :
    M.lqReturn x u + M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u))) =
      x ⬝ᵥ (M.lqRiccati P *ᵥ x) +
        (u + M.lqF P *ᵥ x) ⬝ᵥ (M.lqG P *ᵥ (u + M.lqF P *ᵥ x)) := by
  have h := M.toLS.loss_add_cont hR hP hG x u
  have hl : M.toLS.loss x u = M.lqReturn x u := by
    rw [Miao.LinearQuadratic.LSProblem.loss, lqReturn]
    simp only [toLS]
    rw [Miao.LinearQuadratic.LSProblem.dot_S_comm M.Sᵀ x u, transpose_transpose]
    ring
  rw [hl] at h
  rw [M.lq_riccati_eq_T hP, M.lq_F_eq]
  exact h

/-- **HM, (A.3.4)**, p. 112: at `u = −Fx` the right side of (2.17) is
`xᵀQx + βxᵀAᵀPAx − xᵀDᵀCᵀDx + β tr(PΣ) + βd`, `C = (R + βBᵀPB)⁻¹` (symmetric, so `Cᵀ = C`). -/
theorem eq_A_3_4 {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R)
    (hG : IsUnit (M.lqG P).det) (Sig : Matrix X X ℝ) (d : ℝ) (x : X → ℝ) :
    M.lqRHS P Sig d x (-(M.lqF P *ᵥ x)) =
      x ⬝ᵥ (M.Q *ᵥ x) + M.β * (x ⬝ᵥ ((M.Aᵀ * P * M.A) *ᵥ x)) -
        x ⬝ᵥ (((M.lqD P)ᵀ * (M.lqG P)⁻¹ᵀ * M.lqD P) *ᵥ x) + M.β * (P * Sig).trace +
          M.β * d := by
  have hBP : (M.Bᵀ * P * M.B)ᵀ = M.Bᵀ * P * M.B := by
    simp [transpose_mul, hP, Matrix.mul_assoc]
  have hGs : (M.lqG P)ᵀ = M.lqG P := by simp [lqG, hR, hBP]
  have hsq := M.lq_complete_square hP hR hG x (-(M.lqF P *ᵥ x))
  rw [neg_add_cancel, mulVec_zero, dotProduct_zero, add_zero] at hsq
  have : M.lqRHS P Sig d x (-(M.lqF P *ᵥ x)) = (M.lqReturn x (-(M.lqF P *ᵥ x)) +
      M.β * ((M.A *ᵥ x + M.B *ᵥ -(M.lqF P *ᵥ x)) ⬝ᵥ
        (P *ᵥ (M.A *ᵥ x + M.B *ᵥ -(M.lqF P *ᵥ x))))) + M.β * (P * Sig).trace + M.β * d := by
    rw [lqRHS]; ring
  rw [this, hsq, transpose_nonsing_inv, hGs, lqRiccati, sub_mulVec, add_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- **HM, (2.18)–(2.19)**, p. 90: if `R` and `P` are symmetric, `R + βBᵀPB` is negative
definite, `P` solves the DARE (2.19) and `d = β tr(PΣ)/(1 − β)` (`β ≠ 1`), then at every `x`
the right side of (2.17) is maximised by `u = −Fx` (2.18), uniquely, with maximum value
`xᵀPx + d`. -/
theorem eq_2_18_2_19 {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R)
    (hG : (-(M.lqG P)).PosDef) (hric : M.lqRiccati P = P) (hβ : M.β ≠ 1) (Sig : Matrix X X ℝ)
    (x : X → ℝ) :
    M.lqRHS P Sig (M.lqConst P Sig) x (-(M.lqF P *ᵥ x)) = lqValue P (M.lqConst P Sig) x ∧
      ∀ u, M.lqRHS P Sig (M.lqConst P Sig) x u ≤
          M.lqRHS P Sig (M.lqConst P Sig) x (-(M.lqF P *ᵥ x)) ∧
        (M.lqRHS P Sig (M.lqConst P Sig) x u =
          M.lqRHS P Sig (M.lqConst P Sig) x (-(M.lqF P *ᵥ x)) → u = -(M.lqF P *ᵥ x)) := by
  have hGu : IsUnit (M.lqG P).det := by
    have := (hG.isUnit).neg
    rw [neg_neg] at this
    exact (isUnit_iff_isUnit_det _).1 this
  have hneg : ∀ w : U → ℝ, w ⬝ᵥ (M.lqG P *ᵥ w) ≤ 0 ∧ (w ⬝ᵥ (M.lqG P *ᵥ w) = 0 → w = 0) := by
    intro w
    have hpd := (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hG).2
    by_cases hw : w = 0
    · subst hw; simp
    · have := hpd hw
      rw [neg_mulVec, dotProduct_neg] at this
      exact ⟨by linarith, fun h => absurd h (by linarith)⟩
  have hd : M.β * (P * Sig).trace + M.β * M.lqConst P Sig = M.lqConst P Sig := by
    have h1 : (1 : ℝ) - M.β ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
    rw [lqConst]
    field_simp
    ring
  have hform : ∀ u, M.lqRHS P Sig (M.lqConst P Sig) x u = lqValue P (M.lqConst P Sig) x +
      (u + M.lqF P *ᵥ x) ⬝ᵥ (M.lqG P *ᵥ (u + M.lqF P *ᵥ x)) := by
    intro u
    have hsq := M.lq_complete_square hP hR hGu x u
    rw [hric] at hsq
    have e : M.lqRHS P Sig (M.lqConst P Sig) x u = (M.lqReturn x u +
        M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)))) +
        (M.β * (P * Sig).trace + M.β * M.lqConst P Sig) := by
      rw [lqRHS]; ring
    rw [e, hsq, hd, lqValue]
    ring
  have hstar : M.lqRHS P Sig (M.lqConst P Sig) x (-(M.lqF P *ᵥ x)) =
      lqValue P (M.lqConst P Sig) x := by
    rw [hform, neg_add_cancel, mulVec_zero, dotProduct_zero, add_zero]
  refine ⟨hstar, fun u => ⟨?_, fun heq => ?_⟩⟩
  · rw [hstar, hform]
    linarith [(hneg (u + M.lqF P *ᵥ x)).1]
  · rw [hstar, hform] at heq
    have := (hneg (u + M.lqF P *ᵥ x)).2 (by linarith)
    exact eq_neg_of_add_eq_zero_left this

/-- **HM, (2.15)**, p. 89: under the hypotheses of `eq_2_18_2_19`, `v(x) = xᵀPx + d` solves the
Bellman equation `v(x) = max_u {g(x, u) + βE v(Ax + Bu + ε)}`, the maximum attained exactly at
`u = −Fx`. -/
theorem eq_2_15 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → X → ℝ}
    {Sig : Matrix X X ℝ} (hε : LQShock μ ε Sig) {P : Matrix X X ℝ} (hP : Pᵀ = P)
    (hR : M.Rᵀ = M.R) (hG : (-(M.lqG P)).PosDef) (hric : M.lqRiccati P = P) (hβ : M.β ≠ 1)
    (x : X → ℝ) :
    IsGreatest (Set.range fun u => M.lqReturn x u +
        M.β * ∫ ω, lqValue P (M.lqConst P Sig) (M.A *ᵥ x + M.B *ᵥ u + ε ω) ∂μ)
      (lqValue P (M.lqConst P Sig) x) ∧
    ∀ u, M.lqReturn x u +
        M.β * ∫ ω, lqValue P (M.lqConst P Sig) (M.A *ᵥ x + M.B *ᵥ u + ε ω) ∂μ =
          lqValue P (M.lqConst P Sig) x → u = -(M.lqF P *ᵥ x) := by
  obtain ⟨hstar, hmax⟩ := M.eq_2_18_2_19 hP hR hG hric hβ Sig x
  simp only [M.eq_2_17 hε]
  refine ⟨⟨⟨-(M.lqF P *ᵥ x), hstar⟩, ?_⟩, fun u hu => (hmax u).2 (hu.trans hstar.symm)⟩
  rintro _ ⟨u, rfl⟩
  exact hstar ▸ (hmax u).1

/-- HM, p. 91: comparing constants in (2.17), `d = β tr(PΣ) + βd`, so `d = β tr(PΣ)/(1 − β)`
(`β ≠ 1`). -/
theorem eq_2_19_d {β d t : ℝ} (hβ : β ≠ 1) : d = β * t + β * d ↔ d = β / (1 - β) * t := by
  have h1 : (1 : ℝ) - β ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- HM, p. 91: the closed loop under `u = −Fx` is `x_{t+1} = (A − BF)x_t + ε_{t+1}`. -/
theorem lq_closed_loop (P : Matrix X X ℝ) (x e : X → ℝ) :
    M.A *ᵥ x + M.B *ᵥ (-(M.lqF P *ᵥ x)) + e = (M.A - M.B * M.lqF P) *ᵥ x + e := by
  rw [sub_mulVec, mulVec_neg, mulVec_mulVec, sub_eq_add_neg]

/-- HM, p. 91: the matrix Riccati difference equation `P_{s+1} = T(P_s)` (`T` the right side
of (2.19)): its fixed points are exactly the solutions of the DARE. -/
theorem lq_riccati_iter_fixed (P : Matrix X X ℝ) :
    M.lqRiccati P = P ↔ (M.lqRiccati)^[1] P = P := by
  simp

/-- `(−G)⁻¹ = −G⁻¹` for square matrices. -/
theorem lq_inv_neg (G : Matrix U U ℝ) : (-G)⁻¹ = -G⁻¹ := by
  by_cases h : IsUnit G.det
  · refine inv_eq_left_inv ?_
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬IsUnit (-G).det := by
      rw [det_neg, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at h
      simp [h]
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

/-- The maximisation problem with `S = 0` as Miao's minimisation problem `(−Q, −R)`. -/
def toLSneg : Miao.LinearQuadratic.LSProblem X U X := ⟨M.A, M.B, 0, -M.Q, -M.R, 0, M.β⟩

/-- With `S = 0` and symmetric `P`, the book's Riccati map is `P ↦ −T(−P)` for Miao's
operator `T` of the problem `(−Q, −R)`. -/
theorem lq_riccati_eq_neg (hS : M.S = 0) {P : Matrix X X ℝ} (hP : Pᵀ = P) :
    M.lqRiccati P = -(M.toLSneg.T (-P)) := by
  have hG : M.toLSneg.G (-P) = -(M.lqG P) := by
    simp only [Miao.LinearQuadratic.LSProblem.G, toLSneg, lqG, Matrix.mul_neg, Matrix.neg_mul,
      smul_neg, neg_add]
  have hN : M.toLSneg.N (-P) = -(M.lqD P) := by
    simp only [Miao.LinearQuadratic.LSProblem.N, toLSneg, lqD, hS, transpose_zero,
      Matrix.mul_neg, Matrix.neg_mul, smul_neg, zero_add]
  have hDt : (M.lqD P)ᵀ = M.β • (M.Aᵀ * P * M.B) := by
    simp [lqD, hS, transpose_mul, hP, Matrix.mul_assoc]
  rw [Miao.LinearQuadratic.LSProblem.T, hG, hN, lq_inv_neg, lqRiccati, hDt]
  simp only [toLSneg, Matrix.mul_neg, Matrix.neg_mul, smul_neg, zero_add, neg_neg, neg_sub]
  abel

/-- The Riccati map preserves symmetry (for symmetric `Q`, `R`). -/
theorem lq_riccati_symm (hQ : M.Qᵀ = M.Q) (hR : M.Rᵀ = M.R) {P : Matrix X X ℝ} (hP : Pᵀ = P) :
    (M.lqRiccati P)ᵀ = M.lqRiccati P := by
  have hBP : (M.Bᵀ * P * M.B)ᵀ = M.Bᵀ * P * M.B := by
    simp [transpose_mul, hP, Matrix.mul_assoc]
  have hGs : (M.lqG P)ᵀ = M.lqG P := by simp [lqG, hR, hBP]
  simp only [lqRiccati, transpose_sub, transpose_add, transpose_smul, hQ, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hGs, Matrix.mul_assoc, hP]

/-- HM, p. 91: **convergence of the Riccati iteration** `P_{s+1} = T(P_s)`. The book states no
conditions; with `S = 0`, `Q` and `R` negative definite, `β ≥ 0` and `(√βA, √βB)`
controllable or stabilisable, the DARE (2.19) has a unique negative semidefinite solution `P`,
and the iteration converges to `P` from every negative semidefinite `P₀` (in particular from
`P₀ = −0.01I`, footnote 11). Proof: Miao's Proposition 9.3.1 for `(−Q, −R)`. -/
theorem lq_riccati_iteration_converges [Nonempty X] [DecidableEq X] (hS : M.S = 0)
    (hQ : (-M.Q).PosDef) (hR : (-M.R).PosDef) (hβ : 0 ≤ M.β)
    (hstab : Miao.LinearQuadratic.ls_Controllable (Real.sqrt M.β • M.A) (Real.sqrt M.β • M.B) ∨
      Miao.LinearQuadratic.ls_Stabilizable (Real.sqrt M.β • M.A) (Real.sqrt M.β • M.B)) :
    ∃ P : Matrix X X ℝ, ((-P).PosSemidef ∧ M.lqRiccati P = P) ∧
      (∀ P' : Matrix X X ℝ, (-P').PosSemidef → M.lqRiccati P' = P' → P' = P) ∧
      ∀ P₀ : Matrix X X ℝ, (-P₀).PosSemidef →
        Tendsto (fun s => (M.lqRiccati)^[s] P₀) atTop (𝓝 P) := by
  have hQs : M.Qᵀ = M.Q := by
    have := (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hQ).1
    rw [transpose_neg] at this; exact neg_injective this
  have hRs : M.Rᵀ = M.R := by
    have := (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hR).1
    rw [transpose_neg] at this; exact neg_injective this
  have symm_of : ∀ P : Matrix X X ℝ, (-P).PosSemidef → Pᵀ = P := fun P h => by
    have := (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 h).1
    rw [transpose_neg] at this; exact neg_injective this
  obtain ⟨P', ⟨hP'psd, hP'fix⟩, huniq, hconv⟩ :=
    M.toLSneg.proposition_9_3_1 rfl hQ hR hβ hstab
  have hP's : P'ᵀ = P' := (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hP'psd).1
  have hiter : ∀ P₀ : Matrix X X ℝ, P₀ᵀ = P₀ → ∀ s,
      ((M.lqRiccati)^[s] P₀)ᵀ = (M.lqRiccati)^[s] P₀ ∧
        (M.lqRiccati)^[s] P₀ = -((M.toLSneg.T)^[s] (-P₀)) := by
    intro P₀ hP₀ s
    induction s with
    | zero => simp [hP₀]
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨M.lq_riccati_symm hQs hRs ih.1, ?_⟩
      rw [M.lq_riccati_eq_neg hS ih.1, ih.2, neg_neg]
  refine ⟨-P', ⟨by rwa [neg_neg], ?_⟩, fun P'' hP'' hfix => ?_, fun P₀ hP₀ => ?_⟩
  · rw [M.lq_riccati_eq_neg hS (by rw [transpose_neg, hP's]), neg_neg, hP'fix]
  · have hs := symm_of P'' hP''
    have : M.toLSneg.T (-P'') = -P'' := by
      have := M.lq_riccati_eq_neg hS hs
      rw [hfix] at this
      rw [← neg_neg (M.toLSneg.T (-P'')), ← this]
    rw [← neg_neg P'', huniq (-P'') hP'' this]
  · have h := (hconv (-P₀) hP₀).neg
    refine h.congr fun s => ?_
    exact ((hiter P₀ (symm_of P₀ hP₀) s).2).symm

omit [DecidableEq U] in
/-- HM, §2.4.3, p. 91 (certainty equivalence): the feedback `F`, the DARE and the maximiser
of (2.17) are the same for every shock covariance `Σ`, in particular for the deterministic
problem `Σ = 0`: the right sides of (2.17) for `Σ` and for `0` differ by the constant
`β tr(PΣ)`. -/
theorem lq_certainty_equivalence (P Sig : Matrix X X ℝ) (d : ℝ) (x : X → ℝ) (u : U → ℝ) :
    M.lqRHS P Sig d x u = M.lqRHS P 0 d x u + M.β * (P * Sig).trace := by
  simp only [lqRHS, Matrix.mul_zero, trace_zero]
  ring

/-- **HM, Appendix A.3, p. 112: the printed `P = Q + βAᵀPA + DᵀCᵀD` is false.** Scalar model
`A = B = 1`, `Q = −3/2`, `R = −1`, `S = 0`, `β = 1/2`: `P = −2` is symmetric with
`R + βBᵀPB = −2` negative definite and solves the DARE (2.19) (so `xᵀPx + d` solves the
Bellman equation by `eq_2_15`), but `Q + βAᵀPA + DᵀCᵀD = −3 ≠ −2`. -/
theorem eq_A_3_printed_false :
    let M : LQModel (Fin 1) (Fin 1) := ⟨1, 1, !![-3 / 2], !![-1], 0, 1 / 2⟩
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![-2]
    M.lqG P = !![-2] ∧ (-(M.lqG P)).PosDef ∧ M.lqRiccati P = P ∧
      M.Q + M.β • (M.Aᵀ * P * M.A) + (M.lqD P)ᵀ * (M.lqG P)⁻¹ᵀ * M.lqD P ≠ P := by
  intro M P
  have hG : M.lqG P = !![-2] := by
    ext i j
    fin_cases i; fin_cases j
    simp [M, P, lqG]
    norm_num
  have hinv : (!![-2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![-1 / 2] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp
  have hD : M.lqD P = !![-1] := by
    ext i j
    fin_cases i; fin_cases j
    simp [M, P, lqD]
  refine ⟨hG, ?_, ?_, ?_⟩
  · rw [hG, Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun v hv => ?_⟩
    have hv0 : v 0 ≠ 0 := by
      intro h; apply hv; ext i; fin_cases i; simpa using h
    simp [dotProduct, mulVec]
    nlinarith [mul_self_pos.2 hv0]
  · rw [lqRiccati, hG, hD, hinv]
    ext i j
    fin_cases i; fin_cases j
    simp [M, P, Matrix.mul_apply]
    norm_num
  · rw [hG, hD, hinv]
    intro h
    have := congrFun (congrFun h 0) 0
    simp [M, P, Matrix.mul_apply] at this
    norm_num at this

end LQModel

end HM.PerturbationTools
