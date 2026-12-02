/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYLinearQuadratic.MFG

/-!
# The mean field type control problem: ansatz, mean system, and solvability

Bensoussan, Frehse and Yam (2013), Section 6.3, pp. 48–51, at level (a).

* **The HJB equation (6.25)** adds to the mean field game HJB the averaged derivative (6.24),
  `(∫Du m)ᵀĀx − zᵀ(I − S)ᵀQ̄Sx` with `∫Du m = Pz + ρ`; the terminal condition (6.26) subtracts
  `zᵀ(I − S_T)ᵀQ̄_TS_Tx`. With the ansatz (6.28), **corrected** to
  `u = ½xᵀPx + ρᵀx + τ` (the book prints `ρ*(t)` without `x`), the residual is
  `−½xᵀE₁x − xᵀE₂ − E₃` (`eq_6_29_residual`) with the same `E₁` as (6.9),
  `E₂ = ρ̇ + (Aᵀ + Āᵀ − PN)ρ + (PĀ + ĀᵀP − Q̄S − SᵀQ̄ + SᵀQ̄S)z` (6.31) and
  `E₃ = τ̇ + tr aP − ½ρᵀNρ + ρᵀĀz + ½zᵀSᵀQ̄Sz` (not printed; it is the `τ` equation). So (6.25)
  holds for all `x` iff (6.29), (6.31) and the `τ` equation hold (`eq_6_29_iff`), and (6.26)
  holds for all `x` iff `P(T) = Q_T + Q̄_T`, `ρ(T) = (−Q̄_TS_T − S_TᵀQ̄_T + S_TᵀQ̄_TS_T)z(T)` and
  `τ(T) = ½z(T)ᵀS_TᵀQ̄_TS_Tz(T)` (`eq_6_26_iff`). The mean equation of (6.30) is (6.7) (the
  Fokker–Planck equation (6.27) is (6.5)): `eq_6_7`.
* **The maximum principle (6.32)–(6.34).** The adjoint drift of (6.32) is the `x`-gradient of
  `H(x, m, q) + (EY)ᵀĀx − zᵀ(I − S)ᵀQ̄Sx`, which is
  `AᵀY + (Q + Q̄)X + ĀᵀEY − (Q̄S + SᵀQ̄(I − S))EX` (`eq_6_32_grad`): the sign of the `EX` term is
  `+` inside the bracket, not the printed `−` (refuted in `BFY.RiccatiODE.ric_eq_6_32_printed`).
  Taking expectations gives (6.34) (`eq_6_34_mean`, through `BFY.RiccatiODE.ric_eq_6_32_coeff`).
* **(6.30)–(6.31) ⇔ (6.34) under `Ȳ = ρ + PX̄`** (`eq_6_34_iff`), the MFTC analogue of
  (6.18)–(6.19); the book only says the systems are different.
* **Solvability** (p. 50, "it always has a solution"; p. 51, "more generally"): under (6.35) the
  mean system (6.34) has a solution (`BFY.RiccatiODE.ric_mftc_mean_system_exists`, with the
  symmetric Riccati equation (6.36), `BFY.RiccatiODE.ric_eq_6_36`); if moreover the hypotheses of
  (6.9) hold, the whole ansatz system (6.29)–(6.31) has a solution (`lq_mftc_solvable`). The
  comparison with the mean field game is `BFY.RiccatiODE.ric_eq_6_21_iff` and
  `ric_eq_6_36_instance` (same data: (6.21) blows up, (6.36) does not).
* **Correction** (precision of "always"): (6.35) alone does not give the Riccati equation (6.29)
  a solution: for scalar data satisfying (6.35) with `Q_T + Q̄_T = −1`, (6.29) has no solution on
  `[0, T]` for `T ≥ 1` (`lq_mftc_needs_6_9`), so the ansatz needs the hypotheses of (6.9) too.
-/

namespace BFY.LinearQuadratic

open Set Matrix MeasureTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- BFY, (6.25), p. 49 [level (a)]: the residual of the mean field type control HJB equation
(6.25): the mean field game residual minus the averaged derivative (6.24), with `∫Du m = Pz + ρ`:
`−u_t − tr aD²u − H(x, m, Du) − [(Pz + ρ)ᵀĀx − zᵀ(I − S)ᵀQ̄Sx]`. -/
noncomputable def lq_hjbResMFTC (A Abar N Q Qbar S a P : Matrix ι ι ℝ) (ρ z x : ι → ℝ)
    (ut : ℝ) : ℝ :=
  lq_hjbRes A Abar N Q Qbar S a P ρ z x ut
    - ((P *ᵥ z + ρ) ⬝ᵥ (Abar *ᵥ x) - z ⬝ᵥ (((1 - S)ᵀ * Qbar * S) *ᵥ x))

/-- BFY, (6.25), (6.28)–(6.31), pp. 49–50 [level (a)]: **the MFTC HJB residual of the
(corrected) ansatz** `u = ½xᵀPx + ρᵀx + τ` is `−½xᵀE₁x − xᵀE₂ − E₃` with
`E₁ = Ṗ + PA + AᵀP − PNP + Q + Q̄` (6.29),
`E₂ = ρ̇ + (Aᵀ + Āᵀ − PN)ρ + (PĀ + ĀᵀP − Q̄S − SᵀQ̄ + SᵀQ̄S)z` (6.31),
`E₃ = τ̇ + tr aP − ½ρᵀNρ + ρᵀĀz + ½(Sz)ᵀQ̄(Sz)`. -/
theorem eq_6_29_residual {A Abar N Q Qbar S a P : Matrix ι ι ℝ} (hP : Pᵀ = P) (hN : Nᵀ = N)
    (hQ : Qbarᵀ = Qbar) (Pd : Matrix ι ι ℝ) (ρ ρd z : ι → ℝ) (τd : ℝ) (x : ι → ℝ) :
    lq_hjbResMFTC A Abar N Q Qbar S a P ρ z x
        ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ ρd + τd) =
      -((1 / 2 : ℝ) * (x ⬝ᵥ ((Pd + P * A + Aᵀ * P - P * N * P + (Q + Qbar)) *ᵥ x)))
        - x ⬝ᵥ (ρd + (Aᵀ + Abarᵀ - P * N) *ᵥ ρ
          + (P * Abar + Abarᵀ * P - Qbar * S - Sᵀ * Qbar + Sᵀ * Qbar * S) *ᵥ z)
        - (τd + trace (a * P) - (1 / 2 : ℝ) * (ρ ⬝ᵥ (N *ᵥ ρ)) + ρ ⬝ᵥ (Abar *ᵥ z)
          + (1 / 2 : ℝ) * ((S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ z)))) := by
  rw [lq_hjbResMFTC, eq_6_9_residual hP hN hQ]
  have e1 : (P *ᵥ z + ρ) ⬝ᵥ (Abar *ᵥ x) = x ⬝ᵥ ((Abarᵀ * P) *ᵥ z) + x ⬝ᵥ (Abarᵀ *ᵥ ρ) := by
    rw [add_dotProduct, ← mulVec_mulVec, BFY.RiccatiODE.ric_dot_transpose,
      BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm (Abar *ᵥ x), dotProduct_comm (Abar *ᵥ x)]
  have e2 : z ⬝ᵥ (((1 - S)ᵀ * Qbar * S) *ᵥ x) = x ⬝ᵥ ((Sᵀ * Qbar * (1 - S)) *ᵥ z) := by
    rw [dotProduct_comm, ← BFY.RiccatiODE.ric_dot_transpose]
    congr 2
    rw [transpose_mul, transpose_mul, transpose_transpose, hQ, Matrix.mul_assoc]
  rw [e1, e2]
  simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, Matrix.mul_sub,
    Matrix.mul_one]
  ring

/-- BFY, (6.25), (6.29), (6.31), pp. 49–50 [level (a)]: **the corrected ansatz solves the MFTC
HJB equation (6.25) at time `t` for all `x` iff (6.29), (6.31) and the `τ` equation hold** (for
`P`, `Ṗ`, `N`, `Q`, `Q̄` symmetric). -/
theorem eq_6_29_iff {A Abar N Q Qbar S a P Pd : Matrix ι ι ℝ} (hP : Pᵀ = P) (hPd : Pdᵀ = Pd)
    (hN : Nᵀ = N) (hQ0 : Qᵀ = Q) (hQ : Qbarᵀ = Qbar) (ρ ρd z : ι → ℝ) (τd : ℝ) :
    (∀ x, lq_hjbResMFTC A Abar N Q Qbar S a P ρ z x
        ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ ρd + τd) = 0) ↔
      (Pd + P * A + Aᵀ * P - P * N * P + (Q + Qbar) = 0 ∧
        ρd + (Aᵀ + Abarᵀ - P * N) *ᵥ ρ
          + (P * Abar + Abarᵀ * P - Qbar * S - Sᵀ * Qbar + Sᵀ * Qbar * S) *ᵥ z = 0 ∧
        τd + trace (a * P) - (1 / 2 : ℝ) * (ρ ⬝ᵥ (N *ᵥ ρ)) + ρ ⬝ᵥ (Abar *ᵥ z)
          + (1 / 2 : ℝ) * ((S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ z))) = 0) := by
  have hE : (Pd + P * A + Aᵀ * P - P * N * P + (Q + Qbar))ᵀ =
      Pd + P * A + Aᵀ * P - P * N * P + (Q + Qbar) := by
    simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose, hP, hPd, hN,
      hQ0, hQ, Matrix.mul_assoc]
    abel
  constructor
  · intro h
    refine lq_poly_zero hE fun x => ?_
    have := h x
    rw [eq_6_29_residual hP hN hQ] at this
    linarith
  · rintro ⟨h1, h2, h3⟩ x
    rw [eq_6_29_residual hP hN hQ, h1, h2, h3]
    simp

/-- BFY, (6.26), (6.29), (6.31), pp. 49–50 [level (a)]: **the MFTC terminal condition** (6.26),
`u(x, T) = h(x, m(T)) − z(T)ᵀ(I − S_T)ᵀQ̄_TS_Tx`, holds for all `x` iff `P(T) = Q_T + Q̄_T`,
`ρ(T) = (−Q̄_TS_T − S_TᵀQ̄_T + S_TᵀQ̄_TS_T)z(T)` and `τ(T) = ½(S_Tz(T))ᵀQ̄_T(S_Tz(T))`. -/
theorem eq_6_26_iff {QT QbarT ST PT : Matrix ι ι ℝ} (hP : PTᵀ = PT) (hQT : QTᵀ = QT)
    (hQ : QbarTᵀ = QbarT) (ρT zT : ι → ℝ) (τT : ℝ) :
    (∀ x, lq_u PT ρT τT x =
        lq_h QT QbarT ST x zT - zT ⬝ᵥ (((1 - ST)ᵀ * QbarT * ST) *ᵥ x)) ↔
      (PT = QT + QbarT ∧ ρT = (-(QbarT * ST) - STᵀ * QbarT + STᵀ * QbarT * ST) *ᵥ zT ∧
        τT = (1 / 2 : ℝ) * ((ST *ᵥ zT) ⬝ᵥ (QbarT *ᵥ (ST *ᵥ zT)))) := by
  have e2 : ∀ x, zT ⬝ᵥ (((1 - ST)ᵀ * QbarT * ST) *ᵥ x) =
      x ⬝ᵥ ((STᵀ * QbarT * (1 - ST)) *ᵥ zT) := fun x => by
    rw [dotProduct_comm, ← BFY.RiccatiODE.ric_dot_transpose]
    congr 2
    rw [transpose_mul, transpose_mul, transpose_transpose, hQ, Matrix.mul_assoc]
  have eρ : ρT + (STᵀ * QbarT * (1 - ST)) *ᵥ zT =
      ρT - (-(QbarT * ST) - STᵀ * QbarT + STᵀ * QbarT * ST) *ᵥ zT + -(QbarT *ᵥ (ST *ᵥ zT)) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, sub_mulVec, add_mulVec, neg_mulVec,
      mulVec_mulVec]
    abel
  have key : ∀ x, (lq_u PT ρT τT x =
        lq_h QT QbarT ST x zT - zT ⬝ᵥ (((1 - ST)ᵀ * QbarT * ST) *ᵥ x)) ↔
      lq_u PT (ρT - (-(QbarT * ST) - STᵀ * QbarT + STᵀ * QbarT * ST) *ᵥ zT
        + -(QbarT *ᵥ (ST *ᵥ zT))) τT x = lq_h QT QbarT ST x zT := fun x => by
    rw [← eρ, e2]
    simp only [lq_u, dotProduct_add]
    constructor <;> intro h <;> linarith
  simp only [key]
  rw [eq_6_13_iff hP hQT hQ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    exact sub_eq_zero.1 (add_eq_right.1 h2)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    rw [h2, sub_self, zero_add]

/-- BFY, (6.30)–(6.31), (6.34), p. 50 [level (a)]: **the MFTC ansatz system is the mean system
(6.34) under `Ȳ = ρ + PX̄`.** Let `P` solve (6.29) on `[0, T]`. Then `(z, ρ)` solves (6.30)–(6.31)
iff `(X̄, Ȳ) = (z, ρ + Pz)` solves (6.34): `dX̄/dt = (A + Ā)X̄ − NȲ`,
`−dȲ/dt = (A + Ā)ᵀȲ + (Q + (I − S)ᵀQ̄(I − S))X̄`, `Ȳ(T) = (Q_T + (I − S_T)ᵀQ̄_T(I − S_T))X̄(T)`. -/
theorem eq_6_34_iff {A Abar N Q Qbar S QT QbarT ST : Matrix ι ι ℝ} {T : ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hP : BFY.RiccatiODE.ric_IsSol A A N (Q + Qbar) 0 T P)
    (hPT : P T = QT + QbarT) (z ρ : ℝ → ι → ℝ) :
    ((∀ τ ∈ Icc 0 T, HasDerivWithinAt z ((A + Abar - N * P τ) *ᵥ z τ - N *ᵥ ρ τ) (Icc 0 T) τ) ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt ρ (-((Aᵀ + Abarᵀ - P τ * N) *ᵥ ρ τ
        + (P τ * Abar + Abarᵀ * P τ - Qbar * S - Sᵀ * Qbar + Sᵀ * Qbar * S) *ᵥ z τ))
        (Icc 0 T) τ) ∧
      ρ T = (-(QbarT * ST) - STᵀ * QbarT + STᵀ * QbarT * ST) *ᵥ z T) ↔
    ((∀ τ ∈ Icc 0 T, HasDerivWithinAt z ((A + Abar) *ᵥ z τ - N *ᵥ (ρ τ + P τ *ᵥ z τ))
        (Icc 0 T) τ) ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun t => ρ t + P t *ᵥ z t)
        (-((A + Abar)ᵀ *ᵥ (ρ τ + P τ *ᵥ z τ) + (Q + (1 - S)ᵀ * Qbar * (1 - S)) *ᵥ z τ))
        (Icc 0 T) τ) ∧
      ρ T + P T *ᵥ z T = (QT + (1 - ST)ᵀ * QbarT * (1 - ST)) *ᵥ z T) := by
  have ez : ∀ τ, (A + Abar - N * P τ) *ᵥ z τ - N *ᵥ ρ τ =
      (A + Abar) *ᵥ z τ - N *ᵥ (ρ τ + P τ *ᵥ z τ) := fun τ => by
    simp only [sub_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have er : ∀ τ, -((Aᵀ + Abarᵀ - P τ * N) *ᵥ ρ τ
        + (P τ * Abar + Abarᵀ * P τ - Qbar * S - Sᵀ * Qbar + Sᵀ * Qbar * S) *ᵥ z τ)
      + (BFY.RiccatiODE.ric_field A A N (Q + Qbar) (P τ) *ᵥ z τ
        + P τ *ᵥ ((A + Abar - N * P τ) *ᵥ z τ - N *ᵥ ρ τ)) =
      -((A + Abar)ᵀ *ᵥ (ρ τ + P τ *ᵥ z τ) + (Q + (1 - S)ᵀ * Qbar * (1 - S)) *ᵥ z τ) := fun τ => by
    unfold BFY.RiccatiODE.ric_field
    simp only [transpose_sub, transpose_add, transpose_one, neg_mulVec, add_mulVec, sub_mulVec,
      mulVec_add, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_mul]
    abel
  have eT : ρ T + P T *ᵥ z T - (QT + (1 - ST)ᵀ * QbarT * (1 - ST)) *ᵥ z T =
      ρ T - (-(QbarT * ST) - STᵀ * QbarT + STᵀ * QbarT * ST) *ᵥ z T := by
    rw [hPT]
    simp only [transpose_sub, transpose_one, add_mulVec, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, sub_mulVec, neg_mulVec, Matrix.mul_assoc]
    abel
  constructor
  · rintro ⟨hz, hr, hrT⟩
    refine ⟨fun τ hτ => (hz τ hτ).congr_deriv (ez τ), fun τ hτ => ?_, ?_⟩
    · exact ((hr τ hτ).add (BFY.RiccatiODE.ric_hasDerivWithinAt_mulVec (hP τ hτ)
        (hz τ hτ))).congr_deriv (er τ)
    · rw [← sub_eq_zero, eT, hrT, sub_self]
  · rintro ⟨hz, hY, hYT⟩
    have hz' : ∀ τ ∈ Icc 0 T, HasDerivWithinAt z ((A + Abar - N * P τ) *ᵥ z τ - N *ᵥ ρ τ)
        (Icc 0 T) τ := fun τ hτ => (hz τ hτ).congr_deriv (ez τ).symm
    refine ⟨hz', fun τ hτ => ?_, ?_⟩
    · have h := (hY τ hτ).sub (BFY.RiccatiODE.ric_hasDerivWithinAt_mulVec (hP τ hτ) (hz' τ hτ))
      refine (h.congr (fun t _ => by simp) (by simp)).congr_deriv ?_
      rw [← er τ]
      abel
    · have h := eT
      rw [hYT, sub_self] at h
      exact sub_eq_zero.1 h.symm

/-- BFY, (6.32), p. 50 [level (a)], corrected: **the MFTC adjoint drift is a gradient.** For
`Q`, `Q̄` symmetric, the `x`-derivative of `H(x, m, q) + ȳᵀĀx − zᵀ(I − S)ᵀQ̄Sx` (the
Hamiltonian plus the averaged derivative (6.24) with `∫Du m` replaced by `ȳ = EY`) along `e` is
`(Aᵀq + (Q + Q̄)x + Āᵀȳ − (Q̄S + SᵀQ̄(I − S))z)·e`; the book prints `−(Q̄S − SᵀQ̄(I − S))`. -/
theorem eq_6_32_grad (A Abar N : Matrix ι ι ℝ) {Q Qbar : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    (hQbar : Qbarᵀ = Qbar) (S : Matrix ι ι ℝ) (x z q ybar e : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => lq_H A Abar N Q Qbar S (x + θ • e) z q
        + ybar ⬝ᵥ (Abar *ᵥ (x + θ • e)) - z ⬝ᵥ (((1 - S)ᵀ * Qbar * S) *ᵥ (x + θ • e)))
      ((Aᵀ *ᵥ q + (Q + Qbar) *ᵥ x + Abarᵀ *ᵥ ybar
        - (Qbar * S + Sᵀ * Qbar * (1 - S)) *ᵥ z) ⬝ᵥ e) 0 := by
  have hH := (eq_6_15_grad A Abar N hQ hQbar hQ hQbar S S x z q e).1
  have hl := (lq_hasDerivAt_line x e 0).hasDerivWithinAt (s := univ)
  have h1 := BFY.RiccatiODE.ric_hasDerivWithinAt_dot (hasDerivWithinAt_const (0 : ℝ) univ ybar)
    (BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec Abar hl)
  have h2 := BFY.RiccatiODE.ric_hasDerivWithinAt_dot (hasDerivWithinAt_const (0 : ℝ) univ z)
    (BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec ((1 - S)ᵀ * Qbar * S) hl)
  rw [hasDerivWithinAt_univ] at h1 h2
  refine ((hH.add h1).sub h2).congr_deriv ?_
  have t1 : ybar ⬝ᵥ (Abar *ᵥ e) = (Abarᵀ *ᵥ ybar) ⬝ᵥ e := by
    rw [dotProduct_comm, ← BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm]
  have t2 : z ⬝ᵥ (((1 - S)ᵀ * Qbar * S) *ᵥ e) = ((Sᵀ * Qbar * (1 - S)) *ᵥ z) ⬝ᵥ e := by
    rw [dotProduct_comm, ← BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm]
    congr 2
    rw [transpose_mul, transpose_mul, transpose_transpose, hQbar, Matrix.mul_assoc]
  simp only [zero_dotProduct, zero_add, t1, t2, add_mulVec, sub_dotProduct, add_dotProduct]
  ring

/-- BFY, (6.32)–(6.34), p. 50 [level (a)], corrected: **taking expectations in (6.32).** For
integrable `X`, `Y` with means `X̄`, `Ȳ`:
`E[AX − NY + ĀEX] = (A + Ā)X̄ − NȲ`,
`E[AᵀY + (Q + Q̄)X + ĀᵀEY − (Q̄S + SᵀQ̄(I − S))EX] = (A + Ā)ᵀȲ + (Q + (I − S)ᵀQ̄(I − S))X̄`,
`E[(Q_T + Q̄_T)X − (Q̄_TS_T + S_TᵀQ̄_T(I − S_T))EX] = (Q_T + (I − S_T)ᵀQ̄_T(I − S_T))X̄`: the
system (6.34). -/
theorem eq_6_34_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A Abar N Q Qbar S QT QbarT ST : Matrix ι ι ℝ) {X Y : Ω → ι → ℝ} (hX : Integrable X μ)
    (hY : Integrable Y μ) :
    ∫ ω, (A *ᵥ X ω - N *ᵥ Y ω + Abar *ᵥ ∫ ω', X ω' ∂μ) ∂μ =
        (A + Abar) *ᵥ (∫ ω, X ω ∂μ) - N *ᵥ ∫ ω, Y ω ∂μ ∧
      ∫ ω, (Aᵀ *ᵥ Y ω + (Q + Qbar) *ᵥ X ω + Abarᵀ *ᵥ (∫ ω', Y ω' ∂μ)
          - (Qbar * S + Sᵀ * Qbar * (1 - S)) *ᵥ ∫ ω', X ω' ∂μ) ∂μ =
        (A + Abar)ᵀ *ᵥ (∫ ω, Y ω ∂μ) + (Q + (1 - S)ᵀ * Qbar * (1 - S)) *ᵥ ∫ ω, X ω ∂μ ∧
      ∫ ω, ((QT + QbarT) *ᵥ X ω - (QbarT * ST + STᵀ * QbarT * (1 - ST)) *ᵥ ∫ ω', X ω' ∂μ) ∂μ =
        (QT + (1 - ST)ᵀ * QbarT * (1 - ST)) *ᵥ ∫ ω, X ω ∂μ := by
  have i3 := lq_integrable_mulVec hY Aᵀ
  have i4 := lq_integrable_mulVec hX (Q + Qbar)
  have i5 := lq_integrable_mulVec hX (QT + QbarT)
  refine ⟨(eq_6_17_mean A Abar N Q Qbar S QT QbarT ST hX hY).1, ?_, ?_⟩
  · have i34 : Integrable (fun ω => Aᵀ *ᵥ Y ω + (Q + Qbar) *ᵥ X ω) μ := i3.add i4
    have i345 : Integrable (fun ω => Aᵀ *ᵥ Y ω + (Q + Qbar) *ᵥ X ω
        + Abarᵀ *ᵥ (∫ ω', Y ω' ∂μ)) μ := i34.add (integrable_const _)
    rw [integral_sub i345 (integrable_const _), integral_add i34 (integrable_const _),
      integral_add i3 i4, lq_integral_mulVec hX, lq_integral_mulVec hY, integral_const,
      integral_const, ← BFY.RiccatiODE.ric_eq_6_32_coeff]
    simp only [probReal_univ, one_smul, transpose_add, add_mulVec, sub_mulVec]
    abel
  · rw [integral_sub i5 (integrable_const _), lq_integral_mulVec hX, integral_const,
      ← BFY.RiccatiODE.ric_eq_6_32_coeff]
    simp only [probReal_univ, one_smul, add_mulVec, sub_mulVec]

/-- BFY, (6.29)–(6.35), pp. 49–51 [level (a)]: **the MFTC ansatz system has a solution** under
(6.35) together with the hypotheses of (6.9): if `Q + (I − S)ᵀQ̄(I − S) ⪰ 0`,
`Q_T + (I − S_T)ᵀQ̄_T(I − S_T) ⪰ 0`, `Q + Q̄ ⪰ 0`, `Q_T + Q̄_T ⪰ 0` and `R ≻ 0`, then for every
`x̄₀` there are `P` solving (6.29) and `(z, ρ)` solving (6.30)–(6.31) with `z(0) = x̄₀`. -/
theorem lq_mftc_solvable [Fintype κ] [DecidableEq κ] {A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (h635 : (Q + (1 - S)ᵀ * Qbar * (1 - S)).PosSemidef)
    (h635T : (QT + (1 - ST)ᵀ * QbarT * (1 - ST)).PosSemidef)
    (hQ : (Q + Qbar).PosSemidef) (hQT : (QT + QbarT).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : ι → ℝ) :
    ∃ (P : ℝ → Matrix ι ι ℝ) (z ρ : ℝ → ι → ℝ), P T = QT + QbarT ∧
      BFY.RiccatiODE.ric_IsSol A A (B * R⁻¹ * Bᵀ) (Q + Qbar) 0 T P ∧ z 0 = x₀ ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt z
        ((A + Abar - B * R⁻¹ * Bᵀ * P τ) *ᵥ z τ - (B * R⁻¹ * Bᵀ) *ᵥ ρ τ) (Icc 0 T) τ) ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt ρ (-((Aᵀ + Abarᵀ - P τ * (B * R⁻¹ * Bᵀ)) *ᵥ ρ τ
        + (P τ * Abar + Abarᵀ * P τ - Qbar * S - Sᵀ * Qbar + Sᵀ * Qbar * S) *ᵥ z τ))
        (Icc 0 T) τ) ∧
      ρ T = (-(QbarT * ST) - STᵀ * QbarT + STᵀ * QbarT * ST) *ᵥ z T := by
  obtain ⟨P, hPT, hP, -, -⟩ := BFY.RiccatiODE.ric_eq_6_9 (A := A) (B := B) hQ hQT hR hT
  obtain ⟨-, X, Y, hX0, hYT, -, hXY⟩ := BFY.RiccatiODE.ric_mftc_mean_system_exists
    (A := A) (Abar := Abar) (B := B) h635 h635T hR hT x₀
  have hY : (fun t => (Y t - P t *ᵥ X t) + P t *ᵥ X t) = Y := funext fun t => sub_add_cancel _ _
  obtain ⟨h1, h2, h3⟩ := (eq_6_34_iff hP hPT X (fun t => Y t - P t *ᵥ X t)).2
    ⟨fun τ hτ => by rw [congrFun hY τ]; exact (hXY τ hτ).1,
      fun τ hτ => by rw [hY, congrFun hY τ]; exact (hXY τ hτ).2,
      by rw [congrFun hY T, hYT]⟩
  exact ⟨P, X, fun t => Y t - P t *ᵥ X t, hPT, hP, hX0, h1, h2, h3⟩

/-- BFY, pp. 50–51 [level (a)], precision of "this system always has a solution, provided
(6.35)": **(6.35) does not make the Riccati equation (6.29) solvable.** For the scalar data
`A = 0`, `B = R = 1`, `Q = Q̄ = S = 0`, `Q_T = 0`, `Q̄_T = −1`, `S_T = 1`, condition (6.35) holds
(both matrices are `0`), so (6.34) has a solution (`BFY.RiccatiODE.ric_mftc_mean_system_exists`),
but (6.29), `dP/dt + PA + AᵀP − PBR⁻¹BᵀP + Q + Q̄ = 0`, `P(T) = Q_T + Q̄_T = −1`, has no solution
on `[0, T]` for `T ≥ 1` (`BFY.RiccatiODE.ric_indefinite_blowup`). -/
theorem lq_mftc_needs_6_9 {T : ℝ} (hT : 1 ≤ T) :
    (BFY.RiccatiODE.ric_sc 0 + (1 - BFY.RiccatiODE.ric_sc 0)ᵀ * BFY.RiccatiODE.ric_sc 0
        * (1 - BFY.RiccatiODE.ric_sc 0)).PosSemidef ∧
      (BFY.RiccatiODE.ric_sc 0 + (1 - BFY.RiccatiODE.ric_sc 1)ᵀ * BFY.RiccatiODE.ric_sc (-1)
        * (1 - BFY.RiccatiODE.ric_sc 1)).PosSemidef ∧
      (BFY.RiccatiODE.ric_sc 1).PosDef ∧
      ¬ ∃ P : ℝ → Matrix Unit Unit ℝ,
        P T = BFY.RiccatiODE.ric_sc 0 + BFY.RiccatiODE.ric_sc (-1) ∧
        BFY.RiccatiODE.ric_IsSol (BFY.RiccatiODE.ric_sc 0) (BFY.RiccatiODE.ric_sc 0)
          (BFY.RiccatiODE.ric_sc 1 * (BFY.RiccatiODE.ric_sc 1)⁻¹ * (BFY.RiccatiODE.ric_sc 1)ᵀ)
          (BFY.RiccatiODE.ric_sc 0 + BFY.RiccatiODE.ric_sc 0) 0 T P := by
  have e1 : BFY.RiccatiODE.ric_sc 0 + (1 - BFY.RiccatiODE.ric_sc 0)ᵀ * BFY.RiccatiODE.ric_sc 0
      * (1 - BFY.RiccatiODE.ric_sc 0) = BFY.RiccatiODE.ric_sc 0 := by
    rw [BFY.RiccatiODE.ric_sc_one]
    simp only [BFY.RiccatiODE.ric_sc_sub, BFY.RiccatiODE.ric_sc_transpose,
      BFY.RiccatiODE.ric_sc_mul, BFY.RiccatiODE.ric_sc_add]
    norm_num
  have e2 : BFY.RiccatiODE.ric_sc 0 + (1 - BFY.RiccatiODE.ric_sc 1)ᵀ
      * BFY.RiccatiODE.ric_sc (-1) * (1 - BFY.RiccatiODE.ric_sc 1) = BFY.RiccatiODE.ric_sc 0 := by
    rw [BFY.RiccatiODE.ric_sc_one]
    simp only [BFY.RiccatiODE.ric_sc_sub, BFY.RiccatiODE.ric_sc_transpose,
      BFY.RiccatiODE.ric_sc_mul, BFY.RiccatiODE.ric_sc_add]
    norm_num
  have e3 : BFY.RiccatiODE.ric_sc 0 + BFY.RiccatiODE.ric_sc (-1) = BFY.RiccatiODE.ric_sc (-1) := by
    rw [BFY.RiccatiODE.ric_sc_add]
    norm_num
  have e4 : BFY.RiccatiODE.ric_sc 0 + BFY.RiccatiODE.ric_sc 0 = BFY.RiccatiODE.ric_sc 0 := by
    rw [BFY.RiccatiODE.ric_sc_add]
    norm_num
  rw [e1, e2, e3, e4]
  exact ⟨BFY.RiccatiODE.ric_sc_posSemidef le_rfl, BFY.RiccatiODE.ric_sc_posSemidef le_rfl,
    BFY.RiccatiODE.ric_sc_posDef one_pos, BFY.RiccatiODE.ric_indefinite_blowup hT⟩

end BFY.LinearQuadratic
