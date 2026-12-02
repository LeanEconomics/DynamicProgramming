/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYLinearQuadratic.Setting
import BFYRiccatiODE.Companion
import BFYRiccatiODE.Scalar
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# The mean field game: the quadratic ansatz, the mean system and the maximum principle

Bensoussan, Frehse and Yam (2013), Section 6.2, pp. 45–48, at level (a) (and level (b) for the
two steps that use the Fokker–Planck equation and the forward–backward SDE).

* **The ansatz (6.6)** `u(x, t) = ½xᵀP(t)x + xᵀr(t) + s(t)` (`lq_u`): its gradient is
  `Du = Px + r` and its Hessian `D²u = P` (`eq_6_6_grad`, `eq_6_6_hess`), its time derivative is
  `½xᵀṖx + xᵀṙ + ṡ` (`eq_6_6_time`).
* **The HJB equation (6.4) reduces to (6.9), (6.12), (6.14).** With `N = BR⁻¹Bᵀ` and `P`, `N`,
  `Q̄` symmetric, the HJB residual of the ansatz is the quadratic polynomial
  `−½xᵀE₁x − xᵀE₂ − E₃` (`eq_6_9_residual`) with `E₁ = Ṗ + PA + AᵀP − PNP + Q + Q̄`,
  `E₂ = ṙ + (Aᵀ − PN)r + (PĀ − Q̄S)z`, `E₃ = ṡ + tr aP − ½rᵀNr + rᵀĀz + ½zᵀSᵀQ̄Sz`, so the
  HJB equation holds for all `x` iff `E₁ = E₂ = E₃ = 0` (`eq_6_9_iff`, by the vanishing of a
  quadratic polynomial, `lq_poly_zero`); the terminal condition of (6.4) holds for all `x` iff
  `P(T) = Q_T + Q̄_T`, `r(T) = −Q̄_TS_Tz(T)` (6.13), `s(T) = ½z(T)ᵀS_TᵀQ̄_TS_Tz(T)`
  (`eq_6_13_iff`). The integral form (6.14) of `s` follows by the fundamental theorem of calculus
  (`eq_6_14`).
* **For a given mean path the HJB equation is solved by the ansatz** (`lq_mfg_hjb_exists`): for
  `Q + Q̄ ⪰ 0`, `Q_T + Q̄_T ⪰ 0`, `R ≻ 0` and continuous `z`, the Riccati equation (6.9)
  (`BFY.RiccatiODE.ric_eq_6_9`, "a unique positive symmetric solution") and the linear
  equations (6.12)–(6.14) (`BFY.RiccatiODE.ric_companion_r_exists`, `ric_companion_s_exists`)
  have solutions, and the ansatz then solves (6.4) on `[0, T] × ℝⁿ`.
* **The mean (6.7)** (level (b), the Fokker–Planck step): if a flow of probability measures has
  first moments moving as the Fokker–Planck equation (6.5) prescribes for the test function `x`
  (the `tr aD²` term vanishes on it), its mean solves (6.7) (`eq_6_7`); a proved instance is
  the Dirac flow along a solution of (6.7) (`lq_eq_6_7_dirac`).
* **The maximum principle (6.15)–(6.17).** The adjoint drift and terminal value of (6.15) are
  the `x`-gradients of `H` and `h` and the control (6.16) is the minimiser of `lq_ham`
  (`eq_6_15_grad`); taking expectations at each time turns the drift of (6.15) into that of
  (6.17) (`eq_6_17_mean`), by linearity of the integral (`lq_integral_mulVec`).
* **(6.17) ⇔ (6.10) + (6.12) under (6.18)–(6.19)** (`eq_6_18_19`): given `P` solving (6.9),
  `(z, r)` solves (6.10)–(6.13) iff `(X̄, Ȳ) = (z, r + Pz)` solves (6.17); no symmetry is used.
* **(6.20)–(6.22)**: if `Σ` solves the nonsymmetric Riccati equation (6.21), then `X̄` solving
  `dX̄/dt = (A + Ā − NΣ)X̄` and `r = (Σ − P)X̄` solve (6.10)–(6.13) (`eq_6_22`, through
  `BFY.RiccatiODE.ric_reduction`).

* **"(6.10) and (6.12) do not necessarily have a solution"** (p. 47): for scalar convex data
  and `T = 1` the mean system (6.17) has no solution for `x̄₀ ≠ 0` (`lq_eq_6_17_no_solution`).

Proved in `BFYRiccatiODE` and only pointed to here: (6.9) (`ric_eq_6_9`), (6.21) can blow up so
that "conditions are needed" (`ric_eq_6_21_iff`), and the printed claim that solvability of (6.17)
is equivalent to solvability of (6.21) is false (`ric_eq_6_17_solvable`).

Departures: the measure enters through its first moment; derivatives in time are within
`[0, T]`; the Fokker–Planck equation is used only through its first moment (an explicit
hypothesis, level (b)); the forward–backward SDE (6.15) is used only through its drift at a fixed
time (the expectation of the stochastic integral is the content of `BFY.MeanFieldGames.eq_3_14`
for `n = 1`).
-/

namespace BFY.LinearQuadratic

open Set Matrix MeasureTheory

variable {ι κ : Type*} [Fintype ι]

/-- BFY, (6.6), p. 46 [level (a)]: the quadratic ansatz `u(x) = ½xᵀPx + xᵀr + s`. -/
noncomputable def lq_u (P : Matrix ι ι ℝ) (r : ι → ℝ) (s : ℝ) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) + x ⬝ᵥ r + s

/-- A symmetric matrix moves across the dot product (reverse form). -/
theorem lq_dot_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (a b : ι → ℝ) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) :=
  (BFY.RiccatiODE.ric_dot_mulVec_symm hM a b).symm

/-- BFY, (6.6), p. 46 [level (a)]: **the gradient of the ansatz** is `Du = Px + r` (for `P`
symmetric): along every direction `e`, `d/dθ u(x + θe)|₀ = (Px + r)·e`. -/
theorem eq_6_6_grad {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (r : ι → ℝ) (s : ℝ) (x e : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => lq_u P r s (x + θ • e)) ((P *ᵥ x + r) ⬝ᵥ e) 0 := by
  have hl := (lq_hasDerivAt_line x e 0).hasDerivWithinAt (s := univ)
  have h1 := BFY.RiccatiODE.ric_hasDerivWithinAt_dot hl
    (BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec P hl)
  have h2 := BFY.RiccatiODE.ric_hasDerivWithinAt_dot hl (hasDerivWithinAt_const (0 : ℝ) univ r)
  have h := ((h1.const_mul (1 / 2 : ℝ)).add h2).add_const s
  rw [hasDerivWithinAt_univ] at h
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, dotProduct_zero, add_dotProduct]
  have h3 : x ⬝ᵥ (P *ᵥ e) = e ⬝ᵥ (P *ᵥ x) := by rw [dotProduct_comm, lq_dot_symm hP]
  rw [h3, dotProduct_comm (P *ᵥ x) e, dotProduct_comm r e]
  ring

/-- BFY, (6.6), p. 46 [level (a)]: **the Hessian of the ansatz** is `D²u = P`: the gradient
`y ↦ Py + r` moves at rate `Pe` along `e`. -/
theorem eq_6_6_hess (P : Matrix ι ι ℝ) (r x e : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => P *ᵥ (x + θ • e) + r) (P *ᵥ e) 0 := by
  have hl := (lq_hasDerivAt_line x e 0).hasDerivWithinAt (s := univ)
  have h := (BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec P hl).add_const r
  rwa [hasDerivWithinAt_univ] at h

/-- BFY, (6.6), p. 46 [level (a)]: **the time derivative of the ansatz**: if `P`, `r`, `s`
have derivatives `Ṗ` (entrywise), `ṙ`, `ṡ` within `S` at `t`, then `t ↦ u(x, t)` has derivative
`½xᵀṖx + xᵀṙ + ṡ`. -/
theorem eq_6_6_time {P : ℝ → Matrix ι ι ℝ} {Pd : Matrix ι ι ℝ} {r : ℝ → ι → ℝ} {rd : ι → ℝ}
    {s : ℝ → ℝ} {sd : ℝ} {S : Set ℝ} {t : ℝ}
    (hP : HasDerivWithinAt (fun τ => BFY.RiccatiODE.ric_vec (P τ))
      (BFY.RiccatiODE.ric_vec Pd) S t)
    (hr : HasDerivWithinAt r rd S t) (hs : HasDerivWithinAt s sd S t) (x : ι → ℝ) :
    HasDerivWithinAt (fun τ => lq_u (P τ) (r τ) (s τ) x)
      ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ rd + sd) S t := by
  have hx := hasDerivWithinAt_const t S x
  have h1 := BFY.RiccatiODE.ric_hasDerivWithinAt_dot hx
    (BFY.RiccatiODE.ric_hasDerivWithinAt_mulVec hP hx)
  have h2 := BFY.RiccatiODE.ric_hasDerivWithinAt_dot hx hr
  refine (((h1.const_mul (1 / 2 : ℝ)).add h2).add hs).congr_deriv ?_
  simp only [zero_dotProduct, zero_add, mulVec_zero, add_zero]

/-- **A quadratic polynomial vanishing identically has zero coefficients**: for `M` symmetric,
if `½xᵀMx + xᵀc + d = 0` for all `x`, then `M = 0`, `c = 0`, `d = 0`. -/
theorem lq_poly_zero {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {c : ι → ℝ} {d : ℝ}
    (h : ∀ x, (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x)) + x ⬝ᵥ c + d = 0) : M = 0 ∧ c = 0 ∧ d = 0 := by
  classical
  have hd : d = 0 := by simpa using h 0
  have hq : ∀ x, x ⬝ᵥ (M *ᵥ x) = 0 ∧ x ⬝ᵥ c = 0 := fun x => by
    have h1 := h x
    have h2 := h (-x)
    simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at h2
    constructor <;> linarith
  refine ⟨?_, ?_, hd⟩
  · have hb : ∀ x y, x ⬝ᵥ (M *ᵥ y) = 0 := fun x y => by
      have h1 := (hq (x + y)).1
      simp only [mulVec_add, dotProduct_add, add_dotProduct, (hq x).1, (hq y).1] at h1
      rw [dotProduct_comm y (M *ᵥ x), lq_dot_symm hM] at h1
      linarith
    ext i j
    have := hb (Pi.single i 1) (Pi.single j 1)
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  · exact dotProduct_self_eq_zero.1 (hq c).2

/-- BFY, (6.4), p. 45 [level (a)]: the residual of the HJB equation (6.4) at `x` for a function
with time derivative `u_t`, gradient `Du = Px + r` and Hessian `P`, against the mean `z`:
`−u_t − tr aD²u − H(x, m, Du)`. -/
noncomputable def lq_hjbRes (A Abar N Q Qbar S a P : Matrix ι ι ℝ) (r z x : ι → ℝ) (ut : ℝ) :
    ℝ :=
  -ut - trace (a * P) - lq_H A Abar N Q Qbar S x z (P *ᵥ x + r)

/-- BFY, (6.9), (6.12), (6.14), pp. 46–47 [level (a)]: **the HJB residual of the ansatz is a
quadratic polynomial in `x`.** For `P`, `N = BR⁻¹Bᵀ`, `Q̄` symmetric and time derivatives `Ṗ`,
`ṙ`, `ṡ`, the residual of (6.4) at `u = ½xᵀPx + xᵀr + s` is `−½xᵀE₁x − xᵀE₂ − E₃` with
`E₁ = Ṗ + PA + AᵀP − PNP + Q + Q̄`, `E₂ = ṙ + (Aᵀ − PN)r + (PĀ − Q̄S)z`,
`E₃ = ṡ + tr aP − ½rᵀNr + rᵀĀz + ½(Sz)ᵀQ̄(Sz)`. -/
theorem eq_6_9_residual {A Abar N Q Qbar S a P : Matrix ι ι ℝ} (hP : Pᵀ = P) (hN : Nᵀ = N)
    (hQ : Qbarᵀ = Qbar) (Pd : Matrix ι ι ℝ) (r rd z : ι → ℝ) (sd : ℝ) (x : ι → ℝ) :
    lq_hjbRes A Abar N Q Qbar S a P r z x ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ rd + sd) =
      -((1 / 2 : ℝ) * (x ⬝ᵥ ((Pd + P * A + Aᵀ * P - P * N * P + (Q + Qbar)) *ᵥ x)))
        - x ⬝ᵥ (rd + (Aᵀ - P * N) *ᵥ r + (P * Abar - Qbar * S) *ᵥ z)
        - (sd + trace (a * P) - (1 / 2 : ℝ) * (r ⬝ᵥ (N *ᵥ r)) + r ⬝ᵥ (Abar *ᵥ z)
          + (1 / 2 : ℝ) * ((S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ z)))) := by
  have F1 : (P *ᵥ x + r) ⬝ᵥ (N *ᵥ (P *ᵥ x + r)) = x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x)))
      + 2 * (x ⬝ᵥ (P *ᵥ (N *ᵥ r))) + r ⬝ᵥ (N *ᵥ r) := by
    have a1 : (P *ᵥ x) ⬝ᵥ (N *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x))) := lq_dot_symm hP _ _
    have a2 : (P *ᵥ x) ⬝ᵥ (N *ᵥ r) = x ⬝ᵥ (P *ᵥ (N *ᵥ r)) := lq_dot_symm hP _ _
    have a3 : r ⬝ᵥ (N *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (N *ᵥ r)) := by
      rw [BFY.RiccatiODE.ric_dot_mulVec_symm hN, BFY.RiccatiODE.ric_dot_mulVec_symm hP,
        dotProduct_comm]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, a1, a2, a3]
    ring
  have F2 : (P *ᵥ x + r) ⬝ᵥ (A *ᵥ x + Abar *ᵥ z) = x ⬝ᵥ (P *ᵥ (A *ᵥ x))
      + x ⬝ᵥ (P *ᵥ (Abar *ᵥ z)) + x ⬝ᵥ (Aᵀ *ᵥ r) + r ⬝ᵥ (Abar *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct]
    rw [lq_dot_symm hP, lq_dot_symm hP, BFY.RiccatiODE.ric_dot_transpose,
      dotProduct_comm r (A *ᵥ x)]
    ring
  have F3 : (x - S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (x - S *ᵥ z)) = x ⬝ᵥ (Qbar *ᵥ x)
      - 2 * (x ⬝ᵥ (Qbar *ᵥ (S *ᵥ z))) + (S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ z)) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [dotProduct_comm (S *ᵥ z) (Qbar *ᵥ x), lq_dot_symm hQ]
    ring
  have F4 : x ⬝ᵥ ((Pd + P * A + Aᵀ * P - P * N * P + (Q + Qbar)) *ᵥ x) = x ⬝ᵥ (Pd *ᵥ x)
      + 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) - x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x))) + x ⬝ᵥ (Q *ᵥ x)
      + x ⬝ᵥ (Qbar *ᵥ x) := by
    simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_sub]
    rw [BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm (A *ᵥ x), lq_dot_symm hP]
    ring
  have F5 : x ⬝ᵥ (rd + (Aᵀ - P * N) *ᵥ r + (P * Abar - Qbar * S) *ᵥ z) = x ⬝ᵥ rd
      + x ⬝ᵥ (Aᵀ *ᵥ r) - x ⬝ᵥ (P *ᵥ (N *ᵥ r)) + x ⬝ᵥ (P *ᵥ (Abar *ᵥ z))
      - x ⬝ᵥ (Qbar *ᵥ (S *ᵥ z)) := by
    simp only [sub_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_sub]
    ring
  simp only [lq_hjbRes, lq_H]
  rw [F1, F2, F3, F4, F5]
  ring

/-- BFY, (6.9), (6.12), (6.14), pp. 46–47 [level (a)]: **the ansatz solves the HJB equation
(6.4) at time `t` iff (6.9), (6.12) and the `ṡ` equation of (6.14) hold.** For `P`, `Ṗ`, `N`, `Q`,
`Q̄` symmetric, `−u_t − tr aD²u = H(x, m, Du)` for every `x` iff
`Ṗ + PA + AᵀP − PNP + Q + Q̄ = 0`, `−ṙ = (Aᵀ − PN)r + (PĀ − Q̄S)z` and
`ṡ = −tr aP + ½rᵀNr − rᵀĀz − ½zᵀSᵀQ̄Sz`. -/
theorem eq_6_9_iff {A Abar N Q Qbar S a P Pd : Matrix ι ι ℝ} (hP : Pᵀ = P)
    (hPd : Pdᵀ = Pd) (hN : Nᵀ = N) (hQ0 : Qᵀ = Q) (hQ : Qbarᵀ = Qbar) (r rd z : ι → ℝ)
    (sd : ℝ) :
    (∀ x, lq_hjbRes A Abar N Q Qbar S a P r z x
        ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ rd + sd) = 0) ↔
      (Pd + P * A + Aᵀ * P - P * N * P + (Q + Qbar) = 0 ∧
        rd + (Aᵀ - P * N) *ᵥ r + (P * Abar - Qbar * S) *ᵥ z = 0 ∧
        sd + trace (a * P) - (1 / 2 : ℝ) * (r ⬝ᵥ (N *ᵥ r)) + r ⬝ᵥ (Abar *ᵥ z)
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
    rw [eq_6_9_residual hP hN hQ] at this
    linarith
  · rintro ⟨h1, h2, h3⟩ x
    rw [eq_6_9_residual hP hN hQ, h1, h2, h3]
    simp

/-- BFY, (6.4) terminal condition and (6.13), pp. 46–47 [level (a)]: **the terminal condition**
`u(x, T) = h(x, m(T))` holds for all `x` iff `P(T) = Q_T + Q̄_T`, `r(T) = −Q̄_TS_Tz(T)` and
`s(T) = ½(S_Tz(T))ᵀQ̄_T(S_Tz(T))` (for `P(T)`, `Q_T`, `Q̄_T` symmetric). -/
theorem eq_6_13_iff {QT QbarT ST PT : Matrix ι ι ℝ} (hP : PTᵀ = PT)
    (hQT : QTᵀ = QT) (hQ : QbarTᵀ = QbarT) (rT zT : ι → ℝ) (sT : ℝ) :
    (∀ x, lq_u PT rT sT x = lq_h QT QbarT ST x zT) ↔
      (PT = QT + QbarT ∧ rT = -(QbarT *ᵥ (ST *ᵥ zT)) ∧
        sT = (1 / 2 : ℝ) * ((ST *ᵥ zT) ⬝ᵥ (QbarT *ᵥ (ST *ᵥ zT)))) := by
  have key : ∀ x, lq_u PT rT sT x - lq_h QT QbarT ST x zT =
      (1 / 2 : ℝ) * (x ⬝ᵥ ((PT - (QT + QbarT)) *ᵥ x)) + x ⬝ᵥ (rT + QbarT *ᵥ (ST *ᵥ zT))
        + (sT - (1 / 2 : ℝ) * ((ST *ᵥ zT) ⬝ᵥ (QbarT *ᵥ (ST *ᵥ zT)))) := fun x => by
    simp only [lq_u, lq_h, sub_mulVec, add_mulVec, mulVec_sub, dotProduct_sub, sub_dotProduct,
      dotProduct_add]
    rw [dotProduct_comm (ST *ᵥ zT) (QbarT *ᵥ x), lq_dot_symm hQ]
    ring
  have hE : (PT - (QT + QbarT))ᵀ = PT - (QT + QbarT) := by
    rw [transpose_sub, transpose_add, hP, hQT, hQ]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := lq_poly_zero hE fun x => by rw [← key, h x, sub_self]
    refine ⟨sub_eq_zero.1 h1, ?_, sub_eq_zero.1 h3⟩
    rw [← sub_eq_zero, sub_neg_eq_add]
    exact h2
  · rintro ⟨rfl, rfl, rfl⟩ x
    have := key x
    simp only [sub_self, zero_mulVec, dotProduct_zero, mul_zero, neg_add_cancel, add_zero]
      at this
    exact sub_eq_zero.1 this

/-- BFY, (6.14), p. 47 [level (a)]: **the formula for `s`**: if `ṡ = −g` on `[t, T]` with `g`
continuous, then `s(t) = s(T) + ∫_t^T g(τ) dτ` (with `s(T) = ½z(T)ᵀS_TᵀQ̄_TS_Tz(T)` and
`g = tr aP − ½rᵀNr + rᵀĀz + ½zᵀSᵀQ̄Sz` this is (6.14)). -/
theorem eq_6_14 {s g : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T) (hg : ContinuousOn g (Icc t T))
    (hs : ∀ τ ∈ Icc t T, HasDerivWithinAt s (-g τ) (Icc t T) τ) :
    s t = s T + ∫ τ in t..T, g τ := by
  have hsc : ContinuousOn s (Icc t T) := fun τ hτ => (hs τ hτ).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htT hsc
    (fun τ hτ => ((hs τ (Ioo_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hτ.1.le, hτ.2⟩)).mono Ioi_subset_Ici_self)
    ((hg.neg).intervalIntegrable_of_Icc htT)
  rw [intervalIntegral.integral_neg] at h
  linarith


/-- BFY, (6.4)–(6.14), pp. 45–47 [level (a)]: **for a given mean path the ansatz solves the HJB
equation (6.4).** Let `Q + Q̄ ⪰ 0`, `Q_T + Q̄_T ⪰ 0`, `R ≻ 0`, `Q̄`, `Q_T`, `Q̄_T` symmetric and
`z` continuous on `[0, T]`. Then there are `P` solving (6.9), `r` solving (6.12)–(6.13) and `s`
solving the `ṡ` equation of (6.14), and `u = ½xᵀPx + xᵀr + s` satisfies, at every `t ∈ [0, T]`
and `x`, `−u_t − tr aD²u = H(x, m(t), Du)` (with `u_t` the derivative within `[0, T]`), and
`u(x, T) = h(x, m(T))`. -/
theorem lq_mfg_hjb_exists [Fintype κ] [DecidableEq κ]
    {A Abar Q Qbar S QT QbarT ST a : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : (Q + Qbar).PosSemidef) (hQT : (QT + QbarT).PosSemidef) (hR : R.PosDef)
    (hQbar : Qbarᵀ = Qbar) (hQTs : QTᵀ = QT) (hQbarT : QbarTᵀ = QbarT) {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ → ι → ℝ} (hz : ContinuousOn z (Icc 0 T)) :
    ∃ (P : ℝ → Matrix ι ι ℝ) (r : ℝ → ι → ℝ) (s : ℝ → ℝ),
      BFY.RiccatiODE.ric_IsSol A A (B * R⁻¹ * Bᵀ) (Q + Qbar) 0 T P ∧
      (∀ x, lq_u (P T) (r T) (s T) x = lq_h QT QbarT ST x (z T)) ∧
      ∀ t ∈ Icc 0 T, ∀ x, ∃ ut : ℝ,
        HasDerivWithinAt (fun τ => lq_u (P τ) (r τ) (s τ) x) ut (Icc 0 T) t ∧
        lq_hjbRes A Abar (B * R⁻¹ * Bᵀ) Q Qbar S a (P t) (r t) (z t) x ut = 0 := by
  obtain ⟨P, hPT, hP, hPs, -⟩ := BFY.RiccatiODE.ric_eq_6_9 (A := A) (B := B) hQ hQT hR hT
  have hN : (B * R⁻¹ * Bᵀ)ᵀ = B * R⁻¹ * Bᵀ :=
    BFY.RiccatiODE.ric_N_symm (BFY.RiccatiODE.ric_transpose_of_isHermitian hR.isHermitian)
  have hc : ContinuousOn (fun t => Abar *ᵥ z t) (Icc 0 T) :=
    BFY.RiccatiODE.ric_continuousOn_const_mulVec Abar hz
  have hq : ContinuousOn (fun t => -((Qbar * S) *ᵥ z t)) (Icc 0 T) :=
    (BFY.RiccatiODE.ric_continuousOn_const_mulVec (Qbar * S) hz).neg
  obtain ⟨r, hrT, hr⟩ := BFY.RiccatiODE.ric_companion_r_exists hT hP hc hq
    (-(QbarT *ᵥ (ST *ᵥ z T)))
  have hrc : ContinuousOn r (Icc 0 T) := fun τ hτ => (hr τ hτ).continuousWithinAt
  have hPc := hP.continuousOn
  have htr : ContinuousOn (fun τ => trace (a * P τ)) (Icc 0 T) := by
    simp only [trace, diag, mul_apply]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul (continuousOn_pi.1 hPc (j, i))
  have hg : ContinuousOn (fun τ => trace (a * P τ)
      - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + r τ ⬝ᵥ (Abar *ᵥ z τ)
      + (1 / 2 : ℝ) * ((S *ᵥ z τ) ⬝ᵥ (Qbar *ᵥ (S *ᵥ z τ)))) (Icc 0 T) := by
    have hSz := BFY.RiccatiODE.ric_continuousOn_const_mulVec S hz
    exact ((htr.sub (continuousOn_const.mul (BFY.RiccatiODE.ric_continuousOn_dot hrc
      (BFY.RiccatiODE.ric_continuousOn_const_mulVec _ hrc)))).add
      (BFY.RiccatiODE.ric_continuousOn_dot hrc hc)).add (continuousOn_const.mul
      (BFY.RiccatiODE.ric_continuousOn_dot hSz
        (BFY.RiccatiODE.ric_continuousOn_const_mulVec Qbar hSz)))
  obtain ⟨s, hsT, hs⟩ := BFY.RiccatiODE.ric_companion_s_exists hT hg
    ((1 / 2 : ℝ) * ((ST *ᵥ z T) ⬝ᵥ (QbarT *ᵥ (ST *ᵥ z T))))
  have hT' : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  refine ⟨P, r, s, hP, (eq_6_13_iff (hPs T hT').1 hQTs hQbarT _ _ _).2 ⟨hPT, hrT, hsT⟩,
    fun t ht x => ⟨_, eq_6_6_time (hP t ht) (hr t ht) (hs t ht) x, ?_⟩⟩
  rw [eq_6_9_residual (hPs t ht).1 hN hQbar]
  have e1 : BFY.RiccatiODE.ric_field A A (B * R⁻¹ * Bᵀ) (Q + Qbar) (P t) + P t * A + Aᵀ * P t
      - P t * (B * R⁻¹ * Bᵀ) * P t + (Q + Qbar) = 0 := by
    unfold BFY.RiccatiODE.ric_field
    abel
  have e2 : -((A - B * R⁻¹ * Bᵀ * P t)ᵀ *ᵥ r t + P t *ᵥ (Abar *ᵥ z t) + -((Qbar * S) *ᵥ z t))
      + (Aᵀ - P t * (B * R⁻¹ * Bᵀ)) *ᵥ r t + (P t * Abar - Qbar * S) *ᵥ z t = 0 := by
    rw [transpose_sub, transpose_mul, (hPs t ht).1, hN]
    simp only [sub_mulVec, mulVec_mulVec]
    abel
  rw [e1, e2]
  simp
  ring

/-- `∫ M X = M ∫ X` for an integrable random vector `X`. -/
theorem lq_integral_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ}
    (hX : Integrable X μ) (M : Matrix ι ι ℝ) :
    ∫ ω, M *ᵥ X ω ∂μ = M *ᵥ ∫ ω, X ω ∂μ := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integral_comp_comm hX
  simpa using h

/-- BFY, (6.5) and (6.7), p. 46 [level (b)]: **the mean of the Fokker–Planck flow.** Let `m(t)`
be probability measures on `ℝⁿ` with integrable first moments `z(t) = ∫x m(x, t)dx` that move
as (6.5) prescribes for the test function `x` (for which the term `tr aD²` vanishes):
`dz/dt = ∫ b(x, t) m(x, t)dx` with the closed-loop drift
`b(x, t) = (A − NP(t))x − Nr(t) + Āz(t)`. Then `z` solves (6.7):
`dz/dt = (A + Ā − NP(t))z(t) − Nr(t)`. -/
theorem eq_6_7 {A Abar N : Matrix ι ι ℝ} {P : ℝ → Matrix ι ι ℝ} {r : ℝ → ι → ℝ} {T : ℝ}
    {m : ℝ → Measure (ι → ℝ)} [∀ t, IsProbabilityMeasure (m t)]
    (hint : ∀ t ∈ Icc 0 T, Integrable (fun x : ι → ℝ => x) (m t))
    (hFP : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ => ∫ x, x ∂(m τ))
      (∫ x, ((A - N * P t) *ᵥ x - N *ᵥ r t + Abar *ᵥ ∫ y, y ∂(m t)) ∂(m t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ => ∫ x, x ∂(m τ))
      ((A + Abar - N * P t) *ᵥ (∫ x, x ∂(m t)) - N *ᵥ r t) (Icc 0 T) t := by
  intro t ht
  refine (hFP t ht).congr_deriv ?_
  have h1 := hint t ht
  have h2 : Integrable (fun x : ι → ℝ => (A - N * P t) *ᵥ x) (m t) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A - N * P t))).integrable_comp h1
  have h3 : Integrable (fun x : ι → ℝ => (A - N * P t) *ᵥ x - N *ᵥ r t) (m t) :=
    h2.sub (integrable_const _)
  rw [integral_add h3 (integrable_const _),
    integral_sub h2 (integrable_const _), lq_integral_mulVec h1,
    integral_const, integral_const]
  simp only [probReal_univ, one_smul, sub_mulVec, add_mulVec]
  abel


/-- BFY, (6.5)–(6.7), p. 46 [level (b)] (non-vacuity of `eq_6_7`): along any solution `z` of
(6.7) on `[0, T]`, the flow of Dirac measures `m(t) = δ_{z(t)}` has integrable first moments that
move as `eq_6_7` requires. -/
theorem lq_eq_6_7_dirac {A Abar N : Matrix ι ι ℝ} {P : ℝ → Matrix ι ι ℝ} {r : ℝ → ι → ℝ}
    {T : ℝ} {z : ℝ → ι → ℝ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z ((A + Abar - N * P t) *ᵥ z t - N *ᵥ r t)
      (Icc 0 T) t) :
    (∀ t ∈ Icc 0 T, Integrable (fun x : ι → ℝ => x) (Measure.dirac (z t))) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ => ∫ x, x ∂(Measure.dirac (z τ)))
      (∫ x, ((A - N * P t) *ᵥ x - N *ᵥ r t + Abar *ᵥ ∫ y, y ∂(Measure.dirac (z t)))
        ∂(Measure.dirac (z t))) (Icc 0 T) t := by
  refine ⟨fun t _ => integrable_dirac enorm_lt_top, fun t ht => ?_⟩
  simp only [integral_dirac]
  refine (hz t ht).congr_deriv ?_
  simp only [sub_mulVec, add_mulVec]
  abel

/-- The `x`-derivative of a quadratic form: for `M` symmetric,
`d/dθ (y + θe)ᵀM(y + θe)|₀ = 2(My)·e`. -/
theorem lq_quad_deriv {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (y e : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => (y + θ • e) ⬝ᵥ (M *ᵥ (y + θ • e))) (2 * ((M *ᵥ y) ⬝ᵥ e)) 0 := by
  have hl := (lq_hasDerivAt_line y e 0).hasDerivWithinAt (s := univ)
  have h := BFY.RiccatiODE.ric_hasDerivWithinAt_dot hl
    (BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec M hl)
  rw [hasDerivWithinAt_univ] at h
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [dotProduct_comm e, BFY.RiccatiODE.ric_dot_mulVec_symm hM]
  ring

/-- BFY, (6.15)–(6.16), p. 47 [level (a)]: **the adjoint equation of the maximum principle.** For
`Q`, `Q̄`, `Q_T`, `Q̄_T` symmetric, the drift of `−dY` in (6.15) is the `x`-gradient of the
Hamiltonian, `D_xH(x, m, q) = Aᵀq + (Q + Q̄)x − Q̄Sz`, and the terminal value `Y(T)` is the
gradient of `h`, `D_xh(x, m) = (Q_T + Q̄_T)x − Q̄_TS_Tz` (both as directional derivatives along
every `e`); the control (6.16) `V = −R⁻¹BᵀY` minimises the Lagrangian (`lq_ham`). -/
theorem eq_6_15_grad (A Abar N : Matrix ι ι ℝ) {Q Qbar QT QbarT : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    (hQbar : Qbarᵀ = Qbar) (hQT : QTᵀ = QT) (hQbarT : QbarTᵀ = QbarT) (S ST : Matrix ι ι ℝ)
    (x z q e : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => lq_H A Abar N Q Qbar S (x + θ • e) z q)
      ((Aᵀ *ᵥ q + (Q + Qbar) *ᵥ x - (Qbar * S) *ᵥ z) ⬝ᵥ e) 0 ∧
    HasDerivAt (fun θ : ℝ => lq_h QT QbarT ST (x + θ • e) z)
      (((QT + QbarT) *ᵥ x - (QbarT * ST) *ᵥ z) ⬝ᵥ e) 0 := by
  have hl := (lq_hasDerivAt_line x e 0).hasDerivWithinAt (s := univ)
  have hlin := BFY.RiccatiODE.ric_hasDerivWithinAt_dot (hasDerivWithinAt_const (0 : ℝ) univ q)
    ((BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec A hl).add_const (Abar *ᵥ z))
  rw [hasDerivWithinAt_univ] at hlin
  have hsh : ∀ (K : Matrix ι ι ℝ) (w : ι → ℝ),
      (fun θ : ℝ => (x + θ • e - w) ⬝ᵥ (K *ᵥ (x + θ • e - w))) =
        fun θ : ℝ => (x - w + θ • e) ⬝ᵥ (K *ᵥ (x - w + θ • e)) := fun K w => by
    funext θ
    rw [show x + θ • e - w = x - w + θ • e by abel]
  have hq1 := lq_quad_deriv hQ x e
  have hq2 := lq_quad_deriv hQbar (x - S *ᵥ z) e
  have hq3 := lq_quad_deriv hQT x e
  have hq4 := lq_quad_deriv hQbarT (x - ST *ᵥ z) e
  rw [← hsh] at hq2 hq4
  have hAe : q ⬝ᵥ (A *ᵥ e) = (Aᵀ *ᵥ q) ⬝ᵥ e := by
    rw [dotProduct_comm, ← BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm]
  constructor
  · have h := ((hlin.const_add (-((1 / 2 : ℝ) * (q ⬝ᵥ (N *ᵥ q))))).add
      ((hq1.add hq2).const_mul (1 / 2 : ℝ)))
    refine h.congr_deriv ?_
    simp only [zero_dotProduct, zero_add, hAe, add_mulVec, mulVec_sub, ← mulVec_mulVec,
      add_dotProduct, sub_dotProduct]
    ring
  · refine ((hq3.add hq4).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [add_mulVec, mulVec_sub, ← mulVec_mulVec, add_dotProduct, sub_dotProduct]
    ring

/-- `M X` is integrable for an integrable random vector `X`. -/
theorem lq_integrable_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ι → ℝ} (hX : Integrable X μ) (M : Matrix ι ι ℝ) :
    Integrable (fun ω => M *ᵥ X ω) μ :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integrable_comp hX

/-- BFY, (6.15)–(6.17), p. 47 [level (a)]: **taking expectations in (6.15).** For integrable
random vectors `X`, `Y` (the state and adjoint at a fixed time) with means `X̄ = EX`, `Ȳ = EY`,
the expected drifts and terminal value of (6.15) are those of (6.17):
`E[AX − NY + ĀEX] = (A + Ā)X̄ − NȲ`, `E[AᵀY + (Q + Q̄)X − Q̄S EX] = AᵀȲ + (Q + Q̄(I − S))X̄`,
`E[(Q_T + Q̄_T)X − Q̄_TS_T EX] = (Q_T + Q̄_T(I − S_T))X̄`. -/
theorem eq_6_17_mean [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A Abar N Q Qbar S QT QbarT ST : Matrix ι ι ℝ) {X Y : Ω → ι → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    ∫ ω, (A *ᵥ X ω - N *ᵥ Y ω + Abar *ᵥ ∫ ω', X ω' ∂μ) ∂μ =
        (A + Abar) *ᵥ (∫ ω, X ω ∂μ) - N *ᵥ ∫ ω, Y ω ∂μ ∧
      ∫ ω, (Aᵀ *ᵥ Y ω + (Q + Qbar) *ᵥ X ω - (Qbar * S) *ᵥ ∫ ω', X ω' ∂μ) ∂μ =
        Aᵀ *ᵥ (∫ ω, Y ω ∂μ) + (Q + Qbar * (1 - S)) *ᵥ ∫ ω, X ω ∂μ ∧
      ∫ ω, ((QT + QbarT) *ᵥ X ω - (QbarT * ST) *ᵥ ∫ ω', X ω' ∂μ) ∂μ =
        (QT + QbarT * (1 - ST)) *ᵥ ∫ ω, X ω ∂μ := by
  have i1 := lq_integrable_mulVec hX A
  have i2 := lq_integrable_mulVec hY N
  have i3 := lq_integrable_mulVec hY Aᵀ
  have i4 := lq_integrable_mulVec hX (Q + Qbar)
  have i5 := lq_integrable_mulVec hX (QT + QbarT)
  refine ⟨?_, ?_, ?_⟩
  · have i12 : Integrable (fun ω => A *ᵥ X ω - N *ᵥ Y ω) μ := i1.sub i2
    rw [integral_add i12 (integrable_const _), integral_sub i1 i2,
      lq_integral_mulVec hX, lq_integral_mulVec hY, integral_const]
    simp only [probReal_univ, one_smul, add_mulVec]
    abel
  · have i34 : Integrable (fun ω => Aᵀ *ᵥ Y ω + (Q + Qbar) *ᵥ X ω) μ := i3.add i4
    rw [integral_sub i34 (integrable_const _), integral_add i3 i4,
      lq_integral_mulVec hX, lq_integral_mulVec hY, integral_const]
    simp only [probReal_univ, one_smul, add_mulVec, mul_sub, mul_one, sub_mulVec]
    abel
  · rw [integral_sub i5 (integrable_const _), lq_integral_mulVec hX, integral_const]
    simp only [probReal_univ, one_smul, add_mulVec, mul_sub, mul_one, sub_mulVec]
    abel

/-- BFY, (6.17)–(6.19), pp. 47–48 [level (a)]: **(6.17) is identical to (6.10) and (6.12)
under `z = X̄`, `r = Ȳ − PX̄`.** Let `P` solve (6.9) on `[0, T]`. Then `(z, r)` solves (6.10),
(6.12), (6.13) iff `(X̄, Ȳ) = (z, r + Pz)` solves the mean system (6.17):
`dX̄/dt = (A + Ā)X̄ − NȲ`, `−dȲ/dt = AᵀȲ + (Q + Q̄(I − S))X̄`,
`Ȳ(T) = (Q_T + Q̄_T(I − S_T))X̄(T)`. -/
theorem eq_6_18_19 [DecidableEq ι] {A Abar N Q Qbar S QT QbarT ST : Matrix ι ι ℝ} {T : ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hP : BFY.RiccatiODE.ric_IsSol A A N (Q + Qbar) 0 T P)
    (hPT : P T = QT + QbarT) (z r : ℝ → ι → ℝ) :
    ((∀ τ ∈ Icc 0 T, HasDerivWithinAt z ((A + Abar - N * P τ) *ᵥ z τ - N *ᵥ r τ) (Icc 0 T) τ) ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt r
        (-((Aᵀ - P τ * N) *ᵥ r τ + (P τ * Abar - Qbar * S) *ᵥ z τ)) (Icc 0 T) τ) ∧
      r T = -((QbarT * ST) *ᵥ z T)) ↔
    ((∀ τ ∈ Icc 0 T, HasDerivWithinAt z ((A + Abar) *ᵥ z τ - N *ᵥ (r τ + P τ *ᵥ z τ))
        (Icc 0 T) τ) ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun t => r t + P t *ᵥ z t)
        (-(Aᵀ *ᵥ (r τ + P τ *ᵥ z τ) + (Q + Qbar * (1 - S)) *ᵥ z τ)) (Icc 0 T) τ) ∧
      r T + P T *ᵥ z T = (QT + QbarT * (1 - ST)) *ᵥ z T) := by
  have ez : ∀ τ, (A + Abar - N * P τ) *ᵥ z τ - N *ᵥ r τ =
      (A + Abar) *ᵥ z τ - N *ᵥ (r τ + P τ *ᵥ z τ) := fun τ => by
    simp only [sub_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have er : ∀ τ, -((Aᵀ - P τ * N) *ᵥ r τ + (P τ * Abar - Qbar * S) *ᵥ z τ)
      + (BFY.RiccatiODE.ric_field A A N (Q + Qbar) (P τ) *ᵥ z τ
        + P τ *ᵥ ((A + Abar - N * P τ) *ᵥ z τ - N *ᵥ r τ)) =
      -(Aᵀ *ᵥ (r τ + P τ *ᵥ z τ) + (Q + Qbar * (1 - S)) *ᵥ z τ) := fun τ => by
    unfold BFY.RiccatiODE.ric_field
    simp only [neg_mulVec, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
    abel
  have eT : r T + P T *ᵥ z T - (QT + QbarT * (1 - ST)) *ᵥ z T = r T + (QbarT * ST) *ᵥ z T := by
    rw [hPT]
    simp only [add_mulVec, Matrix.mul_sub, Matrix.mul_one, sub_mulVec]
    abel
  constructor
  · rintro ⟨hz, hr, hrT⟩
    refine ⟨fun τ hτ => (hz τ hτ).congr_deriv (ez τ), fun τ hτ => ?_, ?_⟩
    · exact ((hr τ hτ).add (BFY.RiccatiODE.ric_hasDerivWithinAt_mulVec (hP τ hτ)
        (hz τ hτ))).congr_deriv (er τ)
    · rw [← sub_eq_zero, eT, hrT, neg_add_cancel]
  · rintro ⟨hz, hY, hYT⟩
    have hz' : ∀ τ ∈ Icc 0 T, HasDerivWithinAt z ((A + Abar - N * P τ) *ᵥ z τ - N *ᵥ r τ)
        (Icc 0 T) τ := fun τ hτ => (hz τ hτ).congr_deriv (ez τ).symm
    refine ⟨hz', fun τ hτ => ?_, ?_⟩
    · have h := (hY τ hτ).sub (BFY.RiccatiODE.ric_hasDerivWithinAt_mulVec (hP τ hτ) (hz' τ hτ))
      refine (h.congr (fun t _ => by simp) (by simp)).congr_deriv ?_
      rw [← er τ]
      abel
    · have h := eT
      rw [hYT, sub_self] at h
      rw [← sub_eq_zero, sub_neg_eq_add, ← h]

/-- BFY, (6.20)–(6.22), p. 48 [level (a)]: **the nonsymmetric Riccati route.** Let `P` solve
(6.9) and `Σ` solve (6.21), `dΣ/dt + Σ(A + Ā) + AᵀΣ − ΣNΣ + Q + Q̄(I − S) = 0`,
`Σ(T) = Q_T + Q̄_T(I − S_T)`, on `[0, T]`. If `dX̄/dt = (A + Ā − NΣ)X̄`, then `z = X̄` and
`r = (Σ − P)X̄` (6.22) solve (6.10), (6.12), (6.13) (through `Ȳ = ΣX̄`, (6.20),
`BFY.RiccatiODE.ric_reduction`, and `eq_6_18_19`). -/
theorem eq_6_22 [DecidableEq ι] {A Abar N Q Qbar S QT QbarT ST : Matrix ι ι ℝ} {T : ℝ}
    {P Sig : ℝ → Matrix ι ι ℝ} (hP : BFY.RiccatiODE.ric_IsSol A A N (Q + Qbar) 0 T P)
    (hPT : P T = QT + QbarT)
    (hSig : BFY.RiccatiODE.ric_IsSol (A + Abar) A N (Q + Qbar * (1 - S)) 0 T Sig)
    (hSigT : Sig T = QT + QbarT * (1 - ST)) {X : ℝ → ι → ℝ}
    (hX : ∀ τ ∈ Icc 0 T, HasDerivWithinAt X ((A + Abar - N * Sig τ) *ᵥ X τ) (Icc 0 T) τ) :
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt X
        ((A + Abar - N * P τ) *ᵥ X τ - N *ᵥ ((Sig τ - P τ) *ᵥ X τ)) (Icc 0 T) τ) ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun t => (Sig t - P t) *ᵥ X t)
        (-((Aᵀ - P τ * N) *ᵥ ((Sig τ - P τ) *ᵥ X τ) + (P τ * Abar - Qbar * S) *ᵥ X τ))
        (Icc 0 T) τ) ∧
      (Sig T - P T) *ᵥ X T = -((QbarT * ST) *ᵥ X T) := by
  have hred := BFY.RiccatiODE.ric_reduction hSig hX
  have hY : (fun t => (Sig t - P t) *ᵥ X t + P t *ᵥ X t) = fun t => Sig t *ᵥ X t :=
    funext fun t => by rw [sub_mulVec, sub_add_cancel]
  refine (eq_6_18_19 hP hPT X (fun t => (Sig t - P t) *ᵥ X t)).2 ⟨fun τ hτ => ?_,
    fun τ hτ => ?_, ?_⟩
  · rw [congrFun hY τ]
    exact (hred τ hτ).1
  · rw [hY, congrFun hY τ]
    exact (hred τ hτ).2
  · rw [congrFun hY T, hSigT]


/-- BFY, p. 47, "(6.10) and (6.12) do not necessarily have a solution" [level (a)]: **the mean
system (6.17) can fail to have a solution.** For the scalar data of
`BFY.RiccatiODE.ric_eq_6_21_iff` (`A = Ā = 0`, `B = R = 1`, `Q = Q̄ = S = 0`, `Q_T = 0`,
`Q̄_T = 1`, `S_T = 2`) and `T = 1`, (6.17) has no solution on `[0, 1]` for any `x̄₀ ≠ 0`; since
here `Q + Q̄ = 0` and `Q_T + Q̄_T = 1` give (6.9) a solution, (6.10), (6.12) have none either
(`eq_6_18_19`). -/
theorem lq_eq_6_17_no_solution {x₀ : Unit → ℝ} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ X Y : ℝ → Unit → ℝ, X 0 = x₀ ∧
      Y 1 = (BFY.RiccatiODE.ric_sc 0 + BFY.RiccatiODE.ric_sc 1 * (1 - BFY.RiccatiODE.ric_sc 2))
        *ᵥ X 1 ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt X ((BFY.RiccatiODE.ric_sc 0 + BFY.RiccatiODE.ric_sc 0) *ᵥ X τ
          - (BFY.RiccatiODE.ric_sc 1 * (BFY.RiccatiODE.ric_sc 1)⁻¹
            * (BFY.RiccatiODE.ric_sc 1)ᵀ) *ᵥ Y τ) (Icc 0 1) τ ∧
        HasDerivWithinAt Y (-((BFY.RiccatiODE.ric_sc 0)ᵀ *ᵥ Y τ
          + (BFY.RiccatiODE.ric_sc 0 + BFY.RiccatiODE.ric_sc 0 * (1 - BFY.RiccatiODE.ric_sc 0))
            *ᵥ X τ)) (Icc 0 1) τ := by
  rintro ⟨X, Y, hX0, hYT, hd⟩
  obtain ⟨h1, h2, h3⟩ := BFY.RiccatiODE.ric_sc_data_6_21
  rw [BFY.RiccatiODE.ric_sc_N_one] at hd
  simp only [h1, h2, h3, BFY.RiccatiODE.ric_sc_transpose, BFY.RiccatiODE.ric_sc_mulVec,
    zero_smul, zero_sub, one_smul, add_zero, neg_zero] at hd hYT
  have hy : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => Y t ()) 0 (Icc 0 1) τ :=
    fun τ hτ => hasDerivWithinAt_pi.1 (hd τ hτ).2 ()
  have hx : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => X t () + t * Y 0 ())
      (-(Y τ ()) + Y 0 ()) (Icc 0 1) τ := fun τ hτ => by
    have := hasDerivWithinAt_pi.1 (hd τ hτ).1 ()
    exact (this.add ((hasDerivWithinAt_id τ (Icc 0 1)).mul_const (Y 0 ()))).congr_deriv
      (by simp)
  have toIci : ∀ {f : ℝ → ℝ} {f' : ℝ → ℝ}, (∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt f (f' τ) (Icc 0 1) τ) → ∀ τ ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt f (f' τ) (Ici τ) τ := fun h τ hτ =>
    (h τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ)
  have hYc := constant_of_has_deriv_right_zero
    (fun τ hτ => (hy τ hτ).continuousWithinAt) (toIci hy)
  have hx' : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => X t () + t * Y 0 ()) 0
      (Icc 0 1) τ := fun τ hτ => (hx τ hτ).congr_deriv (by rw [hYc τ hτ]; ring)
  have hXc := constant_of_has_deriv_right_zero
    (fun τ hτ => (hx' τ hτ).continuousWithinAt) (toIci hx')
  have e1 := hXc 1 ⟨zero_le_one, le_rfl⟩
  have e2 := hYc 1 ⟨zero_le_one, le_rfl⟩
  have e3 := congrFun hYT ()
  simp only [Pi.smul_apply, smul_eq_mul] at e3
  have e0 := congrFun hX0 ()
  apply hx₀
  funext u
  have : x₀ () = 0 := by linarith
  simpa using this

end BFY.LinearQuadratic
