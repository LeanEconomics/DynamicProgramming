import BFYRiccatiODE.Verification
import Mathlib.Analysis.Calculus.Deriv.Pow
import BFYRiccatiODE.Companion
import BFYRiccatiODE.Scalar
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Monetarism.TidyR12SDEExist
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Monetarism.TidyR12SDEGBM
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linear–quadratic model: data (6.1)–(6.3), the Hamiltonian, and `∂H/∂m` (6.23)–(6.24)

Bensoussan, Frehse and Yam (2013), Section 6.1, p. 45, and Section 6.3, pp. 48–49, at level (a).
The state is `x ∈ ℝⁿ` (`ι → ℝ`, `ι` finite), the control `v ∈ ℝᵈ` (`κ → ℝ`), and the measure `m`
enters only through its first moment `z = ∫ξ m(ξ) dξ`, which is the argument `z` below.

* The data (6.1)–(6.3): running cost `f(x, m, v) = ½[xᵀQx + vᵀRv + (x − Sz)ᵀQ̄(x − Sz)]`
  (`lq_f`), drift `g(x, m, v) = Ax + Āz + Bv` (`lq_g`), terminal cost
  `h(x, m) = ½[xᵀQ_Tx + (x − S_Tz)ᵀQ̄_T(x − S_Tz)]` (`lq_h`).
* **The Hamiltonian** (the right-hand side of the HJB equation in (6.4) and (6.25)):
  `H(x, m, q) = −½qᵀBR⁻¹Bᵀq + q·(Ax + Āz) + ½[xᵀQx + (x − Sz)ᵀQ̄(x − Sz)]` (`lq_H`). For
  `R ≻ 0` the Lagrangian `f + q·g` is minimised by `v̂(q) = −R⁻¹Bᵀq` (the feedback (6.16),
  (6.33), (6.62)) with minimum `H` (`lq_ham`), by completing the square (`lq_square`).
* **(6.23)**: the derivative of `H(ξ, ·, q)` in `m`, along a direction with first moment `w`
  (as for `m + θ m̃`, `∫ξ m̃ = w`), is the linear function `x ↦ qᵀĀx − (ξ − Sz)ᵀQ̄Sx` evaluated
  at `w` (`eq_6_23`); **(6.24)**: its average under a population with mean `z` is
  `(∫Du m)ᵀĀx − zᵀ(I − S)ᵀQ̄Sx` (`eq_6_24`), for a finite population with weights summing to one.

Departures: the measure argument is replaced by its first moment (the data depend on `m` only
through it); the derivative in `m` is the directional derivative of the moment form, and the
population average in (6.24) is a finite weighted population (the cost-of-means setting of
`BFY.RiccatiODE.ric_mean_cost_split`).
-/

namespace BFY.LinearQuadratic

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- BFY, (6.1), p. 45 [level (a)]: the running cost
`f(x, m, v) = ½[xᵀQx + vᵀRv + (x − Sz)ᵀQ̄(x − Sz)]`, `z = ∫ξ m(ξ) dξ`. -/
noncomputable def lq_f (Q Qbar S : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x z : ι → ℝ) (v : κ → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x) + v ⬝ᵥ (R *ᵥ v) + (x - S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (x - S *ᵥ z)))

/-- BFY, (6.2), p. 45 [level (a)]: the drift `g(x, m, v) = Ax + Āz + Bv`. -/
def lq_g (A Abar : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (x z : ι → ℝ) (v : κ → ℝ) : ι → ℝ :=
  A *ᵥ x + Abar *ᵥ z + B *ᵥ v

/-- BFY, (6.3), p. 45 [level (a)]: the terminal cost
`h(x, m) = ½[xᵀQ_Tx + (x − S_Tz)ᵀQ̄_T(x − S_Tz)]`. -/
noncomputable def lq_h (QT QbarT ST : Matrix ι ι ℝ) (x z : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (QT *ᵥ x) + (x - ST *ᵥ z) ⬝ᵥ (QbarT *ᵥ (x - ST *ᵥ z)))

/-- BFY, (6.4), p. 45 [level (a)]: the Hamiltonian of the LQ model, the right-hand side of the
HJB equation: `H(x, m, q) = −½qᵀNq + q·(Ax + Āz) + ½[xᵀQx + (x − Sz)ᵀQ̄(x − Sz)]`, where
`N = BR⁻¹Bᵀ` is passed as the matrix `N`. -/
noncomputable def lq_H (A Abar N Q Qbar S : Matrix ι ι ℝ) (x z q : ι → ℝ) : ℝ :=
  -((1 / 2 : ℝ) * (q ⬝ᵥ (N *ᵥ q))) + q ⬝ᵥ (A *ᵥ x + Abar *ᵥ z)
    + (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x) + (x - S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (x - S *ᵥ z)))

variable [DecidableEq κ]

/-- **Completing the square in the control.** For `R` symmetric and invertible, with
`a = Bᵀq` and `v̂ = −R⁻¹a`: `½vᵀRv + q·Bv = ½(v − v̂)ᵀR(v − v̂) − ½aᵀR⁻¹a`. -/
theorem lq_square (B : Matrix ι κ ℝ) {R : Matrix κ κ ℝ} (hR : Rᵀ = R) (hRu : IsUnit R.det)
    (q : ι → ℝ) (v : κ → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) + q ⬝ᵥ (B *ᵥ v) =
      (1 / 2 : ℝ) * ((v + R⁻¹ *ᵥ (Bᵀ *ᵥ q)) ⬝ᵥ (R *ᵥ (v + R⁻¹ *ᵥ (Bᵀ *ᵥ q))))
        - (1 / 2 : ℝ) * ((Bᵀ *ᵥ q) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ q))) := by
  set a := Bᵀ *ᵥ q
  have hRG : R *ᵥ (R⁻¹ *ᵥ a) = a := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hRu, one_mulVec]
  have h1 : (R⁻¹ *ᵥ a) ⬝ᵥ (R *ᵥ v) = a ⬝ᵥ v := by
    rw [BFY.RiccatiODE.ric_dot_mulVec_symm hR, hRG]
  have h2 : q ⬝ᵥ (B *ᵥ v) = a ⬝ᵥ v := BFY.RiccatiODE.ric_dot_mulVec_rect B q v
  rw [mulVec_add, hRG, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2,
    dotProduct_comm v a, dotProduct_comm (R⁻¹ *ᵥ a) a]
  ring

/-- BFY, (6.4), (6.16), (6.33), (6.62), pp. 45–57 [level (a)]: **the Hamiltonian of the LQ
model.** For `R ≻ 0`, `v̂(q) = −R⁻¹Bᵀq` minimises the Lagrangian `f(x, m, v) + q·g(x, m, v)` over
`v ∈ ℝᵈ`, and the minimum is `H(x, m, q)` with `N = BR⁻¹Bᵀ`. -/
theorem lq_ham (A Abar Q Qbar S : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {R : Matrix κ κ ℝ}
    (hR : R.PosDef) (x z q : ι → ℝ) :
    (∀ v, lq_f Q Qbar S R x z (-(R⁻¹ *ᵥ (Bᵀ *ᵥ q))) + q ⬝ᵥ lq_g A Abar B x z (-(R⁻¹ *ᵥ (Bᵀ *ᵥ q)))
      ≤ lq_f Q Qbar S R x z v + q ⬝ᵥ lq_g A Abar B x z v) ∧
    lq_f Q Qbar S R x z (-(R⁻¹ *ᵥ (Bᵀ *ᵥ q))) + q ⬝ᵥ lq_g A Abar B x z (-(R⁻¹ *ᵥ (Bᵀ *ᵥ q)))
      = lq_H A Abar (B * R⁻¹ * Bᵀ) Q Qbar S x z q := by
  have hRs := BFY.RiccatiODE.ric_transpose_of_isHermitian hR.isHermitian
  have hRu := BFY.RiccatiODE.ric_isUnit_det hR
  have key : ∀ v, lq_f Q Qbar S R x z v + q ⬝ᵥ lq_g A Abar B x z v =
      (1 / 2 : ℝ) * ((v + R⁻¹ *ᵥ (Bᵀ *ᵥ q)) ⬝ᵥ (R *ᵥ (v + R⁻¹ *ᵥ (Bᵀ *ᵥ q))))
        + lq_H A Abar (B * R⁻¹ * Bᵀ) Q Qbar S x z q := fun v => by
    have hs := lq_square B hRs hRu q v
    have hN : q ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ q) = (Bᵀ *ᵥ q) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, BFY.RiccatiODE.ric_dot_mulVec_rect]
    simp only [lq_f, lq_g, lq_H, dotProduct_add, hN]
    linarith
  have hzero : -(R⁻¹ *ᵥ (Bᵀ *ᵥ q)) + R⁻¹ *ᵥ (Bᵀ *ᵥ q) = 0 := neg_add_cancel _
  refine ⟨fun v => ?_, ?_⟩
  · rw [key, key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
    have := hR.posSemidef.dotProduct_mulVec_nonneg (v + R⁻¹ *ᵥ (Bᵀ *ᵥ q))
    simp only [star_trivial] at this
    linarith
  · rw [key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]

omit [Fintype ι] [DecidableEq κ] in
/-- `θ ↦ c + θ w` has derivative `w` (vector valued). -/
theorem lq_hasDerivAt_line [Finite ι] (c w : ι → ℝ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => c + θ • w) w θ := by
  have := Fintype.ofFinite ι
  simpa using ((hasDerivAt_id θ).smul_const w).const_add c

/-- BFY, (6.23), p. 48 [level (a)]: the derivative of the Hamiltonian in `m`,
`∂H/∂m(ξ, m, q)(x) = qᵀĀx − (ξ − S∫ηm)ᵀQ̄Sx` (a linear function of `x`). -/
def lq_dHdm (Abar Qbar S : Matrix ι ι ℝ) (ξ z q x : ι → ℝ) : ℝ :=
  q ⬝ᵥ (Abar *ᵥ x) - (ξ - S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ x))

omit [DecidableEq κ] in
/-- BFY, (6.23), p. 48 [level (a)]: **the derivative of `H` in `m`.** For `Q̄` symmetric, moving
the first moment of `m` along `w` (as `m + θm̃` with `∫ξm̃ = w` does), the Hamiltonian
`H(ξ, m, q)` has derivative `∂H/∂m(ξ, m, q)` evaluated at `w`:
`d/dθ H(ξ, z + θw, q)|_{θ=0} = qᵀĀw − (ξ − Sz)ᵀQ̄Sw`. -/
theorem eq_6_23 (A Abar N Q : Matrix ι ι ℝ) {Qbar : Matrix ι ι ℝ} (hQ : Qbarᵀ = Qbar)
    (S : Matrix ι ι ℝ) (ξ z q w : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => lq_H A Abar N Q Qbar S ξ (z + θ • w) q)
      (lq_dHdm Abar Qbar S ξ z q w) 0 := by
  have hl := (lq_hasDerivAt_line z w 0).hasDerivWithinAt (s := Set.univ)
  have h1 := BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec Abar hl
  have h2 := BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec S hl
  have hd : HasDerivWithinAt (fun θ : ℝ => ξ - S *ᵥ (z + θ • w)) (-(S *ᵥ w)) Set.univ 0 := by
    simpa using h2.const_sub ξ
  have h3 := BFY.RiccatiODE.ric_hasDerivWithinAt_dot hd
    (BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec Qbar hd)
  have h4 := BFY.RiccatiODE.ric_hasDerivWithinAt_dot (hasDerivWithinAt_const (0 : ℝ) Set.univ q)
    ((hasDerivWithinAt_const (0 : ℝ) Set.univ (A *ᵥ ξ)).add h1)
  have h := ((h4.const_add (-((1 / 2 : ℝ) * (q ⬝ᵥ (N *ᵥ q))))).add
    ((h3.const_add (ξ ⬝ᵥ (Q *ᵥ ξ))).const_mul (1 / 2 : ℝ)))
  rw [hasDerivWithinAt_univ] at h
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, mulVec_neg, dotProduct_neg, neg_dotProduct, zero_dotProduct,
    zero_add, lq_dHdm]
  have hs : (ξ - S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ w)) = (S *ᵥ w) ⬝ᵥ (Qbar *ᵥ (ξ - S *ᵥ z)) := by
    rw [BFY.RiccatiODE.ric_dot_mulVec_symm hQ, dotProduct_comm]
  rw [hs]
  ring

omit [DecidableEq κ] in
/-- BFY, (6.24), p. 48 [level (a)]: **the averaged derivative.** For a finite population with
weights `wₖ` summing to one, states `ξₖ` with mean `z = Σ wₖξₖ`, and any gradient field `Du`,
`Σ wₖ ∂H/∂m(ξₖ, m, Du(ξₖ))(x) = (Σ wₖ Du(ξₖ))ᵀĀx − zᵀ(I − S)ᵀQ̄Sx`. -/
theorem eq_6_24 {Ω : Type*} [Fintype Ω] [DecidableEq ι] (Abar Qbar S : Matrix ι ι ℝ)
    (w : Ω → ℝ) (hw : ∑ k, w k = 1) (ξ : Ω → ι → ℝ) (Du : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    ∑ k, w k * lq_dHdm Abar Qbar S (ξ k) (∑ l, w l • ξ l) (Du (ξ k)) x =
      (∑ k, w k • Du (ξ k)) ⬝ᵥ (Abar *ᵥ x)
        - (∑ l, w l • ξ l) ⬝ᵥ (((1 - S)ᵀ * Qbar * S) *ᵥ x) := by
  set z := ∑ l, w l • ξ l
  have e1 : ∑ k, w k * (Du (ξ k) ⬝ᵥ (Abar *ᵥ x)) = (∑ k, w k • Du (ξ k)) ⬝ᵥ (Abar *ᵥ x) := by
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have e2 : ∑ k, w k * ((ξ k - S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ x))) =
      (z - S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ x)) := by
    have : z - S *ᵥ z = ∑ k, w k • (ξ k - S *ᵥ z) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
      rfl
    rw [this, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have e3 : (z - S *ᵥ z) ⬝ᵥ (Qbar *ᵥ (S *ᵥ x)) = z ⬝ᵥ (((1 - S)ᵀ * Qbar * S) *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, BFY.RiccatiODE.ric_dot_transpose, sub_mulVec,
      one_mulVec]
  simp only [lq_dHdm, mul_sub, Finset.sum_sub_distrib, e1, e2, e3]

end BFY.LinearQuadratic

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The optimal closed loop (6.62)–(6.64)

Bensoussan, Frehse and Yam (2013), Section 6.5, p. 57 (and Section 6.2, p. 46), at level (a) for
the drift and level (b) for the stochastic differential equation, in dimension one.

* **The closed-loop drift** (`eq_6_63_drift`): with the feedback (6.62)
  `v̂(x) = −R⁻¹Bᵀ(P(t)x + r(t))`, the drift `g(x, m, v̂(x)) = Ax + Āz + Bv̂(x)` of (6.2) is
  `(A − BR⁻¹BᵀP(t))x − BR⁻¹Bᵀr(t) + Āz(t)`. **Correction**: (6.63) prints the term
  `−R⁻¹B*r(t)`, which is not even dimensionally consistent (`R⁻¹Bᵀr ∈ ℝᵈ` is added to a state
  in `ℝⁿ`); the drift is `−BR⁻¹B*r(t)`, as in (6.5) and (6.7).
* **Affine drifts with continuous coefficients are admissible SDE coefficients**
  (`lq_cl_sdeCoeff`): `(t, x) ↦ α(t)x + β(t)` with `α`, `β` continuous on `[0, T]` is Lipschitz
  in `x` uniformly in `t`, bounded at `0`, and uniformly continuous in `t` against `1 + |x|`
  (Heine–Cantor), as `Cochrane.Monetarism.TidyR12SDEPicard.SDECoeff` requires.
* **The closed loop (6.63) is well posed for `n = d = 1`** (`eq_6_63`): for continuous `P`, `r`,
  `z` on `[0, T]` (solutions of (6.9), (6.12), (6.10)) and a constant volatility `σ`, the scalar
  SDE `dx̂ = ((a − b²P(t)/R)x̂ − b²r(t)/R + āz(t))dt + σ dw`, `x̂(0) = ξ`, has a mean-square
  continuous solution, unique a.s. at every time
  (`Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`); on the constructed Brownian motion of
  `Monetarism` from a deterministic `x₀` (`lq_cl_bmPath`).

Departures: `n = d = 1` (one Brownian motion; the multivariate SDE theory is not available); the
coefficient paths `P`, `r`, `z` are taken continuous, which holds for the ODE solutions of
(6.9), (6.10), (6.12). That the law of `x̂(t)` is Gaussian with mean `z(t)` (p. 47, "it is a
gaussian") needs the expectation of the mean-square time integral, which is not proved here.
-/

namespace BFY.LinearQuadratic

open Set Matrix MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProducts
  Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR12SDEPicard Cochrane.Monetarism.TidyR12SDEExist
  Cochrane.Monetarism.TidyR12SDETools
open scoped NNReal

/-- BFY, (6.62)–(6.63), p. 57 [level (a)], corrected: **the closed-loop drift.** With the
feedback `v̂(x) = −R⁻¹Bᵀ(Px + r)` (6.62), `Ax + Āz + Bv̂(x) = (A − BR⁻¹BᵀP)x − BR⁻¹Bᵀr + Āz`;
the book prints `−R⁻¹B*r` in (6.63). -/
theorem eq_6_63_drift {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A Abar P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (x z r : ι → ℝ) :
    lq_g A Abar B x z (-(R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x + r)))) =
      (A - B * R⁻¹ * Bᵀ * P) *ᵥ x - (B * R⁻¹ * Bᵀ) *ᵥ r + Abar *ᵥ z := by
  simp only [lq_g, mulVec_neg, mulVec_add, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- BFY, (6.63), p. 57 [level (b)]: **affine drifts are admissible SDE coefficients.** If `α`, `β`
are continuous on `[0, T]`, then `(t, x) ↦ α(t)x + β(t)` satisfies the conditions of the scalar
SDE theory on `[0, T]` for some `L ≥ 0` and `K`. -/
theorem lq_cl_sdeCoeff {α β : ℝ → ℝ} {T : ℝ} (hα : ContinuousOn α (Icc 0 T))
    (hβ : ContinuousOn β (Icc 0 T)) :
    ∃ L K : ℝ, 0 ≤ L ∧ SDECoeff (fun t x => α t * x + β t) 0 T L K := by
  obtain ⟨La, hLa⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ
  have ua := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hα)
  have ub := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hβ)
  refine ⟨|La|, Kb, abs_nonneg _, ⟨fun u hu x y => ?_, fun u hu => ?_, fun ε hε => ?_⟩⟩
  · have h1 : α u * x + β u - (α u * y + β u) = α u * (x - y) := by ring
    rw [h1, abs_mul]
    have h2 : |α u| ≤ |La| := ((Real.norm_eq_abs _).symm.le.trans (hLa u hu)).trans (le_abs_self _)
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  · simpa using hKb u hu
  · obtain ⟨d1, hd1, h1⟩ := ua (ε / 2) (by positivity)
    obtain ⟨d2, hd2, h2⟩ := ub (ε / 2) (by positivity)
    refine ⟨min d1 d2 / 2, by positivity, fun u hu v hv huv x => ?_⟩
    have hd : dist u v < min d1 d2 := by
      rw [Real.dist_eq]
      have := half_lt_self (lt_min hd1 hd2)
      linarith
    have e1 := h1 u hu v hv (hd.trans_le (min_le_left _ _))
    have e2 := h2 u hu v hv (hd.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at e1 e2
    have h3 : α u * x + β u - (α v * x + β v) = (α u - α v) * x + (β u - β v) := by ring
    rw [h3]
    calc |(α u - α v) * x + (β u - β v)| ≤ |α u - α v| * |x| + |β u - β v| := by
          rw [← abs_mul]
          exact abs_add_le _ _
      _ ≤ ε / 2 * |x| + ε / 2 := by gcongr
      _ ≤ ε * (1 + |x|) := by nlinarith [abs_nonneg x]

/-- BFY, (2.2)–(2.4) for (6.63) [level (b)]: a constant volatility is an admissible SDE
coefficient for every `L ≥ 0`. -/
theorem lq_cl_vol_sdeCoeff (σ : ℝ) {L : ℝ} (hL : 0 ≤ L) (T : ℝ) :
    SDECoeff (fun _ _ => σ) 0 T L |σ| where
  lip _ _ x y := by
    simp only [sub_self, abs_zero]
    positivity
  bound0 _ _ := le_rfl
  time ε hε := ⟨1, one_pos, fun _ _ _ _ _ x => by
    simp only [sub_self, abs_zero]
    exact mul_nonneg hε.le (by positivity)⟩

/-- BFY, (6.63), p. 57 [level (b)]: the drift of the scalar closed loop,
`(a − nP(t))x − nr(t) + āz(t)` with `n = b²/R` (the scalar `BR⁻¹Bᵀ`). -/
def lq_cl_drift (a abar n : ℝ) (P r z : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (a - n * P t) * x + (-(n * r t) + abar * z t)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (6.63), p. 57 [level (b)], `n = d = 1`: **the optimal closed loop is well posed.** For
`P`, `r`, `z` continuous on `[0, T]`, a Brownian motion `W` with an admissible filtration and a
square-integrable `𝓕₀`-measurable `ξ`, the SDE
`dx̂ = ((a − nP(t))x̂ − nr(t) + āz(t))dt + σ dw`, `x̂(0) = ξ`, has a mean-square continuous
solution on `[0, T]`, and every mean-square continuous solution agrees with it a.s. at every
`t ∈ [0, T]`. -/
theorem eq_6_63 (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (a abar n σ : ℝ) {P r z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ContinuousOn P (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T)) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 μ)
    (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ X : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 X 0 T ∧ X 0 =ᵐ[μ] ξ ∧
      (∀ t ∈ Icc 0 T, X t =ᵐ[μ] fun ω => ξ ω
        + dtInt μ 𝓕 (fun u ω => lq_cl_drift a abar n P r z u (X u ω)) 0 t ω
        + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) ∧
      ∀ Y : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 Y 0 T →
        (∀ t ∈ Icc 0 T, Y t =ᵐ[μ] fun ω => ξ ω
          + dtInt μ 𝓕 (fun u ω => lq_cl_drift a abar n P r z u (Y u ω)) 0 t ω
          + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) →
        ∀ t ∈ Icc 0 T, Y t =ᵐ[μ] X t := by
  have hα : ContinuousOn (fun t => a - n * P t) (Icc 0 T) :=
    continuousOn_const.sub (continuousOn_const.mul hP)
  have hβ : ContinuousOn (fun t => -(n * r t) + abar * z t) (Icc 0 T) :=
    (continuousOn_const.mul hr).neg.add (continuousOn_const.mul hz)
  obtain ⟨L, K, hL, hb⟩ := lq_cl_sdeCoeff hα hβ
  have hb' : SDECoeff (lq_cl_drift a abar n P r z) 0 T L K := hb
  have hv : SDECoeff (fun (_ : ℝ) (_ : ℝ) => σ) 0 T L |σ| := lq_cl_vol_sdeCoeff σ hL T
  exact sde_existsUnique (b := lq_cl_drift a abar n P r z) (σ := fun _ _ => σ) hB hW h𝓕 le_rfl
    hT hb' hv hξ2 hξ

/-- BFY, (6.63), p. 57 [level (b)] (non-vacuity on a constructed probability space): on the
Brownian motion `bmPath` of `Monetarism` with its natural filtration, the scalar closed loop
started from a deterministic `x₀` has a mean-square continuous solution on `[0, T]`. -/
theorem lq_cl_bmPath (a abar n σ x₀ : ℝ) {P r z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ContinuousOn P (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T)) :
    ∃ X : ℝ → (ℕ → ℝ) → ℝ, MSIntegrand Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath) X 0 T ∧
      X 0 =ᵐ[Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq] fun _ => x₀ := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X, h1, h2, -, -⟩ := eq_6_63 hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a abar n σ hT hP hr hz (memLp_const x₀) stronglyMeasurable_const
  exact ⟨X, h1, h2⟩

end BFY.LinearQuadratic

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The mean–variance problem: the precommitment solution (6.37)–(6.53)

Bensoussan, Frehse and Yam (2013), Section 6.4, pp. 51–55, at level (a): the wealth
`dx = rxdt + xv·(αdt + σdw)` (6.37) with `x` scalar, `v, α ∈ ℝᵐ`, `σ ∈ L(ℝᵈ; ℝᵐ)`, and the
objective `J = Ex(T) − (γ/2)var x(T)` (6.38), to be maximised. Throughout,
`β(t) = αᵀ(σσᵀ)⁻¹α` (`lq_mv_beta`); `r` and `β` are continuous functions of time.

* **(6.38)–(6.41)**: `Ex − (γ/2)var x = E(x − (γ/2)x²) + (γ/2)(Ex)²` (`eq_6_39`), and in terms
  of the law `m` of `x(T)` (`eq_6_41`).
* **(6.44)–(6.46)**: for `u_xx < 0` and `x ≠ 0`, the control maximising
  `x u_x vᵀα + ½x²u_xx vᵀσσᵀv` (the integrand of the Gâteaux derivative) is
  `v̂ = −u_x/(x u_xx)(σσᵀ)⁻¹α` (6.45), with maximum `−½(u_x²/u_xx)β` (`eq_6_45`, via
  `lq_mv_max`); substituting it in (6.44) gives (6.46) (`eq_6_46`).
* **(6.48)–(6.50)**: with `u = −½P(t)x² + s(t)x + ρ(t)` (6.48) the residual of (6.46) is
  `x²[½Ṗ + (r − ½β)P] − x[ṡ + (r − β)s] − [ρ̇ + ½(s²/P)β]` (`eq_6_48_residual`); the closed
  forms (6.50) `P = γexp∫_t^T(2r − β)`, `s = (1 + γq(T))exp∫_t^T(r − β)`,
  `ρ = ∫_t^T ½(s²/P)β` solve the three equations with `P(T) = γ`, `s(T) = 1 + γq(T)`,
  `ρ(T) = 0` (`eq_6_50`), so `u` solves (6.46) with its terminal condition (`eq_6_48`).
* **(6.51)–(6.52)**: the closed-loop drift and diffusion are
  `x(r + α·v̂) = rx + β(s/P − x)` and `½x²|σᵀv̂|² = ½(x − s/P)²β` (`eq_6_51`), with
  `s/P = (1 + γq(T))/γ · exp(−∫_t^T r)` (`lq_mv_sP`). The mean `q(t)` of (6.49) then solves
  `q̇ − (r − β)q = (s/P)β`, `q(0) = x₀`, in closed form (`lq_mv_q`, `lq_mv_q_ode`), and
  `q(T) = x₀e^{∫(r − β)} + (1 + γq(T))/γ · (1 − e^{−∫β})`. **Correction** (p. 54): the book
  prints a stray factor `L` in this relation. Its unique solution is (6.52),
  `q(T) = x₀e^{∫r} + (e^{∫β} − 1)/γ` (`eq_6_52`), and with a factor `L` the value (6.52)
  solves the relation only for `L = 1` (`lq_mv_stray_L`).
* **(6.53), corrected**: the optimal feedback is
  `v̂(x, t) = (σσᵀ)⁻¹α · [−1 + (1 + γq(T))/(γx) · exp(−∫_t^T r)]` (`eq_6_53`); the book prints
  `−(σσᵀ)⁻¹α + (1/x)(1 + γq(T))/γ · exp(−∫_t^T r)`, a vector plus a scalar, which for `m = 1`
  is a different number (`lq_mv_eq_6_53_printed`).
* **"This optimal feedback depends on the initial condition `x₀`"** (p. 55):
  `lq_mv_depends_x0`. The same phenomenon in the drift-control instance of Chapter 4 is
  `BFY.MeanFieldTypeControl.mv_remark5`.

Departures: the Fokker–Planck equations (6.40), (6.42), (6.47), (6.51) and the first variation
(6.42)–(6.43) are not formalised (level (c): Fréchet derivative of the law in the feedback, with
Dirac initial data and degenerate diffusion); the equation for the mean `q` is verified for the
closed form rather than derived from (6.51); the optimality of `v̂` among all feedbacks is not
proved here.
-/

namespace BFY.LinearQuadratic

open Set Matrix MeasureTheory ProbabilityTheory

/-- BFY, (6.45), p. 53 [level (a)]: `β = αᵀ(σσᵀ)⁻¹α`. -/
noncomputable def lq_mv_beta {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ]
    (σ : Matrix κ δ ℝ) (α : κ → ℝ) : ℝ :=
  α ⬝ᵥ ((σ * σᵀ)⁻¹ *ᵥ α)

/-- BFY, (6.40), p. 51 [level (a)]: `|σᵀv|² = vᵀσσᵀv`. -/
theorem lq_mv_sq {κ δ : Type*} [Fintype κ] [Fintype δ] (σ : Matrix κ δ ℝ) (v : κ → ℝ) :
    (σᵀ *ᵥ v) ⬝ᵥ (σᵀ *ᵥ v) = v ⬝ᵥ ((σ * σᵀ) *ᵥ v) := by
  rw [← mulVec_mulVec, BFY.RiccatiODE.ric_dot_mulVec_rect σ v]

/-- **Maximising a concave quadratic.** For `Σ ≻ 0`, `k > 0` and `a`:
`vᵀa − (k/2)vᵀΣv ≤ aᵀΣ⁻¹a/(2k)` for every `v`, with equality at `v = Σ⁻¹a/k`. -/
theorem lq_mv_max {κ : Type*} [Fintype κ] [DecidableEq κ] {Sg : Matrix κ κ ℝ} (hS : Sg.PosDef)
    {k : ℝ} (hk : 0 < k) (a : κ → ℝ) :
    (∀ v : κ → ℝ, v ⬝ᵥ a - k / 2 * (v ⬝ᵥ (Sg *ᵥ v)) ≤ a ⬝ᵥ (Sg⁻¹ *ᵥ a) / (2 * k)) ∧
      (k⁻¹ • (Sg⁻¹ *ᵥ a)) ⬝ᵥ a - k / 2 * ((k⁻¹ • (Sg⁻¹ *ᵥ a)) ⬝ᵥ (Sg *ᵥ (k⁻¹ • (Sg⁻¹ *ᵥ a))))
        = a ⬝ᵥ (Sg⁻¹ *ᵥ a) / (2 * k) := by
  have hSs := BFY.RiccatiODE.ric_transpose_of_isHermitian hS.isHermitian
  have hSu := BFY.RiccatiODE.ric_isUnit_det hS
  set w := Sg⁻¹ *ᵥ a with hw
  have hSw : Sg *ᵥ w = a := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
  have hwa : w ⬝ᵥ a = a ⬝ᵥ w := dotProduct_comm _ _
  have key : ∀ v : κ → ℝ, v ⬝ᵥ a - k / 2 * (v ⬝ᵥ (Sg *ᵥ v)) =
      a ⬝ᵥ w / (2 * k) - k / 2 * ((v - k⁻¹ • w) ⬝ᵥ (Sg *ᵥ (v - k⁻¹ • w))) := fun v => by
    have h1 : (k⁻¹ • w) ⬝ᵥ (Sg *ᵥ v) = k⁻¹ * (v ⬝ᵥ a) := by
      rw [smul_dotProduct, BFY.RiccatiODE.ric_dot_mulVec_symm hSs, hSw, dotProduct_comm,
        smul_eq_mul]
    simp only [mulVec_sub, mulVec_smul, hSw, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, h1, hwa]
    field_simp
    ring
  refine ⟨fun v => ?_, ?_⟩
  · rw [key]
    have := hS.posSemidef.dotProduct_mulVec_nonneg (v - k⁻¹ • w)
    simp only [star_trivial] at this
    have : 0 ≤ k / 2 * ((v - k⁻¹ • w) ⬝ᵥ (Sg *ᵥ (v - k⁻¹ • w))) := by positivity
    linarith
  · rw [key, sub_self, mulVec_zero, dotProduct_zero, mul_zero, sub_zero]

/-- BFY, (6.44)–(6.45), pp. 52–53 [level (a)]: the candidate feedback (6.45),
`v̂ = −u_x/(x u_xx) · (σσᵀ)⁻¹α`. -/
noncomputable def lq_mv_vhat {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ]
    (σ : Matrix κ δ ℝ) (α : κ → ℝ) (x ux uxx : ℝ) : κ → ℝ :=
  (-ux / (x * uxx)) • ((σ * σᵀ)⁻¹ *ᵥ α)

/-- BFY, (6.44)–(6.45), pp. 52–53 [level (a)]: **the maximising control.** For `σσᵀ ≻ 0`,
`x ≠ 0`, `u_xx < 0`, the control `v̂` of (6.45) maximises
`x u_x vᵀα + ½x²u_xx vᵀσσᵀv` over `v ∈ ℝᵐ`, and the maximum is `−½(u_x²/u_xx)β`. -/
theorem eq_6_45 {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ] {σ : Matrix κ δ ℝ}
    (hS : (σ * σᵀ).PosDef) (α : κ → ℝ) {x ux uxx : ℝ} (hx : x ≠ 0) (huxx : uxx < 0) :
    (∀ v : κ → ℝ, x * ux * (v ⬝ᵥ α) + x ^ 2 / 2 * uxx * (v ⬝ᵥ ((σ * σᵀ) *ᵥ v)) ≤
      x * ux * (lq_mv_vhat σ α x ux uxx ⬝ᵥ α) + x ^ 2 / 2 * uxx *
        (lq_mv_vhat σ α x ux uxx ⬝ᵥ ((σ * σᵀ) *ᵥ lq_mv_vhat σ α x ux uxx))) ∧
    x * ux * (lq_mv_vhat σ α x ux uxx ⬝ᵥ α) + x ^ 2 / 2 * uxx *
        (lq_mv_vhat σ α x ux uxx ⬝ᵥ ((σ * σᵀ) *ᵥ lq_mv_vhat σ α x ux uxx)) =
      -(1 / 2) * (ux ^ 2 / uxx) * lq_mv_beta σ α := by
  have hk : 0 < -(x ^ 2 * uxx) := by
    have := pow_pos (abs_pos.2 hx) 2
    rw [sq_abs] at this
    nlinarith
  obtain ⟨hle, heq⟩ := lq_mv_max hS hk ((x * ux) • α)
  have hv : (-(x ^ 2 * uxx))⁻¹ • ((σ * σᵀ)⁻¹ *ᵥ ((x * ux) • α)) = lq_mv_vhat σ α x ux uxx := by
    rw [lq_mv_vhat, mulVec_smul, smul_smul]
    congr 1
    field_simp
  have hform : ∀ v : κ → ℝ, x * ux * (v ⬝ᵥ α) + x ^ 2 / 2 * uxx * (v ⬝ᵥ ((σ * σᵀ) *ᵥ v)) =
      v ⬝ᵥ ((x * ux) • α) - -(x ^ 2 * uxx) / 2 * (v ⬝ᵥ ((σ * σᵀ) *ᵥ v)) := fun v => by
    rw [dotProduct_smul, smul_eq_mul]
    ring
  rw [hv] at heq
  refine ⟨fun v => ?_, ?_⟩
  · rw [hform, hform, heq]
    exact hle v
  · rw [hform, heq, lq_mv_beta, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    field_simp

/-- BFY, (6.44)–(6.46), pp. 52–53 [level (a)]: **substituting (6.45) in (6.44) gives (6.46).**
For `σσᵀ ≻ 0`, `x ≠ 0`, `u_xx < 0`:
`−u_t − x(r + α·v̂)u_x − ½x²|σᵀv̂|²u_xx = −u_t − xru_x + ½(u_x²/u_xx)αᵀ(σσᵀ)⁻¹α`. -/
theorem eq_6_46 {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ] {σ : Matrix κ δ ℝ}
    (hS : (σ * σᵀ).PosDef) (α : κ → ℝ) (r ut : ℝ) {x ux uxx : ℝ} (hx : x ≠ 0)
    (huxx : uxx < 0) :
    -ut - x * (r + α ⬝ᵥ lq_mv_vhat σ α x ux uxx) * ux
        - x ^ 2 / 2 * ((σᵀ *ᵥ lq_mv_vhat σ α x ux uxx) ⬝ᵥ (σᵀ *ᵥ lq_mv_vhat σ α x ux uxx)) * uxx
      = -ut - x * r * ux + (1 / 2) * (ux ^ 2 / uxx) * lq_mv_beta σ α := by
  have h := (eq_6_45 (ux := ux) hS α hx huxx).2
  rw [lq_mv_sq, dotProduct_comm α]
  linarith

/-- The derivative of `t ↦ ∫_t^T f` is `−f(t)` for continuous `f`. -/
theorem lq_mv_deriv_int {f : ℝ → ℝ} (hf : Continuous f) (T t : ℝ) :
    HasDerivAt (fun t => ∫ τ in t..T, f τ) (-f t) t :=
  intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- `t ↦ ∫_t^T f` is continuous for continuous `f`. -/
theorem lq_mv_cont_int {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) :
    Continuous (fun t => ∫ τ in t..T, f τ) :=
  continuous_iff_continuousAt.2 fun t => (lq_mv_deriv_int hf T t).continuousAt

/-- BFY, (6.50), p. 54 [level (a)]: `P(t) = γ exp ∫_t^T (2r − β)`. -/
noncomputable def lq_mv_P (γ T : ℝ) (r β : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ * Real.exp (∫ τ in t..T, (2 * r τ - β τ))

/-- BFY, (6.50), p. 54 [level (a)]: `s(t) = K exp ∫_t^T (r − β)`, `K = 1 + γq(T)`. -/
noncomputable def lq_mv_s (K T : ℝ) (r β : ℝ → ℝ) (t : ℝ) : ℝ :=
  K * Real.exp (∫ τ in t..T, (r τ - β τ))

/-- BFY, (6.50), p. 54 [level (a)]: `ρ(t) = ∫_t^T ½(s²/P)β`. -/
noncomputable def lq_mv_rho (γ K T : ℝ) (r β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in t..T, (1 / 2 : ℝ) * (lq_mv_s K T r β τ ^ 2 / lq_mv_P γ T r β τ) * β τ

/-- BFY, (6.48), p. 53 [level (a)]: the ansatz `u = −½Px² + sx + ρ`. -/
noncomputable def lq_mv_u (P s ρ x : ℝ) : ℝ := -(1 / 2) * P * x ^ 2 + s * x + ρ

/-- BFY, (6.48)–(6.50), pp. 53–54 [level (a)]: **the residual of (6.46) at the ansatz (6.48).**
With `u_t = −½Ṗx² + ṡx + ρ̇`, `u_x = −Px + s`, `u_xx = −P` (`P ≠ 0`):
`−u_t − xru_x + ½(u_x²/u_xx)β = x²[½Ṗ + (r − ½β)P] − x[ṡ + (r − β)s] − [ρ̇ + ½(s²/P)β]`. -/
theorem eq_6_48_residual {P : ℝ} (hP : P ≠ 0) (Pd s sd ρd r β x : ℝ) :
    -(-(1 / 2) * Pd * x ^ 2 + sd * x + ρd) - x * r * (-P * x + s)
        + (1 / 2) * ((-P * x + s) ^ 2 / (-P)) * β =
      x ^ 2 * ((1 / 2) * Pd + (r - (1 / 2) * β) * P) - x * (sd + (r - β) * s)
        - (ρd + (1 / 2) * (s ^ 2 / P) * β) := by
  field_simp
  ring

variable {r β : ℝ → ℝ}

/-- BFY, (6.49)–(6.50), pp. 53–54 [level (a)]: **the closed forms (6.50) solve the equations
for `P`, `s`, `ρ`.** For continuous `r`, `β` and `γ ≠ 0`:
`½Ṗ + (r − ½β)P = 0`, `P(T) = γ`; `ṡ + (r − β)s = 0`, `s(T) = K = 1 + γq(T)`;
`ρ̇ + ½(s²/P)β = 0`, `ρ(T) = 0`. -/
theorem eq_6_50 (hr : Continuous r) (hβ : Continuous β) {γ : ℝ} (hγ : γ ≠ 0) (K T t : ℝ) :
    HasDerivAt (lq_mv_P γ T r β) (-(2 * r t - β t) * lq_mv_P γ T r β t) t ∧
      (1 / 2) * (-(2 * r t - β t) * lq_mv_P γ T r β t) + (r t - (1 / 2) * β t)
        * lq_mv_P γ T r β t = 0 ∧ lq_mv_P γ T r β T = γ ∧
    HasDerivAt (lq_mv_s K T r β) (-(r t - β t) * lq_mv_s K T r β t) t ∧
      lq_mv_s K T r β T = K ∧
    HasDerivAt (lq_mv_rho γ K T r β)
      (-((1 / 2 : ℝ) * (lq_mv_s K T r β t ^ 2 / lq_mv_P γ T r β t) * β t)) t ∧
      lq_mv_rho γ K T r β T = 0 := by
  have h2 : Continuous fun τ => 2 * r τ - β τ := (continuous_const.mul hr).sub hβ
  have h1 : Continuous fun τ => r τ - β τ := hr.sub hβ
  have dP : ∀ t, HasDerivAt (lq_mv_P γ T r β) (-(2 * r t - β t) * lq_mv_P γ T r β t) t :=
    fun t => by
      have := ((lq_mv_deriv_int h2 T t).exp).const_mul γ
      refine this.congr_deriv ?_
      simp only [lq_mv_P]
      ring
  have dS : ∀ t, HasDerivAt (lq_mv_s K T r β) (-(r t - β t) * lq_mv_s K T r β t) t :=
    fun t => by
      have := ((lq_mv_deriv_int h1 T t).exp).const_mul K
      refine this.congr_deriv ?_
      simp only [lq_mv_s]
      ring
  have cP : Continuous (lq_mv_P γ T r β) :=
    continuous_iff_continuousAt.2 fun t => (dP t).continuousAt
  have cS : Continuous (lq_mv_s K T r β) :=
    continuous_iff_continuousAt.2 fun t => (dS t).continuousAt
  have hPne : ∀ t, lq_mv_P γ T r β t ≠ 0 := fun t =>
    mul_ne_zero hγ (Real.exp_pos _).ne'
  have cg : Continuous fun τ => (1 / 2 : ℝ) * (lq_mv_s K T r β τ ^ 2 / lq_mv_P γ T r β τ) * β τ :=
    (continuous_const.mul ((cS.pow 2).div cP hPne)).mul hβ
  refine ⟨dP t, by ring, ?_, dS t, ?_, lq_mv_deriv_int cg T t, ?_⟩
  · simp [lq_mv_P]
  · simp [lq_mv_s]
  · simp [lq_mv_rho]

/-- BFY, (6.46), (6.48)–(6.50), pp. 53–54 [level (a)]: **the ansatz (6.48) with the closed forms
(6.50) solves (6.46).** For continuous `r`, `β`, `γ ≠ 0` and `K = 1 + γq_T`, the function
`u(x, t) = −½P(t)x² + s(t)x + ρ(t)` has `u_x = −Px + s`, `u_xx = −P` and satisfies
`−u_t − xru_x + ½(u_x²/u_xx)β = 0` at every `(x, t)`, and
`u(x, T) = x − (γ/2)x² + γxq_T`. -/
theorem eq_6_48 (hr : Continuous r) (hβ : Continuous β) {γ : ℝ} (hγ : γ ≠ 0) (qT T t x : ℝ) :
    HasDerivAt (fun x => lq_mv_u (lq_mv_P γ T r β t) (lq_mv_s (1 + γ * qT) T r β t)
        (lq_mv_rho γ (1 + γ * qT) T r β t) x)
      (-lq_mv_P γ T r β t * x + lq_mv_s (1 + γ * qT) T r β t) x ∧
    HasDerivAt (fun x => -lq_mv_P γ T r β t * x + lq_mv_s (1 + γ * qT) T r β t)
      (-lq_mv_P γ T r β t) x ∧
    (∃ ut, HasDerivAt (fun t => lq_mv_u (lq_mv_P γ T r β t) (lq_mv_s (1 + γ * qT) T r β t)
        (lq_mv_rho γ (1 + γ * qT) T r β t) x) ut t ∧
      -ut - x * r t * (-lq_mv_P γ T r β t * x + lq_mv_s (1 + γ * qT) T r β t)
        + (1 / 2) * ((-lq_mv_P γ T r β t * x + lq_mv_s (1 + γ * qT) T r β t) ^ 2
          / (-lq_mv_P γ T r β t)) * β t = 0) ∧
    lq_mv_u (lq_mv_P γ T r β T) (lq_mv_s (1 + γ * qT) T r β T)
      (lq_mv_rho γ (1 + γ * qT) T r β T) x = x - γ / 2 * x ^ 2 + γ * x * qT := by
  obtain ⟨dP, eP, PT, dS, ST, dR, RT⟩ := eq_6_50 hr hβ hγ (1 + γ * qT) T t
  have hPne : lq_mv_P γ T r β t ≠ 0 := mul_ne_zero hγ (Real.exp_pos _).ne'
  refine ⟨?_, ?_, ⟨_, ((((dP.const_mul (-(1 / 2 : ℝ))).mul_const (x ^ 2)).add
    (dS.mul_const x)).add dR), ?_⟩, ?_⟩
  · have h := ((((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) * lq_mv_P γ T r β t)).add
      ((hasDerivAt_id x).const_mul (lq_mv_s (1 + γ * qT) T r β t))).add_const
      (lq_mv_rho γ (1 + γ * qT) T r β t)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [id]
      ring
    · simp only [lq_mv_u, Pi.add_apply, Pi.pow_apply, id]
  · have h := ((hasDerivAt_id x).const_mul (-lq_mv_P γ T r β t)).add_const
      (lq_mv_s (1 + γ * qT) T r β t)
    simpa using h
  · have h := eq_6_48_residual hPne (-(2 * r t - β t) * lq_mv_P γ T r β t)
      (lq_mv_s (1 + γ * qT) T r β t) (-(r t - β t) * lq_mv_s (1 + γ * qT) T r β t)
      (-((1 / 2 : ℝ) * (lq_mv_s (1 + γ * qT) T r β t ^ 2 / lq_mv_P γ T r β t) * β t)) (r t)
      (β t) x
    have h' : -(-(1 / 2 : ℝ) * (-(2 * r t - β t) * lq_mv_P γ T r β t) * x ^ 2
        + (-(r t - β t) * lq_mv_s (1 + γ * qT) T r β t) * x
        + -((1 / 2 : ℝ) * (lq_mv_s (1 + γ * qT) T r β t ^ 2 / lq_mv_P γ T r β t) * β t))
        - x * r t * (-lq_mv_P γ T r β t * x + lq_mv_s (1 + γ * qT) T r β t)
        + (1 / 2) * ((-lq_mv_P γ T r β t * x + lq_mv_s (1 + γ * qT) T r β t) ^ 2
          / (-lq_mv_P γ T r β t)) * β t = 0 := by
      rw [h]
      ring
    convert h' using 2
  · rw [PT, ST, RT, lq_mv_u]
    ring

/-- BFY, (6.51), p. 54 [level (a)]: `s(t)/P(t) = (1 + γq(T))/γ · exp(−∫_t^T r)`. -/
theorem lq_mv_sP (hr : Continuous r) (hβ : Continuous β) {γ : ℝ} (hγ : γ ≠ 0) (K T t : ℝ) :
    lq_mv_s K T r β t / lq_mv_P γ T r β t = K / γ * Real.exp (-∫ τ in t..T, r τ) := by
  have e : (∫ τ in t..T, (r τ - β τ)) = (∫ τ in t..T, (2 * r τ - β τ)) + -∫ τ in t..T, r τ := by
    have h2 : Continuous fun τ => 2 * r τ := continuous_const.mul hr
    rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) (hβ.intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun τ => 2 * r τ) (h2.intervalIntegrable _ _)
        (hβ.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    ring
  rw [lq_mv_s, lq_mv_P, e, Real.exp_add]
  field_simp

/-- BFY, (6.45), (6.51), pp. 53–54 [level (a)]: **the closed-loop coefficients.** At the
ansatz, `u_x/u_xx = x − s/P`; for `σσᵀ ≻ 0`, `P ≠ 0` and `x ≠ 0` the feedback (6.45) gives the
drift `x(r + α·v̂) = rx + β(s/P − x)` and the diffusion `½x²|σᵀv̂|² = ½(x − s/P)²β`. -/
theorem eq_6_51 {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ] {σ : Matrix κ δ ℝ}
    (hS : (σ * σᵀ).PosDef) (α : κ → ℝ) {P : ℝ} (hP : P ≠ 0) (s r0 : ℝ) {x : ℝ} (hx : x ≠ 0) :
    x * (r0 + α ⬝ᵥ lq_mv_vhat σ α x (-P * x + s) (-P)) =
        r0 * x + lq_mv_beta σ α * (s / P - x) ∧
      (1 / 2) * x ^ 2 * ((σᵀ *ᵥ lq_mv_vhat σ α x (-P * x + s) (-P)) ⬝ᵥ
        (σᵀ *ᵥ lq_mv_vhat σ α x (-P * x + s) (-P))) =
        (1 / 2) * (x - s / P) ^ 2 * lq_mv_beta σ α := by
  have hSs := BFY.RiccatiODE.ric_transpose_of_isHermitian hS.isHermitian
  have hSu := BFY.RiccatiODE.ric_isUnit_det hS
  have hb : ((σ * σᵀ)⁻¹ *ᵥ α) ⬝ᵥ ((σ * σᵀ) *ᵥ ((σ * σᵀ)⁻¹ *ᵥ α)) = lq_mv_beta σ α := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec, lq_mv_beta, dotProduct_comm]
  constructor
  · rw [lq_mv_vhat, dotProduct_smul, smul_eq_mul, ← lq_mv_beta]
    field_simp
    ring
  · rw [lq_mv_sq, lq_mv_vhat, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, hb]
    field_simp
    ring

/-- BFY, (6.49), (6.51), p. 54 [level (a)]: the mean of the closed loop in closed form,
`q(t) = x₀e^{∫_0^t (r − β)} + (K/γ)e^{−∫_t^T r}(1 − e^{−∫_0^t β})`, `K = 1 + γq(T)`. -/
noncomputable def lq_mv_q (x₀ γ K T : ℝ) (r β : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ * Real.exp (∫ τ in (0)..t, (r τ - β τ))
    + K / γ * Real.exp (-∫ τ in t..T, r τ) * (1 - Real.exp (-∫ τ in (0)..t, β τ))

/-- BFY, (6.51)–(6.52), p. 54 [level (a)]: **the mean equation.** `q = lq_mv_q` solves
`q̇ − (r − β)q = (K/γ)e^{−∫_t^T r}β` (`= (s/P)β`, `lq_mv_sP`), `q(0) = x₀`, and
`q(T) = x₀e^{∫_0^T r − ∫_0^T β} + (K/γ)(1 − e^{−∫_0^T β})` (the relation of p. 54 without the
stray `L`). -/
theorem lq_mv_q_ode (hr : Continuous r) (hβ : Continuous β) (x₀ γ K T t : ℝ) :
    HasDerivAt (lq_mv_q x₀ γ K T r β)
      ((r t - β t) * lq_mv_q x₀ γ K T r β t + K / γ * Real.exp (-∫ τ in t..T, r τ) * β t) t ∧
    lq_mv_q x₀ γ K T r β 0 = x₀ ∧
    lq_mv_q x₀ γ K T r β T = x₀ * Real.exp ((∫ τ in (0)..T, r τ) - ∫ τ in (0)..T, β τ)
      + K / γ * (1 - Real.exp (-∫ τ in (0)..T, β τ)) := by
  have dA := ((hr.sub hβ).integral_hasStrictDerivAt 0 t).hasDerivAt
  have dB := (hβ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have dC := (lq_mv_deriv_int hr T t).neg
  refine ⟨?_, ?_, ?_⟩
  · have h := ((dA.exp).const_mul x₀).add (((dC.exp).const_mul (K / γ)).mul
      ((dB.neg.exp).const_sub 1))
    refine h.congr_deriv ?_
    simp only [lq_mv_q, neg_neg, Pi.sub_apply, Pi.neg_apply]
    ring
  · simp [lq_mv_q]
  · simp only [lq_mv_q, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
    rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) (hβ.intervalIntegrable _ _)]

/-- BFY, (6.52), p. 54 [level (a)]: **the value of `q(T)`.** For `γ ≠ 0`, with
`R = ∫_0^T r`, `B = ∫_0^T β`, the relation `q = x₀e^{R − B} + (1 + γq)/γ · (1 − e^{−B})` holds iff
`q = x₀e^R + (e^B − 1)/γ` (6.52). -/
theorem eq_6_52 {γ : ℝ} (hγ : γ ≠ 0) (x₀ R B q : ℝ) :
    q = x₀ * Real.exp (R - B) + (1 + γ * q) / γ * (1 - Real.exp (-B)) ↔
      q = x₀ * Real.exp R + (Real.exp B - 1) / γ := by
  have hE := (Real.exp_pos B).ne'
  rw [Real.exp_sub, Real.exp_neg]
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination h
  · intro h
    field_simp at h ⊢
    linear_combination h

/-- BFY, p. 54 [level (a)], correction: **the factor `L` is a misprint.** If (6.52) satisfies the
printed relation `q = x₀e^{R − B} + L(1 + γq)/γ · (1 − e^{−B})` with `B ≠ 0` and
`x₀e^R + e^B/γ ≠ 0`, then `L = 1`. -/
theorem lq_mv_stray_L {γ : ℝ} (hγ : γ ≠ 0) {x₀ R B L : ℝ} (hB : B ≠ 0)
    (hne : x₀ * Real.exp R + Real.exp B / γ ≠ 0)
    (h : x₀ * Real.exp R + (Real.exp B - 1) / γ = x₀ * Real.exp (R - B)
      + L * ((1 + γ * (x₀ * Real.exp R + (Real.exp B - 1) / γ)) / γ) * (1 - Real.exp (-B))) :
    L = 1 := by
  have htrue := (eq_6_52 hγ x₀ R B (x₀ * Real.exp R + (Real.exp B - 1) / γ)).2 rfl
  have hK : (1 + γ * (x₀ * Real.exp R + (Real.exp B - 1) / γ)) / γ =
      x₀ * Real.exp R + Real.exp B / γ := by
    field_simp
    ring
  have hD : 1 - Real.exp (-B) ≠ 0 := by
    intro h0
    have : Real.exp (-B) = 1 := by linarith
    rw [Real.exp_eq_one_iff, neg_eq_zero] at this
    exact hB this
  rw [hK] at h htrue
  have : (L - 1) * ((x₀ * Real.exp R + Real.exp B / γ) * (1 - Real.exp (-B))) = 0 := by
    linear_combination htrue - h
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 (mul_ne_zero hne hD)

/-- BFY, (6.53), p. 55 [level (a)], corrected: **the optimal feedback.** At the ansatz with the
closed forms (6.50) (`γ ≠ 0`, `x ≠ 0`), the feedback (6.45) is
`v̂(x, t) = [−1 + (1 + γq_T)/(γx) · exp(−∫_t^T r)] (σσᵀ)⁻¹α`. -/
theorem eq_6_53 {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ] (σ : Matrix κ δ ℝ)
    (α : κ → ℝ) (hr : Continuous r) (hβ : Continuous β) {γ : ℝ} (hγ : γ ≠ 0) (qT T t : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    lq_mv_vhat σ α x (-lq_mv_P γ T r β t * x + lq_mv_s (1 + γ * qT) T r β t)
        (-lq_mv_P γ T r β t) =
      (-1 + (1 + γ * qT) / (γ * x) * Real.exp (-∫ τ in t..T, r τ)) • ((σ * σᵀ)⁻¹ *ᵥ α) := by
  have hP : lq_mv_P γ T r β t ≠ 0 := mul_ne_zero hγ (Real.exp_pos _).ne'
  have hs := (div_eq_iff hP).1 (lq_mv_sP hr hβ hγ (1 + γ * qT) T t)
  rw [lq_mv_vhat, hs]
  congr 1
  field_simp

/-- BFY, (6.53), p. 55 [level (a)], counterexample: **the printed feedback is wrong** even for
`m = d = 1`, where it is a number: with `σ = 2`, `α = 1` (so `(σσᵀ)⁻¹α = 1/4`), `x = 1` and
`(1 + γq_T)/γ · exp(−∫_t^T r) = 1`, the printed `−(σσᵀ)⁻¹α + (1/x)·1 = 3/4` differs from the
corrected `(σσᵀ)⁻¹α·(−1 + 1/x) = 0`. -/
theorem lq_mv_eq_6_53_printed :
    -((2 * 2 : ℝ)⁻¹ * 1) + 1 / 1 * 1 ≠ ((2 * 2 : ℝ)⁻¹ * 1) * (-1 + 1 / 1 * 1) := by
  norm_num

/-- BFY, p. 55 [level (a)]: **the precommitment feedback depends on the initial condition.** For
`γ > 0`, `x ≠ 0` and `(σσᵀ)⁻¹α ≠ 0`, two initial wealths `x₀ ≠ x₀'` give, through
`q_T = x₀e^R + (e^B − 1)/γ` (6.52), different feedbacks (6.53) at every `(x, t)`. -/
theorem lq_mv_depends_x0 {κ : Type*} {w : κ → ℝ} (hw : w ≠ 0) {γ : ℝ}
    (hγ : 0 < γ) (R B c : ℝ) {x x₀ x₀' : ℝ} (hx : x ≠ 0) (hne : x₀ ≠ x₀') :
    (-1 + (1 + γ * (x₀ * Real.exp R + (Real.exp B - 1) / γ)) / (γ * x) * Real.exp c) • w ≠
      (-1 + (1 + γ * (x₀' * Real.exp R + (Real.exp B - 1) / γ)) / (γ * x) * Real.exp c) • w := by
  intro h
  have h1 := smul_left_injective ℝ hw h
  have hγx : γ * x ≠ 0 := mul_ne_zero hγ.ne' hx
  have h2 : (1 + γ * (x₀ * Real.exp R + (Real.exp B - 1) / γ)) / (γ * x) =
      (1 + γ * (x₀' * Real.exp R + (Real.exp B - 1) / γ)) / (γ * x) := by
    have := Real.exp_pos c
    nlinarith [this, h1]
  rw [div_left_inj' hγx] at h2
  have h3 : x₀ * Real.exp R = x₀' * Real.exp R := by
    field_simp at h2
    exact mul_left_cancel₀ hγ.ne' (by linarith [h2])
  exact hne (mul_right_cancel₀ (Real.exp_pos R).ne' h3)

/-- BFY, (6.38)–(6.39), p. 51 [level (a)]: **the mean–variance objective as a mean field type
functional.** For a square-integrable terminal wealth `X` on a probability space,
`EX − (γ/2)var X = E(X − (γ/2)X²) + (γ/2)(EX)²`. -/
theorem eq_6_39 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (γ : ℝ) :
    μ[X] - γ / 2 * variance X μ = (∫ ω, (X ω - γ / 2 * X ω ^ 2) ∂μ) + γ / 2 * μ[X] ^ 2 := by
  rw [variance_eq_sub hX, integral_sub (hX.integrable one_le_two)
    (hX.integrable_sq.const_mul _), integral_const_mul]
  simp only [Pi.pow_apply]
  ring

/-- BFY, (6.41), p. 52 [level (a)]: **the objective in terms of the law** `m` of `X`:
`J = ∫m(x)(x − (γ/2)x²)dx + (γ/2)(∫m(x)x dx)²`. -/
theorem eq_6_41 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (γ : ℝ) :
    μ[X] - γ / 2 * variance X μ = (∫ x, (x - γ / 2 * x ^ 2) ∂(μ.map X))
      + γ / 2 * (∫ x, x ∂(μ.map X)) ^ 2 := by
  have hm := hX.aestronglyMeasurable.aemeasurable
  rw [eq_6_39 hX, integral_map hm (by fun_prop), integral_map hm (by fun_prop)]

end BFY.LinearQuadratic

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The mean–variance problem: the time-consistent solution (6.54)–(6.58)

Bensoussan, Frehse and Yam (2013), Section 6.4, pp. 55–56, at level (a) for the HJB equation and
its solution, and level (b) for the spike expansion (one Brownian motion, `d = 1`). As in
`BFYLinearQuadratic.MeanVariance`, `β = αᵀ(σσᵀ)⁻¹α` and `r`, `β` are continuous in time; we
write `E(t) = exp ∫_t^T r` (the book's `exp(r(T − t))` for constant `r`).

* **The spike expansion, corrected** (`eq_6_56_spike`, `lq_tc_spike_deriv`): freezing the control
  at `v` on `[t, t + ε]` from `x`, the wealth is the geometric Brownian motion
  `x(t + ε) = x·exp((m − c²/2)ε + c(W_{t+ε} − W_t))`, `m = r + vᵀα`, `c = σᵀv`
  (`Cochrane.Monetarism.TidyR12SDEGBM.gbm_eq_sdeSol`: it is THE solution of (6.54)). For an affine
  `Ψ(y) = py + k` (as `Ψ` is, `Ψ_xx = 0`):
  `(EΨ(x(t + ε)))² − E(Ψ(x(t + ε))²) = −p²x²e^{2mε}(e^{c²ε} − 1) = −εx²Ψ_x²|σᵀv|² + o(ε)`.
  **Correction** (p. 56): the book has `−εx²(∂²Ψ/∂x²)|σᵀv|² + o(ε)`, which is `o(ε)` here,
  while the gap has derivative `−x²Ψ_x²c² ≠ 0` (`lq_tc_spike_printed`); the next display also
  drops the factor `γ`.
* **The HJB equation (6.56), corrected** (`eq_6_56`): with `(∂Ψ/∂x)²` in place of `∂²Ψ/∂x²`,
  `V_t + V_x rx + max_v[xV_x vᵀα + (x²/2)(V_xx − γΨ_x²)vᵀσσᵀv] = 0`, `V(x, T) = x`, is solved for
  `x ≠ 0` by `V = xE(t) + (1/(2γ))∫_t^T β` (6.57, corrected), the maximum being attained at
  `v̂ = e^{−∫_t^T r}/(xγ) · (σσᵀ)⁻¹α` (6.58, corrected); `Ψ = xE(t) + (1/γ)∫_t^T β` solves the
  `Ψ` equation of p. 55 with `v̂`, `Ψ(x, T) = x` (`eq_6_57_psi`).
* **The printed (6.56) has no finite maximum** (`lq_tc_hjb_printed`): since `V_xx = Ψ_xx = 0`
  the printed bracket is `xV_x vᵀα`, unbounded above in `v` whenever `xα ≠ 0`.
* **At `x = 0` the corrected equation fails** for the stated `V` when `β(t) ≠ 0`
  (`lq_tc_hjb_zero`): the bracket vanishes identically and `V_t = −β/(2γ)`; the stated solution
  holds on `x ≠ 0`, where the feedback (6.58) is defined.
* **(6.57)–(6.58) as printed** use `αᵀ(σσᵀ)α` and `(σσᵀ)α` instead of `αᵀ(σσᵀ)⁻¹α` and
  `(σσᵀ)⁻¹α`: with `V` built on any rate `b(t)` in place of `β(t)`, the corrected HJB residual is
  `(β(t) − b(t))/(2γ)` (`lq_tc_residual_rate`), and for `σ = 2`, `α = 1` the two rates differ
  (`lq_tc_eq_6_57_printed`).
* **Time consistency** (p. 56): `v̂` of (6.58) does not involve the initial condition, in contrast
  with the precommitment feedback (`lq_mv_depends_x0`); compare
  `BFY.MeanFieldTypeControl.mv_remark5` and `eq_4_33_mv`, `eq_4_34_mv` (Chapter 4).

Departures: the spike expansion is computed exactly for one Brownian motion and an affine `Ψ`
(the case at hand), not via the general Taylor argument of Section 4.4
(`BFY.MeanFieldTypeControl.eq_4_32`); the equilibrium property of `v̂` (that no spike improves
`J_{x,t}`) is not proved here.
-/

namespace BFY.LinearQuadratic

open Set Matrix MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7BrownianQV Cochrane.Monetarism.TidyR7ItoUnbounded
  Cochrane.Monetarism.TidyR12SDEGauss Cochrane.Monetarism.TidyR12SDEGBM
  Cochrane.Monetarism.TidyR12SDEExist
open scoped NNReal

variable {r β : ℝ → ℝ}

/-- BFY, (6.57), p. 56 [level (a)], corrected: `V(x, t) = xE(t) + (1/(2γ))∫_t^T β`. -/
noncomputable def lq_tc_V (γ T : ℝ) (r β : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x * Real.exp (∫ τ in t..T, r τ) + 1 / (2 * γ) * ∫ τ in t..T, β τ

/-- BFY, (6.57), p. 56 [level (a)], corrected: `Ψ(x, t) = xE(t) + (1/γ)∫_t^T β`. -/
noncomputable def lq_tc_Psi (γ T : ℝ) (r β : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x * Real.exp (∫ τ in t..T, r τ) + 1 / γ * ∫ τ in t..T, β τ

/-- BFY, (6.58), p. 56 [level (a)], corrected: `v̂(x, t) = e^{−∫_t^T r}/(xγ) · (σσᵀ)⁻¹α`. -/
noncomputable def lq_tc_vhat {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ]
    (σ : Matrix κ δ ℝ) (α : κ → ℝ) (γ T : ℝ) (r : ℝ → ℝ) (t x : ℝ) : κ → ℝ :=
  (Real.exp (-∫ τ in t..T, r τ) / (x * γ)) • ((σ * σᵀ)⁻¹ *ᵥ α)

/-- BFY, (6.56), p. 56 [level (a)]: the bracket of the corrected HJB equation,
`xV_x vᵀα + (x²/2)(V_xx − γΨ_x²)vᵀσσᵀv`. -/
noncomputable def lq_tc_bracket {κ δ : Type*} [Fintype κ] [Fintype δ] (σ : Matrix κ δ ℝ) (α : κ → ℝ)
    (γ x Vx Vxx Psix : ℝ) (v : κ → ℝ) : ℝ :=
  x * Vx * (v ⬝ᵥ α) + x ^ 2 / 2 * (Vxx - γ * Psix ^ 2) * (v ⬝ᵥ ((σ * σᵀ) *ᵥ v))

/-- BFY, (6.56)–(6.58), p. 56 [level (a)]: the derivatives of `V` and `Ψ`:
`V_t = −r(t)xE(t) − β(t)/(2γ)`, `V_x = E(t)`, `V_xx = 0`, `Ψ_t = −r(t)xE(t) − β(t)/γ`,
`Ψ_x = E(t)`, `Ψ_xx = 0`. -/
theorem lq_tc_derivs (hr : Continuous r) (hβ : Continuous β) (γ T t x : ℝ) :
    HasDerivAt (fun t => lq_tc_V γ T r β t x)
      (-(r t) * x * Real.exp (∫ τ in t..T, r τ) - β t / (2 * γ)) t ∧
    HasDerivAt (lq_tc_V γ T r β t) (Real.exp (∫ τ in t..T, r τ)) x ∧
    HasDerivAt (fun t => lq_tc_Psi γ T r β t x)
      (-(r t) * x * Real.exp (∫ τ in t..T, r τ) - β t / γ) t ∧
    HasDerivAt (lq_tc_Psi γ T r β t) (Real.exp (∫ τ in t..T, r τ)) x ∧
    HasDerivAt (fun _ : ℝ => Real.exp (∫ τ in t..T, r τ)) 0 x := by
  have dE := (lq_mv_deriv_int hr T t).exp
  have dB := lq_mv_deriv_int hβ T t
  refine ⟨?_, ?_, ?_, ?_, hasDerivAt_const _ _⟩
  · refine ((dE.const_mul x).add (dB.const_mul (1 / (2 * γ)))).congr_deriv ?_
    ring
  · exact (((hasDerivAt_id' x).mul_const (Real.exp (∫ τ in t..T, r τ))).add_const
      (1 / (2 * γ) * ∫ τ in t..T, β τ)).congr_deriv (one_mul _)
  · refine ((dE.const_mul x).add (dB.const_mul (1 / γ))).congr_deriv ?_
    ring
  · exact (((hasDerivAt_id' x).mul_const (Real.exp (∫ τ in t..T, r τ))).add_const
      (1 / γ * ∫ τ in t..T, β τ)).congr_deriv (one_mul _)

/-- BFY, (6.56)–(6.58), p. 56 [level (a)], corrected: **the time-consistent HJB equation is
solved by (6.57)–(6.58).** For `γ > 0`, `σσᵀ ≻ 0` and `x ≠ 0`, with `V_x = Ψ_x = E(t)` and
`V_xx = 0`, the bracket `xV_x vᵀα + (x²/2)(V_xx − γΨ_x²)vᵀσσᵀv` is maximised at `v̂` (6.58), and
`V_t + V_x rx + bracket(v̂) = 0`; moreover `V(x, T) = x`. -/
theorem eq_6_56 {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ] {σ : Matrix κ δ ℝ}
    (hS : (σ * σᵀ).PosDef) (α : κ → ℝ) {γ : ℝ} (hγ : 0 < γ) (T t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (∀ v, lq_tc_bracket σ α γ x (Real.exp (∫ τ in t..T, r τ)) 0
        (Real.exp (∫ τ in t..T, r τ)) v ≤
      lq_tc_bracket σ α γ x (Real.exp (∫ τ in t..T, r τ)) 0 (Real.exp (∫ τ in t..T, r τ))
        (lq_tc_vhat σ α γ T r t x)) ∧
    (-(r t) * x * Real.exp (∫ τ in t..T, r τ) - lq_mv_beta σ α / (2 * γ))
      + Real.exp (∫ τ in t..T, r τ) * (r t * x)
      + lq_tc_bracket σ α γ x (Real.exp (∫ τ in t..T, r τ)) 0 (Real.exp (∫ τ in t..T, r τ))
        (lq_tc_vhat σ α γ T r t x) = 0 ∧
    lq_tc_V γ T r β T x = x := by
  set E := Real.exp (∫ τ in t..T, r τ) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hk : 0 < x ^ 2 * γ * E ^ 2 := by positivity
  obtain ⟨hle, heq⟩ := lq_mv_max hS hk ((x * E) • α)
  have hv : (x ^ 2 * γ * E ^ 2)⁻¹ • ((σ * σᵀ)⁻¹ *ᵥ ((x * E) • α)) = lq_tc_vhat σ α γ T r t x := by
    rw [lq_tc_vhat, mulVec_smul, smul_smul, Real.exp_neg, ← hE]
    congr 1
    field_simp
  have hform : ∀ v : κ → ℝ, lq_tc_bracket σ α γ x E 0 E v =
      v ⬝ᵥ ((x * E) • α) - x ^ 2 * γ * E ^ 2 / 2 * (v ⬝ᵥ ((σ * σᵀ) *ᵥ v)) := fun v => by
    rw [lq_tc_bracket, dotProduct_smul, smul_eq_mul]
    ring
  rw [hv] at heq
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [hform, hform, heq]
    exact hle v
  · rw [hform, heq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← lq_mv_beta]
    field_simp
    ring
  · simp [lq_tc_V]

/-- BFY, p. 55 and (6.57)–(6.58), p. 56 [level (a)], corrected: **the mean map `Ψ` solves its
equation** `Ψ_t + Ψ_x(rx + xv̂ᵀα) + ½x²Ψ_xx|σᵀv̂|² = 0`, `Ψ(x, T; T) = x`, with the feedback
(6.58) (`γ ≠ 0`, `x ≠ 0`). -/
theorem eq_6_57_psi {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ] (σ : Matrix κ δ ℝ)
    (α : κ → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (T t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (-(r t) * x * Real.exp (∫ τ in t..T, r τ) - lq_mv_beta σ α / γ)
      + Real.exp (∫ τ in t..T, r τ) * (r t * x + x * (lq_tc_vhat σ α γ T r t x ⬝ᵥ α))
      + 1 / 2 * x ^ 2 * 0 * ((σᵀ *ᵥ lq_tc_vhat σ α γ T r t x) ⬝ᵥ
        (σᵀ *ᵥ lq_tc_vhat σ α γ T r t x)) = 0 ∧
    lq_tc_Psi γ T r β T x = x := by
  refine ⟨?_, by simp [lq_tc_Psi]⟩
  rw [lq_tc_vhat, smul_dotProduct, smul_eq_mul, dotProduct_comm, ← lq_mv_beta, Real.exp_neg]
  have := Real.exp_pos (∫ τ in t..T, r τ)
  field_simp
  ring

/-- BFY, (6.56), p. 56 [level (a)], counterexample: **the printed HJB equation has no finite
maximum.** With `∂²Ψ/∂x²` in place of `(∂Ψ/∂x)²`, and `V_xx = Ψ_xx = 0`, the printed bracket is
`xV_x vᵀα`; for `x ≠ 0`, `V_x ≠ 0` and `α ≠ 0` it exceeds every bound. -/
theorem lq_tc_hjb_printed {κ δ : Type*} [Fintype κ] [Fintype δ] (σ : Matrix κ δ ℝ) {α : κ → ℝ}
    (hα : α ≠ 0) (γ : ℝ) {x Vx : ℝ} (hx : x ≠ 0) (hVx : Vx ≠ 0) (M : ℝ) :
    ∃ v : κ → ℝ, M < x * Vx * (v ⬝ᵥ α) + x ^ 2 / 2 * (0 - γ * 0) * (v ⬝ᵥ ((σ * σᵀ) *ᵥ v)) := by
  have hαα : 0 < α ⬝ᵥ α := by
    rcases (dotProduct_self_eq_zero (v := α)).not.2 hα |> lt_or_gt_of_ne with h | h
    · exact absurd h (not_lt.2 (dotProduct_self_star_nonneg α))
    · exact h
  refine ⟨((|M| + 1) / (x * Vx * (α ⬝ᵥ α))) • α, ?_⟩
  rw [smul_dotProduct, smul_eq_mul]
  have hne : x * Vx * (α ⬝ᵥ α) ≠ 0 := mul_ne_zero (mul_ne_zero hx hVx) hαα.ne'
  have : x * Vx * ((|M| + 1) / (x * Vx * (α ⬝ᵥ α)) * (α ⬝ᵥ α)) = |M| + 1 := by
    field_simp
  simp only [sub_zero, mul_zero, zero_mul, add_zero]
  rw [this]
  linarith [le_abs_self M]

/-- BFY, (6.56)–(6.57), p. 56 [level (a)]: **at `x = 0` the stated solution fails** the
(corrected) HJB equation when `β(t) ≠ 0`: the bracket vanishes for every `v`, and
`V_t + V_x r·0 + 0 = −β(t)/(2γ) ≠ 0`. -/
theorem lq_tc_hjb_zero {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ] (σ : Matrix κ δ ℝ)
    (α : κ → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (T t Vx Vxx Psix : ℝ) (hβ : lq_mv_beta σ α ≠ 0) :
    (∀ v, lq_tc_bracket σ α γ 0 Vx Vxx Psix v = 0) ∧
      (-(r t) * 0 * Real.exp (∫ τ in t..T, r τ) - lq_mv_beta σ α / (2 * γ)) + Vx * (r t * 0)
        + 0 ≠ 0 := by
  refine ⟨fun v => by simp [lq_tc_bracket], ?_⟩
  simp only [mul_zero, zero_mul, add_zero, zero_sub, neg_ne_zero]
  exact div_ne_zero hβ (mul_ne_zero two_ne_zero hγ)

/-- BFY, (6.57), p. 56 [level (a)]: **the rate in `V` must be `β = αᵀ(σσᵀ)⁻¹α`.** If `V` is
built with a rate `b(t)` (`V_t = −r(t)xE(t) − b(t)/(2γ)`), the residual of the corrected HJB
equation at its maximum is `(β(t) − b(t))/(2γ)`. -/
theorem lq_tc_residual_rate {κ δ : Type*} [Fintype κ] [Fintype δ] [DecidableEq κ]
    {σ : Matrix κ δ ℝ} (hS : (σ * σᵀ).PosDef) (α : κ → ℝ) {γ : ℝ} (hγ : 0 < γ) (T t b : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    (-(r t) * x * Real.exp (∫ τ in t..T, r τ) - b / (2 * γ))
      + Real.exp (∫ τ in t..T, r τ) * (r t * x)
      + lq_tc_bracket σ α γ x (Real.exp (∫ τ in t..T, r τ)) 0 (Real.exp (∫ τ in t..T, r τ))
        (lq_tc_vhat σ α γ T r t x) = (lq_mv_beta σ α - b) / (2 * γ) := by
  have h := (eq_6_56 (r := r) (β := fun _ => 0) hS α hγ T t hx).2.1
  field_simp at h ⊢
  linarith

/-- BFY, (6.57)–(6.58), p. 56 [level (a)], counterexample: **`αᵀ(σσᵀ)α` is not `αᵀ(σσᵀ)⁻¹α`.**
For the scalar data `σ = 2`, `α = 1`: `ασσᵀα = 4 ≠ 1/4 = α(σσᵀ)⁻¹α`, and likewise
`(σσᵀ)α = 4 ≠ 1/4 = (σσᵀ)⁻¹α`; by `lq_tc_residual_rate` the printed `V` leaves the residual
`(1/4 − 4)/(2γ) ≠ 0`. -/
theorem lq_tc_eq_6_57_printed :
    (1 * (2 * 2) * 1 : ℝ) ≠ 1 * (2 * 2 : ℝ)⁻¹ * 1 ∧ ((2 * 2) * 1 : ℝ) ≠ (2 * 2 : ℝ)⁻¹ * 1 := by
  norm_num

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (6.54), p. 55 [level (b)], `d = 1`: **the wealth under a frozen control is a geometric
Brownian motion.** With the control frozen at `v` from `x` at time `t`, the wealth
`x·exp((m − c²/2)(u − t) + c(W_u − W_t))`, `m = r + vᵀα`, `c = σᵀv`, is a.s. equal at every
`u ∈ [t, T']` to the solution of `dx = mx du + cx dw`, `x(t) = x`
(`Cochrane.Monetarism.TidyR12SDEGBM.gbm_eq_sdeSol`). -/
theorem lq_tc_spike_state (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {t T' : ℝ} (ht : 0 ≤ t) (htT : t ≤ T') (x m c : ℝ) :
    ∀ u ∈ Icc t T', gbm W (fun _ => x) t (m - c ^ 2 / 2) c u =ᵐ[μ]
      sdeSol μ 𝓕 W (fun _ y => m * y) (fun _ y => c * y) (fun _ => x) t u := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have h := gbm_eq_sdeSol (κ := m - c ^ 2 / 2) (σ := c) hB hW h𝓕 ht (memLp_const x)
    stronglyMeasurable_const htT
  simpa only [sub_add_cancel] using h

/-- BFY, p. 56 [level (b)], corrected, `d = 1`: **the exact spike gap.** For the wealth `X` of
`lq_tc_spike_state` at `t + ε` (`ε ≥ 0`) and an affine `Ψ(y) = py + k`:
`(EΨ(X))² − E(Ψ(X)²) = −p²x²e^{2mε}(e^{c²ε} − 1)`. -/
theorem eq_6_56_spike (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (x m c p k : ℝ) :
    (∫ ω, (p * gbm W (fun _ => x) t (m - c ^ 2 / 2) c (t + ε) ω + k) ∂μ) ^ 2
      - ∫ ω, (p * gbm W (fun _ => x) t (m - c ^ 2 / 2) c (t + ε) ω + k) ^ 2 ∂μ =
    -(p ^ 2 * x ^ 2 * Real.exp (2 * m * ε) * (Real.exp (c ^ 2 * ε) - 1)) := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  set X := gbm W (fun _ => x) t (m - c ^ 2 / 2) c (t + ε) with hXdef
  have htε : t ≤ t + ε := le_add_of_nonneg_right hε
  have hX2 : MemLp X 2 μ := memLp_gbm hB hW h𝓕 ht (memLp_const x) stronglyMeasurable_const htε
  have iX : Integrable X μ := hX2.integrable one_le_two
  have iX2 : Integrable (fun ω => X ω ^ 2) μ := hX2.integrable_sq
  have hEX : ∫ ω, X ω ∂μ = x * Real.exp (m * ε) := by
    simp only [hXdef, gbm]
    rw [integral_const_mul, integral_exp_incr hB ht htε]
    congr 2
    ring
  have hEX2 : ∫ ω, X ω ^ 2 ∂μ = x ^ 2 * (Real.exp (2 * m * ε) * Real.exp (c ^ 2 * ε)) := by
    rw [hXdef, integral_gbm_sq hB hW h𝓕 ht stronglyMeasurable_const htε, ← Real.exp_add]
    simp only [integral_const, probReal_univ, one_smul]
    congr 2
    ring
  have e1 : ∫ ω, (p * X ω + k) ∂μ = p * (∫ ω, X ω ∂μ) + k := by
    rw [integral_add (iX.const_mul p) (integrable_const k), integral_const_mul, integral_const]
    simp
  have e2 : ∫ ω, (p * X ω + k) ^ 2 ∂μ =
      p ^ 2 * (∫ ω, X ω ^ 2 ∂μ) + 2 * p * k * (∫ ω, X ω ∂μ) + k ^ 2 := by
    have hf : (fun ω => (p * X ω + k) ^ 2) = fun ω => p ^ 2 * X ω ^ 2 + 2 * p * k * X ω + k ^ 2 :=
      funext fun ω => by ring
    have iA1 : Integrable (fun ω => p ^ 2 * X ω ^ 2) μ := iX2.const_mul _
    have iA2 : Integrable (fun ω => 2 * p * k * X ω) μ := iX.const_mul _
    have iA : Integrable (fun ω => p ^ 2 * X ω ^ 2 + 2 * p * k * X ω) μ := iA1.add iA2
    rw [hf, integral_add iA (integrable_const _), integral_add iA1 iA2, integral_const_mul,
      integral_const_mul, integral_const]
    simp
  rw [e1, e2, hEX, hEX2]
  have : Real.exp (2 * m * ε) = Real.exp (m * ε) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [this]
  ring

/-- The closed form of the spike gap has derivative `−p²x²c²` at `ε = 0`. -/
theorem lq_tc_spike_deriv (x m c p : ℝ) :
    HasDerivAt (fun ε : ℝ => -(p ^ 2 * x ^ 2 * Real.exp (2 * m * ε) * (Real.exp (c ^ 2 * ε) - 1)))
      (-(p ^ 2 * x ^ 2 * c ^ 2)) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * m)).exp
  have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (c ^ 2)).exp).sub_const 1
  have h := ((h1.const_mul (p ^ 2 * x ^ 2)).mul h2).neg
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
  · simp
  · simp only [id, Pi.neg_apply, Pi.mul_apply]

/-- BFY, p. 56 [level (b)], corrected, `d = 1`: **the spike gap is `−εx²Ψ_x²|σᵀv|² + o(ε)`**:
the map `ε ↦ (EΨ(x(t + ε)))² − E(Ψ(x(t + ε))²)` has right derivative `−x²p²c²` at `0`
(`p = Ψ_x`, `c = σᵀv`). -/
theorem lq_tc_spike_corrected (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {t : ℝ} (ht : 0 ≤ t) (x m c p k : ℝ) :
    HasDerivWithinAt (fun ε => (∫ ω, (p * gbm W (fun _ => x) t (m - c ^ 2 / 2) c (t + ε) ω + k)
        ∂μ) ^ 2 - ∫ ω, (p * gbm W (fun _ => x) t (m - c ^ 2 / 2) c (t + ε) ω + k) ^ 2 ∂μ)
      (-(p ^ 2 * x ^ 2 * c ^ 2)) (Ici 0) 0 := by
  refine (lq_tc_spike_deriv x m c p).hasDerivWithinAt.congr (fun ε hε => ?_) ?_
  · exact eq_6_56_spike hB hW h𝓕 ht hε x m c p k
  · exact eq_6_56_spike hB hW h𝓕 ht le_rfl x m c p k

/-- BFY, p. 56 [level (b)], counterexample, `d = 1`: **the printed expansion is wrong.** For
affine `Ψ` (`Ψ_xx = 0`) the printed `−εx²Ψ_xx|σᵀv|² + o(ε)` would make the spike gap `o(ε)`,
i.e. give it right derivative `0` at `ε = 0`; this fails whenever `p x c ≠ 0`. -/
theorem lq_tc_spike_printed (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {t : ℝ} (ht : 0 ≤ t) (x m c p k : ℝ) (hpxc : p * x * c ≠ 0) :
    ¬ HasDerivWithinAt (fun ε => (∫ ω, (p * gbm W (fun _ => x) t (m - c ^ 2 / 2) c (t + ε) ω + k)
        ∂μ) ^ 2 - ∫ ω, (p * gbm W (fun _ => x) t (m - c ^ 2 / 2) c (t + ε) ω + k) ^ 2 ∂μ)
      (-(0 * x ^ 2 * c ^ 2)) (Ici 0) 0 := by
  intro h
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 (mem_Ici.2 le_rfl)
  have := hu.eq_deriv _ h (lq_tc_spike_corrected hB hW h𝓕 ht x m c p k)
  have h2 : (p * x * c) ^ 2 = 0 := by linear_combination this
  exact hpxc (pow_eq_zero_iff two_ne_zero |>.1 h2)

end BFY.LinearQuadratic

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The `N`-player linear–quadratic game (6.59)–(6.64)

Bensoussan, Frehse and Yam (2013), Section 6.5, p. 57, at level (a) for the structure of the
game; the approximation claim is level (c).

* **The game (6.59)–(6.61) is (5.1)–(5.2) with the data (6.1)–(6.3)** (`eq_6_61`): player `i`
  faces the empirical measure `m⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} δ_{xʲ}` of the others, whose first moment
  is the mean of the others `(N − 1)⁻¹ Σ_{j ≠ i} xʲ` (`lq_np_others`); hence the drift of (6.59)
  is `g(xⁱ, m⁻ⁱ, vⁱ)` and the integrands of (6.61) are `f(xⁱ, m⁻ⁱ, vⁱ)` and `h(xⁱ, m⁻ⁱ)`.
* **The mean of the others averages to the population mean** (`lq_np_others_avg`):
  `N⁻¹ Σᵢ (N − 1)⁻¹ Σ_{j ≠ i} xʲ = N⁻¹ Σⱼ xʲ` for `N ≥ 2`; so the average drift of (6.59) is
  `(A + Ā)x̄ + Bv̄` (`eq_6_59_mean`), the finite-`N` form of the mean dynamics (6.7).
* (6.62)–(6.64): the feedback `v̂(x) = −R⁻¹Bᵀ(P(t)x + r(t))` minimises the Lagrangian
  (`lq_ham`); the closed loop (6.63), corrected, is `BFYLinearQuadratic.ClosedLoop`.

Not formalised (level (c)): that the duplicated controls `v̂ⁱ` form an approximate Nash
equilibrium, open loop or among Lipschitz feedbacks (Sections 5.4–5.5 applied to (6.59)–(6.61)),
which needs the coupled `N`-player SDE in `ℝⁿ` and propagation of chaos.
-/

namespace BFY.LinearQuadratic

open Matrix MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}

/-- BFY, (6.59), p. 57 [level (a)]: the mean of the other players,
`(N − 1)⁻¹ Σ_{j ≠ i} xʲ`. -/
noncomputable def lq_np_others (x : Fin N → ι → ℝ) (i : Fin N) : ι → ℝ :=
  ((N : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i, x j

/-- BFY, (6.59), p. 57 [level (a)]: the drift of player `i`,
`Axⁱ + Bvⁱ + Ā(N − 1)⁻¹ Σ_{j ≠ i} xʲ`. -/
noncomputable def lq_np_drift (A Abar : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (x : Fin N → ι → ℝ)
    (v : Fin N → κ → ℝ) (i : Fin N) : ι → ℝ :=
  A *ᵥ x i + B *ᵥ v i + Abar *ᵥ lq_np_others x i

/-- BFY, (6.59)–(6.61), p. 57, with (5.1)–(5.2) and (6.1)–(6.3) [level (a)]: **the `N`-player game
is the mean field game data evaluated at the empirical measure of the others.** For `N ≥ 2`, the
first moment of `m⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} δ_{xʲ}` is the mean of the others; consequently the
drift of (6.59) is `g(xⁱ, m⁻ⁱ, vⁱ)` and the running and terminal integrands of (6.61) are
`f(xⁱ, m⁻ⁱ, vⁱ)` and `h(xⁱ, m⁻ⁱ)`. -/
theorem eq_6_61 (hN : 2 ≤ N) (A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (x : Fin N → ι → ℝ) (v : Fin N → κ → ℝ) (i : Fin N) :
    (∫ y, y ∂(((N : ℝ) - 1)⁻¹.toNNReal • ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)))
        = lq_np_others x i ∧
      lq_np_drift A Abar B x v i = lq_g A Abar B (x i) (lq_np_others x i) (v i) ∧
      (1 / 2 : ℝ) * (x i ⬝ᵥ (Q *ᵥ x i) + (x i - S *ᵥ lq_np_others x i) ⬝ᵥ
          (Qbar *ᵥ (x i - S *ᵥ lq_np_others x i)) + v i ⬝ᵥ (R *ᵥ v i)) =
        lq_f Q Qbar S R (x i) (lq_np_others x i) (v i) ∧
      (1 / 2 : ℝ) * (x i ⬝ᵥ (QT *ᵥ x i) + (x i - ST *ᵥ lq_np_others x i) ⬝ᵥ
          (QbarT *ᵥ (x i - ST *ᵥ lq_np_others x i))) =
        lq_h QT QbarT ST (x i) (lq_np_others x i) := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_smul_nnreal_measure, integral_finsetSum_measure]
    · simp only [integral_dirac, lq_np_others, NNReal.smul_def, Real.coe_toNNReal _ hN1]
    · exact fun j _ => integrable_dirac enorm_lt_top
  · simp only [lq_np_drift, lq_g]
    abel
  · simp only [lq_f]
    ring
  · rfl

omit [Fintype ι] in
/-- BFY, (6.59), p. 57 [level (a)]: **the others' means average to the population mean**:
for `N ≥ 2`, `Σᵢ (N − 1)⁻¹ Σ_{j ≠ i} xʲ = Σⱼ xʲ`. -/
theorem lq_np_others_avg (hN : 2 ≤ N) (x : Fin N → ι → ℝ) :
    ∑ i, lq_np_others x i = ∑ j, x j := by
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, x j = (∑ j, x j) - x i := fun i => by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp only [lq_np_others, h1, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  have e : (N : ℝ) • ∑ j, x j - ∑ j, x j = ((N : ℝ) - 1) • ∑ j, x j := by
    rw [sub_smul, one_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ N, e, smul_smul, inv_mul_cancel₀ hN1, one_smul]

/-- BFY, (6.59), p. 57, and (6.7), p. 46 [level (a)]: **the population mean of the drifts.** For
`N ≥ 2`, `N⁻¹ Σᵢ [Axⁱ + Bvⁱ + Ā(N − 1)⁻¹ Σ_{j ≠ i} xʲ] = (A + Ā)x̄ + Bv̄` with `x̄ = N⁻¹ Σ xʲ`,
`v̄ = N⁻¹ Σ vʲ`. -/
theorem eq_6_59_mean (hN : 2 ≤ N) (A Abar : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (x : Fin N → ι → ℝ) (v : Fin N → κ → ℝ) :
    (N : ℝ)⁻¹ • ∑ i, lq_np_drift A Abar B x v i =
      (A + Abar) *ᵥ ((N : ℝ)⁻¹ • ∑ j, x j) + B *ᵥ ((N : ℝ)⁻¹ • ∑ j, v j) := by
  simp only [lq_np_drift, Finset.sum_add_distrib, ← mulVec_sum, lq_np_others_avg hN, add_mulVec,
    mulVec_smul, smul_add]
  abel

end BFY.LinearQuadratic

set_option linter.style.longLine false
#print axioms BFY.LinearQuadratic.lq_f
#print axioms BFY.LinearQuadratic.lq_g
#print axioms BFY.LinearQuadratic.lq_h
#print axioms BFY.LinearQuadratic.lq_H
#print axioms BFY.LinearQuadratic.lq_square
#print axioms BFY.LinearQuadratic.lq_ham
#print axioms BFY.LinearQuadratic.lq_hasDerivAt_line
#print axioms BFY.LinearQuadratic.lq_dHdm
#print axioms BFY.LinearQuadratic.eq_6_23
#print axioms BFY.LinearQuadratic.eq_6_24
#print axioms BFY.LinearQuadratic.lq_u
#print axioms BFY.LinearQuadratic.lq_dot_symm
#print axioms BFY.LinearQuadratic.eq_6_6_grad
#print axioms BFY.LinearQuadratic.eq_6_6_hess
#print axioms BFY.LinearQuadratic.eq_6_6_time
#print axioms BFY.LinearQuadratic.lq_poly_zero
#print axioms BFY.LinearQuadratic.lq_hjbRes
#print axioms BFY.LinearQuadratic.eq_6_9_residual
#print axioms BFY.LinearQuadratic.eq_6_9_iff
#print axioms BFY.LinearQuadratic.eq_6_13_iff
#print axioms BFY.LinearQuadratic.eq_6_14
#print axioms BFY.LinearQuadratic.lq_mfg_hjb_exists
#print axioms BFY.LinearQuadratic.lq_integral_mulVec
#print axioms BFY.LinearQuadratic.eq_6_7
#print axioms BFY.LinearQuadratic.lq_eq_6_7_dirac
#print axioms BFY.LinearQuadratic.lq_quad_deriv
#print axioms BFY.LinearQuadratic.eq_6_15_grad
#print axioms BFY.LinearQuadratic.lq_integrable_mulVec
#print axioms BFY.LinearQuadratic.eq_6_17_mean
#print axioms BFY.LinearQuadratic.eq_6_18_19
#print axioms BFY.LinearQuadratic.eq_6_22
#print axioms BFY.LinearQuadratic.lq_eq_6_17_no_solution
#print axioms BFY.LinearQuadratic.lq_hjbResMFTC
#print axioms BFY.LinearQuadratic.eq_6_29_residual
#print axioms BFY.LinearQuadratic.eq_6_29_iff
#print axioms BFY.LinearQuadratic.eq_6_26_iff
#print axioms BFY.LinearQuadratic.eq_6_34_iff
#print axioms BFY.LinearQuadratic.eq_6_32_grad
#print axioms BFY.LinearQuadratic.eq_6_34_mean
#print axioms BFY.LinearQuadratic.lq_mftc_solvable
#print axioms BFY.LinearQuadratic.lq_mftc_needs_6_9
#print axioms BFY.LinearQuadratic.eq_6_63_drift
#print axioms BFY.LinearQuadratic.lq_cl_sdeCoeff
#print axioms BFY.LinearQuadratic.lq_cl_vol_sdeCoeff
#print axioms BFY.LinearQuadratic.lq_cl_drift
#print axioms BFY.LinearQuadratic.eq_6_63
#print axioms BFY.LinearQuadratic.lq_cl_bmPath
#print axioms BFY.LinearQuadratic.lq_mv_beta
#print axioms BFY.LinearQuadratic.lq_mv_sq
#print axioms BFY.LinearQuadratic.lq_mv_max
#print axioms BFY.LinearQuadratic.lq_mv_vhat
#print axioms BFY.LinearQuadratic.eq_6_45
#print axioms BFY.LinearQuadratic.eq_6_46
#print axioms BFY.LinearQuadratic.lq_mv_deriv_int
#print axioms BFY.LinearQuadratic.lq_mv_cont_int
#print axioms BFY.LinearQuadratic.lq_mv_P
#print axioms BFY.LinearQuadratic.lq_mv_s
#print axioms BFY.LinearQuadratic.lq_mv_rho
#print axioms BFY.LinearQuadratic.lq_mv_u
#print axioms BFY.LinearQuadratic.eq_6_48_residual
#print axioms BFY.LinearQuadratic.eq_6_50
#print axioms BFY.LinearQuadratic.eq_6_48
#print axioms BFY.LinearQuadratic.lq_mv_sP
#print axioms BFY.LinearQuadratic.eq_6_51
#print axioms BFY.LinearQuadratic.lq_mv_q
#print axioms BFY.LinearQuadratic.lq_mv_q_ode
#print axioms BFY.LinearQuadratic.eq_6_52
#print axioms BFY.LinearQuadratic.lq_mv_stray_L
#print axioms BFY.LinearQuadratic.eq_6_53
#print axioms BFY.LinearQuadratic.lq_mv_eq_6_53_printed
#print axioms BFY.LinearQuadratic.lq_mv_depends_x0
#print axioms BFY.LinearQuadratic.eq_6_39
#print axioms BFY.LinearQuadratic.eq_6_41
#print axioms BFY.LinearQuadratic.lq_tc_V
#print axioms BFY.LinearQuadratic.lq_tc_Psi
#print axioms BFY.LinearQuadratic.lq_tc_vhat
#print axioms BFY.LinearQuadratic.lq_tc_bracket
#print axioms BFY.LinearQuadratic.lq_tc_derivs
#print axioms BFY.LinearQuadratic.eq_6_56
#print axioms BFY.LinearQuadratic.eq_6_57_psi
#print axioms BFY.LinearQuadratic.lq_tc_hjb_printed
#print axioms BFY.LinearQuadratic.lq_tc_hjb_zero
#print axioms BFY.LinearQuadratic.lq_tc_residual_rate
#print axioms BFY.LinearQuadratic.lq_tc_eq_6_57_printed
#print axioms BFY.LinearQuadratic.lq_tc_spike_state
#print axioms BFY.LinearQuadratic.eq_6_56_spike
#print axioms BFY.LinearQuadratic.lq_tc_spike_deriv
#print axioms BFY.LinearQuadratic.lq_tc_spike_corrected
#print axioms BFY.LinearQuadratic.lq_tc_spike_printed
#print axioms BFY.LinearQuadratic.lq_np_others
#print axioms BFY.LinearQuadratic.lq_np_drift
#print axioms BFY.LinearQuadratic.eq_6_61
#print axioms BFY.LinearQuadratic.lq_np_others_avg
#print axioms BFY.LinearQuadratic.eq_6_59_mean
