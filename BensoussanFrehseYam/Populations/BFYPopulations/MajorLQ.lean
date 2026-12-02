/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYLinearQuadratic.MFG

/-!
# The major player, linear quadratic case: Hamiltonians, the Riccati reduction and the mean
(BFY §8.3.2, (8.60)–(8.74), (8.80), pp. 82–86)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.3.2, pp. 82–86, at level (a) as
coefficient algebra. The population law `m` enters only through its mean `z = ∫ ξ m(ξ) dξ`, so
the data are functions of `z`; derivatives in `m` are derivatives along `z + θw`, `w = ∫ ξ m̃`.

* **The data** (8.60)–(8.63) (`pop_LQData`, `pop_f0`, `pop_g0`, `pop_f`, `pop_g`), with the tracking
  errors `x₀ − H₀z − γ₀` and `x − Hx₀ − H̄z − γ` (`pop_e0`, `pop_e`); `N₀ = B₀R₀⁻¹B₀ᵀ`,
  `N = BR⁻¹Bᵀ` (`pop_N0`, `pop_N`).
* **The Hamiltonians** (8.64)–(8.69): for `R₀, R ≻ 0`, `v̂₀ = −R₀⁻¹B₀ᵀp` and `v̂ = −R⁻¹Bᵀq`
  minimise the Lagrangians, with minima `H₀`, `H` and drifts `G₀`, `G` (`eq_8_65`, `eq_8_68`).
* **The derivatives of p. 84–85** as directional derivatives: `H₀,ₓ₀`, `∂H₀/∂m`, `G_{x₀} = Γ`,
  `∂G/∂m(ξ) = Fξ`, `G_q = −BR⁻¹Bᵀ`, `H_{x₀}`, `∂H/∂m` (`eq_8_84_H0x0`, `eq_8_84_H0m`, `eq_8_85_Gx0`,
  `eq_8_85_Gm`, `eq_8_85_Gq`, `eq_8_85_Hx0`, `eq_8_85_Hm`); the functional form `∂/∂m(ξ) = ξᵀ(…)`
  against a perturbation `m̃` supported on finitely many points (`pop_dm_points`).
* **(8.45), corrected**: the linearisation of `G(x, x₀, m, Du)` in `Du` is `G_q Dũ`
  (`eq_8_85_Gq`); the printed `G·Dũ` differs (`pop_eq_8_45_printed`).
* **The ansatz (8.70) and (8.71)–(8.73)**: the drift part of the HJB residual of
  `u = ½xᵀPx + xᵀr + s` is a quadratic polynomial in `x` with the coefficients of (8.71), (8.72),
  (8.73) (`eq_8_70_residual`), and vanishes identically iff they vanish (`eq_8_70_iff`); the
  Riccati equation (8.71) has a unique symmetric `P ⪰ 0` (`eq_8_71`, from
  `BFY.RiccatiODE.ric_eq_8_71`), and (8.72)–(8.73) have solutions for continuous `x₀(·)`, `z(·)`
  (`eq_8_72_exists`, `eq_8_73_exists`).
* **(8.74)**: the mean of the closed-loop drift (`eq_8_74`).
* **(8.80)**: the optimal controls (`eq_8_80`).

With a common noise (`σ₀ ≠ 0`) `x₀`, `z`, `r`, `s` are random and (8.72)–(8.73) are backward SDEs
whose `dw₀` coefficients `K_l`, `k_l` are matched by definition; the identities here are those of
the `dt` coefficients, and existence is proved for the deterministic case `σ₀ = 0`.
-/

namespace BFY.Populations

open Set Matrix MeasureTheory

/-- BFY, (8.60)–(8.63), pp. 82–83 [level (a)]: the data of the linear quadratic major-player
model: the major player's `A₀, B₀, F₀, Q₀, H₀, γ₀, R₀` and the representative agent's
`A, Γ (Gam), B, F, Q, H (Hm), H̄ (Hb), γ, R`. -/
structure pop_LQData (ι0 δ0 ι δ : Type*) where
  /-- major player: state matrix -/
  A0 : Matrix ι0 ι0 ℝ
  /-- major player: control matrix -/
  B0 : Matrix ι0 δ0 ℝ
  /-- major player: mean field coefficient -/
  F0 : Matrix ι0 ι ℝ
  /-- major player: state cost -/
  Q0 : Matrix ι0 ι0 ℝ
  /-- major player: tracking of the mean -/
  H0 : Matrix ι0 ι ℝ
  /-- major player: tracking offset -/
  γ0 : ι0 → ℝ
  /-- major player: control cost -/
  R0 : Matrix δ0 δ0 ℝ
  /-- representative agent: state matrix -/
  A : Matrix ι ι ℝ
  /-- representative agent: coefficient of the major player's state `Γ` -/
  Gam : Matrix ι ι0 ℝ
  /-- representative agent: control matrix -/
  B : Matrix ι δ ℝ
  /-- representative agent: mean field coefficient -/
  F : Matrix ι ι ℝ
  /-- representative agent: state cost -/
  Q : Matrix ι ι ℝ
  /-- representative agent: tracking of the major player `H` -/
  Hm : Matrix ι ι0 ℝ
  /-- representative agent: tracking of the mean `H̄` -/
  Hb : Matrix ι ι ℝ
  /-- representative agent: tracking offset -/
  γ : ι → ℝ
  /-- representative agent: control cost -/
  R : Matrix δ δ ℝ

variable {ι0 δ0 ι δ : Type*} [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ]

variable [DecidableEq δ0] [DecidableEq δ]

/-- `N₀ = B₀R₀⁻¹B₀ᵀ`. -/
noncomputable def pop_N0 (D : pop_LQData ι0 δ0 ι δ) : Matrix ι0 ι0 ℝ := D.B0 * D.R0⁻¹ * D.B0ᵀ

/-- `N = BR⁻¹Bᵀ`. -/
noncomputable def pop_N (D : pop_LQData ι0 δ0 ι δ) : Matrix ι ι ℝ := D.B * D.R⁻¹ * D.Bᵀ

/-- The major player's tracking error `x₀ − H₀z − γ₀`. -/
def pop_e0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) : ι0 → ℝ :=
  x0 - D.H0 *ᵥ z - D.γ0

/-- The representative agent's tracking error `x − Hx₀ − H̄z − γ`. -/
def pop_e (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ) : ι → ℝ :=
  x - D.Hm *ᵥ x0 - D.Hb *ᵥ z - D.γ

/-- BFY, (8.61), p. 82 [level (a)]: the major player's running cost
`f₀ = ½[(x₀ − H₀z − γ₀)ᵀQ₀(x₀ − H₀z − γ₀) + v₀ᵀR₀v₀]`, `z = ∫ ξ m(ξ) dξ`. -/
noncomputable def pop_f0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) (v0 : δ0 → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (pop_e0 D x0 z ⬝ᵥ (D.Q0 *ᵥ pop_e0 D x0 z) + v0 ⬝ᵥ (D.R0 *ᵥ v0))

/-- BFY, (8.60), p. 82 [level (a)]: the major player's drift `g₀ = A₀x₀ + B₀v₀ + F₀z`. -/
def pop_g0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) (v0 : δ0 → ℝ) : ι0 → ℝ :=
  D.A0 *ᵥ x0 + D.B0 *ᵥ v0 + D.F0 *ᵥ z

/-- BFY, (8.63), p. 83 [level (a)]: the representative agent's running cost
`f = ½[(x − Hx₀ − H̄z − γ)ᵀQ(x − Hx₀ − H̄z − γ) + vᵀRv]`. -/
noncomputable def pop_f (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (v : δ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (pop_e D x x0 z ⬝ᵥ (D.Q *ᵥ pop_e D x x0 z) + v ⬝ᵥ (D.R *ᵥ v))

/-- BFY, (8.62), p. 82 [level (a)]: the representative agent's drift `g = Ax + Γx₀ + Bv + Fz`. -/
def pop_g (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ) (v : δ → ℝ) :
    ι → ℝ :=
  D.A *ᵥ x + D.Gam *ᵥ x0 + D.B *ᵥ v + D.F *ᵥ z

/-- BFY, (8.65), p. 83 [level (a)]: the major player's Hamiltonian
`H₀ = ½(x₀ − H₀z − γ₀)ᵀQ₀(x₀ − H₀z − γ₀) + p·(A₀x₀ + F₀z) − ½pᵀB₀R₀⁻¹B₀ᵀp`. -/
noncomputable def pop_H0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) (p : ι0 → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (pop_e0 D x0 z ⬝ᵥ (D.Q0 *ᵥ pop_e0 D x0 z)) + p ⬝ᵥ (D.A0 *ᵥ x0 + D.F0 *ᵥ z)
    - (1 / 2 : ℝ) * (p ⬝ᵥ (pop_N0 D *ᵥ p))

/-- BFY, (8.66), p. 83 [level (a)]: `G₀ = A₀x₀ + F₀z − B₀R₀⁻¹B₀ᵀp`. -/
noncomputable def pop_G0 (D : pop_LQData ι0 δ0 ι δ) (x0 : ι0 → ℝ) (z : ι → ℝ) (p : ι0 → ℝ) :
    ι0 → ℝ :=
  D.A0 *ᵥ x0 + D.F0 *ᵥ z - pop_N0 D *ᵥ p

/-- BFY, (8.68), p. 83 [level (a)]: the representative agent's Hamiltonian
`H = ½(x − Hx₀ − H̄z − γ)ᵀQ(x − Hx₀ − H̄z − γ) + q·(Ax + Γx₀ + Fz) − ½qᵀBR⁻¹Bᵀq`. -/
noncomputable def pop_H (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q : ι → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (pop_e D x x0 z ⬝ᵥ (D.Q *ᵥ pop_e D x x0 z))
    + q ⬝ᵥ (D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z) - (1 / 2 : ℝ) * (q ⬝ᵥ (pop_N D *ᵥ q))

/-- BFY, (8.69), p. 83 [level (a)]: `G = Ax + Γx₀ + Fz − BR⁻¹Bᵀq`. -/
noncomputable def pop_G (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q : ι → ℝ) :
    ι → ℝ :=
  D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z - pop_N D *ᵥ q

omit [Fintype ι0] [Fintype ι] in
/-- Completing the square in a control: for `R ≻ 0`, `½vᵀRv + q·Bv` is
`½(v − v̂)ᵀR(v − v̂) − ½qᵀBR⁻¹Bᵀq` with `v̂ = −R⁻¹Bᵀq`. -/
theorem pop_square {κ ε : Type*} [Fintype κ] [Fintype ε] [DecidableEq ε] (B : Matrix κ ε ℝ)
    {R : Matrix ε ε ℝ} (hR : R.PosDef) (q : κ → ℝ) (v : ε → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) + q ⬝ᵥ (B *ᵥ v) =
      (1 / 2 : ℝ) * ((v + R⁻¹ *ᵥ (Bᵀ *ᵥ q)) ⬝ᵥ (R *ᵥ (v + R⁻¹ *ᵥ (Bᵀ *ᵥ q))))
        - (1 / 2 : ℝ) * (q ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ q)) := by
  have hRs := BFY.RiccatiODE.ric_transpose_of_isHermitian hR.isHermitian
  have hRu := BFY.RiccatiODE.ric_isUnit_det hR
  have hN : q ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ q) = (Bᵀ *ᵥ q) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, BFY.RiccatiODE.ric_dot_mulVec_rect]
  rw [hN]
  exact BFY.LinearQuadratic.lq_square B hRs hRu q v

omit [Fintype ι0] [Fintype ι] in
/-- The minimum of `½(v − v̂)ᵀR(v − v̂)` is at `v = v̂`. -/
theorem pop_square_nonneg {ε : Type*} [Fintype ε] {R : Matrix ε ε ℝ}
    (hR : R.PosDef) (w : ε → ℝ) : 0 ≤ (1 / 2 : ℝ) * (w ⬝ᵥ (R *ᵥ w)) := by
  have := hR.posSemidef.dotProduct_mulVec_nonneg w
  simp only [star_trivial] at this
  positivity

omit [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.64)–(8.66), p. 83 [level (a)]: **the major player's Hamiltonian.** For `R₀ ≻ 0`,
`v̂₀ = −R₀⁻¹B₀ᵀp` minimises `f₀(x₀, m, v₀) + p·g₀(x₀, m, v₀)`, the minimum is `H₀(x₀, m, p)` and
`g₀(x₀, m, v̂₀) = G₀(x₀, m, p)`. -/
theorem eq_8_65 (D : pop_LQData ι0 δ0 ι δ) (hR0 : D.R0.PosDef) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) :
    (∀ v0, pop_f0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))) + p ⬝ᵥ pop_g0 D x0 z (-(D.R0⁻¹ *ᵥ
        (D.B0ᵀ *ᵥ p))) ≤ pop_f0 D x0 z v0 + p ⬝ᵥ pop_g0 D x0 z v0) ∧
      pop_f0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))) + p ⬝ᵥ pop_g0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p)))
        = pop_H0 D x0 z p ∧
      pop_g0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))) = pop_G0 D x0 z p := by
  have key : ∀ v0, pop_f0 D x0 z v0 + p ⬝ᵥ pop_g0 D x0 z v0 =
      (1 / 2 : ℝ) * ((v0 + D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p)) ⬝ᵥ (D.R0 *ᵥ (v0 + D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))))
        + pop_H0 D x0 z p := fun v0 => by
    have hs := pop_square D.B0 hR0 p v0
    simp only [pop_f0, pop_g0, pop_H0, pop_N0, dotProduct_add]
    linarith
  have hzero : -(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p)) + D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p) = 0 := neg_add_cancel _
  refine ⟨fun v0 => ?_, ?_, ?_⟩
  · rw [key, key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
    linarith [pop_square_nonneg hR0 (v0 + D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))]
  · rw [key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
  · simp only [pop_g0, pop_G0, pop_N0, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
    abel

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.67)–(8.69), p. 83 [level (a)]: **the representative agent's Hamiltonian.** For
`R ≻ 0`, `v̂ = −R⁻¹Bᵀq` minimises `f(x, x₀, m, v) + q·g(x, x₀, m, v)`, the minimum is
`H(x, x₀, m, q)` and `g(x, x₀, m, v̂) = G(x, x₀, m, q)`. -/
theorem eq_8_68 (D : pop_LQData ι0 δ0 ι δ) (hR : D.R.PosDef) (x : ι → ℝ) (x0 : ι0 → ℝ)
    (z q : ι → ℝ) :
    (∀ v, pop_f D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))) + q ⬝ᵥ pop_g D x x0 z (-(D.R⁻¹ *ᵥ
        (D.Bᵀ *ᵥ q))) ≤ pop_f D x x0 z v + q ⬝ᵥ pop_g D x x0 z v) ∧
      pop_f D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))) + q ⬝ᵥ pop_g D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q)))
        = pop_H D x x0 z q ∧
      pop_g D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))) = pop_G D x x0 z q := by
  have key : ∀ v, pop_f D x x0 z v + q ⬝ᵥ pop_g D x x0 z v =
      (1 / 2 : ℝ) * ((v + D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q)) ⬝ᵥ (D.R *ᵥ (v + D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))))
        + pop_H D x x0 z q := fun v => by
    have hs := pop_square D.B hR q v
    simp only [pop_f, pop_g, pop_H, pop_N, dotProduct_add]
    linarith
  have hzero : -(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q)) + D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q) = 0 := neg_add_cancel _
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [key, key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
    linarith [pop_square_nonneg hR (v + D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ q))]
  · rw [key, hzero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
  · simp only [pop_g, pop_G, pop_N, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
    abel

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- The derivative at `0` of `θ ↦ ½(u + θe)ᵀS(u + θe) + L(θ)` is `(Su)·e + L'(0)` (`S`
symmetric). -/
theorem pop_quad_line {κ : Type*} [Fintype κ] {S : Matrix κ κ ℝ} (hS : Sᵀ = S) (u e : κ → ℝ)
    {L : ℝ → ℝ} {L' : ℝ} (hL : HasDerivAt L L' 0) :
    HasDerivAt (fun θ : ℝ => (1 / 2 : ℝ) * ((u + θ • e) ⬝ᵥ (S *ᵥ (u + θ • e))) + L θ)
      ((S *ᵥ u) ⬝ᵥ e + L') 0 := by
  have h := ((BFY.LinearQuadratic.lq_quad_deriv hS u e).const_mul (1 / 2 : ℝ)).add hL
  refine h.congr_deriv ?_
  ring

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- The derivative at `0` of the affine function `θ ↦ a + θb`. -/
theorem pop_affine_line (a b : ℝ) : HasDerivAt (fun θ : ℝ => a + θ * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

omit [Fintype δ] [DecidableEq δ] in
/-- BFY, p. 84 [level (a)]: **`H₀,ₓ₀ = Q₀(x₀ − H₀∫ξm − γ₀) + A₀ᵀp`** (for `Q₀` symmetric), as the
derivative along every direction `y`. -/
theorem eq_8_84_H0x0 (D : pop_LQData ι0 δ0 ι δ) (hQ0 : D.Q0ᵀ = D.Q0) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p y : ι0 → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_H0 D (x0 + θ • y) z p)
      ((D.Q0 *ᵥ pop_e0 D x0 z + D.A0ᵀ *ᵥ p) ⬝ᵥ y) 0 := by
  have hf : (fun θ : ℝ => pop_H0 D (x0 + θ • y) z p) = fun θ =>
      (1 / 2 : ℝ) * ((pop_e0 D x0 z + θ • y) ⬝ᵥ (D.Q0 *ᵥ (pop_e0 D x0 z + θ • y)))
        + ((p ⬝ᵥ (D.A0 *ᵥ x0 + D.F0 *ᵥ z) - (1 / 2 : ℝ) * (p ⬝ᵥ (pop_N0 D *ᵥ p)))
          + θ * (p ⬝ᵥ (D.A0 *ᵥ y))) := by
    funext θ
    have he : pop_e0 D (x0 + θ • y) z = pop_e0 D x0 z + θ • y := by
      simp only [pop_e0]
      abel
    simp only [pop_H0, he, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hf]
  refine (pop_quad_line hQ0 _ _ (pop_affine_line _ _)).congr_deriv ?_
  rw [add_dotProduct, BFY.RiccatiODE.ric_dot_mulVec_rect D.A0 p y]

omit [Fintype δ] [DecidableEq δ] in
/-- BFY, p. 84 [level (a)]: **`∂H₀/∂m(ξ) = ξᵀ[−H₀ᵀQ₀(x₀ − H₀∫ηm − γ₀) + F₀ᵀp]`**: moving the
mean of `m` along `w` (as `m + θm̃` with `∫ξm̃ = w` does), `H₀` has derivative
`(−H₀ᵀQ₀(x₀ − H₀z − γ₀) + F₀ᵀp)·w` (for `Q₀` symmetric). -/
theorem eq_8_84_H0m (D : pop_LQData ι0 δ0 ι δ) (hQ0 : D.Q0ᵀ = D.Q0) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) (w : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_H0 D x0 (z + θ • w) p)
      ((-(D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D x0 z)) + D.F0ᵀ *ᵥ p) ⬝ᵥ w) 0 := by
  have hf : (fun θ : ℝ => pop_H0 D x0 (z + θ • w) p) = fun θ =>
      (1 / 2 : ℝ) * ((pop_e0 D x0 z + θ • (-(D.H0 *ᵥ w))) ⬝ᵥ
          (D.Q0 *ᵥ (pop_e0 D x0 z + θ • (-(D.H0 *ᵥ w)))))
        + ((p ⬝ᵥ (D.A0 *ᵥ x0 + D.F0 *ᵥ z) - (1 / 2 : ℝ) * (p ⬝ᵥ (pop_N0 D *ᵥ p)))
          + θ * (p ⬝ᵥ (D.F0 *ᵥ w))) := by
    funext θ
    have he : pop_e0 D x0 (z + θ • w) = pop_e0 D x0 z + θ • (-(D.H0 *ᵥ w)) := by
      simp only [pop_e0, mulVec_add, mulVec_smul, smul_neg]
      abel
    simp only [pop_H0, he, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hf]
  refine (pop_quad_line hQ0 _ _ (pop_affine_line _ _)).congr_deriv ?_
  rw [add_dotProduct, neg_dotProduct, dotProduct_neg, BFY.RiccatiODE.ric_dot_mulVec_rect D.H0,
    BFY.RiccatiODE.ric_dot_mulVec_rect D.F0]

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)]: **`G_{x₀} = Γ`**. -/
theorem eq_8_85_Gx0 (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q : ι → ℝ)
    (y : ι0 → ℝ) : HasDerivAt (fun θ : ℝ => pop_G D x (x0 + θ • y) z q) (D.Gam *ᵥ y) 0 := by
  have hf : (fun θ : ℝ => pop_G D x (x0 + θ • y) z q) =
      fun θ => pop_G D x x0 z q + θ • (D.Gam *ᵥ y) := by
    funext θ
    simp only [pop_G, mulVec_add, mulVec_smul]
    abel
  rw [hf]
  exact BFY.LinearQuadratic.lq_hasDerivAt_line _ _ 0

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)]: **`∂G/∂m(ξ) = Fξ`**: moving the mean along `w`, `G` moves at
rate `Fw`. -/
theorem eq_8_85_Gm (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q w : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_G D x x0 (z + θ • w) q) (D.F *ᵥ w) 0 := by
  have hf : (fun θ : ℝ => pop_G D x x0 (z + θ • w) q) =
      fun θ => pop_G D x x0 z q + θ • (D.F *ᵥ w) := by
    funext θ
    simp only [pop_G, mulVec_add, mulVec_smul]
    abel
  rw [hf]
  exact BFY.LinearQuadratic.lq_hasDerivAt_line _ _ 0

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)], and (8.45), (8.49), (8.53): **`G_q = −BR⁻¹Bᵀ`**: the linearisation of
`G(x, x₀, m, Du)` in `Du` along `Dũ` is `G_q Dũ = −BR⁻¹BᵀDũ`. -/
theorem eq_8_85_Gq (D : pop_LQData ι0 δ0 ι δ) (x : ι → ℝ) (x0 : ι0 → ℝ) (z q y : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_G D x x0 z (q + θ • y)) (-(pop_N D *ᵥ y)) 0 := by
  have hf : (fun θ : ℝ => pop_G D x x0 z (q + θ • y)) =
      fun θ => pop_G D x x0 z q + θ • (-(pop_N D *ᵥ y)) := by
    funext θ
    simp only [pop_G, mulVec_add, mulVec_smul, smul_neg]
    abel
  rw [hf]
  exact BFY.LinearQuadratic.lq_hasDerivAt_line _ _ 0

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)]: **`H_{x₀} = −HᵀQ(x − Hx₀ − H̄∫ξm − γ) + Γᵀq`** (for `Q` symmetric). -/
theorem eq_8_85_Hx0 (D : pop_LQData ι0 δ0 ι δ) (hQ : D.Qᵀ = D.Q) (x : ι → ℝ) (x0 : ι0 → ℝ)
    (z q : ι → ℝ) (y : ι0 → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_H D x (x0 + θ • y) z q)
      ((-(D.Hmᵀ *ᵥ (D.Q *ᵥ pop_e D x x0 z)) + D.Gamᵀ *ᵥ q) ⬝ᵥ y) 0 := by
  have hf : (fun θ : ℝ => pop_H D x (x0 + θ • y) z q) = fun θ =>
      (1 / 2 : ℝ) * ((pop_e D x x0 z + θ • (-(D.Hm *ᵥ y))) ⬝ᵥ
          (D.Q *ᵥ (pop_e D x x0 z + θ • (-(D.Hm *ᵥ y)))))
        + ((q ⬝ᵥ (D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z) - (1 / 2 : ℝ) * (q ⬝ᵥ (pop_N D *ᵥ q)))
          + θ * (q ⬝ᵥ (D.Gam *ᵥ y))) := by
    funext θ
    have he : pop_e D x (x0 + θ • y) z = pop_e D x x0 z + θ • (-(D.Hm *ᵥ y)) := by
      simp only [pop_e, mulVec_add, mulVec_smul, smul_neg]
      abel
    simp only [pop_H, he, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hf]
  refine (pop_quad_line hQ _ _ (pop_affine_line _ _)).congr_deriv ?_
  rw [add_dotProduct, neg_dotProduct, dotProduct_neg, BFY.RiccatiODE.ric_dot_mulVec_rect D.Hm,
    BFY.RiccatiODE.ric_dot_mulVec_rect D.Gam]

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, p. 85 [level (a)]: **`∂H/∂m(ξ) = ξᵀ[−H̄ᵀQ(x − Hx₀ − H̄∫um − γ) + Fᵀq]`**: moving the mean
along `w`, `H` has derivative `(−H̄ᵀQ(x − Hx₀ − H̄z − γ) + Fᵀq)·w` (for `Q` symmetric). -/
theorem eq_8_85_Hm (D : pop_LQData ι0 δ0 ι δ) (hQ : D.Qᵀ = D.Q) (x : ι → ℝ) (x0 : ι0 → ℝ)
    (z q w : ι → ℝ) :
    HasDerivAt (fun θ : ℝ => pop_H D x x0 (z + θ • w) q)
      ((-(D.Hbᵀ *ᵥ (D.Q *ᵥ pop_e D x x0 z)) + D.Fᵀ *ᵥ q) ⬝ᵥ w) 0 := by
  have hf : (fun θ : ℝ => pop_H D x x0 (z + θ • w) q) = fun θ =>
      (1 / 2 : ℝ) * ((pop_e D x x0 z + θ • (-(D.Hb *ᵥ w))) ⬝ᵥ
          (D.Q *ᵥ (pop_e D x x0 z + θ • (-(D.Hb *ᵥ w)))))
        + ((q ⬝ᵥ (D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z) - (1 / 2 : ℝ) * (q ⬝ᵥ (pop_N D *ᵥ q)))
          + θ * (q ⬝ᵥ (D.F *ᵥ w))) := by
    funext θ
    have he : pop_e D x x0 (z + θ • w) = pop_e D x x0 z + θ • (-(D.Hb *ᵥ w)) := by
      simp only [pop_e, mulVec_add, mulVec_smul, smul_neg]
      abel
    simp only [pop_H, he, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hf]
  refine (pop_quad_line hQ _ _ (pop_affine_line _ _)).congr_deriv ?_
  rw [add_dotProduct, neg_dotProduct, dotProduct_neg, BFY.RiccatiODE.ric_dot_mulVec_rect D.Hb,
    BFY.RiccatiODE.ric_dot_mulVec_rect D.F]

omit [Fintype ι0] [Fintype δ0] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- BFY, pp. 84–85 [level (a)]: **the functional form `∂Φ/∂m(ξ) = ξᵀg`.** If `Φ` depends on `m`
through its mean and has derivative `g·w` along every `w`, then for a perturbation `m̃` with
masses `m̃ₛ` at finitely many points `ξₛ` (mean `w = Σₛ m̃ₛξₛ`) the derivative is
`Σₛ m̃ₛ ξₛᵀg = ∫ ξᵀg m̃(dξ)`. -/
theorem pop_dm_points {S : Type*} [Fintype S] {Φ : (ι → ℝ) → ℝ} {z g : ι → ℝ}
    (hΦ : ∀ w, HasDerivAt (fun θ : ℝ => Φ (z + θ • w)) (g ⬝ᵥ w) 0) (mt : S → ℝ)
    (ξ : S → ι → ℝ) :
    HasDerivAt (fun θ : ℝ => Φ (z + θ • ∑ s, mt s • ξ s)) (∑ s, mt s * (ξ s ⬝ᵥ g)) 0 := by
  refine (hΦ _).congr_deriv ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]

/-- BFY, (8.45), p. 78 [level (a)]: **the printed last term of (8.45) is wrong.** The
linearisation of `G(x, x₀, m, Du)` in `Du` along `Dũ` is `G_q Dũ` (`eq_8_85_Gq`), not the printed
`G·Dũ` (a scalar where a vector is needed; for `n = 1` the two differ): in the scalar model with
`A = R = 1` and all other data `0`, at `x = 1` and `Dũ = 1`, `G_q Dũ = 0` and `G·Dũ = 1`. -/
theorem pop_eq_8_45_printed :
    ∃ (D : pop_LQData Unit Unit Unit Unit) (x z q y : Unit → ℝ) (x0 : Unit → ℝ),
      HasDerivAt (fun θ : ℝ => pop_G D x x0 z (q + θ • y)) (-(pop_N D *ᵥ y)) 0 ∧
        -(pop_N D *ᵥ y) ≠ fun _ => pop_G D x x0 z q ⬝ᵥ y := by
  let D : pop_LQData Unit Unit Unit Unit :=
    { A0 := 0, B0 := 0, F0 := 0, Q0 := 0, H0 := 0, γ0 := 0, R0 := 1, A := 1, Gam := 0, B := 0,
      F := 0, Q := 0, Hm := 0, Hb := 0, γ := 0, R := 1 }
  refine ⟨D, fun _ => 1, 0, 0, fun _ => 1, 0, eq_8_85_Gq D _ _ _ _ _, fun h => ?_⟩
  have := congrFun h ()
  simp [D, pop_N, pop_G, dotProduct] at this

/-- BFY, (8.70)–(8.73), pp. 83–84 [level (a)]: the drift part of the residual of the stochastic HJB
equation (8.39) at `x` for a function with time drift `u_t`, gradient `Du = Px + r` and Hessian
`P`: `−u_t − tr aD²u − H(x, x₀, m, Du)`. -/
noncomputable def pop_hjbRes (D : pop_LQData ι0 δ0 ι δ) (a P : Matrix ι ι ℝ) (r : ι → ℝ)
    (x0 : ι0 → ℝ) (z x : ι → ℝ) (ut : ℝ) : ℝ :=
  -ut - trace (a * P) - pop_H D x x0 z (P *ᵥ x + r)

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.70)–(8.73), pp. 83–84 [level (a)]: **the HJB residual of the ansatz
`u = ½xᵀPx + xᵀr + s` is a quadratic polynomial in `x`.** For `P`, `N = BR⁻¹Bᵀ`, `Q` symmetric and
drifts `Ṗ`, `ṙ`, `ṡ` (the `dt` coefficients of `dP`, `dr`, `ds`), the residual is
`−½xᵀE₁x − xᵀE₂ − E₃` with `E₁ = Ṗ + PA + AᵀP − PNP + Q` (8.71),
`E₂ = ṙ + (Aᵀ − PN)r + (PF − QH̄)z + (PΓ − QH)x₀ − Qγ` (8.72) and
`E₃ = ṡ + tr aP + r·(Fz + Γx₀) − ½rᵀNr + ½(Hx₀ + H̄z + γ)ᵀQ(Hx₀ + H̄z + γ)` (8.73). -/
theorem eq_8_70_residual (D : pop_LQData ι0 δ0 ι δ) {a P : Matrix ι ι ℝ} (hP : Pᵀ = P)
    (hN : (pop_N D)ᵀ = pop_N D) (hQ : D.Qᵀ = D.Q) (Pd : Matrix ι ι ℝ) (r rd : ι → ℝ)
    (x0 : ι0 → ℝ) (z : ι → ℝ) (sd : ℝ) (x : ι → ℝ) :
    pop_hjbRes D a P r x0 z x ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ rd + sd) =
      -((1 / 2 : ℝ) * (x ⬝ᵥ ((Pd + P * D.A + D.Aᵀ * P - P * pop_N D * P + D.Q) *ᵥ x)))
        - x ⬝ᵥ (rd + (D.Aᵀ - P * pop_N D) *ᵥ r + (P * D.F - D.Q * D.Hb) *ᵥ z
          + (P * D.Gam - D.Q * D.Hm) *ᵥ x0 - D.Q *ᵥ D.γ)
        - (sd + trace (a * P) + r ⬝ᵥ (D.F *ᵥ z + D.Gam *ᵥ x0)
          - (1 / 2 : ℝ) * (r ⬝ᵥ (pop_N D *ᵥ r))
          + (1 / 2 : ℝ) * ((D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ) ⬝ᵥ
            (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ)))) := by
  set N := pop_N D
  set c := D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ with hc
  set d := D.Gam *ᵥ x0 + D.F *ᵥ z with hd
  have he : pop_e D x x0 z = x - c := by
    simp only [pop_e, hc]
    abel
  have F1 : (P *ᵥ x + r) ⬝ᵥ (N *ᵥ (P *ᵥ x + r)) = x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x)))
      + 2 * (x ⬝ᵥ (P *ᵥ (N *ᵥ r))) + r ⬝ᵥ (N *ᵥ r) := by
    have a1 : (P *ᵥ x) ⬝ᵥ (N *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x))) :=
      BFY.LinearQuadratic.lq_dot_symm hP _ _
    have a2 : (P *ᵥ x) ⬝ᵥ (N *ᵥ r) = x ⬝ᵥ (P *ᵥ (N *ᵥ r)) := BFY.LinearQuadratic.lq_dot_symm hP _ _
    have a3 : r ⬝ᵥ (N *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (N *ᵥ r)) := by
      rw [BFY.RiccatiODE.ric_dot_mulVec_symm hN, BFY.RiccatiODE.ric_dot_mulVec_symm hP,
        dotProduct_comm]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, a1, a2, a3]
    ring
  have F2 : (P *ᵥ x + r) ⬝ᵥ (D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z) = x ⬝ᵥ (P *ᵥ (D.A *ᵥ x))
      + x ⬝ᵥ (P *ᵥ d) + x ⬝ᵥ (D.Aᵀ *ᵥ r) + r ⬝ᵥ d := by
    have hrw : D.A *ᵥ x + D.Gam *ᵥ x0 + D.F *ᵥ z = D.A *ᵥ x + d := by rw [hd]; abel
    rw [hrw]
    simp only [dotProduct_add, add_dotProduct]
    rw [BFY.LinearQuadratic.lq_dot_symm hP, BFY.LinearQuadratic.lq_dot_symm hP,
      BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm r (D.A *ᵥ x)]
    ring
  have F3 : (x - c) ⬝ᵥ (D.Q *ᵥ (x - c)) = x ⬝ᵥ (D.Q *ᵥ x)
      - 2 * (x ⬝ᵥ (D.Q *ᵥ c)) + c ⬝ᵥ (D.Q *ᵥ c) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [dotProduct_comm c (D.Q *ᵥ x), BFY.LinearQuadratic.lq_dot_symm hQ]
    ring
  have F4 : x ⬝ᵥ ((Pd + P * D.A + D.Aᵀ * P - P * N * P + D.Q) *ᵥ x) = x ⬝ᵥ (Pd *ᵥ x)
      + 2 * (x ⬝ᵥ (P *ᵥ (D.A *ᵥ x))) - x ⬝ᵥ (P *ᵥ (N *ᵥ (P *ᵥ x))) + x ⬝ᵥ (D.Q *ᵥ x) := by
    simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_sub]
    rw [BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm (D.A *ᵥ x),
      BFY.LinearQuadratic.lq_dot_symm hP]
    ring
  have F5 : x ⬝ᵥ (rd + (D.Aᵀ - P * N) *ᵥ r + (P * D.F - D.Q * D.Hb) *ᵥ z
      + (P * D.Gam - D.Q * D.Hm) *ᵥ x0 - D.Q *ᵥ D.γ) = x ⬝ᵥ rd + x ⬝ᵥ (D.Aᵀ *ᵥ r)
      - x ⬝ᵥ (P *ᵥ (N *ᵥ r)) + x ⬝ᵥ (P *ᵥ d) - x ⬝ᵥ (D.Q *ᵥ c) := by
    simp only [hc, hd, sub_mulVec, ← mulVec_mulVec, mulVec_add, dotProduct_add, dotProduct_sub]
    ring
  have F6 : r ⬝ᵥ (D.F *ᵥ z + D.Gam *ᵥ x0) = r ⬝ᵥ d := by rw [hd, add_comm]
  simp only [pop_hjbRes, pop_H, he]
  rw [F1, F2, F3, F4, F5, F6]
  ring

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.70)–(8.73), pp. 83–84 [level (a)]: **the ansatz solves the drift part of (8.39) for
all `x` iff (8.71), (8.72) and (8.73) hold** (for `P`, `Ṗ`, `N`, `Q` symmetric). -/
theorem eq_8_70_iff (D : pop_LQData ι0 δ0 ι δ) {a P Pd : Matrix ι ι ℝ} (hP : Pᵀ = P)
    (hPd : Pdᵀ = Pd) (hN : (pop_N D)ᵀ = pop_N D) (hQ : D.Qᵀ = D.Q) (r rd : ι → ℝ)
    (x0 : ι0 → ℝ) (z : ι → ℝ) (sd : ℝ) :
    (∀ x, pop_hjbRes D a P r x0 z x ((1 / 2 : ℝ) * (x ⬝ᵥ (Pd *ᵥ x)) + x ⬝ᵥ rd + sd) = 0) ↔
      (Pd + P * D.A + D.Aᵀ * P - P * pop_N D * P + D.Q = 0 ∧
        rd + (D.Aᵀ - P * pop_N D) *ᵥ r + (P * D.F - D.Q * D.Hb) *ᵥ z
          + (P * D.Gam - D.Q * D.Hm) *ᵥ x0 - D.Q *ᵥ D.γ = 0 ∧
        sd + trace (a * P) + r ⬝ᵥ (D.F *ᵥ z + D.Gam *ᵥ x0)
          - (1 / 2 : ℝ) * (r ⬝ᵥ (pop_N D *ᵥ r))
          + (1 / 2 : ℝ) * ((D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ) ⬝ᵥ
            (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ))) = 0) := by
  have hE : (Pd + P * D.A + D.Aᵀ * P - P * pop_N D * P + D.Q)ᵀ =
      Pd + P * D.A + D.Aᵀ * P - P * pop_N D * P + D.Q := by
    simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose, hP, hPd, hN,
      hQ, Matrix.mul_assoc]
    abel
  constructor
  · intro h
    refine BFY.LinearQuadratic.lq_poly_zero hE fun x => ?_
    have := h x
    rw [eq_8_70_residual D hP hN hQ] at this
    linarith
  · rintro ⟨h1, h2, h3⟩ x
    rw [eq_8_70_residual D hP hN hQ, h1, h2, h3]
    simp

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [DecidableEq δ0] in
/-- `N = BR⁻¹Bᵀ` is symmetric when `R` is. -/
theorem pop_N_symm (D : pop_LQData ι0 δ0 ι δ) (hR : D.Rᵀ = D.R) : (pop_N D)ᵀ = pop_N D := by
  simp only [pop_N, transpose_mul, transpose_transpose, transpose_nonsing_inv, hR,
    Matrix.mul_assoc]

omit [Fintype ι0] [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.71), p. 84 [level (a)]: **the Riccati equation** `Ṗ + PA + AᵀP − PBR⁻¹BᵀP + Q = 0`,
`P(T) = 0`, has, for `Q ⪰ 0` and `R ≻ 0`, a unique solution on `[0, T]`, symmetric and positive
semidefinite (from `BFY.RiccatiODE.ric_eq_8_71`); along it the quadratic coefficient `E₁` of the
HJB residual vanishes. -/
theorem eq_8_71 (D : pop_LQData ι0 δ0 ι δ) (hQ : D.Q.PosSemidef) (hR : D.R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = 0 ∧
      BFY.RiccatiODE.ric_IsSol D.A D.A (pop_N D) D.Q 0 T P ∧
      (∀ t ∈ Icc 0 T, (P t)ᵀ = P t ∧ (P t).PosSemidef) ∧
      (∀ t, BFY.RiccatiODE.ric_field D.A D.A (pop_N D) D.Q (P t) + P t * D.A + D.Aᵀ * P t
        - P t * pop_N D * P t + D.Q = 0) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' T = 0 → BFY.RiccatiODE.ric_IsSol D.A D.A (pop_N D) D.Q 0 T P' →
        ∀ t ∈ Icc 0 T, P' t = P t := by
  obtain ⟨P, hPT, hP, hb, hu⟩ := BFY.RiccatiODE.ric_eq_8_71 (A := D.A) (B := D.B) hQ hR hT
  refine ⟨P, hPT, hP, hb, fun t => ?_, hu⟩
  simp only [BFY.RiccatiODE.ric_field]
  abel

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.72), p. 84 [level (a)], deterministic case (`σ₀ = 0`): **the equation for `r`**
`−ṙ = (Aᵀ − PBR⁻¹Bᵀ)r + (PF − QH̄)z + (PΓ − QH)x₀ − Qγ`, `r(T) = 0`, has a solution for every
symmetric Riccati solution `P` and continuous paths `x₀(·)`, `z(·)` (from
`BFY.RiccatiODE.ric_companion_r_exists`). -/
theorem eq_8_72_exists (D : pop_LQData ι0 δ0 ι δ) (hR : D.Rᵀ = D.R) {T : ℝ} (hT : 0 ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : BFY.RiccatiODE.ric_IsSol D.A D.A (pop_N D) D.Q 0 T P)
    (hPs : ∀ t ∈ Icc 0 T, (P t)ᵀ = P t) {x0 : ℝ → ι0 → ℝ} {z : ℝ → ι → ℝ}
    (hx0 : ContinuousOn x0 (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T)) :
    ∃ r : ℝ → ι → ℝ, r T = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt r
      (-((D.Aᵀ - P t * pop_N D) *ᵥ r t + (P t * D.F - D.Q * D.Hb) *ᵥ z t
        + (P t * D.Gam - D.Q * D.Hm) *ᵥ x0 t - D.Q *ᵥ D.γ)) (Icc 0 T) t := by
  have hc : ContinuousOn (fun t => D.F *ᵥ z t + D.Gam *ᵥ x0 t) (Icc 0 T) :=
    ((Matrix.mulVecLin D.F).continuous_of_finiteDimensional.comp_continuousOn hz).add
      ((Matrix.mulVecLin D.Gam).continuous_of_finiteDimensional.comp_continuousOn hx0)
  have hq : ContinuousOn (fun t => -(D.Q *ᵥ (D.Hm *ᵥ x0 t + D.Hb *ᵥ z t + D.γ))) (Icc 0 T) :=
    ((Matrix.mulVecLin D.Q).continuous_of_finiteDimensional.comp_continuousOn
      ((((Matrix.mulVecLin D.Hm).continuous_of_finiteDimensional.comp_continuousOn hx0).add
        ((Matrix.mulVecLin D.Hb).continuous_of_finiteDimensional.comp_continuousOn hz)).add
          continuousOn_const)).neg
  obtain ⟨r, hrT, hr⟩ := BFY.RiccatiODE.ric_companion_r_exists (B := D.B) (R := D.R) hT hP hc hq 0
  refine ⟨r, hrT, fun t ht => (hr t ht).congr_deriv ?_⟩
  have hNs := pop_N_symm D hR
  have htr : (D.A - D.B * D.R⁻¹ * D.Bᵀ * P t)ᵀ = D.Aᵀ - P t * pop_N D := by
    rw [transpose_sub, transpose_mul, hPs t ht]
    rw [show (D.B * D.R⁻¹ * D.Bᵀ)ᵀ = pop_N D from hNs]
  rw [htr]
  simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add]
  abel

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- BFY, (8.73), p. 84 [level (a)], deterministic case: **the equation for `s`**, `−ṡ = g(t)` with
`g = tr aP + r·(Fz + Γx₀) − ½rᵀBR⁻¹Bᵀr + ½(Hx₀ + H̄z + γ)ᵀQ(Hx₀ + H̄z + γ)`, `s(T) = 0`, has a
solution for every continuous right side (from `BFY.RiccatiODE.ric_companion_s_exists`). -/
theorem eq_8_73_exists {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) :
    ∃ s : ℝ → ℝ, s T = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt s (-g t) (Icc 0 T) t :=
  BFY.RiccatiODE.ric_companion_s_exists hT hg 0

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.74), p. 84 [level (a)]: **the mean of the closed-loop drift.** For a probability
measure `m` on `ℝⁿ` with integrable first moment `z = ∫ ξ m(dξ)`, the closed-loop drift
`G(x, x₀, m, Px + r)` (the optimal feedback (8.80) in (8.69)) has mean
`∫ G dm = (A − BR⁻¹BᵀP + F)z + Γx₀ − BR⁻¹Bᵀr`, the right side of (8.74) (the term `tr aD²x` of
the Fokker–Planck equation vanishes on the linear test function). -/
theorem eq_8_74 (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (r : ι → ℝ) (x0 : ι0 → ℝ)
    (m : Measure (ι → ℝ)) [IsProbabilityMeasure m] (hint : Integrable (fun x : ι → ℝ => x) m) :
    ∫ x, pop_G D x x0 (∫ y, y ∂m) (P *ᵥ x + r) ∂m =
      (D.A - pop_N D * P + D.F) *ᵥ (∫ x, x ∂m) + D.Gam *ᵥ x0 - pop_N D *ᵥ r := by
  set z := ∫ y, y ∂m
  have hG : (fun x => pop_G D x x0 z (P *ᵥ x + r)) =
      fun x => (D.A - pop_N D * P) *ᵥ x + (D.Gam *ᵥ x0 + D.F *ᵥ z - pop_N D *ᵥ r) := by
    funext x
    simp only [pop_G, mulVec_add, sub_mulVec, mulVec_mulVec]
    abel
  have h2 : Integrable (fun x : ι → ℝ => (D.A - pop_N D * P) *ᵥ x) m :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (D.A - pop_N D * P))).integrable_comp hint
  rw [hG, integral_add h2 (integrable_const _), BFY.LinearQuadratic.lq_integral_mulVec hint,
    integral_const]
  simp only [probReal_univ, one_smul, add_mulVec, sub_mulVec]
  abel

/-- BFY, (8.80), p. 86 [level (a)]: **the optimal controls.** For `P` symmetric the gradient of
the ansatz `u = ½xᵀPx + xᵀr + s` is `Px + r` (`BFY.LinearQuadratic.eq_6_6_grad`), and at
`q = Du = Px + r` the feedback `v̂ = −R⁻¹Bᵀ(Px + r)` minimises the representative agent's
Lagrangian; `v̂₀ = −R₀⁻¹B₀ᵀp` minimises the major player's. -/
theorem eq_8_80 (D : pop_LQData ι0 δ0 ι δ) (hR0 : D.R0.PosDef) (hR : D.R.PosDef)
    {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (r : ι → ℝ) (s : ℝ) (x : ι → ℝ) (x0 p : ι0 → ℝ)
    (z : ι → ℝ) :
    (∀ e, HasDerivAt (fun θ : ℝ => BFY.LinearQuadratic.lq_u P r s (x + θ • e))
      ((P *ᵥ x + r) ⬝ᵥ e) 0) ∧
    (∀ v, pop_f D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ (P *ᵥ x + r))))
        + (P *ᵥ x + r) ⬝ᵥ pop_g D x x0 z (-(D.R⁻¹ *ᵥ (D.Bᵀ *ᵥ (P *ᵥ x + r))))
      ≤ pop_f D x x0 z v + (P *ᵥ x + r) ⬝ᵥ pop_g D x x0 z v) ∧
    ∀ v0, pop_f0 D x0 z (-(D.R0⁻¹ *ᵥ (D.B0ᵀ *ᵥ p))) + p ⬝ᵥ pop_g0 D x0 z (-(D.R0⁻¹ *ᵥ
        (D.B0ᵀ *ᵥ p))) ≤ pop_f0 D x0 z v0 + p ⬝ᵥ pop_g0 D x0 z v0 :=
  ⟨fun e => BFY.LinearQuadratic.eq_6_6_grad hP r s x e, (eq_8_68 D hR x x0 z _).1,
    (eq_8_65 D hR0 x0 z p).1⟩

end BFY.Populations
