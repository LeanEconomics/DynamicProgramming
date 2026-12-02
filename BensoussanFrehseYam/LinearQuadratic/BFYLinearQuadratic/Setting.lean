/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYRiccatiODE.Verification
import Mathlib.Analysis.Calculus.Deriv.Pow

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
