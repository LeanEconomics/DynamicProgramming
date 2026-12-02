/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYPopulations.MajorLQ
import BFYFiniteStateMFG.Forward

/-!
# The major player, linear quadratic case: the adjoint system and its reductions
(BFY §8.3.2, (8.75)–(8.90), and (8.59), pp. 82–87)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.3.2, pp. 85–87, at level (a) as
coefficient algebra in its deterministic part, with the population law and the adjoint field `ζ`
supported on finitely many points (the "finite-state skeleton": `m = Σₛ mₛ δ_{ξₛ}`,
`ζ = Σₛ ζₛ δ_{ξₛ}`, so every integral of the book is a finite sum).

* **The drifts** of (8.72), (8.74), (8.76)–(8.79), (8.81) (`pop_dp`, `pop_dchi`, `pop_dlam`,
  `pop_dz`, `pop_dr`, `pop_dtheta`; the drift of `x₀` is `G₀`).
* **(8.75) ⇒ (8.77)–(8.79), (8.81)**: with `η = xᵀλ + θ` (so `Dη = λ`, `D²η = 0`), `χ = ∫ x ζ`,
  `∫ m = 1` and `∫ ζ = 0`, the right sides of (8.51), (8.53) (first moment) and (8.52) reduce to
  the drifts of (8.77), (8.78) and (8.79) + (8.81) (`eq_8_77`, `eq_8_78`, `eq_8_79_81`); (8.52)
  holds for all `x` iff (8.79) and (8.81) hold, and the terminal condition `η(T) = 0`
  (`h₀ = h = 0`) iff `λ(T) = 0`, `θ(T) = 0` (`eq_8_79_iff`, `pop_affine_zero`).
* **`∫ ζ = 0`** (used throughout): the total mass of a solution of a forward equation with an
  intensity generator, a forcing of total mass zero (a divergence) and `ζ(0) = 0` stays zero
  (`pop_zeta_mass`).
* **The system** (8.72), (8.74), (8.76)–(8.79) (`pop_IsFullSys`; the book's pointer "(6.41)–(6.44)
  and (6.37) and (6.39)" after (8.79) is a cross-reference slip), the Nourian–Caines system
  (8.82)–(8.85) (`pop_IsNCSys`) and Huang's (8.86)–(8.90) (`pop_IsHuangSys`): their drifts are the
  full ones with `λ = χ = 0`, resp. `χ = 0` (`eq_8_83`, `eq_8_87_88`), a full solution with
  `λ = χ = 0` is an NC solution and one with `χ = 0` a Huang solution (`pop_full_to_nc`,
  `pop_full_to_huang`), and all three have solutions for centred data (`pop_sys_zero`).
* **(8.59) in the LQ Nourian–Caines case** (`eq_8_59`): with `m` external (`z(·)` given), the
  major player's value is `u₀ = ½x₀ᵀΠx₀ + x₀ᵀρ + σ` with `Π` the Riccati solution for
  `(A₀, B₀R₀⁻¹B₀ᵀ, Q₀)`, and along the optimal state `p = Du₀(x₀(t), t) = Πx₀ + ρ` solves (8.83).

The `dw₀` parts (`q_l`, `μ_l`, `ν_l`, `K_l`, `k_l`) make (8.72)–(8.90) backward SDEs when
`σ₀ ≠ 0`; their existence theory (BSDEs, backward SPDEs) is level (c). The deterministic
systems here are the case `σ₀ = 0` with `ξ₀` deterministic.
-/

namespace BFY.Populations

open Set Matrix

variable {ι0 δ0 ι δ : Type*} [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ]
  [DecidableEq δ0] [DecidableEq δ]

/-- BFY, (8.77), p. 85 [level (a)]: the drift of `−dp`:
`A₀ᵀp + Γᵀλ + Q₀(x₀ − H₀z − γ₀) + (ΓᵀP − HᵀQ)χ`. -/
def pop_dp (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) (lam chi : ι → ℝ) : ι0 → ℝ :=
  D.A0ᵀ *ᵥ p + D.Gamᵀ *ᵥ lam + D.Q0 *ᵥ pop_e0 D x0 z + (D.Gamᵀ * P - D.Hmᵀ * D.Q) *ᵥ chi

/-- BFY, (8.78), p. 85 [level (a)]: the drift of `χ`: `(A − BR⁻¹BᵀP)χ − BR⁻¹Bᵀλ`. -/
noncomputable def pop_dchi (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (lam chi : ι → ℝ) :
    ι → ℝ :=
  (D.A - pop_N D * P) *ᵥ chi - pop_N D *ᵥ lam

/-- BFY, (8.79), p. 86 [level (a)]: the drift of `−dλ`:
`(Aᵀ − PBR⁻¹Bᵀ + Fᵀ)λ − H₀ᵀQ₀(x₀ − H₀z − γ₀) + F₀ᵀp + (FᵀP − H̄ᵀQ)χ`. -/
noncomputable def pop_dlam (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ)
    (z : ι → ℝ) (p : ι0 → ℝ) (lam chi : ι → ℝ) : ι → ℝ :=
  (D.Aᵀ - P * pop_N D + D.Fᵀ) *ᵥ lam - D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D x0 z) + D.F0ᵀ *ᵥ p
    + (D.Fᵀ * P - D.Hbᵀ * D.Q) *ᵥ chi

/-- BFY, (8.74), p. 84 [level (a)]: the drift of `z`: `(A − BR⁻¹BᵀP + F)z + Γx₀ − BR⁻¹Bᵀr`. -/
noncomputable def pop_dz (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ)
    (z r : ι → ℝ) : ι → ℝ :=
  (D.A - pop_N D * P + D.F) *ᵥ z + D.Gam *ᵥ x0 - pop_N D *ᵥ r

/-- BFY, (8.72), p. 84 [level (a)]: the drift of `−dr`:
`(Aᵀ − PBR⁻¹Bᵀ)r + (PF − QH̄)z + (PΓ − QH)x₀ − Qγ`. -/
noncomputable def pop_dr (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ)
    (z r : ι → ℝ) : ι → ℝ :=
  (D.Aᵀ - P * pop_N D) *ᵥ r + (P * D.F - D.Q * D.Hb) *ᵥ z + (P * D.Gam - D.Q * D.Hm) *ᵥ x0
    - D.Q *ᵥ D.γ

/-- BFY, (8.81), p. 86 [level (a)]: the drift of `−dθ`: `λ·(Fz + Γx₀ − BR⁻¹Bᵀr)`. -/
noncomputable def pop_dtheta (D : pop_LQData ι0 δ0 ι δ) (lam : ι → ℝ) (x0 : ι0 → ℝ)
    (z r : ι → ℝ) : ℝ :=
  lam ⬝ᵥ (D.F *ᵥ z + D.Gam *ᵥ x0 - pop_N D *ᵥ r)

omit [Fintype ι0] [Fintype δ0] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- Integrating an affine field against finitely many masses:
`Σₛ ζₛ (Mξₛ + k) = M(Σₛ ζₛξₛ) + (Σₛ ζₛ)k`. -/
theorem pop_sum_affine {S κ : Type*} [Fintype S] (M : Matrix κ ι ℝ) (k : κ → ℝ)
    (ζ : S → ℝ) (ξ : S → ι → ℝ) :
    ∑ s, ζ s • (M *ᵥ ξ s + k) = M *ᵥ (∑ s, ζ s • ξ s) + (∑ s, ζ s) • k := by
  simp only [smul_add, Finset.sum_add_distrib, mulVec_sum, mulVec_smul, Finset.sum_smul]

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- An affine function of `x` vanishes identically iff its coefficients vanish:
`(∀x, x·a + b = 0) ↔ a = 0 ∧ b = 0`. -/
theorem pop_affine_zero {κ : Type*} [Fintype κ] (a : κ → ℝ) (b : ℝ) :
    (∀ x : κ → ℝ, x ⬝ᵥ a + b = 0) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : b = 0 := by simpa using h 0
    refine ⟨?_, hb⟩
    have := h a
    rw [hb, add_zero] at this
    exact dotProduct_self_eq_zero.1 this
  · rintro ⟨rfl, rfl⟩ x
    simp

omit [Fintype δ0] [DecidableEq δ0] [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.51), (8.75), (8.77), p. 85 [level (a)]: **the drift of `p`.** With `η = xᵀλ + θ`
(`Dη = λ`), the law `m = Σₛ mₛδ_{ξₛ}` of mass one and `ζ = Σₛ ζₛδ_{ξₛ}` of mass zero with first
moment `χ = Σₛ ζₛξₛ`, the drift of (8.51),
`H₀,ₓ₀ + ∫ G_{x₀}ᵀDη m + ∫ ζ H_{x₀}(x, x₀, m, Px + r) dx`, equals the drift of (8.77). -/
theorem eq_8_77 {S : Type*} [Fintype S] (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ)
    (x0 : ι0 → ℝ) (z r : ι → ℝ) (p : ι0 → ℝ) (lam : ι → ℝ) (ξ : S → ι → ℝ) (m ζ : S → ℝ)
    (hm : ∑ s, m s = 1) (hζ : ∑ s, ζ s = 0) :
    (D.Q0 *ᵥ pop_e0 D x0 z + D.A0ᵀ *ᵥ p) + ∑ s, m s • (D.Gamᵀ *ᵥ lam)
      + ∑ s, ζ s • (-(D.Hmᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z)) + D.Gamᵀ *ᵥ (P *ᵥ ξ s + r)) =
      pop_dp D P x0 z p lam (∑ s, ζ s • ξ s) := by
  have haff : ∀ s, -(D.Hmᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z)) + D.Gamᵀ *ᵥ (P *ᵥ ξ s + r) =
      (D.Gamᵀ * P - D.Hmᵀ * D.Q) *ᵥ ξ s +
        (D.Hmᵀ *ᵥ (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ)) + D.Gamᵀ *ᵥ r) := fun s => by
    simp only [pop_e, sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]
    abel
  simp only [haff]
  rw [pop_sum_affine, ← Finset.sum_smul, hm, hζ, one_smul, zero_smul, add_zero, pop_dp]
  abel

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.53), (8.75), (8.78), p. 85 [level (a)]: **the moment equation of `ζ`.** With the
first moment `χ = ∫ x ζ`, `∫ ζ = 0` and `∫ m = 1`, the first moment of the right side of (8.53)
(after integration by parts; the term `A*ζ` integrates to zero against `x`),
`∫ G(x, x₀, m, Px + r)ζ dx + ∫ G_qᵀ Dη m dx`, is the drift of (8.78), `(A − BR⁻¹BᵀP)χ − BR⁻¹Bᵀλ`
(for `R` symmetric, so `G_qᵀ = −BR⁻¹Bᵀ`). -/
theorem eq_8_78 {S : Type*} [Fintype S] (D : pop_LQData ι0 δ0 ι δ) (hR : D.Rᵀ = D.R)
    (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ) (z r : ι → ℝ) (lam : ι → ℝ) (ξ : S → ι → ℝ)
    (m ζ : S → ℝ) (hm : ∑ s, m s = 1) (hζ : ∑ s, ζ s = 0) :
    ∑ s, ζ s • pop_G D (ξ s) x0 z (P *ᵥ ξ s + r) + ∑ s, m s • ((-pop_N D)ᵀ *ᵥ lam) =
      pop_dchi D P lam (∑ s, ζ s • ξ s) := by
  have haff : ∀ s, pop_G D (ξ s) x0 z (P *ᵥ ξ s + r) =
      (D.A - pop_N D * P) *ᵥ ξ s + (D.Gam *ᵥ x0 + D.F *ᵥ z - pop_N D *ᵥ r) := fun s => by
    simp only [pop_G, sub_mulVec, ← mulVec_mulVec, mulVec_add]
    abel
  simp only [haff]
  rw [pop_sum_affine, ← Finset.sum_smul, hm, hζ, one_smul, zero_smul, add_zero, pop_dchi,
    transpose_neg, pop_N_symm D hR, neg_mulVec, ← sub_eq_add_neg]

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.52), (8.75), (8.79), (8.81), pp. 80–86 [level (a)]: **the right side of (8.52) at
`η = xᵀλ + θ`.** With `Dη = λ`, `∫ m = 1`, `∫ ζ = 0`, `χ = ∫ xζ`, the right side of (8.52),
`∂H₀/∂m(x) + Dη·G(x, x₀, m, Px + r) + ∫ Dη·∂G/∂m(ξ)(x) m(ξ)dξ + ∫ ζ(ξ) ∂H/∂m(ξ, …)(x) dξ`, with
`∂H₀/∂m(x) = xᵀ(−H₀ᵀQ₀(x₀ − H₀z − γ₀) + F₀ᵀp)`, `∂G/∂m(ξ)(x) = Fx` and
`∂H/∂m(ξ, x₀, m, Pξ + r)(x) = xᵀ(−H̄ᵀQ(ξ − Hx₀ − H̄z − γ) + Fᵀ(Pξ + r))` (pp. 84–85), equals
`xᵀ[drift of (8.79)] + [drift of (8.81)]` (for `P`, `R` symmetric). -/
theorem eq_8_79_81 {S : Type*} [Fintype S] (D : pop_LQData ι0 δ0 ι δ) (hR : D.Rᵀ = D.R)
    {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (x0 : ι0 → ℝ) (z r : ι → ℝ) (p : ι0 → ℝ) (lam : ι → ℝ)
    (ξ : S → ι → ℝ) (m ζ : S → ℝ) (hm : ∑ s, m s = 1) (hζ : ∑ s, ζ s = 0) (x : ι → ℝ) :
    x ⬝ᵥ (-(D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D x0 z)) + D.F0ᵀ *ᵥ p) + lam ⬝ᵥ pop_G D x x0 z (P *ᵥ x + r)
      + ∑ s, m s * (lam ⬝ᵥ (D.F *ᵥ x))
      + ∑ s, ζ s * (x ⬝ᵥ (-(D.Hbᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z)) + D.Fᵀ *ᵥ (P *ᵥ ξ s + r))) =
      x ⬝ᵥ pop_dlam D P x0 z p lam (∑ s, ζ s • ξ s) + pop_dtheta D lam x0 z r := by
  have hNs := pop_N_symm D hR
  have haff : ∀ s, -(D.Hbᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z)) + D.Fᵀ *ᵥ (P *ᵥ ξ s + r) =
      (D.Fᵀ * P - D.Hbᵀ * D.Q) *ᵥ ξ s +
        (D.Hbᵀ *ᵥ (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ)) + D.Fᵀ *ᵥ r) := fun s => by
    simp only [pop_e, sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]
    abel
  have hζsum : ∑ s, ζ s * (x ⬝ᵥ (-(D.Hbᵀ *ᵥ (D.Q *ᵥ pop_e D (ξ s) x0 z))
      + D.Fᵀ *ᵥ (P *ᵥ ξ s + r))) = x ⬝ᵥ ((D.Fᵀ * P - D.Hbᵀ * D.Q) *ᵥ ∑ s, ζ s • ξ s) := by
    have h := pop_sum_affine (D.Fᵀ * P - D.Hbᵀ * D.Q)
      (D.Hbᵀ *ᵥ (D.Q *ᵥ (D.Hm *ᵥ x0 + D.Hb *ᵥ z + D.γ)) + D.Fᵀ *ᵥ r) ζ ξ
    rw [hζ, zero_smul, add_zero] at h
    rw [← h, dotProduct_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [haff, dotProduct_smul, smul_eq_mul]
  have hm' : ∑ s, m s * (lam ⬝ᵥ (D.F *ᵥ x)) = x ⬝ᵥ (D.Fᵀ *ᵥ lam) := by
    rw [← Finset.sum_mul, hm, one_mul, BFY.RiccatiODE.ric_dot_transpose, dotProduct_comm]
  have hG : lam ⬝ᵥ pop_G D x x0 z (P *ᵥ x + r) =
      x ⬝ᵥ ((D.Aᵀ - P * pop_N D) *ᵥ lam) + pop_dtheta D lam x0 z r := by
    have h1 : pop_G D x x0 z (P *ᵥ x + r) =
        (D.A - pop_N D * P) *ᵥ x + (D.F *ᵥ z + D.Gam *ᵥ x0 - pop_N D *ᵥ r) := by
      simp only [pop_G, sub_mulVec, ← mulVec_mulVec, mulVec_add]
      abel
    have h2 : (D.A - pop_N D * P)ᵀ = D.Aᵀ - P * pop_N D := by
      rw [transpose_sub, transpose_mul, hP, hNs]
    rw [h1, dotProduct_add, pop_dtheta, ← h2, BFY.RiccatiODE.ric_dot_transpose,
      dotProduct_comm]
  rw [hζsum, hm', hG, pop_dlam]
  simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg]
  ring

omit [Fintype ι0] [Fintype δ0] [Fintype ι] [Fintype δ] [DecidableEq δ0] [DecidableEq δ] in
/-- BFY, (8.52), (8.75), (8.79), (8.81), pp. 80–86 [level (a)]: **(8.52) for `η = xᵀλ + θ` holds
for every `x` iff (8.79) and (8.81) hold**: `−∂ₜη + Aη = −(xᵀλ̇ + θ̇)` (as `D²η = 0`) equals
`xᵀa + b` for all `x` iff `−λ̇ = a` and `−θ̇ = b`. -/
theorem eq_8_79_iff {κ : Type*} [Fintype κ] (lamd a : κ → ℝ) (thetad b : ℝ) :
    (∀ x : κ → ℝ, -(x ⬝ᵥ lamd + thetad) = x ⬝ᵥ a + b) ↔ -lamd = a ∧ -thetad = b := by
  have h : ∀ x : κ → ℝ, (-(x ⬝ᵥ lamd + thetad) = x ⬝ᵥ a + b ↔
      x ⬝ᵥ (-lamd - a) + (-thetad - b) = 0) := fun x => by
    rw [dotProduct_sub, dotProduct_neg]
    constructor <;> intro h <;> linarith
  simp only [h]
  rw [pop_affine_zero, sub_eq_zero, sub_eq_zero]

omit [Fintype ι0] [Fintype δ0] [DecidableEq δ0] [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.49), (8.53), p. 79 [level (a)]: **`∫ ζ = 0`.** Finite-state form: if
`ζ̇ = ζA(t) + ρ(t)` with `A(t)` an intensity matrix (the generator `A* + div(G·)`), a forcing of
total mass zero (`div(G_q*Dη m)` integrates to zero) and `ζ(0) = 0`, then `Σₓ ζ(t, x) = 0` on
`[0, T]`. -/
theorem pop_zeta_mass {A : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hA : ∀ t ∈ Icc 0 T, SargentStachurski.ContinuousTime.IsIntensity (A t))
    {ζ ρ : ℝ → ι → ℝ} (hρ : ∀ t ∈ Icc 0 T, ∑ x, ρ t x = 0)
    (hζ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ζ (ζ t ᵥ* A t + ρ t) (Icc 0 T) t) (h0 : ζ 0 = 0) :
    ∀ t ∈ Icc 0 T, ∑ x, ζ t x = 0 := by
  have hc := BFY.FiniteStateMFG.fsm_const_of_deriv_zero (g := fun t => ∑ x, ζ t x) (T := T)
    fun t ht => by
      have h := BFY.FiniteStateMFG.fsm_hasDerivWithinAt_sum (hζ t ht)
      simp only [Pi.add_apply, Finset.sum_add_distrib,
        BFY.FiniteStateMFG.fsm_sum_vecMul_eq_zero (hA t ht), hρ t ht, add_zero] at h
      exact h
  intro t ht
  rw [hc t ht, h0]
  simp

/-- BFY, (8.72), (8.74), (8.76)–(8.79), pp. 84–86 [level (a)], deterministic case (`σ₀ = 0`,
`ξ₀` deterministic): `(x₀, p, z, r, χ, λ)` solves the major player's system on `[0, T]` along the
Riccati solution `P`. (The text's pointer to "(6.41)–(6.44) and (6.37) and (6.39)" is a
cross-reference slip for these equations.) -/
def pop_IsFullSys (D : pop_LQData ι0 δ0 ι δ) (P : ℝ → Matrix ι ι ℝ) (T : ℝ) (ξ0 : ι0 → ℝ)
    (wbar : ι → ℝ) (x0 p : ℝ → ι0 → ℝ) (z r chi lam : ℝ → ι → ℝ) : Prop :=
  x0 0 = ξ0 ∧ p T = 0 ∧ z 0 = wbar ∧ r T = 0 ∧ chi 0 = 0 ∧ lam T = 0 ∧ ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x0 (pop_G0 D (x0 t) (z t) (p t)) (Icc 0 T) t ∧
    HasDerivWithinAt p (-pop_dp D (P t) (x0 t) (z t) (p t) (lam t) (chi t)) (Icc 0 T) t ∧
    HasDerivWithinAt z (pop_dz D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t ∧
    HasDerivWithinAt r (-pop_dr D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t ∧
    HasDerivWithinAt chi (pop_dchi D (P t) (lam t) (chi t)) (Icc 0 T) t ∧
    HasDerivWithinAt lam (-pop_dlam D (P t) (x0 t) (z t) (p t) (lam t) (chi t)) (Icc 0 T) t

/-- BFY, (8.82)–(8.85), p. 86 [level (a)], deterministic case: the Nourian–Caines system (`m`
external for the major player: `η = ζ = 0`, so `λ`, `χ` are discarded). -/
def pop_IsNCSys (D : pop_LQData ι0 δ0 ι δ) (P : ℝ → Matrix ι ι ℝ) (T : ℝ) (ξ0 : ι0 → ℝ)
    (wbar : ι → ℝ) (x0 p : ℝ → ι0 → ℝ) (z r : ℝ → ι → ℝ) : Prop :=
  x0 0 = ξ0 ∧ p T = 0 ∧ z 0 = wbar ∧ r T = 0 ∧ ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x0 (pop_G0 D (x0 t) (z t) (p t)) (Icc 0 T) t ∧
    HasDerivWithinAt p (-(D.A0ᵀ *ᵥ p t + D.Q0 *ᵥ pop_e0 D (x0 t) (z t))) (Icc 0 T) t ∧
    HasDerivWithinAt z (pop_dz D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t ∧
    HasDerivWithinAt r (-pop_dr D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t

/-- BFY, (8.86)–(8.90), p. 87 [level (a)], deterministic case: Huang's system (`ζ` neglected, so
`χ = 0`, but `λ` kept). -/
def pop_IsHuangSys (D : pop_LQData ι0 δ0 ι δ) (P : ℝ → Matrix ι ι ℝ) (T : ℝ) (ξ0 : ι0 → ℝ)
    (wbar : ι → ℝ) (x0 p : ℝ → ι0 → ℝ) (z r lam : ℝ → ι → ℝ) : Prop :=
  x0 0 = ξ0 ∧ p T = 0 ∧ z 0 = wbar ∧ r T = 0 ∧ lam T = 0 ∧ ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x0 (pop_G0 D (x0 t) (z t) (p t)) (Icc 0 T) t ∧
    HasDerivWithinAt p (-(D.A0ᵀ *ᵥ p t + D.Gamᵀ *ᵥ lam t + D.Q0 *ᵥ pop_e0 D (x0 t) (z t)))
      (Icc 0 T) t ∧
    HasDerivWithinAt lam (-((D.Aᵀ - P t * pop_N D + D.Fᵀ) *ᵥ lam t
      - D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D (x0 t) (z t)) + D.F0ᵀ *ᵥ p t)) (Icc 0 T) t ∧
    HasDerivWithinAt z (pop_dz D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t ∧
    HasDerivWithinAt r (-pop_dr D (P t) (x0 t) (z t) (r t)) (Icc 0 T) t

omit [Fintype δ0] [DecidableEq δ0] [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.83), p. 86 [level (a)]: the Nourian–Caines drift of `−dp` is the drift of (8.77) with
`λ = χ = 0`: `A₀ᵀp + Q₀(x₀ − H₀z − γ₀)`. -/
theorem eq_8_83 (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) : pop_dp D P x0 z p 0 0 = D.A0ᵀ *ᵥ p + D.Q0 *ᵥ pop_e0 D x0 z := by
  simp [pop_dp]

omit [Fintype δ0] [DecidableEq δ0] in
/-- BFY, (8.87)–(8.88), p. 87 [level (a)]: Huang's drifts of `−dp` and `−dλ` are those of (8.77)
and (8.79) with `χ = 0`. -/
theorem eq_8_87_88 (D : pop_LQData ι0 δ0 ι δ) (P : Matrix ι ι ℝ) (x0 : ι0 → ℝ) (z : ι → ℝ)
    (p : ι0 → ℝ) (lam : ι → ℝ) :
    pop_dp D P x0 z p lam 0 = D.A0ᵀ *ᵥ p + D.Gamᵀ *ᵥ lam + D.Q0 *ᵥ pop_e0 D x0 z ∧
      pop_dlam D P x0 z p lam 0 = (D.Aᵀ - P * pop_N D + D.Fᵀ) *ᵥ lam
        - D.H0ᵀ *ᵥ (D.Q0 *ᵥ pop_e0 D x0 z) + D.F0ᵀ *ᵥ p := by
  simp [pop_dp, pop_dlam]

/-- BFY, (8.82)–(8.85), p. 86 [level (a)]: a solution of the full system (8.76)–(8.79) with
`λ ≡ 0`, `χ ≡ 0` is a solution of the Nourian–Caines system. -/
theorem pop_full_to_nc (D : pop_LQData ι0 δ0 ι δ) {P : ℝ → Matrix ι ι ℝ} {T : ℝ}
    {ξ0 : ι0 → ℝ} {wbar : ι → ℝ} {x0 p : ℝ → ι0 → ℝ} {z r : ℝ → ι → ℝ}
    (h : pop_IsFullSys D P T ξ0 wbar x0 p z r (fun _ => 0) (fun _ => 0)) :
    pop_IsNCSys D P T ξ0 wbar x0 p z r := by
  obtain ⟨h1, h2, h3, h4, -, -, h⟩ := h
  refine ⟨h1, h2, h3, h4, fun t ht => ?_⟩
  obtain ⟨a, b, c, d, -, -⟩ := h t ht
  rw [eq_8_83] at b
  exact ⟨a, b, c, d⟩

/-- BFY, (8.86)–(8.90), p. 87 [level (a)]: a solution of the full system with `χ ≡ 0` is a
solution of Huang's system. -/
theorem pop_full_to_huang (D : pop_LQData ι0 δ0 ι δ) {P : ℝ → Matrix ι ι ℝ} {T : ℝ}
    {ξ0 : ι0 → ℝ} {wbar : ι → ℝ} {x0 p : ℝ → ι0 → ℝ} {z r lam : ℝ → ι → ℝ}
    (h : pop_IsFullSys D P T ξ0 wbar x0 p z r (fun _ => 0) lam) :
    pop_IsHuangSys D P T ξ0 wbar x0 p z r lam := by
  obtain ⟨h1, h2, h3, h4, -, h6, h⟩ := h
  refine ⟨h1, h2, h3, h4, h6, fun t ht => ?_⟩
  obtain ⟨a, b, c, d, -, f⟩ := h t ht
  rw [(eq_8_87_88 D (P t) (x0 t) (z t) (p t) (lam t)).1] at b
  rw [(eq_8_87_88 D (P t) (x0 t) (z t) (p t) (lam t)).2] at f
  exact ⟨a, b, f, c, d⟩

/-- BFY, (8.76)–(8.90) [level (a)]: **non-vacuity**: for centred data (`γ₀ = 0`, `γ = 0`,
`ξ₀ = 0`, `ϖ̄ = 0`) the zero paths solve the full, the Nourian–Caines and Huang's systems, for
every `P`. -/
theorem pop_sys_zero (D : pop_LQData ι0 δ0 ι δ) (hγ0 : D.γ0 = 0) (hγ : D.γ = 0)
    (P : ℝ → Matrix ι ι ℝ) (T : ℝ) :
    pop_IsFullSys D P T 0 0 0 0 0 0 0 0 ∧ pop_IsNCSys D P T 0 0 0 0 0 0 ∧
      pop_IsHuangSys D P T 0 0 0 0 0 0 0 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun t _ => ?_⟩, ⟨rfl, rfl, rfl, rfl, fun t _ => ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, fun t _ => ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (hasDerivWithinAt_const t _ 0).congr_deriv (by
        simp [pop_G0, pop_dp, pop_dz, pop_dr, pop_dchi, pop_dlam, pop_e0, hγ0, hγ])
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact (hasDerivWithinAt_const t _ 0).congr_deriv (by
        simp [pop_G0, pop_dz, pop_dr, pop_e0, hγ0, hγ])
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (hasDerivWithinAt_const t _ 0).congr_deriv (by
        simp [pop_G0, pop_dz, pop_dr, pop_e0, hγ0, hγ])

omit [Fintype δ] [DecidableEq δ] in
/-- BFY, (8.57)–(8.59), pp. 81–82 [level (a)], in the linear quadratic Nourian–Caines case,
deterministic (`σ₀ = 0`, `z(·)` given): **"naturally we have the relation `p = Du₀(x₀(t), t)`".**
Let `Π` solve the Riccati equation `Π̇ + ΠA₀ + A₀ᵀΠ − ΠN₀Π + Q₀ = 0` (`N₀ = B₀R₀⁻¹B₀ᵀ`) and
`ρ` the linear equation `−ρ̇ = (A₀ᵀ − ΠN₀)ρ + ΠF₀z − Q₀(H₀z + γ₀)`, so that
`u₀ = ½x₀ᵀΠx₀ + x₀ᵀρ + σ` has gradient `Πx₀ + ρ`. Along the optimal state
`ẋ₀ = G₀(x₀, m, Πx₀ + ρ)` (8.82), `p = Πx₀ + ρ` solves the adjoint equation (8.83),
`−ṗ = A₀ᵀp + Q₀(x₀ − H₀z − γ₀)`. -/
theorem eq_8_59 (D : pop_LQData ι0 δ0 ι δ) {T : ℝ}
    {Pi0 : ℝ → Matrix ι0 ι0 ℝ} (hPi : BFY.RiccatiODE.ric_IsSol D.A0 D.A0 (pop_N0 D) D.Q0 0 T Pi0)
    {rho x0 : ℝ → ι0 → ℝ} {z : ℝ → ι → ℝ}
    (hrho : ∀ t ∈ Icc 0 T, HasDerivWithinAt rho (-((D.A0ᵀ - Pi0 t * pop_N0 D) *ᵥ rho t
      + Pi0 t *ᵥ (D.F0 *ᵥ z t) - D.Q0 *ᵥ (D.H0 *ᵥ z t + D.γ0))) (Icc 0 T) t)
    (hx0 : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x0 (pop_G0 D (x0 t) (z t) (Pi0 t *ᵥ x0 t + rho t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ => Pi0 τ *ᵥ x0 τ + rho τ)
      (-(D.A0ᵀ *ᵥ (Pi0 t *ᵥ x0 t + rho t) + D.Q0 *ᵥ pop_e0 D (x0 t) (z t))) (Icc 0 T) t := by
  intro t ht
  have h := (BFY.RiccatiODE.ric_hasDerivWithinAt_mulVec (hPi t ht) (hx0 t ht)).add (hrho t ht)
  refine h.congr_deriv ?_
  simp only [BFY.RiccatiODE.ric_field, pop_G0, pop_e0, neg_mulVec, add_mulVec, sub_mulVec,
    mulVec_add, mulVec_sub, ← mulVec_mulVec, Matrix.mul_assoc, neg_add_rev]
  abel

end BFY.Populations
