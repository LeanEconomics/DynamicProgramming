/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYLinearQuadratic.MFG
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
