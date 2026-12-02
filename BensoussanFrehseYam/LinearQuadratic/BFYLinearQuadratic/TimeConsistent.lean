/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYLinearQuadratic.MeanVariance
import Monetarism.TidyR12SDEGBM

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
