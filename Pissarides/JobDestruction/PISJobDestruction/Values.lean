/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Distribution

/-!
# §2.2: asset values, the sharing rule, wages and the reservation productivity

Pissarides, §2.1–2.2, pp. 39–44. A job with idiosyncratic productivity `x` produces `px`; shocks
arrive at rate `λ` and redraw `x` from `G`; jobs continue on `(R, 1]`. The steady-state value
equations are

* (2.4) `rJ(x) = px − w(x) + λ∫_R^1 J(s)dG(s) − λJ(x)`,
* (2.5) `rW(x) = w(x) + λ∫_R^1 W(s)dG(s) + λG(R)U − λW(x)`,
* (2.6) `W(x) − U = β[J(x) + W(x) − V − U]`, (2.7) `rV = −pc + q(θ)[J(1) − V]`.

They are the stationary forms of the continuous-time asset (Bellman) equations and are taken as
hypotheses, as in the book. The output of a job is written `Y x` in the general lemmas
(`values_*_gen`); the book has `Y x = px`, and §§2.3–2.4 use `p(x + h)`, `p((1 + h)x − hx̄)` and
`px[f(k) − (r + δ)k]`.

* `values_J_affine`: from (2.4)–(2.6), `(r + λ)(J(x) − J(y)) = (1 − β)(Y(x) − Y(y))`, so `J` is
  affine and increasing (`J′ = (1 − β)p/(r + λ) ≥ 0`, p. 41); `eq_2_1`: the reservation property
  (2.1), `J(x) ≥ 0 ↔ x ≥ R`, and `J` is continuous.
* `eq_2_8`, `eq_2_9`, `eq_2_10`: free entry `J(1) = pc/q(θ)`, `rU = z + βpcθ/(1 − β)`, and the
  wage `w(x) = (1 − β)z + βp(x + cθ)`.
* `values_private_efficiency`, `values_W_lt_U`, `values_W_R_eq_U`: `J(x) ≥ 0 ↔ W(x) ≥ U`, so all
  separations are privately efficient; `W(x) < U` for `x < R` and `W(R) = U` (p. 42).
* `eq_2_11`, `eq_2_12`, `eq_2_13`, `eq_2_14`, `eq_2_15`: substituting the wage gives (2.11), the
  affine form (2.12), the option-value form (2.13), the job creation condition (2.14) and the job
  destruction condition (2.15).
* `values_solution_exists`: conversely, if `(R, θ)` satisfies (2.15) the value system (2.4)–(2.6),
  (2.9) has the solution `J(x) = (1 − β)p(x − R)/(r + λ)` with the wage (2.10), so the
  hypotheses above are satisfiable.

Correction (p. 42): the book writes "at all productivities `x < R`, `W(R) < U`"; the true statement
is `W(x) < U` (`values_W_lt_U`), and `W(R) < U` is false since `W(R) = U` (`values_W_R_eq_U`).
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (2.6), p. 41: with `V = 0` and `β < 1` the sharing rule
`W − U = β[J + W − V − U]` is `(1 − β)(W − U) = βJ`, i.e. `W − U = βJ/(1 − β)`. -/
theorem eq_2_6 {β J W U : ℝ} (hβ1 : β < 1) :
    (W - U = β * (J + W - 0 - U) ↔ (1 - β) * (W - U) = β * J) ∧
      (W - U = β * (J + W - 0 - U) ↔ W - U = β / (1 - β) * J) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [div_mul_eq_mul_div, eq_div_iff h1]; linarith
  · rw [div_mul_eq_mul_div, eq_div_iff h1] at h; linarith

/-- Pissarides, p. 41: "Since `U` and `V` are both independent of `x`, it follows immediately from
(2.4), (2.5), and (2.6) that `J′(x) ≥ 0`": for output `Y`, `(r + λ)(J(x) − J(y)) =
(1 − β)(Y(x) − Y(y))`. -/
theorem values_J_affine {μ : Measure ℝ} {J W w Y : ℝ → ℝ} {r lam β R U V : ℝ}
    (h4 : ∀ x, r * J x = Y x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : ∀ x, r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U -
      lam * W x)
    (h6 : ∀ x, W x - U = β * (J x + W x - V - U)) (x y : ℝ) :
    (r + lam) * (J x - J y) = (1 - β) * (Y x - Y y) := by
  have e4x := h4 x
  have e4y := h4 y
  have e5x := h5 x
  have e5y := h5 y
  have e6x := h6 x
  have e6y := h6 y
  linear_combination (1 - β) * e4x - (1 - β) * e4y + (1 - β) * e5x - (1 - β) * e5y -
    (r + lam) * e6x + (r + lam) * e6y

/-- Pissarides, (2.1), p. 39: with output `px`, `p > 0`, `β < 1` and `r + λ > 0`, the value
equations (2.4)–(2.6) make `J` continuous and strictly increasing, so the job destruction rule
satisfies the reservation property: with `J(R) = 0`, `J(x) ≥ 0` iff `x ≥ R` (and `J(x) < 0` iff
`x < R`). -/
theorem eq_2_1 {μ : Measure ℝ} {J W w : ℝ → ℝ} {r lam β p R U V : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam)
    (h4 : ∀ x, r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : ∀ x, r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U -
      lam * W x)
    (h6 : ∀ x, W x - U = β * (J x + W x - V - U)) (hJR : J R = 0) :
    (∀ x, J x = (1 - β) * p / (r + lam) * (x - R)) ∧ StrictMono J ∧ Continuous J ∧
      ∀ x, (0 ≤ J x ↔ R ≤ x) ∧ (J x < 0 ↔ x < R) := by
  have hk : 0 < (1 - β) * p / (r + lam) := div_pos (mul_pos (by linarith) hp) hrl
  have hJ : ∀ x, J x = (1 - β) * p / (r + lam) * (x - R) := fun x => by
    have h := values_J_affine (Y := fun x => p * x) h4 h5 h6 x R
    rw [hJR] at h
    field_simp
    linarith
  have hfun : J = fun x => (1 - β) * p / (r + lam) * (x - R) := funext hJ
  refine ⟨hJ, ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · intro x y hxy
    rw [hJ, hJ]
    exact mul_lt_mul_of_pos_left (by linarith) hk
  · rw [hfun]; fun_prop
  · rw [hJ]
    constructor
    · intro h; by_contra hc; have hc' := not_le.mp hc; nlinarith
    · intro h; exact mul_nonneg hk.le (by linarith)
  · rw [hJ]
    constructor
    · intro h; by_contra hc; have hc' := not_lt.mp hc; nlinarith
    · intro h; exact mul_neg_of_pos_of_neg hk (by linarith)

/-- Pissarides, (2.7)–(2.8), p. 41: with `V = 0` the vacancy equation `rV = −pc + q(θ)[J(1) − V]`
holds iff `J(1) = pc/q(θ)`. -/
theorem eq_2_8 {r p c qθ J₁ : ℝ} (hq : qθ ≠ 0) :
    r * 0 = -(p * c) + qθ * (J₁ - 0) ↔ J₁ = p * c / qθ := by
  rw [eq_div_iff hq]
  constructor <;> intro h <;> linarith

/-- Pissarides, (2.9), p. 42: `rU = z + θq(θ)[W(1) − U]`, the sharing rule (2.6) at `x = 1`
(with `V = 0`) and free entry (2.8) give `rU = z + βpcθ/(1 − β)`. -/
theorem eq_2_9 {r β p c z θ qθ U J₁ W₁ : ℝ} (hβ1 : β < 1) (hq : qθ ≠ 0)
    (hU : r * U = z + θ * qθ * (W₁ - U)) (h6 : W₁ - U = β * (J₁ + W₁ - 0 - U))
    (h8 : J₁ = p * c / qθ) : r * U = z + β / (1 - β) * p * c * θ := by
  rw [hU, ((eq_2_6 hβ1).2.1 h6), h8]
  field_simp

/-- The steady-state integral of the worker's value: if `(1 − β)(W(s) − U) = βJ(s)` for all `s`
(the sharing rule with `V = 0`) then `(1 − β)∫_R^1 W dG = (1 − β)Uμ(R, 1] + β∫_R^1 J dG`. -/
theorem values_int_W {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W : ℝ → ℝ} {β R U : ℝ}
    (hJ : IntegrableOn J (Set.Ioi R) μ) (h6 : ∀ s, (1 - β) * (W s - U) = β * J s) :
    (1 - β) * ∫ s in Set.Ioi R, W s ∂μ =
      (1 - β) * U * μ.real (Set.Ioi R) + β * ∫ s in Set.Ioi R, J s ∂μ := by
  rw [← integral_const_mul]
  have e : (fun s => (1 - β) * W s) = fun s => (1 - β) * U + β * J s := by
    funext s; linear_combination h6 s
  rw [e, integral_add (integrable_const _) (hJ.const_mul β), setIntegral_const,
    integral_const_mul, smul_eq_mul]
  ring

/-- Pissarides, (2.10), p. 42, for a general output `Y`: multiplying (2.4) by `β` and (2.5) by
`1 − β`, subtracting, and using (2.6) with `V = 0` and (2.9) gives
`w(x) = (1 − β)z + β(Y(x) + pcθ)`. -/
theorem values_wage_gen {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w Y : ℝ → ℝ}
    {r lam β p c z θ R U x : ℝ} (hβ1 : β < 1) (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h4 : r * J x = Y x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U - lam * W x)
    (h6 : ∀ s, W s - U = β * (J s + W s - 0 - U)) (h9 : r * U = z + β / (1 - β) * p * c * θ) :
    w x = (1 - β) * z + β * (Y x + p * c * θ) := by
  have h6' : ∀ s, (1 - β) * (W s - U) = β * J s := fun s => (eq_2_6 hβ1).1.1 (h6 s)
  have hI := values_int_W hJ h6'
  have hG := distribution_G_add μ R
  have h1 : (1 - β) ≠ 0 := by linarith
  have h9' : (1 - β) * (r * U) = (1 - β) * z + β * p * c * θ := by
    rw [h9]; field_simp
  linear_combination β * h4 - (1 - β) * h5 + (r + lam) * h6' x - lam * hI -
    lam * (1 - β) * U * hG + h9'

/-- Pissarides, (2.10), p. 42: "Multiplying the asset equation for the firm, (2.4), by `β` and the
one for the worker, (2.5), by `1 − β`, then subtracting one from the other and making use of the
sharing rule (2.6), the zero-profit condition `V = 0`, and equation (2.9), gives
`w(x) = (1 − β)z + βp(x + cθ)`." -/
theorem eq_2_10 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w : ℝ → ℝ}
    {r lam β p c z θ R U x : ℝ} (hβ1 : β < 1) (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h4 : r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U - lam * W x)
    (h6 : ∀ s, W s - U = β * (J s + W s - 0 - U)) (h9 : r * U = z + β / (1 - β) * p * c * θ) :
    w x = (1 - β) * z + β * p * (x + c * θ) := by
  rw [values_wage_gen (Y := fun x => p * x) hβ1 hJ h4 h5 h6 h9]
  ring

/-- Pissarides, p. 42: "by the nature of the sharing rule (2.6), the firm and worker agree about
the jobs that should be destroyed": with `V = 0` and `0 < β < 1`, `J ≥ 0 ↔ W ≥ U`,
`J = 0 ↔ W = U` and `J < 0 ↔ W < U`. -/
theorem values_private_efficiency {β J W U : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (h6 : W - U = β * (J + W - 0 - U)) :
    (0 ≤ J ↔ U ≤ W) ∧ (J = 0 ↔ W = U) ∧ (J < 0 ↔ W < U) := by
  have h := (eq_2_6 hβ1).1.1 h6
  have h1 : 0 < 1 - β := by linarith
  refine ⟨⟨fun hJ => ?_, fun hW => ?_⟩, ⟨fun hJ => ?_, fun hW => ?_⟩, ⟨fun hJ => ?_, fun hW => ?_⟩⟩
  · nlinarith
  · nlinarith
  · rw [hJ, mul_zero] at h
    have := (mul_eq_zero.mp h).resolve_left h1.ne'
    linarith
  · rw [hW, sub_self, mul_zero] at h
    exact ((mul_eq_zero.mp h.symm).resolve_left hβ0.ne')
  · nlinarith
  · nlinarith

/-- Pissarides, p. 42 (corrected): "at all productivities `x < R`, `W(x) < U`" and `W(R) = U`: if
`J` is strictly increasing with `J(R) = 0` and the sharing rule holds with `V = 0`, the worker
wants to quit exactly where the firm wants to close. -/
theorem values_W_lt_U {J W : ℝ → ℝ} {β R U : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hJ : StrictMono J) (hJR : J R = 0) (h6 : ∀ x, W x - U = β * (J x + W x - 0 - U)) :
    W R = U ∧ (∀ x, x < R → W x < U) ∧ ∀ x, R ≤ x → U ≤ W x := by
  refine ⟨(values_private_efficiency hβ0 hβ1 (h6 R)).2.1.mp hJR, fun x hx => ?_, fun x hx => ?_⟩
  · have := hJ hx
    rw [hJR] at this
    exact (values_private_efficiency hβ0 hβ1 (h6 x)).2.2.mp this
  · have := hJ.monotone hx
    rw [hJR] at this
    exact (values_private_efficiency hβ0 hβ1 (h6 x)).1.mp this

/-- Pissarides, p. 42 (the misprint "at all productivities `x < R`, `W(R) < U`"): `W(R) < U` is
false; at the reservation productivity the worker is indifferent, `W(R) = U`. -/
theorem values_W_R_eq_U {β J W U : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hJR : J = 0)
    (h6 : W - U = β * (J + W - 0 - U)) : ¬ W < U :=
  fun h => absurd ((values_private_efficiency hβ0 hβ1 h6).2.1.mp hJR) h.ne

/-- Pissarides, (2.11), p. 43, for a general output `Y`: substituting the wage into (2.4) gives
`(r + λ)J(x) = (1 − β)(Y(x) − z) − βpcθ + λ∫_R^1 J dG`. -/
theorem values_eq_2_11_gen {μ : Measure ℝ} {J w Y : ℝ → ℝ} {r lam β p c z θ R x : ℝ}
    (h4 : r * J x = Y x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h10 : w x = (1 - β) * z + β * (Y x + p * c * θ)) :
    (r + lam) * J x = (1 - β) * (Y x - z) - β * p * c * θ + lam * ∫ s in Set.Ioi R, J s ∂μ := by
  rw [h10] at h4
  linarith

/-- Pissarides, (2.11), p. 43: "Substitution of the wage equation into (2.4) gives
`(r + λ)J(x) = (1 − β)(px − z) − βpcθ + λ∫_R^1 J(s)dG(s)`." -/
theorem eq_2_11 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p c z θ R x : ℝ}
    (h4 : r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h10 : w x = (1 - β) * z + β * p * (x + c * θ)) :
    (r + lam) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ :=
  values_eq_2_11_gen (Y := fun x => p * x) h4 (by rw [h10]; ring)

/-- Pissarides, (2.12), p. 43, for a general output `Y`: subtracting (2.11) at `x = R`, where
`J(R) = 0`, gives `(r + λ)J(x) = (1 − β)(Y(x) − Y(R))`. -/
theorem values_eq_2_12_gen {μ : Measure ℝ} {J Y : ℝ → ℝ} {r lam β p c z θ R x : ℝ}
    (hx : (r + lam) * J x = (1 - β) * (Y x - z) - β * p * c * θ + lam * ∫ s in Set.Ioi R, J s ∂μ)
    (hR : (r + lam) * J R = (1 - β) * (Y R - z) - β * p * c * θ + lam * ∫ s in Set.Ioi R, J s ∂μ)
    (hJR : J R = 0) : (r + lam) * J x = (1 - β) * (Y x - Y R) := by
  rw [hJR, mul_zero] at hR
  linarith

/-- Pissarides, (2.12), p. 43: "Evaluating now (2.11) at `x = R` and subtracting the resulting
equation from (2.11) after noting that `J(R) = 0` ... `(r + λ)J(x) = (1 − β)p(x − R)`." -/
theorem eq_2_12 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β p c z θ R x : ℝ}
    (hx : (r + lam) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (hR : (r + lam) * J R = (1 - β) * (p * R - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (hJR : J R = 0) : (r + lam) * J x = (1 - β) * p * (x - R) := by
  rw [values_eq_2_12_gen (Y := fun x => p * x) hx hR hJR]
  ring

/-- Pissarides, (2.13), p. 43 (the integral step): if `(r + λ)J(s) = (1 − β)A(s − R)` for all `s`
(with `r + λ ≠ 0`) then `∫_R^1 J(s)dG(s) = (1 − β)A/(r + λ) · ∫_R^1 (s − R)dG(s)`. -/
theorem values_int_J {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β A R : ℝ} (hrl : r + lam ≠ 0)
    (h12 : ∀ s, (r + lam) * J s = (1 - β) * A * (s - R)) :
    ∫ s in Set.Ioi R, J s ∂μ = (1 - β) * A / (r + lam) * jd_Phi μ R := by
  have e : J = fun s => (1 - β) * A / (r + lam) * (s - R) := by
    funext s
    rw [div_mul_eq_mul_div, eq_div_iff hrl]
    linarith [h12 s]
  rw [e, integral_const_mul, jd_Phi_eq_setIntegral]

/-- Pissarides, (2.13), p. 43: "Substitution now of `J(x)` from (2.12) into the integral
expression of (2.11), gives `(r + λ)J(x) = (1 − β)(px − z) − βpcθ +
(λ(1 − β)p/(r + λ))∫_R^1 (s − R)dG(s)`." -/
theorem eq_2_13 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β p c z θ R x : ℝ} (hrl : r + lam ≠ 0)
    (h11 : (r + lam) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (h12 : ∀ s, (r + lam) * J s = (1 - β) * p * (s - R)) :
    (r + lam) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * (1 - β) * p / (r + lam) * jd_Phi μ R := by
  rw [h11, values_int_J hrl h12]
  ring

/-- Pissarides, (2.14), p. 43: (2.12) at `x = 1` and free entry (2.8) give the job creation
condition `(1 − β)(1 − R)/(r + λ) = c/q(θ)`. -/
theorem eq_2_14 {J₁ r lam β p c R qθ : ℝ} (hp : p ≠ 0) (hrl : r + lam ≠ 0) (hq : qθ ≠ 0)
    (h12 : (r + lam) * J₁ = (1 - β) * p * (1 - R)) (h8 : J₁ = p * c / qθ) :
    (1 - β) * (1 - R) / (r + lam) = c / qθ := by
  rw [h8] at h12
  field_simp
  field_simp at h12
  linear_combination -h12

/-- Pissarides, (2.15), p. 44: (2.13) at `x = R` with `J(R) = 0` gives the job destruction
condition `R − z/p − βcθ/(1 − β) + (λ/(r + λ))∫_R^1 (s − R)dG(s) = 0`. -/
theorem eq_2_15 {μ : Measure ℝ} {r lam β p c z θ R : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (hrl : r + lam ≠ 0)
    (h13 : (r + lam) * 0 = (1 - β) * (p * R - z) - β * p * c * θ +
      lam * (1 - β) * p / (r + lam) * jd_Phi μ R) :
    R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R = 0 := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R =
      ((1 - β) * (p * R - z) - β * p * c * θ + lam * (1 - β) * p / (r + lam) * jd_Phi μ R) /
        ((1 - β) * p) := by
    field_simp
  rw [e, ← h13, mul_zero, zero_div]

/-- Pissarides, pp. 41–44 (the four equations "uniquely solve" the steady state): if `(R, θ)`
satisfies the job destruction condition (2.15), `r > 0`, `r + λ > 0`, `β < 1` and `p ≠ 0`, then
`J(x) = (1 − β)p(x − R)/(r + λ)`, `w(x)` from (2.10), `rU = z + βpcθ/(1 − β)` and `W` from the
sharing rule solve the value equations (2.4)–(2.6) with `V = 0` and `J(R) = 0`. -/
theorem values_solution_exists {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z θ R : ℝ} (hr : 0 < r)
    (hrl : 0 < r + lam) (hβ1 : β < 1) (hp : p ≠ 0)
    (h15 : R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R = 0) :
    ∃ J W w : ℝ → ℝ, ∃ U : ℝ,
      (∀ x, r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x) ∧
      (∀ x, r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U - lam * W x) ∧
      (∀ x, W x - U = β * (J x + W x - 0 - U)) ∧ r * U = z + β / (1 - β) * p * c * θ ∧
      J R = 0 ∧ (∀ x, w x = (1 - β) * z + β * p * (x + c * θ)) ∧
      IntegrableOn J (Set.Ioi R) μ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  set k : ℝ := (1 - β) * p / (r + lam) with hk
  set U : ℝ := (z + β / (1 - β) * p * c * θ) / r with hU
  set J : ℝ → ℝ := fun x => k * (x - R) with hJ
  set w : ℝ → ℝ := fun x => (1 - β) * z + β * p * (x + c * θ) with hw
  set W : ℝ → ℝ := fun x => U + β / (1 - β) * J x with hW
  have hJint : Integrable J μ := (hint.sub (integrable_const R)).const_mul k
  have hIJ : ∫ s in Set.Ioi R, J s ∂μ = k * jd_Phi μ R := by
    rw [hJ, integral_const_mul, jd_Phi_eq_setIntegral]
  have hIW : ∫ s in Set.Ioi R, W s ∂μ =
      U * μ.real (Set.Ioi R) + β / (1 - β) * (k * jd_Phi μ R) := by
    rw [hW, integral_add (integrable_const _) (hJint.integrableOn.const_mul _), setIntegral_const,
      integral_const_mul, hIJ, smul_eq_mul, mul_comm]
  have hG := distribution_G_add μ R
  have hrU : r * U = z + β / (1 - β) * p * c * θ := by rw [hU]; field_simp
  -- the job destruction condition, cleared of denominators
  have hJD : (1 - β) * p * R = (1 - β) * z + β * p * c * θ - lam * k * jd_Phi μ R := by
    have e : (1 - β) * p * (R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R) =
        (1 - β) * p * R - ((1 - β) * z + β * p * c * θ - lam * k * jd_Phi μ R) := by
      rw [hk]; field_simp; ring
    rw [h15, mul_zero] at e
    linarith
  have h4 : ∀ x, r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x := by
    intro x
    rw [hIJ]
    have hkr : (r + lam) * k = (1 - β) * p := by rw [hk]; field_simp
    simp only [hJ, hw]
    linear_combination (x - R) * hkr - hJD
  refine ⟨J, W, w, U, h4, fun x => ?_, fun x => ?_, hrU, by simp [hJ], fun x => rfl,
    hJint.integrableOn⟩
  · rw [hIW]
    have e4 := h4 x
    rw [hIJ] at e4
    simp only [hW]
    have hwa : (1 + β / (1 - β)) * w x = z + β / (1 - β) * p * c * θ + β / (1 - β) * p * x := by
      simp only [hw]; field_simp; ring
    linear_combination hrU + (β / (1 - β)) * e4 - hwa - lam * U * hG
  · simp only [hW]
    field_simp
    ring

end Pissarides.JobDestruction
