/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Statics

/-!
# §2.3: a multiplicative (mean-preserving) shift of the productivity distribution

Pissarides, §2.3, pp. 50–53, (2.21)–(2.31). Productivities become `x(h) = x + h(x − x̄)` (2.21);
the effects of `h` are evaluated at `h = 0` by implicit differentiation of the reworked
job creation and job destruction conditions (2.22)–(2.23).

The comparative statics are split in two steps.

1. *Derivatives along a solution path* (`eq_2_24_25`): if `R(h)`, `θ(h)` solve (2.22)–(2.23) near
   `h = 0` and are differentiable at `0`, `q` is differentiable at `θ(0)` and `G` has no atom at
   `R(0)`, then `(R′, θ′)` satisfies the linear equations (2.24)–(2.25), with the elasticity
   `η(θ) = −θq′(θ)/q(θ)` of (2.26). `shifts_instance`: these hypotheses hold together in an
   example (point mass at `1`, `q(θ) = 1/θ`).
2. *Signs from the linear system* (`shifts_linear`, used also in `Parameters`): the system
   `DR′ = Ω + kθ′`, `mθ′ = n(a − R′)` with `D, m, n > 0`, `k ≥ 0` has exactly one solution, with
   `(mD + nk)θ′ = n(Da − Ω)` and `(mD + nk)R′ = mΩ + nka`. Then `eq_2_27`, `eq_2_28` and
   `shifts_theta_pos` give `∂θ/∂h > 0`, and `eq_2_30`, `eq_2_31`, `shifts_R_pos` give
   `∂R/∂h > 0` under `z ≤ px̄`.

Also: `shifts_condMean_ge`: in equilibrium `z ≤ pE(x | x ≥ R)` (p. 50);
`eq_2_21_23` derives (2.22)–(2.23) from the value equations with output
`p((1 + h)x − hx̄)`; `shifts_JC_h`: higher `h` raises `θ` at given `R` (p. 51);
`shifts_JD_shift`: at given `θ` the job destruction curve shifts up iff `x̄ > rU/p`;
`shifts_JD_shift_counterexample`: the book's condition `x̄ ≥ rU` does not ensure it.

Corrections: p. 51 prints "`x̄ ≥ rU`, the reservation wage of the unemployed" where `x̄ ≥ rU/p` is
meant (units); the positivity of (2.28) needs a nondegenerate distribution (`x̄ < 1`) and `r > 0`.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- The derivative of the option value along a path: at a non-atom `R(t)` of `G`,
`d/dt ∫_{R(t)}^1 (s − R(t))dG(s) = −(1 − G(R(t)))R′(t)` (Miao `jd_Phi_hasDerivAt`). -/
theorem shifts_Phi_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {R : ℝ → ℝ} {R' t : ℝ} (hR : HasDerivAt R R' t)
    (hatom : μ {R t} = 0) :
    HasDerivAt (fun s => jd_Phi μ (R s)) (-(1 - jd_G μ (R t)) * R') t := by
  rw [jd_one_sub_G]
  exact (jd_Phi_hasDerivAt hint hatom).comp t hR

/-- Pissarides, (2.25)–(2.26), p. 51: the derivative of the expected hiring cost along a path,
`d/dt c/q(θ(t)) = (cη(θ)/(θq(θ)))θ′`, with the elasticity `η(θ) = −θq′(θ)/q(θ)` (2.26). -/
theorem shifts_cost_hasDerivAt {q θ : ℝ → ℝ} {q' θ' c η t : ℝ} (hθ : HasDerivAt θ θ' t)
    (hq : HasDerivAt q q' (θ t)) (hq0 : q (θ t) ≠ 0) (hθ0 : θ t ≠ 0)
    (hη : η = -(θ t) * q' / q (θ t)) :
    HasDerivAt (fun s => c / q (θ s)) (c * η / (θ t * q (θ t)) * θ') t := by
  have h1 : HasDerivAt (fun s => c / q (θ s)) ((0 * q (θ t) - c * (q' * θ')) / q (θ t) ^ 2) t :=
    (hasDerivAt_const t c).div (hq.comp t hθ) hq0
  convert h1 using 1
  rw [hη]
  field_simp
  ring

/-- Pissarides, (2.21)–(2.23), p. 51: "Reworking the job creation and job destruction conditions
for `x(h)` as defined in (2.21) gives (2.22) and (2.23)": with output
`p((1 + h)x − hx̄)`, the affine form (2.12) for all `s`, (2.11) at `x = R` with `J(R) = 0`, and
`J(1) = pc/q(θ)` give `(1 − β)(1 + h)(1 − R)/(r + λ) = c/q(θ)` (2.22) and
`(1 + h)R − hx̄ + ((1 + h)λ/(r + λ))∫_R^1 (s − R)dG(s) = z/p + βcθ/(1 − β)` (2.23). -/
theorem eq_2_21_23 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β p c z θ R h xbar qθ : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam) (hq : qθ ≠ 0)
    (h11 : (r + lam) * J R = (1 - β) * (p * ((1 + h) * R - h * xbar) - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (h12 : ∀ s, (r + lam) * J s =
      (1 - β) * (p * ((1 + h) * s - h * xbar) - p * ((1 + h) * R - h * xbar)))
    (hJR : J R = 0) (h8 : J 1 = p * c / qθ) :
    (1 - β) * (1 + h) * (1 - R) / (r + lam) = c / qθ ∧
      (1 + h) * R - h * xbar + (1 + h) * lam / (r + lam) * jd_Phi μ R =
        z / p + β / (1 - β) * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have h12' : ∀ s, (r + lam) * J s = (1 - β) * (p * (1 + h)) * (s - R) := fun s => by
    rw [h12 s]; ring
  refine ⟨?_, ?_⟩
  · have e := h12' 1
    rw [h8] at e
    field_simp
    field_simp at e
    linear_combination -e
  · rw [values_int_J hrl.ne' h12', hJR, mul_zero] at h11
    have e : (1 + h) * R - h * xbar + (1 + h) * lam / (r + lam) * jd_Phi μ R -
        (z / p + β / (1 - β) * c * θ) =
        ((1 - β) * (p * ((1 + h) * R - h * xbar) - z) - β * p * c * θ +
          lam * ((1 - β) * (p * (1 + h)) / (r + lam) * jd_Phi μ R)) / ((1 - β) * p) := by
      field_simp
      ring
    rw [← h11, zero_div] at e
    linarith

/-- Pissarides, (2.24)–(2.25), p. 51: "Differentiation of (2.23) gives
`[1 − (λ/(r + λ))(1 − G(R))]∂R/∂h = x̄ − R − (λ/(r + λ))∫_R^1 (s − R)dG(s) + (β/(1 − β))c∂θ/∂h`"
and "Differentiation also of (2.22) with respect to `h` gives
`(cη(θ)/(θq(θ)))∂θ/∂h = ((1 − β)/(r + λ))[1 − R − ∂R/∂h]`", at `h = 0`, for a solution path
`(R(h), θ(h))` of (2.22)–(2.23) differentiable at `0`. -/
theorem eq_2_24_25 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q R θ : ℝ → ℝ} {r lam β p c z xbar R' θ' q' η : ℝ} (hrl : r + lam ≠ 0)
    (hR : HasDerivAt R R' 0) (hθ : HasDerivAt θ θ' 0) (hq : HasDerivAt q q' (θ 0))
    (hq0 : q (θ 0) ≠ 0) (hθ0 : θ 0 ≠ 0) (hη : η = -(θ 0) * q' / q (θ 0))
    (hatom : μ {R 0} = 0)
    (hJC : ∀ᶠ h in 𝓝 0, (1 - β) * (1 + h) * (1 - R h) / (r + lam) = c / q (θ h))
    (hJD : ∀ᶠ h in 𝓝 0, (1 + h) * R h - h * xbar + (1 + h) * lam / (r + lam) * jd_Phi μ (R h) =
      z / p + β / (1 - β) * c * θ h) :
    (1 - lam / (r + lam) * (1 - jd_G μ (R 0))) * R' =
        xbar - R 0 - lam / (r + lam) * jd_Phi μ (R 0) + β / (1 - β) * c * θ' ∧
      c * η / (θ 0 * q (θ 0)) * θ' = (1 - β) / (r + lam) * (1 - R 0 - R') := by
  have hP := shifts_Phi_hasDerivAt hint hR hatom
  have hC := shifts_cost_hasDerivAt (c := c) hθ hq hq0 hθ0 hη
  have hid : HasDerivAt (fun h : ℝ => 1 + h) 1 0 := (hasDerivAt_id' 0).const_add 1
  constructor
  · have hd := ((((hid.mul hR).sub ((hasDerivAt_id' 0).mul_const xbar)).add
      ((hid.mul_const (lam / (r + lam))).mul hP)).sub
      ((hθ.const_mul (β / (1 - β) * c)).const_add (z / p)))
    have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun h => (1 + h) * R h - h * xbar + (1 + h) * (lam / (r + lam)) * jd_Phi μ (R h) -
        (z / p + β / (1 - β) * c * θ h)) (by
        filter_upwards [hJD] with h hh
        linear_combination hh)
    have := hd.unique h0
    linear_combination this
  · have hd := (((hid.const_mul (1 - β)).mul (hR.const_sub 1)).div_const (r + lam)).sub hC
    have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun h => (1 - β) * (1 + h) * (1 - R h) / (r + lam) - c / q (θ h)) (by
        filter_upwards [hJC] with h hh
        linear_combination hh)
    have := hd.unique h0
    field_simp at this ⊢
    linear_combination -this

/-- Pissarides, pp. 51–56 (the implicit-function step common to (2.24)–(2.25), (2.32)–(2.33),
(2.35)–(2.36) and (2.39)–(2.40)): for `D, m, n > 0` and `k ≥ 0` every solution of
`DR′ = Ω + kθ′`, `mθ′ = n(a − R′)` satisfies `(mD + nk)θ′ = n(Da − Ω)` and
`(mD + nk)R′ = mΩ + nka`, and exactly one solution exists. -/
theorem shifts_linear {D m n k Ω a : ℝ} (hD : 0 < D) (hm : 0 < m) (hn : 0 < n) (hk : 0 ≤ k) :
    (∀ R' θ', D * R' = Ω + k * θ' → m * θ' = n * (a - R') →
      (m * D + n * k) * θ' = n * (D * a - Ω) ∧ (m * D + n * k) * R' = m * Ω + n * k * a) ∧
      ∃! x : ℝ × ℝ, D * x.1 = Ω + k * x.2 ∧ m * x.2 = n * (a - x.1) := by
  have hdet : 0 < m * D + n * k := by positivity
  have key : ∀ R' θ', D * R' = Ω + k * θ' → m * θ' = n * (a - R') →
      (m * D + n * k) * θ' = n * (D * a - Ω) ∧ (m * D + n * k) * R' = m * Ω + n * k * a :=
    fun R' θ' h1 h2 => ⟨by linear_combination D * h2 - n * h1,
      by linear_combination m * h1 + k * h2⟩
  refine ⟨key, ⟨((m * Ω + n * k * a) / (m * D + n * k), n * (D * a - Ω) / (m * D + n * k)),
    ⟨?_, ?_⟩, ?_⟩⟩
  · field_simp; ring
  · field_simp; ring
  · rintro ⟨R', θ'⟩ ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := key R' θ' h1 h2
    simp only [Prod.mk.injEq]
    constructor
    · rw [eq_div_iff hdet.ne']; linarith
    · rw [eq_div_iff hdet.ne']; linarith

/-- Pissarides, (2.27), p. 52: "Substitution of `∂R/∂h` from (2.24) into (2.25) reveals that the
sign of `∂θ/∂h` is the same as the sign of
`[1 − (λ/(r + λ))(1 − G(R))](1 − R) − x̄ + R + (λ/(r + λ))∫_R^1 (s − R)dG(s)`" (when
`1 − (λ/(r + λ))(1 − G(R)) > 0`, `cη/(θq) > 0`, `r + λ > 0`, `0 ≤ β < 1`, `c ≥ 0`). -/
theorem eq_2_27 {r lam β c η θ qθ R G Φ xbar R' θ' : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 ≤ c) (hD : 0 < 1 - lam / (r + lam) * (1 - G))
    (hm : 0 < c * η / (θ * qθ))
    (h24 : (1 - lam / (r + lam) * (1 - G)) * R' = xbar - R - lam / (r + lam) * Φ +
      β / (1 - β) * c * θ')
    (h25 : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (1 - R - R')) :
    (0 < θ' ↔ 0 < (1 - lam / (r + lam) * (1 - G)) * (1 - R) - xbar + R +
      lam / (r + lam) * Φ) := by
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have hk : 0 ≤ β / (1 - β) * c := mul_nonneg (div_nonneg hβ0 (by linarith)) hc
  obtain ⟨e1, -⟩ := (shifts_linear (Ω := xbar - R - lam / (r + lam) * Φ) (a := 1 - R) hD hm hn hk).1
    R' θ' (by linear_combination h24) h25
  have hdet : 0 < c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
      (1 - β) / (r + lam) * (β / (1 - β) * c) := by positivity
  constructor
  · intro h
    have : 0 < (1 - β) / (r + lam) * ((1 - lam / (r + lam) * (1 - G)) * (1 - R) -
        (xbar - R - lam / (r + lam) * Φ)) := by rw [← e1]; positivity
    have := pos_of_mul_pos_right this hn.le
    linarith
  · intro h
    have : 0 < (c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
        (1 - β) / (r + lam) * (β / (1 - β) * c)) * θ' := by
      rw [e1]; exact mul_pos hn (by linarith)
    exact pos_of_mul_pos_right this hdet.le

/-- Pissarides, (2.28), p. 52: "Collecting terms, we find that the sign of (2.27) is the same as
the sign of `1 − x̄ − (λ/(r + λ))∫_R^1 (1 − s)dG(s)`": the two expressions are equal. -/
theorem eq_2_28 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    (r lam R : ℝ) :
    (1 - lam / (r + lam) * (1 - jd_G μ R)) * (1 - R) - (∫ s, s ∂μ) + R +
        lam / (r + lam) * jd_Phi μ R =
      1 - (∫ s, s ∂μ) - lam / (r + lam) * ∫ s in Set.Ioi R, (1 - s) ∂μ := by
  rw [distribution_int_one_sub hint]
  ring

/-- Pissarides, pp. 51–52: "Hence the effect of higher `h` on `θ` is positive": for a solution
`(∂R/∂h, ∂θ/∂h)` of (2.24)–(2.25), with support in `[0, 1]`, `x̄ < 1`, `r > 0`, `λ ≥ 0`,
`0 ≤ β < 1`, `c ≥ 0` and `cη/(θq) > 0`, `∂θ/∂h > 0`. -/
theorem shifts_theta_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {r lam β c η θ qθ R R' θ' : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 ≤ c) (hx : ∫ s, s ∂μ < 1)
    (hm : 0 < c * η / (θ * qθ))
    (h24 : (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' = (∫ s, s ∂μ) - R -
      lam / (r + lam) * jd_Phi μ R + β / (1 - β) * c * θ')
    (h25 : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (1 - R - R')) : 0 < θ' := by
  have hrl : 0 < r + lam := by linarith
  have hD : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R) := by
    have hk : lam / (r + lam) < 1 := (div_lt_one hrl).mpr (by linarith)
    have hk0 : 0 ≤ lam / (r + lam) := div_nonneg hlam hrl.le
    have := jd_G_mem μ R
    nlinarith
  refine (eq_2_27 hrl hβ0 hβ1 hc hD hm h24 h25).mpr ?_
  rw [eq_2_28 hint]
  exact distribution_eq_2_28_pos h1 hint hr hlam hx

/-- Pissarides, (2.30), p. 52: "we substitute `∂θ/∂h` from (2.25) into (2.24) and find that the
sign of `∂R/∂h` is the same as the sign of
`x̄ − R − (λ/(r + λ))∫_R^1 (s − R)dG(s) + (βθq(θ)/η(θ))(1 − R)/(r + λ)`": with
`m = cη/(θq)`, `(mD + nk)∂R/∂h = m·(2.30)`, so the signs agree. -/
theorem eq_2_30 {r lam β c η θ qθ R G Φ xbar R' θ' : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 < c) (hη : 0 < η) (hθ : 0 < θ) (hq : 0 < qθ)
    (hD : 0 < 1 - lam / (r + lam) * (1 - G))
    (h24 : (1 - lam / (r + lam) * (1 - G)) * R' = xbar - R - lam / (r + lam) * Φ +
      β / (1 - β) * c * θ')
    (h25 : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (1 - R - R')) :
    (0 < R' ↔ 0 < xbar - R - lam / (r + lam) * Φ + β * θ * qθ / η * ((1 - R) / (r + lam))) := by
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have hk : 0 ≤ β / (1 - β) * c := mul_nonneg (div_nonneg hβ0 (by linarith)) hc.le
  have hm : 0 < c * η / (θ * qθ) := by positivity
  obtain ⟨-, e2⟩ := (shifts_linear (Ω := xbar - R - lam / (r + lam) * Φ) (a := 1 - R) hD hm hn hk).1
    R' θ' (by linear_combination h24) h25
  have h1 : (1 - β) ≠ 0 := by linarith
  have e3 : c * η / (θ * qθ) * (xbar - R - lam / (r + lam) * Φ) +
      (1 - β) / (r + lam) * (β / (1 - β) * c) * (1 - R) =
      c * η / (θ * qθ) * (xbar - R - lam / (r + lam) * Φ +
        β * θ * qθ / η * ((1 - R) / (r + lam))) := by
    field_simp
  rw [e3] at e2
  have hdet : 0 < c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
      (1 - β) / (r + lam) * (β / (1 - β) * c) := by positivity
  constructor
  · intro h
    have : 0 < c * η / (θ * qθ) * (xbar - R - lam / (r + lam) * Φ +
        β * θ * qθ / η * ((1 - R) / (r + lam))) := by rw [← e2]; positivity
    exact pos_of_mul_pos_right this hm.le
  · intro h
    have : 0 < (c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
        (1 - β) / (r + lam) * (β / (1 - β) * c)) * R' := by rw [e2]; positivity
    exact pos_of_mul_pos_right this hdet.le

/-- Pissarides, (2.31), p. 52: "Making use of the job creation condition (2.14) to get rid of
`1 − R` from the last term", (2.30) equals
`x̄ − R − (λ/(r + λ))∫_R^1 (s − R)dG(s) + βcθ/((1 − β)η(θ))`. -/
theorem eq_2_31 {r lam β c η θ qθ R Φ xbar : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hη : η ≠ 0) (hq : qθ ≠ 0) (hJC : (1 - β) * (1 - R) / (r + lam) = c / qθ) :
    xbar - R - lam / (r + lam) * Φ + β * θ * qθ / η * ((1 - R) / (r + lam)) =
      xbar - R - lam / (r + lam) * Φ + β / ((1 - β) * η) * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : (1 - R) / (r + lam) = c / qθ / (1 - β) := by
    rw [← hJC]; field_simp
  rw [e]
  field_simp

/-- Pissarides, pp. 52–53: "(2.31) ... is unambiguously positive under the restriction
`x̄ ≥ z/p`, given the job destruction condition (2.15) and the fact that `0 ≤ η(θ) ≤ 1`": for a
solution of (2.24)–(2.25) at an equilibrium `(R, θ)` (2.14)–(2.15) with `θ > 0`, `0 < η < 1`,
`0 < β < 1`, `c, p > 0`, `x̄ ≥ z/p`, `∂R/∂h > 0`. -/
theorem shifts_R_pos {μ : Measure ℝ} {r lam β p c z η θ qθ R xbar R' θ' : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1)
    (hθ : 0 < θ) (hq : 0 < qθ) (hD : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R))
    (hx : z / p ≤ xbar) (hJC : (1 - β) * (1 - R) / (r + lam) = c / qθ)
    (hJD : equilibrium_JD μ r lam β p c z R θ)
    (h24 : (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' = xbar - R -
      lam / (r + lam) * jd_Phi μ R + β / (1 - β) * c * θ')
    (h25 : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (1 - R - R')) : 0 < R' := by
  refine (eq_2_30 hrl hβ0.le hβ1 hc hη0 hθ hq hD h24 h25).mpr ?_
  rw [eq_2_31 hrl hβ1 hη0.ne' hq.ne' hJC]
  rw [equilibrium_JD_iff] at hJD
  have h1 : 0 < 1 - β := by linarith
  have hk : β / ((1 - β) * η) * c * θ - β * c / (1 - β) * θ > 0 := by
    have e : β / ((1 - β) * η) * c * θ - β * c / (1 - β) * θ =
        β * c * θ / (1 - β) * ((1 - η) / η) := by field_simp
    rw [e]
    exact mul_pos (by positivity) (div_pos (by linarith) hη0)
  linarith

/-- Pissarides, p. 51 (corrected): at given `θ` (`∂θ/∂h = 0`), (2.24) shifts the job destruction
curve by `[1 − (λ/(r + λ))(1 − G(R))]∂R/∂h = x̄ − R − (λ/(r + λ))Φ(R)`, and with (2.15) and
`rU = z + βpcθ/(1 − β)` (2.9) this is `x̄ − rU/p`: the curve shifts up iff `x̄ > rU/p` (the book
prints "`x̄ ≥ rU`"). -/
theorem shifts_JD_shift {μ : Measure ℝ} {r lam β p c z θ R U xbar R' : ℝ} (hp : 0 < p)
    (hD : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R)) (h9 : r * U = z + β / (1 - β) * p * c * θ)
    (hJD : equilibrium_JD μ r lam β p c z R θ)
    (h24 : (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' = xbar - R -
      lam / (r + lam) * jd_Phi μ R + β / (1 - β) * c * 0) :
    xbar - R - lam / (r + lam) * jd_Phi μ R = xbar - r * U / p ∧ (0 < R' ↔ r * U / p < xbar) := by
  rw [equilibrium_JD_iff] at hJD
  have e : xbar - R - lam / (r + lam) * jd_Phi μ R = xbar - r * U / p := by
    rw [h9]
    have : (z + β / (1 - β) * p * c * θ) / p = z / p + β * c / (1 - β) * θ := by
      field_simp
    rw [this]
    linarith
  refine ⟨e, ?_⟩
  rw [mul_zero, add_zero, e] at h24
  constructor
  · intro h
    have : 0 < (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' := mul_pos hD h
    linarith
  · intro h
    have : 0 < (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' := by linarith
    exact pos_of_mul_pos_right this hD.le

/-- Pissarides, p. 51 ("it would shift it up if the restriction was strengthened to `x̄ ≥ rU`"),
counterexample: with `G = ½δ_{1/2} + ½δ_1` (`x̄ = 3/4`), `r = λ = 1`, `β = 1/2`, `p = 4/5`,
`c = 1`, `z = 29/50`, the pair `(R, θ) = (9/10, 1/5)` satisfies (2.15), `rU = 37/50 ≤ x̄`, yet
`x̄ − R − (λ/(r + λ))Φ(R) = −7/40 < 0`: at given `θ` the job destruction curve shifts down. -/
theorem shifts_JD_shift_counterexample :
    let μ := distribution_twoPoint (1 / 2) (1 / 2)
    equilibrium_JD μ 1 1 (1 / 2) (4 / 5) 1 (29 / 50) (9 / 10) (1 / 5) ∧
      (1 : ℝ) * (37 / 50) = 29 / 50 + (1 / 2) / (1 - 1 / 2) * (4 / 5) * 1 * (1 / 5) ∧
      (1 : ℝ) * (37 / 50) ≤ ∫ s, s ∂μ ∧
      (∫ s, s ∂μ) - 9 / 10 - 1 / (1 + 1) * jd_Phi μ (9 / 10) = -7 / 40 := by
  intro μ
  obtain ⟨-, -, -, hmean, -, -, hP, -, -⟩ := distribution_twoPoint_facts (a := 1 / 2) (w := 1 / 2)
    (R := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · unfold equilibrium_JD
    rw [hP]; norm_num
  · rw [hmean]; norm_num
  · rw [hmean, hP]; norm_num

/-- Pissarides, p. 50: the restriction `z ≤ px̄` "is always satisfied by the conditional
productivity mean, `z ≤ pE(x | x ≥ R)`": at a solution of (2.15) with `θ ≥ 0`, `r > 0`, `λ ≥ 0`,
`0 ≤ β < 1`, `c ≥ 0`, `p > 0` and `μ(R, 1] > 0`, `z/p ≤ E(x | x > R)`. -/
theorem shifts_condMean_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z R θ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hm : 0 < μ.real (Set.Ioi R))
    (hJD : equilibrium_JD μ r lam β p c z R θ) : z / p ≤ equilibrium_condMean μ R := by
  rw [equilibrium_JD_iff] at hJD
  have hrl : 0 < r + lam := by linarith
  have hI : ∫ s in Set.Ioi R, s ∂μ = R * μ.real (Set.Ioi R) + jd_Phi μ R := by
    rw [jd_Phi_eq_setIntegral, integral_sub hint.integrableOn (integrable_const R),
      setIntegral_const, smul_eq_mul]
    ring
  have hP := jd_Phi_nonneg μ R
  have hm1 : μ.real (Set.Ioi R) ≤ 1 := measureReal_le_one
  have hk1 : lam / (r + lam) ≤ 1 := (div_le_one hrl).mpr (by linarith)
  have hk : 0 ≤ β * c / (1 - β) * θ :=
    mul_nonneg (div_nonneg (mul_nonneg hβ0 hc) (by linarith)) hθ
  have hE : R + jd_Phi μ R ≤ equilibrium_condMean μ R := by
    rw [equilibrium_condMean, hI, le_div_iff₀ hm]
    nlinarith
  nlinarith

/-- Pissarides, p. 51: "higher `h` shifts to the right the job creation curve in figure 2.1,
implying more job creation at given `R`": at given `R < 1`, `h₁ < h₂` (with `1 + h₁ > 0`) gives
`θ₁ < θ₂` on (2.22). -/
theorem shifts_JC_h {q : ℝ → ℝ} {r lam β c R h₁ h₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hR : R < 1) (hc : 0 < c) (hhh : h₁ < h₂) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : (1 - β) * (1 + h₁) * (1 - R) / (r + lam) = c / q θ₁)
    (h₂ : (1 - β) * (1 + h₂) * (1 - R) / (r + lam) = c / q θ₂) : θ₁ < θ₂ := by
  refine equilibrium_theta_of_cost hc hq hanti hθ₁ hθ₂ ?_
  rw [← h₁, ← h₂]
  refine div_lt_div_of_pos_right ?_ hrl
  have : 0 < (1 - β) * (1 - R) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Pissarides, pp. 51–52 (the hypotheses of `eq_2_24_25` are satisfiable): for the point mass
at `1`, `q(θ) = 1/θ`, `r = λ = 1`, `β = 1/2`, `c = 1`, `z/p = 1/2`, the path
`R(h) = (1 + 3h)/(3(1 + h))`, `θ(h) = 1/6` solves (2.22)–(2.23) near `h = 0`, is differentiable,
and `R(0) = 1/3` is not an atom. -/
theorem shifts_instance :
    let R : ℝ → ℝ := fun h => (1 + 3 * h) / (3 * (1 + h))
    let θ : ℝ → ℝ := fun _ => 1 / 6
    let q : ℝ → ℝ := fun x => x⁻¹
    HasDerivAt R (2 / 3) 0 ∧ HasDerivAt θ 0 0 ∧ HasDerivAt q (-36) (θ 0) ∧ q (θ 0) ≠ 0 ∧
      θ 0 ≠ 0 ∧ Measure.dirac (1 : ℝ) {R 0} = 0 ∧
      (∀ᶠ h in 𝓝 0, (1 - 1 / 2) * (1 + h) * (1 - R h) / (1 + 1) = 1 / q (θ h)) ∧
      (∀ᶠ h in 𝓝 0, (1 + h) * R h - h * 1 + (1 + h) * 1 / (1 + 1) *
        jd_Phi (Measure.dirac (1 : ℝ)) (R h) = 1 / 2 + (1 / 2) / (1 - 1 / 2) * 1 * θ h) := by
  intro R θ q
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), h ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨?_, hasDerivAt_const _ _, ?_, by simp [q, θ], by simp [θ], ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun h : ℝ => 1 + 3 * h) 3 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 3).const_add 1
    have h2 : HasDerivAt (fun h : ℝ => 3 * (1 + h)) 3 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul 3
    have := h1.div h2 (by norm_num)
    convert this using 1
    norm_num
  · have := hasDerivAt_inv (show (1 / 6 : ℝ) ≠ 0 by norm_num)
    simp only [θ, q]
    convert this using 1
    norm_num
  · simp only [R]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  · filter_upwards [hev] with h hh
    obtain ⟨hh1, hh2⟩ := hh
    have hp : (1 + h) ≠ 0 := by linarith
    simp only [R, q, θ]
    field_simp
    ring
  · filter_upwards [hev] with h hh
    obtain ⟨hh1, hh2⟩ := hh
    have hp : 0 < 1 + h := by linarith
    have hR1 : (1 + 3 * h) / (3 * (1 + h)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    simp only [R, θ]
    rw [distribution_dirac_Phi, max_eq_left (by linarith)]
    field_simp
    ring

end Pissarides.JobDestruction
