/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Compensation
import PISLaborMarket.Matching

/-!
# §9.9: an alternative approach to the design of policy

Pissarides, §9.9, pp. 230–232.

* `design_scaled`, `eq_9_63`, `design_beveridge_mu`: a neutral improvement `m = μ̄m(su, v)` of
  the matching technology (9.63), `μ̄ > 0`, is again a matching function; it multiplies the
  job-finding rate by `μ̄` and shifts the Beveridge curve in.
* `eq_9_64`, `design_R_higher`: at given `θ`, the reservation productivity with policy exceeds the
  policy-free one iff `a + (1 − ρ)τ − pρ + rpF − z/(1 − t) < −z`, i.e. (9.64)
  `a + τ < (tz + b)/(1 − t) − rpF`; `design_9_64_directions`: with `F = 0`, more benefits, higher
  taxes (when `z + b > 0`) or lower subsidies move towards (9.64).
* `eq_9_65`, `design_9_65_general`, `design_9_65_printed`: at given `θ`, the job creation
  condition is unchanged iff `−ΔR/(r + λ) − ΔF + ΔH = 0`; the printed form with the levels `F`,
  `H` is the case of a policy-free (or `F = H`) starting point.
* `design_neutral`: a policy satisfying (9.64), with the hiring subsidy (9.65), gives the unique
  equilibrium `(R₁, θ₀)` with the policy-free tightness `θ₀` and `R₁ > R₀`.

Not formalised (`docs/source-map.md`): "any one of these policies improves welfare in the
presence of search externalities" (p. 232); the book gives no welfare computation.
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.63), p. 231: the neutrally improved matching function `m̄(X, Y) = μ̄m(X, Y)`,
`μ̄ > 0`, is again a matching function (positive, homogeneous of degree one, strictly increasing
in both arguments, jointly concave). -/
noncomputable def design_scaled (MF : DMMatchingFn) (m : ℝ) (hm : 0 < m) : DMMatchingFn where
  M := fun X Y => m * MF.M X Y
  pos := fun X Y hX hY => mul_pos hm (MF.pos X Y hX hY)
  homog := fun k X Y hk hX hY => by rw [MF.homog k X Y hk hX hY]; ring
  mono_u := fun X X' Y hX hXX hY => mul_lt_mul_of_pos_left (MF.mono_u X X' Y hX hXX hY) hm
  mono_v := fun X Y Y' hX hY hYY => mul_lt_mul_of_pos_left (MF.mono_v X Y Y' hX hY hYY) hm
  concave := by simpa only [smul_eq_mul] using MF.concave.smul hm.le

/-- Pissarides, (9.63), p. 231: "`μ̄` enters as a multiplicative parameter in the rate
`q(s, θ)`": `q̄(θ) = μ̄q(θ)`. -/
theorem eq_9_63 (MF : DMMatchingFn) {m : ℝ} (hm : 0 < m) (θ : ℝ) :
    dm_q (design_scaled MF m hm) θ = m * dm_q MF θ := rfl

/-- Pissarides, p. 231: a rise in `μ̄` "shifts the Beveridge curve inward, just as an exogenous
rise in intensity does": at given `θ > 0`, `λ/(λ + θq̄(θ))` strictly falls when `μ̄` rises. -/
theorem design_beveridge_mu (MF : DMMatchingFn) {lam θ m₁ m₂ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hm₁ : 0 < m₁) (hm : m₁ < m₂) :
    lam / (lam + θ * dm_q (design_scaled MF m₂ (hm₁.trans hm)) θ) <
      lam / (lam + θ * dm_q (design_scaled MF m₁ hm₁) θ) := by
  rw [eq_9_63, eq_9_63]
  have hq : 0 < dm_q MF θ := MF.pos _ _ (inv_pos.mpr hθ) one_pos
  have h1 : θ * (m₁ * dm_q MF θ) < θ * (m₂ * dm_q MF θ) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hm hq) hθ
  have h0 : 0 < θ * (m₁ * dm_q MF θ) := by positivity
  exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)

/-- Pissarides, (9.64), p. 232: with `b = ρ(1 − t)(p + τ)` the condition
`a + (1 − ρ)τ − pρ + rpF − z/(1 − t) < −z` is "more convenient to write ... as
`a + τ < (tz + b)/(1 − t) − rpF`". -/
theorem eq_9_64 {r p z t ρ τ a F b : ℝ} (ht : t < 1) (h22 : b = ρ * (1 - t) * (p + τ)) :
    a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) < -z ↔
      a + τ < (t * z + b) / (1 - t) - r * p * F := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have e : (t * z + b) / (1 - t) = z / (1 - t) - z + ρ * (p + τ) := by
    rw [h22]; field_simp; ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 232: "From (9.30) it follows that the reservation productivity `R` with policy
intervention is higher than in the policy-free environment if" (9.64): at given `θ`, if `R₀`
solves (2.15) and `R₁` solves (9.30), then `R₀ < R₁` iff
`a + (1 − ρ)τ − pρ + rpF − z/(1 − t) < −z` (for `r > 0`, `λ ≥ 0`, `p > 0`). -/
theorem design_R_higher {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z t ρ τ a F θ R₀ R₁ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hp : 0 < p) (ht : t < 1)
    (h₀ : equilibrium_JD μ r lam β p c z R₀ θ)
    (h₁ : destruction_JD μ r lam β p c z t ρ τ a F R₁ θ) :
    R₀ < R₁ ↔ a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) < -z := by
  rw [equilibrium_JD_iff] at h₀
  rw [statics_JD_form hp.ne' ht] at h₁
  have hrl : 0 < r + lam := by linarith
  have hD := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hk : destruction_k r p z t ρ τ a F = a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) := by
    unfold destruction_k; ring
  rw [← hk, ← hD.lt_iff_lt]
  rw [h₀, h₁]
  constructor
  · intro h
    have : destruction_k r p z t ρ τ a F / p < -z / p := by rw [neg_div]; linarith
    exact (div_lt_div_iff_of_pos_right hp).mp this
  · intro h
    have := div_lt_div_of_pos_right h hp
    rw [neg_div] at this
    linarith

/-- Pissarides, p. 232: "the policy needed to achieve the objective of raising job destruction
can be one of the following: more unemployment compensation, more taxes on employment, or less
subsidization of employment": with `F = 0`, the right-hand side `(tz + b)/(1 − t)` of (9.64) rises
with `b`, and with `t < 1` when `z + b > 0`, while the left-hand side rises with `a` and `τ`. -/
theorem design_9_64_directions {z b b' t t' : ℝ} (ht : t < 1) :
    (b < b' → (t * z + b) / (1 - t) < (t * z + b') / (1 - t)) ∧
      (0 < z + b → t < t' → t' < 1 → (t * z + b) / (1 - t) < (t' * z + b) / (1 - t')) := by
  refine ⟨fun h => div_lt_div_of_pos_right (by linarith) (by linarith), fun hzb h1 h2 => ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, (9.65), p. 232: starting from the policy-free job creation condition (2.14) at
`(R₀, θ)`, the policy job creation condition (9.33) holds at `(R₁, θ)` (the same tightness) iff
`−(R₁ − R₀)/(r + λ) − F + H = 0`. -/
theorem eq_9_65 {q : ℝ → ℝ} {r lam β c F H R₀ R₁ θ : ℝ} (hβ1 : β < 1) (hrl : r + lam ≠ 0)
    (h₀ : equilibrium_JC q r lam β c R₀ θ) :
    destruction_JC q r lam β c F H R₁ θ ↔ -((R₁ - R₀) / (r + lam)) - F + H = 0 := by
  unfold destruction_JC
  unfold equilibrium_JC at h₀
  rw [← h₀]
  have h1β : (1 - β) ≠ 0 := by linarith
  have e : (1 - β) * ((1 - R₁) / (r + lam) - F + H) - (1 - β) * (1 - R₀) / (r + lam) =
      (1 - β) * (-((R₁ - R₀) / (r + lam)) - F + H) := by field_simp; ring
  constructor
  · intro h
    have : (1 - β) * (-((R₁ - R₀) / (r + lam)) - F + H) = 0 := by rw [← e, h]; ring
    exact (mul_eq_zero.mp this).resolve_left h1β
  · intro h
    have : (1 - β) * ((1 - R₁) / (r + lam) - F + H) - (1 - β) * (1 - R₀) / (r + lam) = 0 := by
      rw [e, h, mul_zero]
    linarith

/-- Pissarides, (9.65), p. 232 (general form): from a starting point `(R₀, θ)` with firing tax `F₀`
and hiring subsidy `H₀`, the job creation condition (9.33) still holds at `(R₁, θ)` with `F₁`,
`H₁` iff `−ΔR/(r + λ) − ΔF + ΔH = 0`. -/
theorem design_9_65_general {q : ℝ → ℝ} {r lam β c F₀ H₀ F₁ H₁ R₀ R₁ θ : ℝ} (hβ1 : β < 1)
    (hrl : r + lam ≠ 0) (h₀ : destruction_JC q r lam β c F₀ H₀ R₀ θ) :
    destruction_JC q r lam β c F₁ H₁ R₁ θ ↔
      -((R₁ - R₀) / (r + lam)) - (F₁ - F₀) + (H₁ - H₀) = 0 := by
  unfold destruction_JC at h₀ ⊢
  rw [← h₀]
  have h1β : (1 - β) ≠ 0 := by linarith
  have e : (1 - β) * ((1 - R₁) / (r + lam) - F₁ + H₁) -
      (1 - β) * ((1 - R₀) / (r + lam) - F₀ + H₀) =
      (1 - β) * (-((R₁ - R₀) / (r + lam)) - (F₁ - F₀) + (H₁ - H₀)) := by field_simp; ring
  constructor
  · intro h
    have : (1 - β) * (-((R₁ - R₀) / (r + lam)) - (F₁ - F₀) + (H₁ - H₀)) = 0 := by
      rw [← e, h, sub_self]
    exact (mul_eq_zero.mp this).resolve_left h1β
  · intro h
    have := e
    rw [h, mul_zero] at this
    linarith

/-- Pissarides, (9.65), p. 232 (as printed): `−dR/(r + λ) − F + H = 0` mixes the change `dR`
with the levels `F`, `H`; it is the general condition only from a start with `F₀ = H₀` (e.g. the
policy-free economy). From `F₀ = 1`, `H₀ = 0` with no change (`dR = 0`, `F = 1`, `H = 0`) the job
creation condition is trivially unchanged, but the printed expression is `−1 ≠ 0`. -/
theorem design_9_65_printed {q : ℝ → ℝ} {r lam β c R θ F₀ H₀ F₁ H₁ dR : ℝ} :
    (F₀ = H₀ → (-(dR / (r + lam)) - F₁ + H₁ = -(dR / (r + lam)) - (F₁ - F₀) + (H₁ - H₀))) ∧
      (destruction_JC q r lam β c 1 0 R θ → destruction_JC q r lam β c 1 0 R θ) ∧
      -((R - R) / (r + lam)) - (1 : ℝ) + 0 ≠ 0 := by
  refine ⟨fun h => by rw [h]; ring, id, by simp⟩

/-- Pissarides, p. 232: "a policy that induces firms to destroy more jobs should be compensated
by hiring subsidies ... if the objective of policy is to increase job destruction but not
influence job creation". Let `(R₀, θ₀)`, `θ₀ > 0`, be the policy-free equilibrium, let a policy
satisfy (9.64) in the form `k < −z`, let `R₁` solve its job destruction condition (9.30) at `θ₀`,
and let the hiring subsidy satisfy (9.65), `H = F + (R₁ − R₀)/(r + λ)`. Then `R₀ < R₁`, `H > F`,
and `(R₁, θ₀)` is the unique solution of the policy system (9.30), (9.33). -/
theorem design_neutral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z t ρ τ a F R₀ R₁ θ₀ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (ht : t < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₀ : 0 < θ₀)
    (hC₀ : equilibrium_JC q r lam β c R₀ θ₀) (hD₀ : equilibrium_JD μ r lam β p c z R₀ θ₀)
    (h64 : a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) < -z)
    (hD₁ : destruction_JD μ r lam β p c z t ρ τ a F R₁ θ₀) :
    R₀ < R₁ ∧ F < F + (R₁ - R₀) / (r + lam) ∧
      destruction_JC q r lam β c F (F + (R₁ - R₀) / (r + lam)) R₁ θ₀ ∧
      ∀ R θ, 0 < θ → destruction_JD μ r lam β p c z t ρ τ a F R θ →
        destruction_JC q r lam β c F (F + (R₁ - R₀) / (r + lam)) R θ → R = R₁ ∧ θ = θ₀ := by
  have hrl : 0 < r + lam := by linarith
  have hR := (design_R_higher hint hr hlam hp ht hD₀ hD₁).mpr h64
  have hH : F < F + (R₁ - R₀) / (r + lam) := by
    have := div_pos (sub_pos.mpr hR) hrl; linarith
  have hC₁ : destruction_JC q r lam β c F (F + (R₁ - R₀) / (r + lam)) R₁ θ₀ :=
    (eq_9_65 hβ1 hrl.ne' hC₀).mpr (by ring)
  refine ⟨hR, hH, hC₁, fun R θ hθ hD hC => ?_⟩
  exact statics_unique hint hr hlam hβ0 hβ1 hc hp ht hq hanti hθ hθ₀ hD hD₁ hC hC₁

end Pissarides.Policy
