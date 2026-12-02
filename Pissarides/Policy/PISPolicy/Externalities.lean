/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Compensation
import PISEfficiency.Destruction

/-!
# §9.8: search externalities and policy

Pissarides, §9.8, pp. 229–230. The efficient job creation and job destruction conditions are
Chapter 2's (2.14)–(2.15) at labour's share `η` (Chapter 8's (8.21)–(8.22)). A policy package
makes the private conditions (9.30), (9.33) at share `β` coincide with them.

* `eq_9_59_60`: if the policy conditions and the efficient conditions both hold at `(R, θ)`, then
  (9.59) and (9.60) hold; `externality_iff`: conversely, under (9.59)–(9.60) the policy conditions
  at `(R, θ)` are equivalent to the efficient ones.
* `eq_9_61`, `externality_H_sign`: the optimal hiring subsidy (9.61); `H − F > 0` iff `β > η`.
* `eq_9_62`, `externality_vs_9_50`: the other instruments (9.62); compared with (9.50) the required
  `a + τ` is higher by `(β/(1 − β) − η/(1 − η))cpθ`, positive iff `β > η`.
* `externality_planner`: at the planner's steady state (Chapter 8's Euler conditions,
  `eq_8_21_8_22`), the package (9.61)–(9.62) makes `(R, θ)` satisfy the private conditions
  (9.30), (9.33).
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.59), p. 229: `(a + (1 − ρ)τ)/p − ρ + rF − z/(p(1 − t)) − βcθ/(1 − β)
= −z/p − ηcθ/(1 − η)`. -/
def externality_59 (r β η p c z t ρ τ a F θ : ℝ) : Prop :=
  (a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) - β / (1 - β) * c * θ =
    -(z / p) - η / (1 - η) * c * θ

/-- Pissarides, (9.60), p. 229: `−F + H − c/((1 − β)q(θ)) = −c/((1 − η)q(θ))`. -/
def externality_60 (β η c F H qθ : ℝ) : Prop :=
  -F + H - c / ((1 - β) * qθ) = -(c / ((1 - η) * qθ))

/-- Pissarides, (9.59)–(9.60), p. 229: "for efficiency, (9.30) and (9.33), respectively, require
that" (9.59) and (9.60): if the policy conditions (9.30), (9.33) at share `β` and the efficient
conditions ((2.14)–(2.15) at share `η`) both hold at `(R, θ)`, then (9.59) and (9.60) hold. -/
theorem eq_9_59_60 {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β η p c z t ρ τ a F H R θ : ℝ}
    (hβ1 : β < 1) (hη1 : η < 1)
    (hD : destruction_JD μ r lam β p c z t ρ τ a F R θ)
    (hC : destruction_JC q r lam β c F H R θ)
    (hDe : equilibrium_JD μ r lam η p c z R θ) (hCe : equilibrium_JC q r lam η c R θ) :
    externality_59 r β η p c z t ρ τ a F θ ∧ externality_60 β η c F H (q θ) := by
  unfold destruction_JD at hD
  unfold equilibrium_JD at hDe
  unfold destruction_JC at hC
  unfold equilibrium_JC at hCe
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1η : (1 - η) ≠ 0 := by linarith
  constructor
  · unfold externality_59
    have e1 : β * c / (1 - β) * θ = β / (1 - β) * c * θ := by ring
    have e2 : η * c / (1 - η) * θ = η / (1 - η) * c * θ := by ring
    rw [e1] at hD; rw [e2] at hDe
    linarith
  · unfold externality_60
    have h1 : (1 - R) / (r + lam) - F + H = c / q θ / (1 - β) := by
      rw [← hC]; field_simp
    have h2 : (1 - R) / (r + lam) = c / q θ / (1 - η) := by
      rw [← hCe]; field_simp
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    linarith

/-- Pissarides, pp. 229–230: under (9.59) and (9.60) the policy conditions (9.30), (9.33) at
share `β` hold at `(R, θ)` iff the efficient conditions ((2.14)–(2.15) at share `η`) do. -/
theorem externality_iff {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β η p c z t ρ τ a F H R θ : ℝ}
    (hβ1 : β < 1) (hη1 : η < 1)
    (h59 : externality_59 r β η p c z t ρ τ a F θ) (h60 : externality_60 β η c F H (q θ)) :
    (destruction_JD μ r lam β p c z t ρ τ a F R θ ∧ destruction_JC q r lam β c F H R θ) ↔
      (equilibrium_JD μ r lam η p c z R θ ∧ equilibrium_JC q r lam η c R θ) := by
  unfold destruction_JD equilibrium_JD destruction_JC equilibrium_JC
  unfold externality_59 at h59
  unfold externality_60 at h60
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1η : (1 - η) ≠ 0 := by linarith
  have e1 : β * c / (1 - β) * θ = β / (1 - β) * c * θ := by ring
  have e2 : η * c / (1 - η) * θ = η / (1 - η) * c * θ := by ring
  rw [e1, e2]
  have hC : (1 - β) * ((1 - R) / (r + lam) - F + H) = c / q θ ↔
      (1 - R) / (r + lam) - F + H = c / ((1 - β) * q θ) := by
    rw [div_mul_eq_div_div_swap, eq_div_iff h1β]
    constructor <;> intro h <;> linarith
  have hCe : (1 - η) * (1 - R) / (r + lam) = c / q θ ↔
      (1 - R) / (r + lam) = c / ((1 - η) * q θ) := by
    rw [div_mul_eq_div_div_swap, eq_div_iff h1η, mul_div_assoc]
    constructor <;> intro h <;> linarith
  rw [hC, hCe]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Pissarides, (9.61), p. 230: "From (9.60) we find that the optimal hiring subsidy now is
`H = F + (1/(1 − β) − 1/(1 − η))c/q(θ)`". -/
theorem eq_9_61 {β η c F H qθ : ℝ} (hq : qθ ≠ 0) (hβ1 : β < 1) (hη1 : η < 1) :
    externality_60 β η c F H qθ ↔ H = F + (1 / (1 - β) - 1 / (1 - η)) * (c / qθ) := by
  unfold externality_60
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1η : (1 - η) ≠ 0 := by linarith
  have e : (1 / (1 - β) - 1 / (1 - η)) * (c / qθ) = c / ((1 - β) * qθ) - c / ((1 - η) * qθ) := by
    field_simp
  rw [e]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 230: "Thus the subsidy needs to be bigger when `β > η` and smaller otherwise":
for `β, η < 1`, `c, q > 0`, the net hiring subsidy `(1/(1 − β) − 1/(1 − η))c/q` is positive iff
`η < β` (and zero iff `β = η`). -/
theorem externality_H_sign {β η c qθ : ℝ} (hβ1 : β < 1) (hη1 : η < 1) (hc : 0 < c)
    (hq : 0 < qθ) :
    (0 < (1 / (1 - β) - 1 / (1 - η)) * (c / qθ) ↔ η < β) ∧
      ((1 / (1 - β) - 1 / (1 - η)) * (c / qθ) = 0 ↔ β = η) := by
  have hcq : 0 < c / qθ := div_pos hc hq
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - η := by linarith
  have key : 1 / (1 - β) - 1 / (1 - η) = (β - η) / ((1 - β) * (1 - η)) := by field_simp; ring
  rw [key]
  have hD : 0 < (1 - β) * (1 - η) := mul_pos h1 h2
  constructor
  · constructor
    · intro h
      have := (pos_and_pos_or_neg_and_neg_of_mul_pos h)
      rcases this with ⟨h3, -⟩ | ⟨h3, h4⟩
      · have := (div_pos_iff.mp h3)
        rcases this with ⟨h5, -⟩ | ⟨-, h6⟩
        · linarith
        · linarith
      · linarith
    · intro h
      exact mul_pos (div_pos (by linarith) hD) hcq
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h3 | h3
      · rw [div_eq_zero_iff] at h3
        rcases h3 with h3 | h3
        · linarith
        · linarith
      · linarith
    · intro h; rw [h]; simp

/-- Pissarides, (9.62), p. 230: with `H` from (9.61), "(9.59) implies that the other instruments
should satisfy `a + τ = ρ(p + τ) + tz/(1 − t) − rpF + (β/(1 − β) − η/(1 − η))cpθ`" (`p > 0`,
`t < 1`). -/
theorem eq_9_62 {r β η p c z t ρ τ a F θ : ℝ} (hp : 0 < p) (ht : t < 1) :
    externality_59 r β η p c z t ρ τ a F θ ↔
      a + τ = ρ * (p + τ) + t / (1 - t) * z - r * p * F +
        (β / (1 - β) - η / (1 - η)) * c * p * θ := by
  unfold externality_59
  have h1t : (1 - t) ≠ 0 := by linarith
  have hp' := hp.ne'
  have e : ∀ X Y : ℝ, X = Y ↔ X * p = Y * p := fun X Y =>
    ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hp' h⟩
  rw [e]
  have e1 : ((a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) - β / (1 - β) * c * θ) * p =
      a + (1 - ρ) * τ - ρ * p + r * p * F - z / (1 - t) - β / (1 - β) * c * p * θ := by
    field_simp
  have e2 : (-(z / p) - η / (1 - η) * c * θ) * p = -z - η / (1 - η) * c * p * θ := by
    field_simp
  have e3 : z / (1 - t) - z = t / (1 - t) * z := by field_simp; ring
  rw [e1, e2]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 230: "Comparing with (9.50), we find that if `β > η`, the required employment
subsidies, `a` or `τ`, are higher": the right-hand side of (9.62) exceeds that of (9.50) by
`(β/(1 − β) − η/(1 − η))cpθ`, which is positive iff `η < β` (for `c, p, θ > 0`, `β, η < 1`). -/
theorem externality_vs_9_50 {r β η p c z t ρ τ F θ : ℝ} (hβ1 : β < 1) (hη1 : η < 1)
    (hc : 0 < c) (hp : 0 < p) (hθ : 0 < θ) :
    (ρ * (p + τ) + t / (1 - t) * z - r * p * F + (β / (1 - β) - η / (1 - η)) * c * p * θ) -
        (-(r * p * F) + t / (1 - t) * z + ρ * (p + τ)) =
        (β / (1 - β) - η / (1 - η)) * c * p * θ ∧
      (0 < (β / (1 - β) - η / (1 - η)) * c * p * θ ↔ η < β) := by
  refine ⟨by ring, ?_⟩
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - η := by linarith
  have key : β / (1 - β) - η / (1 - η) = (β - η) / ((1 - β) * (1 - η)) := by field_simp; ring
  have hk : 0 < c * p * θ := by positivity
  rw [key, mul_assoc, mul_assoc, ← mul_assoc c]
  constructor
  · intro h
    have := pos_of_mul_pos_left h hk.le
    rw [div_pos_iff_of_pos_right (mul_pos h1 h2)] at this
    linarith
  · intro h
    exact mul_pos (div_pos (by linarith) (mul_pos h1 h2)) hk

/-- Pissarides, §9.8, pp. 229–230 with Chapter 8's (8.17)–(8.22): at a steady state of the
planner's Euler conditions (`eq_8_21_8_22`, share `η`), a package satisfying (9.59)–(9.60)
(equivalently (9.61)–(9.62)) makes the planner's `(R, θ)` satisfy the private job destruction and
job creation conditions (9.30), (9.33) at the bargaining share `β`. -/
theorem externality_planner {μ : Measure ℝ} {q : ℝ → ℝ}
    {r p z c lam t' u θ R g I μ₁ μ₂ μ₁' μ₂' η β t ρ τ a F H : ℝ}
    (hrl : 0 < r + lam) (hlam : 0 < lam) (hp : 0 < p) (hu0 : 0 < u) (hu1 : u < 1) (hg : 0 < g)
    (hq : 0 < q θ) (hη : η < 1) (hβ1 : β < 1)
    (hI : I = p * (jd_Phi μ R + R * (1 - jd_G μ R)))
    (h17 : Real.exp (-r * t') * (z - p * c * θ) - (lam * jd_G μ R + θ * q θ) * μ₁ + μ₁' +
      μ₂ * (p * θ * q θ - lam * I) = 0)
    (h18 : Real.exp (-r * t') - μ₂ * lam + μ₂' = 0)
    (h19 : -(Real.exp (-r * t') * p * c * u) - μ₁ * (1 - η) * q θ * u +
      μ₂ * p * (1 - η) * q θ * u = 0)
    (h20 : lam * g * (1 - u) * μ₁ - (1 - u) * lam * p * R * g * μ₂ = 0)
    (hss₁ : μ₁' = -r * μ₁) (hss₂ : μ₂' = -r * μ₂)
    (h59 : externality_59 r β η p c z t ρ τ a F θ) (h60 : externality_60 β η c F H (q θ)) :
    destruction_JD μ r lam β p c z t ρ τ a F R θ ∧ destruction_JC q r lam β c F H R θ := by
  obtain ⟨hC, hD⟩ := Pissarides.Efficiency.eq_8_21_8_22 hrl hlam hp hu0 hu1 hg hq hη hI h17
    h18 h19 h20 hss₁ hss₂
  exact (externality_iff hβ1 hη h59 h60).mpr ⟨hD, hC⟩

end Pissarides.Policy
