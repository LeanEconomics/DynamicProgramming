/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Wages
import PISLaborMarket.Equilibrium
import PISLaborMarket.Matching

/-!
# §9.3: equilibrium with policy (no idiosyncratic shocks)

Pissarides, §9.3, pp. 212–213. Free entry `V = 0` in (9.8) with the job value (9.9) gives the job
creation condition (9.16); substituting the outside wage (9.14) gives (9.17), written here as
`L = RHS(θ)` with `L = p + a + τ − λpF + (r + λ)pH` (`jobcreation_lhs`) and
`RHS(θ) = z/((1 − ρ)(1 − t)) + pc/((1 − ρ)(1 − β))(βθ + [1 − (1 − β)ρ](r + λ)/q(θ))`
(`jobcreation_rhs`). Unemployment is (9.18).

* `eq_9_16`, `eq_9_16_free`: (9.16), and (9.4) at `a = H = F = 0`.
* `eq_9_17`, `jobcreation_free`: (9.17), and Chapter 1's (1.24) without policy.
* `jobcreation_rhs_strictMono`, `jobcreation_theta_lt`, `jobcreation_lhs_mono`: `RHS` is strictly
  increasing, so `θ` rises with `L`: employment subsidies `a`, hiring subsidies `H` and the tax
  subsidy `τ` raise `θ`, firing taxes `F` lower it (p. 213).
* `jobcreation_t`, `jobcreation_rho`, `jobcreation_net_wage`: the marginal tax rate (with `z > 0`)
  and the replacement rate (when the net outside wage `w₀ + τ` is positive) lower `θ`.
* `eq_9_18`, `jobcreation_u`: the Beveridge curve; unemployment falls with `θ`.
* `jobcreation_proportional_leisure`: with `τ = 0` and `z = ζ(1 − t)p`, (9.17) does not involve
  `t` (the reading of pp. 211–212 in `wages_proportional_leisure`).

Departures: the book states the signs of the instruments without hypotheses; the marginal tax rate
needs `z > 0` and the replacement rate needs a positive net wage (positive benefits).
-/

namespace Pissarides.Policy

open Pissarides.LaborMarket

/-- Pissarides, (9.17), p. 213: the left-hand side `p + a + τ − λpF + (r + λ)pH`. -/
def jobcreation_lhs (r lam p a τ F H : ℝ) : ℝ := p + a + τ - lam * p * F + (r + lam) * p * H

/-- Pissarides, (9.17), p. 213: the right-hand side
`z/((1 − ρ)(1 − t)) + pc/((1 − ρ)(1 − β))(βθ + [1 − (1 − β)ρ](r + λ)/q(θ))`. -/
noncomputable def jobcreation_rhs (q : ℝ → ℝ) (r lam β p c z t ρ θ : ℝ) : ℝ :=
  z / ((1 - ρ) * (1 - t)) +
    p * c / ((1 - ρ) * (1 - β)) * (β * θ + (1 - (1 - β) * ρ) * (r + lam) / q θ)

/-- Pissarides, (9.16), p. 212: from (9.8) with `V = 0` and (9.9) at the outside wage,
`p − w₀ + a + p[(r + λ)H − λF − (r + λ)c/q(θ)] = 0`. -/
theorem eq_9_16 {r lam p c a F H qθ J₀ w₀ : ℝ} (hq : qθ ≠ 0)
    (h8 : r * 0 = -(p * c) + qθ * (J₀ + p * H - 0))
    (h9 : r * J₀ = p + a - w₀ - lam * (J₀ + p * F)) :
    p - w₀ + a + p * ((r + lam) * H - lam * F - (r + lam) / qθ * c) = 0 := by
  have hJ : J₀ = p * c / qθ - p * H := by
    field_simp; linarith
  rw [hJ] at h9
  have e : p * ((r + lam) * H - lam * F - (r + lam) / qθ * c) =
      -(r + lam) * (p * c / qθ - p * H) - lam * p * F := by ring
  rw [e]
  linarith

/-- Pissarides, p. 212: "This condition generalizes (9.4) as substitution of `a = H = F = 0`
makes clear": (9.16) becomes `p − w − (r + λ)pc/q(θ) = 0`. -/
theorem eq_9_16_free {r lam p c w qθ : ℝ} :
    p - w + 0 + p * ((r + lam) * 0 - lam * 0 - (r + lam) / qθ * c) = 0 ↔
      p - w - (r + lam) * (p * c) / qθ = 0 := by
  have e : p - w + 0 + p * ((r + lam) * 0 - lam * 0 - (r + lam) / qθ * c) =
      p - w - (r + lam) * (p * c) / qθ := by ring
  rw [e]

/-- Pissarides, (9.17), p. 213: "Substitution of wages from (9.14) into (9.16) gives the job
creation condition" `L = RHS(θ)`. -/
theorem eq_9_17 {q : ℝ → ℝ} {r lam β p c z t ρ τ a F H θ w₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : t < 1) (hρ1 : ρ < 1)
    (h16 : p - w₀ + a + p * ((r + lam) * H - lam * F - (r + lam) / q θ * c) = 0)
    (h14 : w₀ = wages_w0 r lam β p c z t ρ τ a F H θ) :
    jobcreation_lhs r lam p a τ F H = jobcreation_rhs q r lam β p c z t ρ θ := by
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have h1β : (1 - β) ≠ 0 := by linarith
  have hD := (wages_denom_pos hβ0 hβ1 hρ1).ne'
  have hK : (r + lam) * p * c / q θ = p + a - w₀ - lam * p * F + (r + lam) * p * H := by
    have e : p * ((r + lam) * H - lam * F - (r + lam) / q θ * c) =
        (r + lam) * p * H - lam * p * F - (r + lam) * p * c / q θ := by ring
    rw [e] at h16; linarith
  have e1 : jobcreation_rhs q r lam β p c z t ρ θ = z / ((1 - ρ) * (1 - t)) +
      p * c * β * θ / ((1 - ρ) * (1 - β)) +
        (1 - (1 - β) * ρ) / ((1 - ρ) * (1 - β)) * ((r + lam) * p * c / q θ) := by
    unfold jobcreation_rhs; ring
  rw [e1, hK, h14]
  unfold wages_w0 jobcreation_lhs
  field_simp
  ring

/-- Pissarides, (9.17) and (1.24), pp. 19 and 213: without policy (`a = τ = F = H = ρ = t = 0`),
(9.17) is Chapter 1's job creation condition `(1 − β)(p − z) − (r + λ)pc/q(θ) − βpcθ = 0`
(`equilibrium_gap`). -/
theorem jobcreation_free {q : ℝ → ℝ} {r lam β p c z θ : ℝ} (hβ1 : β < 1) (hq : q θ ≠ 0) :
    jobcreation_lhs r lam p 0 0 0 0 = jobcreation_rhs q r lam β p c z 0 0 θ ↔
      equilibrium_gap q r lam β p z (p * c) θ = 0 := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [equilibrium_gap_eq hq]
  have e : jobcreation_rhs q r lam β p c z 0 0 θ - jobcreation_lhs r lam p 0 0 0 0 =
      -((1 - β) * (p - z) - (r + lam) * (p * c) / q θ - β * (p * c) * θ) / (1 - β) := by
    unfold jobcreation_lhs jobcreation_rhs
    field_simp
    ring
  constructor
  · intro h
    rw [h, sub_self, eq_comm, div_eq_zero_iff, or_iff_left h1β, neg_eq_zero] at e
    exact e
  · intro h
    rw [h, neg_zero, zero_div, sub_eq_zero] at e
    exact e.symm

/-- Pissarides, p. 213 ("(9.17) a line through the origin"; the job creation condition can be
solved uniquely): for `0 ≤ β < 1`, `ρ < 1`, `t < 1`, `p, c > 0`, `r + λ > 0` and `q` positive and
strictly decreasing on `θ > 0`, the right-hand side of (9.17) is strictly increasing on `θ > 0`. -/
theorem jobcreation_rhs_strictMono {q : ℝ → ℝ} {r lam β p c z t ρ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hρ1 : ρ < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictMonoOn (fun θ => jobcreation_rhs q r lam β p c z t ρ θ) (Set.Ioi 0) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  simp only [Set.mem_Ioi] at h₁ h₂
  have hk : 0 < p * c / ((1 - ρ) * (1 - β)) :=
    div_pos (mul_pos hp hc) (mul_pos (by linarith) (by linarith))
  have hm : 0 < (1 - (1 - β) * ρ) * (r + lam) := by
    refine mul_pos ?_ hrl
    rcases le_or_gt ρ 0 with h | h
    · nlinarith
    · nlinarith
  have hqq : q θ₂ < q θ₁ := hanti h₁ h₂ hlt
  have h1 : (1 - (1 - β) * ρ) * (r + lam) / q θ₁ < (1 - (1 - β) * ρ) * (r + lam) / q θ₂ :=
    div_lt_div_of_pos_left hm (hq θ₂ h₂) hqq
  have h2 : β * θ₁ ≤ β * θ₂ := mul_le_mul_of_nonneg_left hlt.le hβ0
  unfold jobcreation_rhs
  have := mul_lt_mul_of_pos_left (show β * θ₁ + (1 - (1 - β) * ρ) * (r + lam) / q θ₁ <
    β * θ₂ + (1 - (1 - β) * ρ) * (r + lam) / q θ₂ by linarith) hk
  linarith

/-- Pissarides, p. 213: with `RHS` strictly increasing on `θ > 0`, if `θ₁, θ₂ > 0` solve
`L₁ = RHS(θ₁)`, `L₂ = RHS(θ₂)` with `L₁ < L₂`, then `θ₁ < θ₂`. -/
theorem jobcreation_theta_lt {f : ℝ → ℝ} {L₁ L₂ θ₁ θ₂ : ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : L₁ = f θ₁) (h₂ : L₂ = f θ₂) (hL : L₁ < L₂) :
    θ₁ < θ₂ := by
  by_contra hc
  have := hf.monotoneOn hθ₂ hθ₁ (not_lt.mp hc)
  linarith

/-- Pissarides, p. 213: "employment subsidies, hiring subsidies, and the implicit tax subsidy
`τ` ... all increase job creation ...; firing taxes ... reduce job creation": the left-hand side
of (9.17) is strictly increasing in `a`, `τ` and `H` (for `p > 0`, `r + λ > 0`) and strictly
decreasing in `F` (for `λ > 0`). With `jobcreation_theta_lt` these give the signs on `θ`. -/
theorem jobcreation_lhs_mono {r lam p a τ F H a' τ' F' H' : ℝ} (hp : 0 < p)
    (hrl : 0 < r + lam) (hlam : 0 < lam) :
    (a < a' → jobcreation_lhs r lam p a τ F H < jobcreation_lhs r lam p a' τ F H) ∧
      (τ < τ' → jobcreation_lhs r lam p a τ F H < jobcreation_lhs r lam p a τ' F H) ∧
      (H < H' → jobcreation_lhs r lam p a τ F H < jobcreation_lhs r lam p a τ F H') ∧
      (F < F' → jobcreation_lhs r lam p a τ F' H < jobcreation_lhs r lam p a τ F H) := by
  unfold jobcreation_lhs
  refine ⟨fun h => by linarith, fun h => by linarith, fun h => ?_, fun h => ?_⟩
  · have := mul_lt_mul_of_pos_left h (mul_pos hrl hp); nlinarith
  · have := mul_lt_mul_of_pos_left h (mul_pos hlam hp); nlinarith

/-- Pissarides, p. 213: "wage taxes reduce job creation": with untaxed leisure `z > 0` and
`t₁ < t₂ < 1`, the solutions `θᵢ > 0` of (9.17) satisfy `θ₂ < θ₁`. -/
theorem jobcreation_t {q : ℝ → ℝ} {r lam β p c z ρ L t₁ t₂ θ₁ θ₂ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hρ1 : ρ < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam) (hz : 0 < z)
    (ht : t₁ < t₂) (ht₂ : t₂ < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : L = jobcreation_rhs q r lam β p c z t₁ ρ θ₁)
    (h₂ : L = jobcreation_rhs q r lam β p c z t₂ ρ θ₂) : θ₂ < θ₁ := by
  have hmono := jobcreation_rhs_strictMono (z := z) (t := t₂) hβ0 hβ1 hρ1 hp hc hrl hq hanti
  have hshift : jobcreation_rhs q r lam β p c z t₁ ρ θ₁ <
      jobcreation_rhs q r lam β p c z t₂ ρ θ₁ := by
    unfold jobcreation_rhs
    have : z / ((1 - ρ) * (1 - t₁)) < z / ((1 - ρ) * (1 - t₂)) :=
      div_lt_div_of_pos_left hz (mul_pos (by linarith) (by linarith))
        (mul_lt_mul_of_pos_left (by linarith) (by linarith))
    linarith
  by_contra hcon
  have := hmono.monotoneOn hθ₁ hθ₂ (not_lt.mp hcon)
  linarith

/-- Pissarides, (9.16), p. 212: at a solution of (9.16), `L − (r + λ)pc/q(θ) = w₀ + τ`, the net
outside wage per `1 − t`; so `(r + λ)pc/q(θ) < L` iff `w₀ + τ > 0`, i.e. iff the benefit
`ρ[w₀ − T(w₀)]` of (9.14) is positive. -/
theorem jobcreation_net_wage {r lam p c a τ F H qθ w₀ : ℝ}
    (h16 : p - w₀ + a + p * ((r + lam) * H - lam * F - (r + lam) / qθ * c) = 0) :
    jobcreation_lhs r lam p a τ F H - (r + lam) * p * c / qθ = w₀ + τ := by
  unfold jobcreation_lhs
  have e : p * ((r + lam) * H - lam * F - (r + lam) / qθ * c) =
      (r + lam) * p * H - lam * p * F - (r + lam) * p * c / qθ := by ring
  rw [e] at h16; linarith

/-- Pissarides, p. 213: "unemployment compensation ... reduce[s] job creation": for
`ρ₁ < ρ₂ < 1`, if `θᵢ > 0` solve (9.17) at `ρᵢ` and the net outside wage at the first solution is
positive (`(r + λ)pc/q(θ₁) < L`, see `jobcreation_net_wage`), then `θ₂ < θ₁`. -/
theorem jobcreation_rho {q : ℝ → ℝ} {r lam β p c z t L ρ₁ ρ₂ θ₁ θ₂ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (ht : t < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam)
    (hρ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : L = jobcreation_rhs q r lam β p c z t ρ₁ θ₁)
    (h₂ : L = jobcreation_rhs q r lam β p c z t ρ₂ θ₂)
    (hnet : (r + lam) * p * c / q θ₁ < L) : θ₂ < θ₁ := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have h1β : (1 - β) ≠ 0 := by linarith
  set m : ℝ := (r + lam) * p * c
  -- `Ψ(θ, ρ) = z/(1 − t) + pcβθ/(1 − β) + (m/q(θ))(1/(1 − β) − ρ) + ρL`
  set Ψ : ℝ → ℝ → ℝ := fun θ ρ =>
    z / (1 - t) + p * c * β * θ / (1 - β) + m / q θ * (1 / (1 - β) - ρ) + ρ * L
  have key : ∀ θ ρ, 0 < θ → ρ < 1 → L = jobcreation_rhs q r lam β p c z t ρ θ → Ψ θ ρ = L := by
    intro θ ρ hθ hρ h
    have hq0 := (hq θ hθ).ne'
    have h1ρ : (1 - ρ) ≠ 0 := by linarith
    simp only [Ψ, m]
    unfold jobcreation_rhs at h
    rw [h]
    field_simp
    ring
  have e₁ := key θ₁ ρ₁ hθ₁ (hρ.trans hρ₂) h₁
  have e₂ := key θ₂ ρ₂ hθ₂ hρ₂ h₂
  have hcoef : 0 < 1 / (1 - β) - ρ₂ := by
    have : 1 ≤ 1 / (1 - β) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have hgap : Ψ θ₁ ρ₂ - Ψ θ₁ ρ₁ = (ρ₂ - ρ₁) * (L - m / q θ₁) := by simp only [Ψ]; ring
  have hm0 : 0 < m := by simp only [m]; positivity
  by_contra hcon
  have hle : θ₁ ≤ θ₂ := not_lt.mp hcon
  have hqq : q θ₂ ≤ q θ₁ := by
    rcases hle.lt_or_eq with h | h
    · exact (hanti hθ₁ hθ₂ h).le
    · rw [h]
  have hmq : m / q θ₁ ≤ m / q θ₂ := div_le_div_of_nonneg_left hm0.le (hq θ₂ hθ₂) hqq
  have hmono : Ψ θ₁ ρ₂ ≤ Ψ θ₂ ρ₂ := by
    simp only [Ψ]
    have h1 : p * c * β * θ₁ / (1 - β) ≤ p * c * β * θ₂ / (1 - β) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hmq hcoef.le
    linarith
  have hpos : 0 < (ρ₂ - ρ₁) * (L - m / q θ₁) := mul_pos (by linarith) (by linarith)
  linarith

/-- Pissarides, (9.18), p. 213: the Beveridge curve `u = λ/(λ + θq(θ))` (Chapter 1's (1.5)). -/
theorem eq_9_18 {lam θ qθ u : ℝ} (hlam : 0 < lam) (hf : 0 < θ * qθ) :
    (lam * (1 - u) = θ * qθ * u ↔ u = lam / (lam + θ * qθ)) ∧ 0 < lam / (lam + θ * qθ) ∧
      lam / (lam + θ * qθ) < 1 :=
  eq_1_5 hlam hf

/-- Pissarides, p. 213: "policy does not influence the rate of job matchings, for given `θ`";
policies that raise `θ` "reduce unemployment": with `θq(θ)` strictly increasing, `θ₁ < θ₂` gives
`λ/(λ + θ₂q(θ₂)) < λ/(λ + θ₁q(θ₁))`. -/
theorem jobcreation_u {q : ℝ → ℝ} {lam θ₁ θ₂ : ℝ} (hlam : 0 < lam)
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hpos : 0 < θ₁ * q θ₁)
    (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    lam / (lam + θ₂ * q θ₂) < lam / (lam + θ₁ * q θ₁) := by
  have h := hmono hθ₁ (hθ₁.trans hθ) hθ
  simp only at h
  exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)

/-- Pissarides, pp. 211–213 (with `wages_proportional_leisure`): with `τ = 0` and leisure
proportional to net productivity, `z = ζ(1 − t)p`, the job creation condition (9.17) does not
depend on `t`. -/
theorem jobcreation_proportional_leisure {q : ℝ → ℝ} {r lam β p c ζ ρ θ t₁ t₂ : ℝ}
    (hρ1 : ρ < 1) (ht₁ : t₁ < 1) (ht₂ : t₂ < 1) :
    jobcreation_rhs q r lam β p c (ζ * (1 - t₁) * p) t₁ ρ θ =
      jobcreation_rhs q r lam β p c (ζ * (1 - t₂) * p) t₂ ρ θ := by
  have h1 : (1 - t₁) ≠ 0 := by linarith
  have h2 : (1 - t₂) ≠ 0 := by linarith
  have h3 : (1 - ρ) ≠ 0 := by linarith
  unfold jobcreation_rhs
  rw [show ζ * (1 - t₁) * p / ((1 - ρ) * (1 - t₁)) = ζ * p / (1 - ρ) by field_simp,
    show ζ * (1 - t₂) * p / ((1 - ρ) * (1 - t₂)) = ζ * p / (1 - ρ) by field_simp]

end Pissarides.Policy
