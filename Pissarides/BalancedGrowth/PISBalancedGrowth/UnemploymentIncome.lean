/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISBalancedGrowth.LargeFirm

/-!
# §3.2: unemployment income

Pissarides, §3.2, pp. 70–74. Imputed income during unemployment is a fraction `ζ` of permanent
income, `z = ζr(A + U)` (3.15), `0 < ζ < 1`. Write `y = f(k) − (r + δ)k`, which equals
`f(k) − kf′(k)` under (3.12).

* `eq_3_16_17`: with `A = 0` and (1.19), `rU = βpcθ/((1 − ζ)(1 − β))` (3.16) and
  `z = (ζ/(1 − ζ))(β/(1 − β))pcθ` (3.17).
* `eq_3_18`: (1.31) with (3.17) gives the corrected wage equation `w = β[y + cθ/(1 − ζ)]p`;
  `eq_3_18_assets`: the same from the asset equations of Ch. 1 with `z = ζrU`;
  `eq_3_18_printed_false`: the printed coefficient `ζ/(1 − ζ)` understates the wage by `βpcθ`.
* `eq_3_19_20`: with `A > 0`, (3.19) and the corrected (3.20),
  `w = ((1 − β)ζ/(1 − ζ))rA + β[y + cθ/(1 − ζ)]p`; `eq_3_20_printed_false`.
* `income_jc`: the job creation residual `(1 − β)y − βcθ/(1 − ζ) − ρc/q(θ)` with effective
  discount `ρ` (`ρ = r + λ` here, `r + λ − g` in (3.27), `f′(k) − δ + λ − g` in (3.30));
  `income_jc_strictAnti`, `income_jc_unique`, `income_jc_exists` (by reduction to Ch. 1's
  `equilibrium_gap`).
* `eq_3_21`: (3.13) with the wage (3.18) holds iff the corrected (3.21),
  `(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((r + λ)/q(θ))c = 0`, holds; `eq_3_21_printed_false`:
  at any solution the printed left-hand side is strictly positive.
* `income_theta_indep_p`, `income_system`: the system (1.29), (1.30), (3.18), (1.32) has, for
  given `k`, exactly one `(u, θ, w)`; `u` and `θ` do not depend on `p` and `w` is proportional to
  `p` (pp. 73–74). `income_zeta_p`: the same with `z = ζp` (p. 74).
* `income_wage_factor_mono`, `income_statics_zeta`: the factor `w/p` rises with `θ` and `ζ`;
  a higher `ζ` lowers `θ`, raises wages and unemployment (p. 73).
* `income_nonhuman_wealth`: with `A > 0` the wage (3.20) makes `θ` increasing in `p`, so a fall
  in productivity lowers tightness and raises unemployment (p. 73).

Corrections: (3.18) as printed drops the `βpcθ` already in (1.31), so its coefficient on `cθ` is
`ζ/(1 − ζ)` instead of `1/(1 − ζ)`; the slip propagates to (3.20), (3.21) (which also carries a
spurious `β` on `(r + λ)c/q(θ)`), (3.27), (3.30), (3.41), (3.48)–(3.54) and (3.56).
-/

namespace Pissarides.BalancedGrowth

open Filter Topology Pissarides.LaborMarket

/-- Pissarides, (3.16)–(3.17), p. 72: with `z = ζrU` ((3.15) with `A = 0`) and (1.19),
`rU = z + (β/(1 − β))pcθ`, we get `rU = (β/((1 − ζ)(1 − β)))pcθ` and
`z = (ζ/(1 − ζ))(β/(1 − β))pcθ`. -/
theorem eq_3_16_17 {r ζ β p c θ z U : ℝ} (hζ1 : ζ < 1) (hβ1 : β < 1)
    (h315 : z = ζ * r * U) (h119 : r * U = z + β / (1 - β) * p * c * θ) :
    r * U = β / ((1 - ζ) * (1 - β)) * p * c * θ ∧
      z = ζ / (1 - ζ) * (β / (1 - β)) * p * c * θ := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have hβ : (1 - β) ≠ 0 := by linarith
  have h1 : (1 - ζ) * (r * U) = β / (1 - β) * p * c * θ := by linarith
  have hrU : r * U = β / ((1 - ζ) * (1 - β)) * p * c * θ := by
    field_simp
    field_simp at h1
    linarith
  refine ⟨hrU, ?_⟩
  rw [h315, mul_assoc, hrU]
  field_simp

/-- Pissarides, (3.18), p. 72, corrected: substituting (3.17) into the wage equation with capital
(1.31), `w = (1 − β)z + βp[y + cθ]` with `y = f(k) − (r + δ)k`, gives
`w = β[y + cθ/(1 − ζ)]p`. -/
theorem eq_3_18 {ζ β p c θ z y w : ℝ} (hζ1 : ζ < 1) (hβ1 : β < 1)
    (h317 : z = ζ / (1 - ζ) * (β / (1 - β)) * p * c * θ)
    (h131 : w = (1 - β) * z + β * p * (y + c * θ)) :
    w = β * (y + c * θ / (1 - ζ)) * p := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have hβ : (1 - β) ≠ 0 := by linarith
  rw [h131, h317]
  field_simp
  ring

/-- Pissarides, (3.15)–(3.18), pp. 72: from the asset equations with capital (Ch. 1, `eq_1_31`:
`rJ = py − w − λJ`, free entry `J = pc/q(θ)`, (1.10), (1.11), the sharing rule) and imputed
income `z = ζrU`, the wage is `w = β[y + cθ/(1 − ζ)]p`. -/
theorem eq_3_18_assets {r lam β ζ p c θ qθ y w z J W U : ℝ} (hβ1 : β < 1) (hζ1 : ζ < 1)
    (hq : 0 < qθ) (h27 : r * J = p * y - w - lam * J) (h7 : J = p * c / qθ)
    (h10 : r * U = z + θ * qθ * (W - U)) (h11 : r * W = w + lam * (U - W))
    (h17 : W - U = β * (J + W - 0 - U)) (h315 : z = ζ * r * U) :
    w = β * (y + c * θ / (1 - ζ)) * p := by
  have h131 := (eq_1_31 hβ1 hq h27 h7 h10 h11 h17).2
  have h119 := eq_1_19 (p := p) (c := c) hβ1 hq h10 h17 h7
  exact eq_3_18 hζ1 hβ1 (eq_3_16_17 hζ1 hβ1 h315 h119).2 h131

/-- Pissarides, (3.18), p. 72, as printed, `w = β[y + (ζ/(1 − ζ))cθ]p`: the true wage exceeds
the printed one by `βpcθ`, so the printed equation is false whenever `β, p, c, θ > 0`. -/
theorem eq_3_18_printed_false {ζ β p c θ y w : ℝ} (hζ1 : ζ < 1) (hβ : 0 < β) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (h318 : w = β * (y + c * θ / (1 - ζ)) * p) :
    w - β * (y + ζ / (1 - ζ) * c * θ) * p = β * p * c * θ ∧
      w ≠ β * (y + ζ / (1 - ζ) * c * θ) * p := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have e : w - β * (y + ζ / (1 - ζ) * c * θ) * p = β * p * c * θ := by
    rw [h318]
    field_simp
    ring
  refine ⟨e, fun h => ?_⟩
  have : 0 < β * p * c * θ := by positivity
  rw [h, sub_self] at e
  linarith

/-- Pissarides, (3.19)–(3.20), p. 72: with nonhuman wealth, `z = ζr(A + U)` (3.15) and (1.19)
give `z = (ζ/(1 − ζ))[rA + (β/(1 − β))pcθ]` (3.19), and with (1.31) the corrected (3.20),
`w = ((1 − β)ζ/(1 − ζ))rA + β[y + cθ/(1 − ζ)]p`. -/
theorem eq_3_19_20 {r ζ β p c θ z U A y w : ℝ} (hζ1 : ζ < 1) (hβ1 : β < 1)
    (h315 : z = ζ * r * (A + U)) (h119 : r * U = z + β / (1 - β) * p * c * θ)
    (h131 : w = (1 - β) * z + β * p * (y + c * θ)) :
    z = ζ / (1 - ζ) * (r * A + β / (1 - β) * p * c * θ) ∧
      w = (1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + c * θ / (1 - ζ)) * p := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have hβ : (1 - β) ≠ 0 := by linarith
  have hz : z = ζ / (1 - ζ) * (r * A + β / (1 - β) * p * c * θ) := by
    have h1 : (1 - ζ) * z = ζ * (r * A + β / (1 - β) * p * c * θ) := by
      linear_combination h315 + ζ * h119
    calc z = (1 - ζ) * z / (1 - ζ) := by field_simp
      _ = _ := by rw [h1]; ring
  refine ⟨hz, ?_⟩
  rw [h131, hz]
  field_simp
  ring

/-- Pissarides, (3.20), p. 72, as printed, with `ζ/(1 − ζ)` on `cθ`: the true wage exceeds it by
`βpcθ`. -/
theorem eq_3_20_printed_false {ζ β p c θ y w r A : ℝ} (hζ1 : ζ < 1)
    (h320 : w = (1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + c * θ / (1 - ζ)) * p) :
    w - ((1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + ζ / (1 - ζ) * c * θ) * p) =
      β * p * c * θ := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  rw [h320]
  field_simp
  ring

/-- Pissarides, (3.21), (3.27), (3.30), pp. 74–78: the job creation residual
`(1 − β)y − βcθ/(1 − ζ) − ρc/q(θ)`, with `y = f(k) − kf′(k)` and effective discount rate `ρ`. -/
noncomputable def income_jc (q : ℝ → ℝ) (ρ β ζ c y θ : ℝ) : ℝ :=
  (1 - β) * y - β * c * θ / (1 - ζ) - ρ * c / q θ

/-- Pissarides, p. 74: the residual `income_jc` is Ch. 1's `equilibrium_gap` (1.24) with
`β = 1/2`, `P = 2(1 − β)y`, `z = 0`, `K = 2βc/(1 − ζ)` and discount `ρ(1 − ζ)/(2β)`. -/
theorem income_jc_eq_gap {q : ℝ → ℝ} {ρ β ζ c y θ : ℝ} (hβ : 0 < β) (hζ1 : ζ < 1)
    (hq : q θ ≠ 0) :
    income_jc q ρ β ζ c y θ = equilibrium_gap q (ρ * (1 - ζ) / (2 * β)) 0 (1 / 2)
      (2 * ((1 - β) * y)) 0 (2 * β * c / (1 - ζ)) θ := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  rw [equilibrium_gap_eq hq, income_jc]
  field_simp
  ring

/-- Pissarides, p. 74 (as Figure 1.1): for `ρ > 0`, `β, c > 0`, `ζ < 1` and `q` positive and
strictly decreasing, `θ ↦ income_jc` is strictly decreasing on `θ > 0`. -/
theorem income_jc_strictAnti {q : ℝ → ℝ} {ρ β ζ c y : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hc : 0 < c)
    (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictAntiOn (income_jc q ρ β ζ c y) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [income_jc]
  have h1 : ρ * c / q a < ρ * c / q b :=
    div_lt_div_of_pos_left (mul_pos hρ hc) (hq b hb) (hanti ha hb hab)
  have h2 : β * c * a / (1 - ζ) ≤ β * c * b / (1 - ζ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab.le (by positivity))
      (by linarith)
  linarith

/-- Pissarides, p. 74: at most one `θ > 0` solves `income_jc = 0`. -/
theorem income_jc_unique {q : ℝ → ℝ} {ρ β ζ c y θ₁ θ₂ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : income_jc q ρ β ζ c y θ₁ = 0)
    (h₂ : income_jc q ρ β ζ c y θ₂ = 0) : θ₁ = θ₂ :=
  (income_jc_strictAnti hρ hβ hc hζ1 hq hanti).injOn hθ₁ hθ₂ (h₁.trans h₂.symm)

/-- Pissarides, p. 74: if `(1 − β)y > 0` and `q` is positive and continuous on `θ > 0` with
`q(θ) → ∞` as `θ → 0⁺`, then `income_jc = 0` has a solution `θ > 0` (Ch. 1,
`equilibrium_theta_exists`). -/
theorem income_jc_exists {q : ℝ → ℝ} {ρ β ζ c y : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hζ1 : ζ < 1) (hy : 0 < y) (hq : ∀ θ > 0, 0 < q θ)
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ θ > 0, income_jc q ρ β ζ c y θ = 0 := by
  have hζ : 0 < 1 - ζ := by linarith
  obtain ⟨θ, hθ, h⟩ := equilibrium_theta_exists (r := ρ * (1 - ζ) / (2 * β)) (lam := 0)
    (β := 1 / 2) (P := 2 * ((1 - β) * y)) (z := 0) (K := 2 * β * c / (1 - ζ))
    (by rw [add_zero]; positivity) (by norm_num) (by norm_num) (by positivity)
    (by have : 0 < (1 - β) * y := mul_pos (by linarith) hy; linarith) hq hcont hinada
  exact ⟨θ, hθ, by rw [income_jc_eq_gap hβ hζ1 (hq θ hθ).ne']; exact h⟩

/-- Pissarides, (3.21), p. 74, corrected: with `p > 0`, `q(θ) > 0`, (3.12) `f′(k) = r + δ`, the
job creation condition (3.13), `p[f(k) − kf′(k)] − w − ((r + λ)/q(θ))pc = 0`, with the wage
(3.18), `w = β[f(k) − (r + δ)k + cθ/(1 − ζ)]p`, holds iff
`(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((r + λ)/q(θ))c = 0`. -/
theorem eq_3_21 {q : ℝ → ℝ} {r lam δ β ζ p c θ k fk f'k w : ℝ} (hp : 0 < p) (hq : 0 < q θ)
    (h312 : f'k = r + δ) (h318 : w = β * (fk - (r + δ) * k + c * θ / (1 - ζ)) * p) :
    p * (fk - k * f'k) - w - (r + lam) / q θ * (p * c) = 0 ↔
      income_jc q (r + lam) β ζ c (fk - k * f'k) θ = 0 := by
  have e : p * (fk - k * f'k) - w - (r + lam) / q θ * (p * c) =
      p * income_jc q (r + lam) β ζ c (fk - k * f'k) θ := by
    rw [h318, h312, income_jc]
    field_simp
    ring
  rw [e, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hp.ne', Or.inr⟩

/-- Pissarides, (3.21), p. 74, as printed,
`(1 − β)[f − kf′] − (ζ/(1 − ζ))βcθ − β((r + λ)/q(θ))c = 0`: at any solution of the corrected
(3.21) with `0 < β < 1`, `c, θ > 0`, `r + λ > 0`, the printed left-hand side equals
`βcθ + (1 − β)(r + λ)c/q(θ) > 0`. -/
theorem eq_3_21_printed_false {q : ℝ → ℝ} {r lam β ζ c θ y : ℝ} (hrl : 0 < r + lam) (hβ : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hθ : 0 < θ) (hζ1 : ζ < 1) (hq : 0 < q θ)
    (h321 : income_jc q (r + lam) β ζ c y θ = 0) :
    (1 - β) * y - ζ / (1 - ζ) * β * c * θ - β * ((r + lam) / q θ) * c =
        β * c * θ + (1 - β) * (r + lam) * c / q θ ∧
      0 < (1 - β) * y - ζ / (1 - ζ) * β * c * θ - β * ((r + lam) / q θ) * c := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have e : (1 - β) * y - ζ / (1 - ζ) * β * c * θ - β * ((r + lam) / q θ) * c =
      income_jc q (r + lam) β ζ c y θ + (β * c * θ + (1 - β) * (r + lam) * c / q θ) := by
    rw [income_jc]
    field_simp
    ring
  rw [e, h321, zero_add]
  refine ⟨rfl, ?_⟩
  have : 0 < (1 - β) * (r + lam) * c / q θ := by
    have : 0 < 1 - β := by linarith
    positivity
  positivity

/-- Pissarides, p. 74: "Labor-market tightness in the steady state is independent of
productivity `p`": if `θ₁, θ₂ > 0` solve (3.13) with the wage (3.18) at productivities
`p₁, p₂ > 0` (same `k`), then `θ₁ = θ₂`. -/
theorem income_theta_indep_p {q : ℝ → ℝ} {r lam δ β ζ c k fk f'k p₁ p₂ θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ : 0 < β) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h312 : f'k = r + δ)
    (h₁ : p₁ * (fk - k * f'k) - β * (fk - (r + δ) * k + c * θ₁ / (1 - ζ)) * p₁ -
      (r + lam) / q θ₁ * (p₁ * c) = 0)
    (h₂ : p₂ * (fk - k * f'k) - β * (fk - (r + δ) * k + c * θ₂ / (1 - ζ)) * p₂ -
      (r + lam) / q θ₂ * (p₂ * c) = 0) : θ₁ = θ₂ := by
  have e₁ := (eq_3_21 (lam := lam) hp₁ (hq θ₁ hθ₁) h312 rfl).1 h₁
  have e₂ := (eq_3_21 (lam := lam) hp₂ (hq θ₂ hθ₂) h312 rfl).1 h₂
  exact income_jc_unique hrl hβ hc hζ1 hq hanti hθ₁ hθ₂ e₁ e₂

/-- Pissarides, p. 74: "The wage equation (3.18) replaces (1.31) in the equilibrium set of
equations ... (1.29), (1.30), (3.18), and (1.32) ... general labor-augmenting productivity shocks
are fully absorbed by wages, so equilibrium unemployment does not respond to them": given `k`
with `y = f(k) − (r + δ)k > 0` and (3.12), there is `(u, θ)` with `θ > 0` such that for every
`p > 0` the triple `(u, θ, β[y + cθ/(1 − ζ)]p)` solves (1.30), (3.18), (1.32), and every
solution `(u′, θ′, w′)` at any `p > 0` has `u′ = u`, `θ′ = θ`. -/
theorem income_system {q : ℝ → ℝ} {r lam δ β ζ c k fk f'k : ℝ} (hrl : 0 < r + lam)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (h312 : f'k = r + δ)
    (hy : 0 < fk - (r + δ) * k) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ u θ : ℝ, 0 < θ ∧ ∀ p > 0,
      (u = lam / (lam + θ * q θ) ∧
        p * (fk - (r + δ) * k) - β * (fk - (r + δ) * k + c * θ / (1 - ζ)) * p -
          (r + lam) * (p * c) / q θ = 0) ∧
      ∀ u' θ' w' : ℝ, 0 < θ' → u' = lam / (lam + θ' * q θ') →
        p * (fk - (r + δ) * k) - w' - (r + lam) * (p * c) / q θ' = 0 →
        w' = β * (fk - (r + δ) * k + c * θ' / (1 - ζ)) * p → u' = u ∧ θ' = θ := by
  have hmpl : fk - (r + δ) * k = fk - k * f'k := capital_mpl h312
  rw [hmpl] at hy ⊢
  obtain ⟨θ, hθ, hjc⟩ := income_jc_exists hrl hβ hβ1 hc hζ1 hy hq hcont hinada
  have hiff : ∀ p θ' w', 0 < p → 0 < θ' → w' = β * (fk - k * f'k + c * θ' / (1 - ζ)) * p →
      (p * (fk - k * f'k) - w' - (r + lam) * (p * c) / q θ' = 0 ↔
        income_jc q (r + lam) β ζ c (fk - k * f'k) θ' = 0) := by
    intro p θ' w' hp hθ' hw
    have e : (r + lam) * (p * c) / q θ' = (r + lam) / q θ' * (p * c) := by ring
    rw [e]
    exact eq_3_21 hp (hq θ' hθ') h312 (by rw [hw, ← hmpl])
  refine ⟨lam / (lam + θ * q θ), θ, hθ, fun p hp => ⟨⟨rfl, ?_⟩, ?_⟩⟩
  · exact (hiff p θ _ hp hθ rfl).2 hjc
  · intro u' θ' w' hθ' hu' hjc' hw'
    have h := (hiff p θ' w' hp hθ' hw').1 hjc'
    have he := income_jc_unique hrl hβ hc hζ1 hq hanti hθ' hθ h hjc
    subst he
    exact ⟨hu', rfl⟩

/-- Pissarides, p. 74: "a very similar but simpler wage equation can be derived by writing
`z = ζp`": then (1.31) gives `w = [(1 − β)ζ + β(y + cθ)]p`, proportional to `p`, and the job
creation condition (1.30) holds iff `(1 − β)(y − ζ) − βcθ − (r + λ)c/q(θ) = 0`, free of `p`. -/
theorem income_zeta_p {r lam β ζ p c θ qθ y w : ℝ} (hp : 0 < p)
    (h131 : w = (1 - β) * (ζ * p) + β * p * (y + c * θ)) :
    w = ((1 - β) * ζ + β * (y + c * θ)) * p ∧
      (p * y - w - (r + lam) * (p * c) / qθ = 0 ↔
        (1 - β) * (y - ζ) - β * c * θ - (r + lam) * c / qθ = 0) := by
  refine ⟨by rw [h131]; ring, ?_⟩
  have e : p * y - w - (r + lam) * (p * c) / qθ =
      p * ((1 - β) * (y - ζ) - β * c * θ - (r + lam) * c / qθ) := by
    rw [h131]; ring
  rw [e, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hp.ne', Or.inr⟩

/-- Pissarides, p. 72 and p. 73: the factor of proportionality `w/p = β[y + cθ/(1 − ζ)]` in
(3.18) is strictly increasing in tightness `θ` and in the valuation of leisure `ζ ∈ (0, 1)`
(for `β, c > 0`, `θ > 0`). -/
theorem income_wage_factor_mono {β c y : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    (∀ ζ θ₁ θ₂, ζ < 1 → θ₁ < θ₂ →
      β * (y + c * θ₁ / (1 - ζ)) < β * (y + c * θ₂ / (1 - ζ))) ∧
    (∀ θ ζ₁ ζ₂, 0 < θ → ζ₁ < ζ₂ → ζ₂ < 1 →
      β * (y + c * θ / (1 - ζ₁)) < β * (y + c * θ / (1 - ζ₂))) := by
  refine ⟨fun ζ θ₁ θ₂ hζ hθ => ?_, fun θ ζ₁ ζ₂ hθ hζ hζ2 => ?_⟩
  · have : c * θ₁ / (1 - ζ) < c * θ₂ / (1 - ζ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hθ hc) (by linarith)
    nlinarith
  · have : c * θ / (1 - ζ₁) < c * θ / (1 - ζ₂) :=
      div_lt_div_of_pos_left (mul_pos hc hθ) (by linarith) (by linarith)
    nlinarith

/-- Pissarides, p. 73: "higher valuation of leisure (higher `ζ`) implies higher wages. Through the
higher wages it also implies lower labor market tightness ... and so lower job creation and
higher unemployment": if `θᵢ > 0` solve the corrected (3.21) at `ζ₁ < ζ₂ < 1`, then `θ₂ < θ₁`,
the wage factor rises, and unemployment rises (for `θq(θ)` increasing). -/
theorem income_statics_zeta {q : ℝ → ℝ} {ρ lam β c y ζ₁ ζ₂ θ₁ θ₂ : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    (hβ : 0 < β) (hc : 0 < c) (hζ : ζ₁ < ζ₂) (hζ2 : ζ₂ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : income_jc q ρ β ζ₁ c y θ₁ = 0)
    (h₂ : income_jc q ρ β ζ₂ c y θ₂ = 0) :
    θ₂ < θ₁ ∧ β * (y + c * θ₁ / (1 - ζ₁)) < β * (y + c * θ₂ / (1 - ζ₂)) ∧
      matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₂ := by
  have hζ1 : ζ₁ < 1 := hζ.trans hζ2
  have hlt : θ₂ < θ₁ := by
    by_contra h
    have hle : θ₁ ≤ θ₂ := not_lt.mp h
    have h3 : income_jc q ρ β ζ₂ c y θ₂ ≤ income_jc q ρ β ζ₂ c y θ₁ :=
      (income_jc_strictAnti hρ hβ hc hζ2 hq hanti).antitoneOn hθ₁ hθ₂ hle
    have h4 : income_jc q ρ β ζ₂ c y θ₁ < income_jc q ρ β ζ₁ c y θ₁ := by
      simp only [income_jc]
      have : β * c * θ₁ / (1 - ζ₁) < β * c * θ₁ / (1 - ζ₂) :=
        div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
      linarith
    linarith
  refine ⟨hlt, ?_, statics_u_anti hlam hq hmono hθ₂ hlt⟩
  -- wages: `βcθ/(1 − ζ) = (1 − β)y − ρc/q(θ)` and `q(θ₁) < q(θ₂)`
  simp only [income_jc] at h₁ h₂
  have hqq : q θ₁ < q θ₂ := hanti hθ₂ hθ₁ hlt
  have h5 : ρ * c / q θ₂ < ρ * c / q θ₁ := div_lt_div_of_pos_left (by positivity) (hq θ₁ hθ₁) hqq
  have e : ∀ ζ θ, β * (y + c * θ / (1 - ζ)) = β * y + β * c * θ / (1 - ζ) := fun ζ θ => by ring
  rw [e, e]
  linarith

/-- Pissarides, p. 73: with nonhuman wealth `A > 0` and the wage (3.20), the job creation
condition (3.13) reads `income_jc = ((1 − β)ζ/(1 − ζ))rA/p`, so tightness depends on `p`:
if `θᵢ > 0` solve it at `p₁ < p₂` (same `k`), then `θ₁ < θ₂`, and unemployment is higher at
the lower productivity ("a permanent fall in productivity `p` ... can increase unemployment"). -/
theorem income_nonhuman_wealth {q : ℝ → ℝ} {ρ lam β ζ c y r A p₁ p₂ θ₁ θ₂ : ℝ} (hρ : 0 < ρ)
    (hlam : 0 < lam) (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hrA : 0 < r * A) (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : p₁ * y - ((1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + c * θ₁ / (1 - ζ)) * p₁) -
      ρ / q θ₁ * (p₁ * c) = 0)
    (h₂ : p₂ * y - ((1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + c * θ₂ / (1 - ζ)) * p₂) -
      ρ / q θ₂ * (p₂ * c) = 0) :
    θ₁ < θ₂ ∧ matching_ssUnemp q lam θ₂ < matching_ssUnemp q lam θ₁ := by
  have hp₂ : 0 < p₂ := hp₁.trans hp
  set a : ℝ := (1 - β) * ζ / (1 - ζ) * (r * A) with ha
  have ha0 : 0 < a := by
    have : 0 < 1 - β := by linarith
    have : 0 < 1 - ζ := by linarith
    positivity
  have key : ∀ p θ, 0 < p → (p * y - (a + β * (y + c * θ / (1 - ζ)) * p) -
      ρ / q θ * (p * c) = 0 ↔ income_jc q ρ β ζ c y θ = a / p) := by
    intro p θ hp
    have e : p * y - (a + β * (y + c * θ / (1 - ζ)) * p) - ρ / q θ * (p * c) =
        income_jc q ρ β ζ c y θ * p - a := by
      rw [income_jc]; ring
    rw [e, sub_eq_zero, eq_div_iff hp.ne']
  have e₁ := (key p₁ θ₁ hp₁).1 h₁
  have e₂ := (key p₂ θ₂ hp₂).1 h₂
  have hlt : a / p₂ < a / p₁ := div_lt_div_of_pos_left ha0 hp₁ hp
  have hθ : θ₁ < θ₂ := by
    by_contra h
    have h3 : income_jc q ρ β ζ c y θ₁ ≤ income_jc q ρ β ζ c y θ₂ :=
      (income_jc_strictAnti hρ hβ hc hζ1 hq hanti).antitoneOn hθ₂ hθ₁ (not_lt.mp h)
    linarith
  exact ⟨hθ, statics_u_anti hlam hq hmono hθ₁ hθ⟩

end Pissarides.BalancedGrowth
