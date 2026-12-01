/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISBalancedGrowth.UnemploymentIncome
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# §3.3: technological progress and the capitalization effect

Pissarides, §3.3, pp. 75–77. Labour-augmenting productivity grows at the rate `g < r`,
`p(t) = e^{gt}p₀` (3.22), the interest rate is exogenous.

* `eq_3_22`: `e^{gt}p₀` grows at the rate `g`, and a path growing at the constant rate `g` from
  `p₀` is `e^{gt}p₀`.
* `eq_3_25_26`: with constant returns the Euler conditions (3.23) and the corrected (3.24) give
  `f′(k) = r + δ` (3.25) and `f(k) − kf′(k) − w/p − ((r + λ − g)/q(θ))c = 0` (3.26).
* `eq_3_27`: with the wage (3.18), (3.26) holds iff the corrected (3.27),
  `(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((r + λ − g)/q(θ))c = 0`;
  `eq_3_27_printed_false`: the printed coefficient `ζ/(1 − ζ)` leaves a residual `βcθ > 0`.
* `capitalization_balanced_path`: along the balanced path wages, the capital stock and the
  capital–labour ratio grow at the rate `g` (p. 76).
* `capitalization_z_growth`: if imputed income is literally `z = ζrU` (3.15) with `U` growing at
  `g`, the reservation-wage equation gives (3.17) with `ζ` replaced by `ζr/(r − g)`; the book's
  "(3.18) as before" holds when `z` is taken from (3.17), as it is in (3.45).
* `capitalization_existsUnique`: for `g < r + λ` there is exactly one `θ > 0` solving (3.27).
* `capitalization_theta_g`: "at higher `g`, `θ` is higher", with lower unemployment and more
  vacancies (p. 76), proved globally by comparing equilibria.
* `capitalization_r_minus_g`: with an endogenous interest rate the effect works through both
  `r − g` and `k`: if `r` and `r − g` both rise with `g`, `θ` falls; if `r` does not rise and
  `r − g` falls, `θ` rises. `capitalization_r_minus_g_counterexample`: the book's "it would also
  work if the difference `r − g` decreased in `g`" (p. 76) fails when `r` rises with `g`
  (through `k`), for `f(k) = √k`, `q(θ) = 1/θ`.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology Pissarides.LaborMarket

/-- Pissarides, (3.22), p. 75: `p(t) = e^{gt}p₀` grows at the rate `g`, `ṗ = gp`; conversely a
path with `ṗ = gp` on `t ≥ 0` and `p(0) = p₀` is `e^{gt}p₀` there. -/
theorem eq_3_22 (g p₀ : ℝ) :
    (∀ t, HasDerivAt (fun s => Real.exp (g * s) * p₀) (g * (Real.exp (g * t) * p₀)) t) ∧
      ∀ p : ℝ → ℝ, p 0 = p₀ → (∀ t, 0 ≤ t → HasDerivAt p (g * p t) t) →
        ∀ t, 0 ≤ t → p t = Real.exp (g * t) * p₀ :=
  ⟨fun t => SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t,
    fun _ hp0 h _ ht => SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt hp0 h ht⟩

/-- Pissarides, (3.23)–(3.26), p. 75: with constant returns, `F₁ = f′(k)` and
`F₂ = f(k) − kf′(k)` (3.10)–(3.11), the Euler conditions (3.23), `F₁ − r − δ = 0`, and the
corrected (3.24), `pF₂ − w − ((r + λ − g)/q(θ))pc = 0`, are equivalent, for `p > 0`, to
`f′(k) − r − δ = 0` (3.25) and `f(k) − kf′(k) − w/p − ((r + λ − g)/q(θ))c = 0` (3.26). -/
theorem eq_3_25_26 {r lam δ g p c w Q k fk f'k F1 F2 : ℝ} (hp : 0 < p) (h310 : F1 = f'k)
    (h311 : F2 = fk - k * f'k) :
    (F1 - r - δ = 0 ∧ p * F2 - w - (r + lam - g) / Q * (p * c) = 0) ↔
      (f'k - r - δ = 0 ∧ fk - k * f'k - w / p - (r + lam - g) / Q * c = 0) := by
  rw [h310, h311]
  have e : p * (fk - k * f'k) - w - (r + lam - g) / Q * (p * c) =
      p * (fk - k * f'k - w / p - (r + lam - g) / Q * c) := by
    field_simp
  rw [e, mul_eq_zero]
  exact and_congr Iff.rfl ⟨fun h => h.resolve_left hp.ne', Or.inr⟩

/-- Pissarides, (3.27), p. 76, corrected: substituting the wage (3.18),
`w = β[f(k) − (r + δ)k + cθ/(1 − ζ)]p`, with (3.25) into (3.26) gives
`(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((r + λ − g)/q(θ))c = 0`. -/
theorem eq_3_27 {q : ℝ → ℝ} {r lam δ g β ζ p c θ k fk f'k w : ℝ} (hp : 0 < p)
    (h325 : f'k - r - δ = 0) (h318 : w = β * (fk - (r + δ) * k + c * θ / (1 - ζ)) * p) :
    fk - k * f'k - w / p - (r + lam - g) / q θ * c = 0 ↔
      income_jc q (r + lam - g) β ζ c (fk - k * f'k) θ = 0 := by
  have hf : f'k = r + δ := by linarith
  have e : fk - k * f'k - w / p - (r + lam - g) / q θ * c =
      income_jc q (r + lam - g) β ζ c (fk - k * f'k) θ := by
    rw [h318, hf, income_jc]
    field_simp
    ring
  rw [e]

/-- Pissarides, (3.27), p. 76, as printed, with `ζ/(1 − ζ)` on `βcθ`: at a solution of the
corrected (3.27) the printed left-hand side equals `βcθ`, positive for `β, c, θ > 0`. -/
theorem eq_3_27_printed_false {q : ℝ → ℝ} {r lam g β ζ c θ y : ℝ} (hζ1 : ζ < 1)
    (h327 : income_jc q (r + lam - g) β ζ c y θ = 0) :
    (1 - β) * y - ζ / (1 - ζ) * β * c * θ - (r + lam - g) / q θ * c = β * c * θ := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  rw [income_jc] at h327
  have e : (1 - β) * y - ζ / (1 - ζ) * β * c * θ - (r + lam - g) / q θ * c =
      ((1 - β) * y - β * c * θ / (1 - ζ) - (r + lam - g) * c / q θ) + β * c * θ := by
    field_simp
    ring
  rw [e, h327, zero_add]

/-- Pissarides, p. 76: "The wage equation is, as before, (3.18) which, with constant `k`,
confirms that in the steady state wages grow at the rate `g`"; likewise the capital stock
`K = kpN` and the capital–labour ratio `K/N = kp` grow at the rate `g` ("the aggregate capital
stock, real wages, and the capital-labor ratio grow in the steady state"). -/
theorem capitalization_balanced_path (g p₀ a k N : ℝ) (t : ℝ) :
    HasDerivAt (fun s => a * (Real.exp (g * s) * p₀)) (g * (a * (Real.exp (g * t) * p₀))) t ∧
      HasDerivAt (fun s => k * (Real.exp (g * s) * p₀) * N)
        (g * (k * (Real.exp (g * t) * p₀) * N)) t := by
  have h := SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t
  refine ⟨?_, ?_⟩
  · convert h.const_mul a using 1; ring
  · convert (h.const_mul k).mul_const N using 1; ring

/-- Pissarides, p. 76 and (3.15)–(3.17): with growth, the asset value of search grows at `g`
(`U̇ = gU`), so the reservation wage equation (1.19) with the capital gain reads
`(r − g)U = z + (β/(1 − β))pcθ`. If imputed income is literally `z = ζrU` (3.15), then
`z = (ζ̃/(1 − ζ̃))(β/(1 − β))pcθ` with `ζ̃ = ζr/(r − g)` (provided `ζr < r − g`): (3.17), and
hence (3.18), hold "as before" only with `ζ` replaced by `ζ̃`. -/
theorem capitalization_z_growth {r g ζ β p c θ z U : ℝ} (hrg : 0 < r - g)
    (hζ : ζ * r < r - g) (hβ1 : β < 1) (h315 : z = ζ * r * U)
    (h119 : (r - g) * U = z + β / (1 - β) * p * c * θ) :
    z = ζ * r / (r - g) / (1 - ζ * r / (r - g)) * (β / (1 - β)) * p * c * θ := by
  have hd : 0 < r - g - ζ * r := by linarith
  have hd' : r - g - ζ * r ≠ 0 := hd.ne'
  have hrg' : r - g ≠ 0 := hrg.ne'
  have hβ : (1 - β) ≠ 0 := by linarith
  have hU : U * (r - g - ζ * r) = β / (1 - β) * p * c * θ := by
    rw [h315] at h119; linear_combination h119
  have hU' : U = β / (1 - β) * p * c * θ / (r - g - ζ * r) := by
    rw [eq_div_iff hd']; exact hU
  have e : 1 - ζ * r / (r - g) = (r - g - ζ * r) / (r - g) := by
    field_simp
  rw [h315, hU', e]
  field_simp

/-- Pissarides, p. 76: "The balanced growth equilibrium is the path for `k`, `θ` and `w`": for
`0 < r + λ − g`, `0 < β < 1`, `c > 0`, `ζ < 1`, `f(k) − kf′(k) > 0` and `q` positive, strictly
decreasing, continuous with `q(0⁺) = ∞`, exactly one `θ > 0` solves the corrected (3.27). -/
theorem capitalization_existsUnique {q : ℝ → ℝ} {r lam g β ζ c y : ℝ} (hrlg : 0 < r + lam - g)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hy : 0 < y) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! θ : ℝ, 0 < θ ∧ income_jc q (r + lam - g) β ζ c y θ = 0 := by
  obtain ⟨θ, hθ, h⟩ := income_jc_exists hrlg hβ hβ1 hc hζ1 hy hq hcont hinada
  exact ⟨θ, ⟨hθ, h⟩, fun θ' h' => income_jc_unique hrlg hβ hc hζ1 hq hanti h'.1 hθ h'.2 h⟩

/-- Pissarides, p. 76: "By differentiation we find that at higher `g`, `θ` is higher. With higher
`θ`, wages and vacancies are both higher and unemployment lower" (the capitalization effect),
proved by comparing the equilibria at `g₁ < g₂` (same `r`, `k`): `θ₁ < θ₂`, `u₂ < u₁`,
`v₁ < v₂`, and the wage factor `β[y + cθ/(1 − ζ)]` is higher. -/
theorem capitalization_theta_g {q : ℝ → ℝ} {r lam g₁ g₂ β ζ c y θ₁ θ₂ : ℝ}
    (hrlg : 0 < r + lam - g₂) (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c) (hζ1 : ζ < 1)
    (hg : g₁ < g₂) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : income_jc q (r + lam - g₁) β ζ c y θ₁ = 0)
    (h₂ : income_jc q (r + lam - g₂) β ζ c y θ₂ = 0) :
    θ₁ < θ₂ ∧ matching_ssUnemp q lam θ₂ < matching_ssUnemp q lam θ₁ ∧
      θ₁ * matching_ssUnemp q lam θ₁ < θ₂ * matching_ssUnemp q lam θ₂ ∧
      β * (y + c * θ₁ / (1 - ζ)) < β * (y + c * θ₂ / (1 - ζ)) := by
  have hlt : θ₁ < θ₂ := by
    by_contra h
    have hle : θ₂ ≤ θ₁ := not_lt.mp h
    have h3 : income_jc q (r + lam - g₂) β ζ c y θ₁ ≤ income_jc q (r + lam - g₂) β ζ c y θ₂ :=
      (income_jc_strictAnti hrlg hβ hc hζ1 hq hanti).antitoneOn hθ₂ hθ₁ hle
    have h4 : income_jc q (r + lam - g₁) β ζ c y θ₁ < income_jc q (r + lam - g₂) β ζ c y θ₁ := by
      simp only [income_jc]
      have : (r + lam - g₂) * c / q θ₁ < (r + lam - g₁) * c / q θ₁ :=
        div_lt_div_of_pos_right (by nlinarith) (hq θ₁ hθ₁)
      linarith
    linarith
  exact ⟨hlt, statics_u_anti hlam hq hmono hθ₁ hlt, statics_v_mono hlam hq hanti hθ₁ hlt,
    (income_wage_factor_mono hβ hc).1 ζ θ₁ θ₂ hζ1 hlt⟩

/-- Pissarides, p. 76: "In our model the capitalization effect is present because the interest
rate is exogenous. It would also work if the difference `r − g` decreased in `g` but not if
`r − g` increased in `g`." With an endogenous interest rate, `k` follows `f′(k) = r + δ`, so
`y(r) = f(k) − kf′(k)` is nonincreasing in `r` (`hy`). Compare equilibria `(rᵢ, gᵢ, θᵢ)` with
`yᵢ = y(rᵢ)`. (a) If `r₁ ≤ r₂` and `r₁ − g₁ < r₂ − g₂`, then `θ₂ < θ₁`. (b) If `r₂ ≤ r₁` and
`r₂ − g₂ < r₁ − g₁`, then `θ₁ < θ₂`. -/
theorem capitalization_r_minus_g {q : ℝ → ℝ} {lam β ζ c r₁ r₂ g₁ g₂ y₁ y₂ θ₁ θ₂ : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hρ₁ : 0 < r₁ + lam - g₁) (hρ₂ : 0 < r₂ + lam - g₂)
    (hy : r₁ ≤ r₂ → y₂ ≤ y₁) (hy' : r₂ ≤ r₁ → y₁ ≤ y₂)
    (h₁ : income_jc q (r₁ + lam - g₁) β ζ c y₁ θ₁ = 0)
    (h₂ : income_jc q (r₂ + lam - g₂) β ζ c y₂ θ₂ = 0) :
    (r₁ ≤ r₂ → r₁ - g₁ < r₂ - g₂ → θ₂ < θ₁) ∧ (r₂ ≤ r₁ → r₂ - g₂ < r₁ - g₁ → θ₁ < θ₂) := by
  have h1β : 0 < 1 - β := by linarith
  have key : ∀ {ra ga ya θa rb gb yb θb : ℝ}, 0 < θa → 0 < θb → 0 < rb + lam - gb →
      ya ≤ yb → rb - gb < ra - ga →
      income_jc q (ra + lam - ga) β ζ c ya θa = 0 → income_jc q (rb + lam - gb) β ζ c yb θb = 0 →
      θa < θb := by
    intro ra ga ya θa rb gb yb θb hθa hθb hρb hyy hrr ha hb
    by_contra h
    have hle : θb ≤ θa := not_lt.mp h
    have h3 : income_jc q (rb + lam - gb) β ζ c yb θa ≤ income_jc q (rb + lam - gb) β ζ c yb θb :=
      (income_jc_strictAnti hρb hβ hc hζ1 hq hanti).antitoneOn hθb hθa hle
    have h4 : income_jc q (ra + lam - ga) β ζ c ya θa <
        income_jc q (rb + lam - gb) β ζ c yb θa := by
      simp only [income_jc]
      have : (rb + lam - gb) * c / q θa < (ra + lam - ga) * c / q θa :=
        div_lt_div_of_pos_right (by nlinarith) (hq θa hθa)
      nlinarith
    linarith
  exact ⟨fun hr hrg => key hθ₂ hθ₁ hρ₁ (hy hr) hrg h₂ h₁,
    fun hr hrg => key hθ₁ hθ₂ hρ₂ (hy' hr) hrg h₁ h₂⟩

/-- Pissarides, p. 76, "It would also work if the difference `r − g` decreased in `g`", is false
when `r` itself rises with `g`: take `f(k) = √k` (so (3.25) gives `√k = 1/(2(r + δ))` and
`f(k) − kf′(k) = √k/2`), `q(θ) = 1/θ`, `δ = 0`, `λ = 1/200`, `β = 1/400`, `ζ = 1/2`, `c = 1`.
At `(g, r) = (0, 1/25)` with `k = (25/2)²` and at `(g, r) = (1/100, 49/1000)` with
`k = (500/49)²`, (3.25) and the corrected (3.27) hold at the stated `θ`; `r − g` falls from
`1/25` to `39/1000`, yet `θ` falls from `1995/16` to `35625/343`. -/
theorem capitalization_r_minus_g_counterexample :
    let q : ℝ → ℝ := fun θ => 1 / θ
    let f : ℝ → ℝ := fun k => Real.sqrt k
    let f' : ℝ → ℝ := fun k => 1 / (2 * Real.sqrt k)
    let k₁ : ℝ := (25 / 2) ^ 2
    let k₂ : ℝ := (500 / 49) ^ 2
    let θ₁ : ℝ := 1995 / 16
    let θ₂ : ℝ := 35625 / 343
    f' k₁ - 1 / 25 - 0 = 0 ∧ f' k₂ - 49 / 1000 - 0 = 0 ∧
      income_jc q (1 / 25 + 1 / 200 - 0) (1 / 400) (1 / 2) 1 (f k₁ - k₁ * f' k₁) θ₁ = 0 ∧
      income_jc q (49 / 1000 + 1 / 200 - 1 / 100) (1 / 400) (1 / 2) 1
        (f k₂ - k₂ * f' k₂) θ₂ = 0 ∧
      (49 / 1000 : ℝ) - 1 / 100 < 1 / 25 - 0 ∧ (1 / 25 : ℝ) < 49 / 1000 ∧ θ₂ < θ₁ := by
  intro q f f' k₁ k₂ θ₁ θ₂
  have s₁ : Real.sqrt k₁ = 25 / 2 := Real.sqrt_sq (by norm_num)
  have s₂ : Real.sqrt k₂ = 500 / 49 := Real.sqrt_sq (by norm_num)
  simp only [f, f', q, income_jc, s₁, s₂, k₁, k₂, θ₁, θ₂]
  norm_num

end Pissarides.BalancedGrowth
