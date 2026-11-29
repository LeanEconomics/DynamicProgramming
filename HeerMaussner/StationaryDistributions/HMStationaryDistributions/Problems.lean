/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMStationaryDistributions.EasyAggregation
import HMStationaryDistributions.Huggett
import HMStationaryDistributions.IncomeDistribution

/-!
# Problems of Chapter 8

Heer and Maußner (HM), Problems 8.1–8.7, pp. 481–484: the analytic parts.

* Problem 8.1: the calibrated steady state is a fixed point of the aggregate system
  (8.14)–(8.15) (`problem_8_1_steady_state`); the linearisation itself is computational.
* Problem 8.4, part 1: the equilibrium rate falls when the credit constraint tightens, given
  monotone excess asset supply (`problem_8_4_rate_mono`).
* Problem 8.6, part 1: the labour condition (8.65) with the constraint `0 ≤ l < 1` has exactly
  one solution, interior or at the corner `l = 0` (`problem_8_6_labour`).
* Problem 8.7, parts 1–2: the homogeneous-agent Sidrauski steady state
  (`SidrauskiSteadyState`) exists for every money growth rate `θ` with `(1 + θ)/β > 1`
  (`problem_8_7_exists`), and its real variables do not depend on `θ`: money is superneutral
  (`problem_8_7_superneutral`). With the printed seigniorage timing
  `trₜ = (Mₜ − Mₜ₋₁)/Pₜ` the steady-state budget gives `c + δk = Y − θ²m/(1 + θ)`
  (`problem_8_7_printed_timing`), so goods-market clearing fails for `θ ≠ 0`; with
  `trₜ = (Mₜ₊₁ − Mₜ)/Pₜ` it gives `c + δk = Y` (`problem_8_7_resource`).

Problems 8.2, 8.3, 8.5 and the remaining parts are computational.
-/

namespace HM.StationaryDistributions

/-- HM, Problem 8.1, p. 481: the steady state of §8.2.1 is a fixed point of (8.14)–(8.15):
if `γC = (1 − τ)w(1 − L)` with `C = Y − δK` and `w = (1 − α)K^αL^{−α}`, then (8.14) returns
`K′ = K`; and with `βR = 1`, `g^w = 0`, (8.15) returns `L′ = L`. -/
theorem problem_8_1_steady_state {α δ γ τ β R K L : ℝ} (hγ : 0 < γ)
    (hC : γ * (K ^ α * L ^ (1 - α) - δ * K) = (1 - τ) * ((1 - α) * K ^ α * L ^ (-α)) * (1 - L))
    (hβR : β * R = 1) (η : ℝ) :
    K = K ^ α * L ^ (1 - α) + (1 - δ) * K -
        1 / γ * (1 - τ) * (1 - α) * K ^ α * L ^ (-α) * (1 - L) ∧
      1 - L = (β * R) ^ (1 / (η - γ + γ * η)) * (1 + 0) ^ (-η / (η - γ + γ * η)) * (1 - L) := by
  constructor
  · have h1 : 1 / γ * (1 - τ) * (1 - α) * K ^ α * L ^ (-α) * (1 - L) =
        K ^ α * L ^ (1 - α) - δ * K := by
      field_simp
      linarith
    rw [h1]; ring
  · rw [hβR, add_zero, Real.one_rpow, Real.one_rpow, one_mul, one_mul]

/-- HM, Problem 8.4, part 1, p. 481: in the production economy, if the excess supply of assets
`A(r, a_min) − K^d(r)` is strictly increasing in `r` and nondecreasing in `a_min`, the
equilibrium rate is lower under a more binding constraint (higher `a_min`). -/
theorem problem_8_4_rate_mono {A Kd : ℝ → ℝ → ℝ}
    (hr : ∀ ab, StrictMono fun r => A r ab - Kd r ab)
    (hab : ∀ r, Monotone fun ab => A r ab - Kd r ab) {ab₁ ab₂ r₁ r₂ : ℝ} (h12 : ab₁ ≤ ab₂)
    (h1 : A r₁ ab₁ - Kd r₁ ab₁ = 0) (h2 : A r₂ ab₂ - Kd r₂ ab₂ = 0) : r₂ ≤ r₁ :=
  huggett_rate_mono_limit (A := fun r ab => A r ab - Kd r ab) hr hab h12 h1 h2

/-- HM, Problem 8.6, part 1, p. 482: for `c > 0` and `ω = (1 − τ_y)εw/(1 + τ_c) > 0` there is
exactly one `l ∈ [0, 1)` satisfying the Kuhn–Tucker conditions of (8.65): either `l > 0` and
`γ₀(1 − l)^{−γ₁}c^η = ω`, or `l = 0` and `ω ≤ γ₀c^η`. -/
theorem problem_8_6_labour {η γ0 γ1 c ω : ℝ} (hγ0 : 0 < γ0) (hγ1 : 0 < γ1) (hc : 0 < c)
    (hω : 0 < ω) :
    ∃! l : ℝ, 0 ≤ l ∧ l < 1 ∧
      ((0 < l ∧ γ0 * (1 - l) ^ (-γ1) * c ^ η = ω) ∨ (l = 0 ∧ ω ≤ γ0 * c ^ η)) := by
  have hk : 0 < γ0 * c ^ η := mul_pos hγ0 (Real.rpow_pos_of_pos hc η)
  have hb : 0 < γ0 * c ^ η / ω := div_pos hk hω
  -- interior solutions satisfy `ω > γ₀c^η`
  have hint : ∀ l, 0 < l → l < 1 → γ0 * (1 - l) ^ (-γ1) * c ^ η = ω → γ0 * c ^ η < ω := by
    intro l hl0 hl1 he
    have : 1 < (1 - l) ^ (-γ1) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by linarith) (by linarith) (by linarith)
    rw [← he]
    nlinarith
  rcases lt_or_ge (γ0 * c ^ η) ω with hlt | hge
  · set ls := 1 - (γ0 * c ^ η / ω) ^ (1 / γ1) with hls
    have hpos : 0 < ls := by
      rw [hls, sub_pos]
      exact Real.rpow_lt_one hb.le ((div_lt_one hω).2 hlt) (by positivity)
    have hlt1 : ls < 1 := by
      rw [hls]; have := Real.rpow_pos_of_pos hb (1 / γ1); linarith
    have hsol := eq_8_65_solution (η := η) hγ0 hγ1 hc hω
    refine ⟨ls, ⟨hpos.le, hlt1, Or.inl ⟨hpos, hsol⟩⟩, ?_⟩
    rintro l ⟨hl0, hl1, (⟨hlp, he⟩ | ⟨rfl, hle⟩)⟩
    · exact eq_8_65_unique hγ0 hγ1 hc hl1 hlt1 he hsol
    · linarith
  · refine ⟨0, ⟨le_rfl, by norm_num, Or.inr ⟨rfl, hge⟩⟩, ?_⟩
    rintro l ⟨hl0, hl1, (⟨hlp, he⟩ | ⟨rfl, -⟩)⟩
    · have := hint l hlp hl1 he; linarith
    · rfl

/-- HM, Problem 8.7, p. 483: the stationary equilibrium of the homogeneous-agent Sidrauski
model (`u = γ ln c + (1 − γ) ln m`, effective labour `L`, money growth `θ`): the capital Euler
equation `β(1 + r) = 1` with `r = α(L/K)^{1−α} − δ`, the resource constraint
`c + δK = K^αL^{1−α}`, and the money condition `u_m/u_c = (1 + θ)/β − 1` (with inflation
`π = θ` in the steady state). -/
def SidrauskiSteadyState (α β δ γ L θ K c m : ℝ) : Prop :=
  0 < K ∧ 0 < c ∧ 0 < m ∧ β * (1 + (α * (L / K) ^ (1 - α) - δ)) = 1 ∧
    c + δ * K = K ^ α * L ^ (1 - α) ∧ (1 - γ) / m = γ / c * ((1 + θ) / β - 1)

/-- HM, Problem 8.7, part 2, p. 483: **money is superneutral** in the homogeneous-agent
Sidrauski model: two steady states for money growth rates `θ₁`, `θ₂` have the same capital,
consumption and output. -/
theorem problem_8_7_superneutral {α β δ γ L θ₁ θ₂ K₁ c₁ m₁ K₂ c₂ m₂ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hL : 0 < L)
    (h₁ : SidrauskiSteadyState α β δ γ L θ₁ K₁ c₁ m₁)
    (h₂ : SidrauskiSteadyState α β δ γ L θ₂ K₂ c₂ m₂) :
    K₁ = K₂ ∧ c₁ = c₂ ∧ K₁ ^ α * L ^ (1 - α) = K₂ ^ α * L ^ (1 - α) := by
  obtain ⟨hK₁, -, -, he₁, hr₁, -⟩ := h₁
  obtain ⟨hK₂, -, -, he₂, hr₂, -⟩ := h₂
  have hr : ∀ K, 0 < K → β * (1 + (α * (L / K) ^ (1 - α) - δ)) = 1 →
      K = L * (α / ((1 / β - 1) + δ)) ^ (1 / (1 - α)) := fun K hK he => by
    refine gp_steady_capital hα1 hK hL ?_ hα0
    field_simp at he ⊢
    linarith
  have hK : K₁ = K₂ := by rw [hr K₁ hK₁ he₁, hr K₂ hK₂ he₂]
  subst hK
  exact ⟨rfl, by linarith, rfl⟩

/-- HM, Problem 8.7: for every money growth rate with `(1 + θ)/β > 1`, a steady state exists
(`α ∈ (0, 1)`, `β ∈ (0, 1)`, `δ ≥ 0`, `γ ∈ (0, 1)`, `L > 0`); real money balances
`m = (1 − γ)c/(γ((1 + θ)/β − 1))` are the only variable that depends on `θ`. -/
theorem problem_8_7_exists {α β δ γ L θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 ≤ δ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hL : 0 < L)
    (hθ : 1 < (1 + θ) / β) :
    ∃ K c m, SidrauskiSteadyState α β δ γ L θ K c m := by
  set ρ := 1 / β - 1 with hρ
  have hρ0 : 0 < ρ := by rw [hρ, sub_pos, lt_div_iff₀ hβ0]; linarith
  have hρδ : 0 < ρ + δ := by linarith
  set K := L * (α / (ρ + δ)) ^ (1 / (1 - α)) with hK
  have hb : 0 < α / (ρ + δ) := div_pos hα0 hρδ
  have hK0 : 0 < K := mul_pos hL (Real.rpow_pos_of_pos hb _)
  have h1α : (1 - α) ≠ 0 := by linarith
  -- `(L/K)^{1−α} = (ρ + δ)/α`
  have hLK : (L / K) ^ (1 - α) = (ρ + δ) / α := by
    have e : L / K = ((α / (ρ + δ)) ^ (1 / (1 - α)))⁻¹ := by
      rw [hK]; field_simp
    rw [e, Real.inv_rpow (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
      show 1 / (1 - α) * (1 - α) = (1 : ℝ) by field_simp, Real.rpow_one, inv_div]
  have hY : K ^ α * L ^ (1 - α) = K * ((ρ + δ) / α) := by
    rw [← hLK, Real.div_rpow hL.le hK0.le, Real.rpow_sub hK0, Real.rpow_one]
    have := Real.rpow_pos_of_pos hK0 α
    field_simp
  set c := K * ((ρ + δ) / α) - δ * K with hc
  have hc0 : 0 < c := by
    rw [hc, show K * ((ρ + δ) / α) - δ * K = K * ((ρ + δ - α * δ) / α) by field_simp]
    have : 0 < ρ + δ - α * δ := by nlinarith
    positivity
  have hd : 0 < (1 + θ) / β - 1 := by linarith
  refine ⟨K, c, (1 - γ) * c / (γ * ((1 + θ) / β - 1)), hK0, hc0, ?_, ?_, ?_, ?_⟩
  · have : 0 < 1 - γ := by linarith
    positivity
  · rw [hLK, hρ]; field_simp; ring
  · rw [hY, hc]; ring
  · have : 0 < 1 - γ := by linarith
    field_simp

/-- HM, Problem 8.7: with the printed seigniorage `trₜ = (Mₜ − Mₜ₋₁)/Pₜ`, in a steady state
(`Mₜ = (1 + θ)Mₜ₋₁`, `Pₜ = (1 + θ)Pₜ₋₁`, `m = Mₜ/Pₜ`, so `tr = θm/(1 + θ)`) the budget
`k + (1 + θ)m = (1 + r)k + m + wL + tr − c` gives `c + δk = Y − θ²m/(1 + θ)` when
`wL + (r + δ)k = Y`: the goods market clears only if `θ = 0` (or `m = 0`). -/
theorem problem_8_7_printed_timing {θ m k r w L c δ Y : ℝ} (hθ : 1 + θ ≠ 0)
    (hbud : k + (1 + θ) * m = (1 + r) * k + m + w * L + θ * m / (1 + θ) - c)
    (hY : w * L + (r + δ) * k = Y) :
    c + δ * k = Y - θ ^ 2 * m / (1 + θ) := by
  have e : θ * m / (1 + θ) - θ * m = -(θ ^ 2 * m / (1 + θ)) := by field_simp; ring
  linarith

/-- HM, Problem 8.7: with seigniorage `trₜ = (Mₜ₊₁ − Mₜ)/Pₜ = θm` in the steady state, the
budget gives the resource constraint `c + δk = Y` used in `SidrauskiSteadyState`. -/
theorem problem_8_7_resource {θ m k r w L c δ Y : ℝ}
    (hbud : k + (1 + θ) * m = (1 + r) * k + m + w * L + θ * m - c)
    (hY : w * L + (r + δ) * k = Y) : c + δ * k = Y := by
  linarith

end HM.StationaryDistributions
