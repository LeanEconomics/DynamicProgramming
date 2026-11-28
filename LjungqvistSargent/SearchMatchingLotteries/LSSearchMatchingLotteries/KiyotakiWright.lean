/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination

/-!
# The Kiyotaki–Wright search model of money

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.8, pp. 1248-1255.

Agents meet with probability `θ ∈ (0, 1]`; a fraction `x ∈ (0, 1)` of goods are an agent's
consumption goods; consuming gives `U`, accepting a good costs `ε ∈ (0, U)`; `β ∈ (0, 1)`. A
fraction `M ∈ [0, 1)` hold money, accepted by commodity traders with probability `Π ∈ [0, 1]`
(written `Pa` in the code, since `Π` is a reserved token).

* (29.8.1): the barter value `Vcⁿ = θx²(U − ε)/(1 − β)` (`eq_29_8_1`).
* The best response (p. 1251): the maximum over `π ∈ [0, 1]` of `πβV_m + (1 − π)βV_c` is
  `βmax{V_m, V_c}`, attained at `π = 1` (`π = 0`) only if `V_m > V_c` (`V_m < V_c`)
  (`kw_max_linear`, `kw_argmax`); for any solution of (29.8.2)-(29.8.3), `V_m − V_c` has the sign
  of `Π − x` (`kw_sign`); hence the best-response correspondence of Figure 29.8.1 (`kw_br`) and
  **exactly three symmetric equilibria, `Π ∈ {0, x, 1}`** (`kw_three_equilibria`).
* §29.8.2: the reduced forms (29.8.4)-(29.8.5) and `V_m = V_c + ψ(Π − x)` (`eq_29_8_4_5`); the
  mixed equilibrium `V_cⁱ(M) = V_mⁱ(M) = (1 − M)V_cⁿ`, strictly below barter when `M > 0`
  (`kw_mixed`); in the pure equilibrium `V_m > V_c` (`kw_pure`).
* Welfare: (29.8.6)-(29.8.8) (`eq_29_8_6`, `eq_29_8_7`, `eq_29_8_8`); **money can raise welfare
  iff `x < 1/2`** (`kw_welfare_iff`), the optimal quantity `M̄* = (1 − 2x)/(2 − 2x)`
  (`kw_optimal_money`), decreasing in `x` with limit `1/2` as `x → 0` (`kw_Mstar_anti`,
  `kw_Mstar_tendsto`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

/-- LS, (29.8.1), p. 1250: `Vcⁿ = θx²(U − ε) + βVcⁿ` iff `Vcⁿ = θx²(U − ε)/(1 − β)`. -/
theorem eq_29_8_1 {θ x U ε β V : ℝ} (hβ : β < 1) :
    V = θ * x ^ 2 * (U - ε) + β * V ↔ V = θ * x ^ 2 * (U - ε) / (1 - β) := by
  rw [eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- LS, p. 1251: `max_{π ∈ [0,1]} [πa + (1 − π)b] = max{a, b}`. -/
theorem kw_max_linear (a b : ℝ) :
    (∀ π, 0 ≤ π → π ≤ 1 → π * a + (1 - π) * b ≤ max a b) ∧
      ∃ π, 0 ≤ π ∧ π ≤ 1 ∧ π * a + (1 - π) * b = max a b := by
  refine ⟨fun π h0 h1 ↦ ?_, ?_⟩
  · have := le_max_left a b; have := le_max_right a b
    nlinarith
  · rcases le_total a b with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [max_eq_right h]; ring⟩
    · exact ⟨1, zero_le_one, le_rfl, by rw [max_eq_left h]; ring⟩

/-- LS, p. 1251: `π ∈ [0, 1]` maximises `πa + (1 − π)b` iff it is `1` when `a > b` and `0` when
`a < b` (any `π` when `a = b`). -/
theorem kw_argmax {a b π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    (∀ π', 0 ≤ π' → π' ≤ 1 → π' * a + (1 - π') * b ≤ π * a + (1 - π) * b) ↔
      (b < a → π = 1) ∧ (a < b → π = 0) := by
  constructor
  · intro h
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have := h 1 zero_le_one le_rfl
      by_contra hne
      have : π < 1 := lt_of_le_of_ne h1 hne
      nlinarith
    · have := h 0 le_rfl zero_le_one
      by_contra hne
      have : 0 < π := lt_of_le_of_ne h0 (Ne.symm hne)
      nlinarith
  · rintro ⟨ha, hb⟩ π' h0' h1'
    rcases lt_trichotomy a b with h | h | h
    · rw [hb h]; nlinarith
    · rw [h]; ring_nf; rfl
    · rw [ha h]; nlinarith

/-- LS, p. 1251: for any solution `(V_c, V_m)` of (29.8.2)-(29.8.3), with the optimal acceptance
choice `max_π[πβV_m + (1 − π)βV_c] = max{βV_m, βV_c}`, the difference `V_m − V_c` has the sign
of `Π − x`: `Π < x ⇒ V_m < V_c`, `Π > x ⇒ V_m > V_c`, `Π = x ⇒ V_m = V_c`. -/
theorem kw_sign {θ x U ε β M Pa Vc Vm : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hUε : ε < U) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) (hPa : 0 ≤ Pa)
    (h2 : Vc = θ * (1 - M) * x ^ 2 * (U - ε + β * Vc) + θ * M * x * max (β * Vm) (β * Vc) +
      (1 - θ * (1 - M) * x ^ 2 - θ * M * x) * (β * Vc))
    (h3 : Vm = θ * (1 - M) * x * Pa * (U - ε + β * Vc) + (1 - θ * (1 - M) * x * Pa) * (β * Vm)) :
    (Pa < x → Vm < Vc) ∧ (x < Pa → Vc < Vm) ∧ (Pa = x → Vm = Vc) := by
  set D := Vm - Vc with hD
  have hmax : max (β * Vm) (β * Vc) = β * Vc + β * max D 0 := by
    rw [← mul_max_of_nonneg _ _ hβ0]
    rcases le_total Vm Vc with h | h
    · rw [max_eq_right h, max_eq_right (by rw [hD]; linarith : D ≤ 0)]; ring
    · rw [max_eq_left h, max_eq_left (by rw [hD]; linarith : 0 ≤ D), hD]; ring
  rw [hmax] at h2
  have key : D * (1 - β + β * θ * (1 - M) * x * Pa) + θ * M * x * β * max D 0 =
      θ * (1 - M) * x * (U - ε) * (Pa - x) := by
    rw [hD]; linear_combination h3 - h2
  have hc : 0 < 1 - β + β * θ * (1 - M) * x * Pa := by
    have : 0 ≤ β * θ * (1 - M) * x * Pa := by
      have : 0 ≤ 1 - M := by linarith
      positivity
    linarith
  have hk : 0 < θ * (1 - M) * x * (U - ε) := by
    have : 0 < 1 - M := by linarith
    have : 0 < U - ε := by linarith
    positivity
  have hm0 : 0 ≤ θ * M * x * β := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hcon
    have hD0 : 0 ≤ D := by rw [hD]; linarith
    rw [max_eq_left hD0] at key
    nlinarith
  · by_contra hcon
    have hD0 : D ≤ 0 := by rw [hD]; linarith
    rw [max_eq_right hD0] at key
    nlinarith
  · rw [h, sub_self, mul_zero] at key
    rw [h] at hc
    rcases lt_trichotomy D 0 with hD0 | hD0 | hD0
    · rw [max_eq_right hD0.le] at key; nlinarith
    · rw [hD] at hD0; linarith
    · rw [max_eq_left hD0.le] at key; nlinarith

/-- LS, p. 1252, **the best-response correspondence** (Figure 29.8.1): an acceptance
probability `π ∈ [0, 1]` is a best response to `Π` iff `π = 0` when `Π < x`, `π = 1` when
`Π > x` (any `π` when `Π = x`). -/
theorem kw_br {θ x U ε β M Pa Vc Vm π : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hUε : ε < U)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) (hPa : 0 ≤ Pa)
    (h2 : Vc = θ * (1 - M) * x ^ 2 * (U - ε + β * Vc) + θ * M * x * max (β * Vm) (β * Vc) +
      (1 - θ * (1 - M) * x ^ 2 - θ * M * x) * (β * Vc))
    (h3 : Vm = θ * (1 - M) * x * Pa * (U - ε + β * Vc) + (1 - θ * (1 - M) * x * Pa) * (β * Vm))
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    (∀ π', 0 ≤ π' → π' ≤ 1 → π' * (β * Vm) + (1 - π') * (β * Vc) ≤
        π * (β * Vm) + (1 - π) * (β * Vc)) ↔ (Pa < x → π = 0) ∧ (x < Pa → π = 1) := by
  obtain ⟨hl, hg, -⟩ := kw_sign hθ hx hUε hβ0.le hβ1 hM0 hM1 hPa h2 h3
  rw [kw_argmax hπ0 hπ1]
  have he := (kw_sign hθ hx hUε hβ0.le hβ1 hM0 hM1 hPa h2 h3).2.2
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨fun h ↦ hb (by nlinarith [hl h]), fun h ↦ ha (by nlinarith [hg h])⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hV : Vc < Vm := lt_of_mul_lt_mul_left h hβ0.le
      rcases lt_trichotomy Pa x with h' | h' | h'
      · have := hl h'; linarith
      · have := he h'; linarith
      · exact hb h'
    · have hV : Vm < Vc := lt_of_mul_lt_mul_left h hβ0.le
      rcases lt_trichotomy Pa x with h' | h' | h'
      · exact ha h'
      · have := he h'; linarith
      · have := hg h'; linarith

/-- LS, p. 1252: **exactly three symmetric equilibria**: `π = Π` is a best response to `Π`
iff `Π ∈ {0, x, 1}`. -/
theorem kw_three_equilibria {θ x U ε β M Pa Vc Vm : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1)
    (hUε : ε < U) (hβ0 : 0 < β) (hβ1 : β < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) (hPa0 : 0 ≤ Pa)
    (hPa1 : Pa ≤ 1)
    (h2 : Vc = θ * (1 - M) * x ^ 2 * (U - ε + β * Vc) + θ * M * x * max (β * Vm) (β * Vc) +
      (1 - θ * (1 - M) * x ^ 2 - θ * M * x) * (β * Vc))
    (h3 : Vm = θ * (1 - M) * x * Pa * (U - ε + β * Vc) + (1 - θ * (1 - M) * x * Pa) * (β * Vm)) :
    (∀ π', 0 ≤ π' → π' ≤ 1 → π' * (β * Vm) + (1 - π') * (β * Vc) ≤
        Pa * (β * Vm) + (1 - Pa) * (β * Vc)) ↔ (Pa = 0 ∨ Pa = x ∨ Pa = 1) := by
  rw [kw_br hθ hx hUε hβ0 hβ1 hM0 hM1 hPa0 h2 h3 hPa0 hPa1]
  constructor
  · rintro ⟨ha, hb⟩
    rcases lt_trichotomy Pa x with h | h | h
    · exact Or.inl (ha h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hb h))
  · rintro (h | h | h)
    · exact ⟨fun _ ↦ h, fun h' ↦ by rw [h] at h'; linarith⟩
    · exact ⟨fun h' ↦ by rw [h] at h'; exact absurd h' (lt_irrefl _),
        fun h' ↦ by rw [h] at h'; exact absurd h' (lt_irrefl _)⟩
    · exact ⟨fun h' ↦ by rw [h] at h'; linarith, fun _ ↦ h⟩

/-- LS, (29.8.4)-(29.8.5), p. 1253: setting `π = Π` in (29.8.2)-(29.8.3), the solution is
`V_c = ψ/(1 − β)[(1 − β)x + βθxΠ(MΠ + (1 − M)x)]`,
`V_m = ψ/(1 − β)[(1 − β)Π + βθxΠ(MΠ + (1 − M)x)]`, `ψ = θ(1 − M)x(U − ε)/(1 − β(1 − θxΠ))`, and
`V_m = V_c + ψ(Π − x)`. -/
theorem eq_29_8_4_5 {θ x U ε β M Pa Vc Vm : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hPa : 0 ≤ Pa)
    (h2 : Vc = θ * (1 - M) * x ^ 2 * (U - ε + β * Vc) +
      θ * M * x * (Pa * (β * Vm) + (1 - Pa) * (β * Vc)) +
      (1 - θ * (1 - M) * x ^ 2 - θ * M * x) * (β * Vc))
    (h3 : Vm = θ * (1 - M) * x * Pa * (U - ε + β * Vc) + (1 - θ * (1 - M) * x * Pa) * (β * Vm)) :
    Vm = Vc + θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) * (Pa - x) ∧
    Vc = θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) / (1 - β) *
      ((1 - β) * x + β * θ * x * Pa * (M * Pa + (1 - M) * x)) ∧
    Vm = θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) / (1 - β) *
      ((1 - β) * Pa + β * θ * x * Pa * (M * Pa + (1 - M) * x)) := by
  have hden : 0 < 1 - β * (1 - θ * x * Pa) := by
    have : 0 ≤ β * θ * x * Pa := by positivity
    nlinarith
  have h1β : 0 < 1 - β := by linarith
  have hD : (Vm - Vc) * (1 - β * (1 - θ * x * Pa)) = θ * (1 - M) * x * (U - ε) * (Pa - x) := by
    linear_combination h3 - h2
  have hDv : Vm = Vc + θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) * (Pa - x) := by
    field_simp; linear_combination hD
  have hVc : (1 - β) * Vc = θ * (1 - M) * x ^ 2 * (U - ε) + θ * M * x * Pa * β * (Vm - Vc) := by
    linear_combination h2
  refine ⟨hDv, ?_, ?_⟩
  · rw [hDv] at hVc
    field_simp at hVc ⊢
    linear_combination hVc
  · have hc : Vc = θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) / (1 - β) *
        ((1 - β) * x + β * θ * x * Pa * (M * Pa + (1 - M) * x)) := by
      rw [hDv] at hVc
      field_simp at hVc ⊢
      linear_combination hVc
    rw [hDv, hc]
    field_simp
    ring

/-- LS, p. 1253-1254: in a mixed monetary equilibrium (`Π = x`), `V_cⁱ(M) = V_mⁱ(M) =
(1 − M)V_cⁿ`, strictly below the barter value when `M > 0`. -/
theorem kw_mixed {θ x U ε β M : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hUε : ε < U) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hM : 0 < M) :
    θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * x)) / (1 - β) *
        ((1 - β) * x + β * θ * x * x * (M * x + (1 - M) * x)) =
      (1 - M) * (θ * x ^ 2 * (U - ε) / (1 - β)) ∧
    (1 - M) * (θ * x ^ 2 * (U - ε) / (1 - β)) < θ * x ^ 2 * (U - ε) / (1 - β) := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < 1 - β * (1 - θ * x * x) := by
    have : 0 ≤ β * θ * x * x := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [show (1 - β) * x + β * θ * x * x * (M * x + (1 - M) * x) =
      x * (1 - β * (1 - θ * x * x)) by ring]
    generalize 1 - β * (1 - θ * x * x) = D at hden ⊢
    field_simp
  have : 0 < θ * x ^ 2 * (U - ε) / (1 - β) := by
    have : 0 < U - ε := by linarith
    positivity
  nlinarith

/-- LS, p. 1254: in the pure monetary equilibrium (`Π = 1`) a money trader is strictly better
off, `V_m = V_c + ψ(1 − x) > V_c`. -/
theorem kw_pure {θ x U ε β M Vc : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1) (hUε : ε < U)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM1 : M < 1) :
    Vc < Vc + θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * 1)) * (1 - x) := by
  have hden : 0 < 1 - β * (1 - θ * x * 1) := by
    have : 0 ≤ β * θ * x := by positivity
    nlinarith
  have : 0 < θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * 1)) * (1 - x) := by
    have : 0 < 1 - M := by linarith
    have : 0 < U - ε := by linarith
    have : 0 < 1 - x := by linarith
    positivity
  linarith

/-- Welfare in the pure monetary equilibrium (29.8.6):
`W(M̄) = θ(1 − M̄)x(U − ε)[M̄ + (1 − M̄)x]/(1 − β)`. -/
noncomputable def kwW (θ x U ε β M : ℝ) : ℝ :=
  θ * (1 - M) * x * (U - ε) * (M + (1 - M) * x) / (1 - β)

/-- LS, (29.8.6), p. 1254: `W = M̄V_mᵖ + (1 − M̄)V_cᵖ` with the values (29.8.4)-(29.8.5) at
`Π = 1`, `M = M̄`, equals `θ(1 − M̄)x(U − ε)[M̄ + (1 − M̄)x]/(1 − β)`. -/
theorem eq_29_8_6 {θ x U ε β M : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    M * (θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * 1)) / (1 - β) *
        ((1 - β) * 1 + β * θ * x * 1 * (M * 1 + (1 - M) * x))) +
      (1 - M) * (θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * 1)) / (1 - β) *
        ((1 - β) * x + β * θ * x * 1 * (M * 1 + (1 - M) * x))) = kwW θ x U ε β M := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < 1 - β * (1 - θ * x * 1) := by
    have : 0 ≤ β * θ * x := by positivity
    nlinarith
  simp only [kwW]
  have e : ∀ K : ℝ, M * (K * ((1 - β) * 1 + β * θ * x * 1 * (M * 1 + (1 - M) * x))) +
      (1 - M) * (K * ((1 - β) * x + β * θ * x * 1 * (M * 1 + (1 - M) * x))) =
      K * ((M + (1 - M) * x) * (1 - β * (1 - θ * x * 1))) := fun K ↦ by ring
  rw [e]
  generalize 1 - β * (1 - θ * x * 1) = D at hden ⊢
  field_simp

/-- LS, (29.8.7), p. 1254: `∂W/∂M̄ = θx(U − ε)/(1 − β) {1 − 2[M̄ + (1 − M̄)x]}`. -/
theorem eq_29_8_7 (θ x U ε β M : ℝ) (hβ : β < 1) :
    HasDerivAt (kwW θ x U ε β) (θ * x * (U - ε) / (1 - β) * (1 - 2 * (M + (1 - M) * x))) M := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h := ((((hasDerivAt_id' M).const_sub 1).const_mul θ).mul_const x |>.mul_const (U - ε)).mul
    (((hasDerivAt_id' M).add (((hasDerivAt_id' M).const_sub 1).mul_const x)))
  refine (h.div_const (1 - β)).congr_deriv ?_
  simp only [Pi.add_apply]
  field_simp
  ring

/-- LS, (29.8.8), p. 1254: `∂²W/∂M̄² = −2θx(U − ε)(1 − x)/(1 − β) < 0`. -/
theorem eq_29_8_8 {θ x U ε β : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1) (hUε : ε < U)
    (hβ : β < 1) (M : ℝ) :
    HasDerivAt (fun M ↦ θ * x * (U - ε) / (1 - β) * (1 - 2 * (M + (1 - M) * x)))
      (-2 * (θ * x * (U - ε) / (1 - β)) * (1 - x)) M ∧
      -2 * (θ * x * (U - ε) / (1 - β)) * (1 - x) < 0 := by
  refine ⟨?_, ?_⟩
  · have h := ((((hasDerivAt_id' M).add (((hasDerivAt_id' M).const_sub 1).mul_const x)).const_mul
      2).const_sub 1).const_mul (θ * x * (U - ε) / (1 - β))
    refine h.congr_deriv ?_
    ring
  · have : 0 < θ * x * (U - ε) / (1 - β) := by
      have : 0 < U - ε := by linarith
      have : 0 < 1 - β := by linarith
      positivity
    have : 0 < 1 - x := by linarith
    nlinarith

/-- `W(0)` is the barter value (29.8.1). -/
theorem kw_W_zero (θ x U ε β : ℝ) : kwW θ x U ε β 0 = θ * x ^ 2 * (U - ε) / (1 - β) := by
  simp only [kwW]; ring

/-- `W(M̄) − W(0) = θx(U − ε)/(1 − β) · M̄[(1 − 2x) − M̄(1 − x)]`. -/
theorem kw_W_sub (θ x U ε β M : ℝ) :
    kwW θ x U ε β M - kwW θ x U ε β 0 =
      θ * x * (U - ε) / (1 - β) * (M * ((1 - 2 * x) - M * (1 - x))) := by
  simp only [kwW]; ring

/-- LS, p. 1255: **money can increase welfare iff `x < 1/2`**: some `M̄ ∈ (0, 1)` gives
`W(M̄) > W(0) = V_cⁿ` exactly when `x < 1/2`. -/
theorem kw_welfare_iff {θ x U ε β : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1) (hUε : ε < U)
    (hβ : β < 1) :
    (∃ M, 0 < M ∧ M < 1 ∧ kwW θ x U ε β 0 < kwW θ x U ε β M) ↔ x < 1 / 2 := by
  have hK : 0 < θ * x * (U - ε) / (1 - β) := by
    have : 0 < U - ε := by linarith
    have : 0 < 1 - β := by linarith
    positivity
  constructor
  · rintro ⟨M, hM0, hM1, hW⟩
    have := kw_W_sub θ x U ε β M
    have hpos : 0 < M * ((1 - 2 * x) - M * (1 - x)) := by
      by_contra hcon
      have : θ * x * (U - ε) / (1 - β) * (M * ((1 - 2 * x) - M * (1 - x))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK.le (not_lt.1 hcon)
      linarith
    have : 0 < (1 - 2 * x) - M * (1 - x) := pos_of_mul_pos_right hpos hM0.le
    nlinarith
  · intro h
    refine ⟨(1 - 2 * x) / (2 * (1 - x)), ?_, ?_, ?_⟩
    · have : 0 < 1 - x := by linarith
      exact div_pos (by linarith) (by positivity)
    · rw [div_lt_one (by linarith)]; linarith
    · have := kw_W_sub θ x U ε β ((1 - 2 * x) / (2 * (1 - x)))
      have h1x : (1 - x) ≠ 0 := by linarith
      have e : (1 - 2 * x) / (2 * (1 - x)) * ((1 - 2 * x) - (1 - 2 * x) / (2 * (1 - x)) *
          (1 - x)) = (1 - 2 * x) ^ 2 / (4 * (1 - x)) := by field_simp; ring
      rw [e] at this
      have : 0 < (1 - 2 * x) ^ 2 / (4 * (1 - x)) := by
        have : 0 < 1 - 2 * x := by linarith
        have : 0 < 1 - x := by linarith
        positivity
      nlinarith

/-- LS, p. 1255: for `x < 1/2` the **optimum quantity of money** `M̄* = (1 − 2x)/(2 − 2x)`
maximises `W` over `M̄ ∈ [0, 1]`, and `M̄* ∈ (0, 1/2]`. -/
theorem kw_optimal_money {θ x U ε β : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx2 : x < 1 / 2)
    (hUε : ε < U) (hβ : β < 1) :
    0 < (1 - 2 * x) / (2 - 2 * x) ∧ (1 - 2 * x) / (2 - 2 * x) ≤ 1 / 2 ∧
      θ * x * (U - ε) / (1 - β) * (1 - 2 * ((1 - 2 * x) / (2 - 2 * x) +
        (1 - (1 - 2 * x) / (2 - 2 * x)) * x)) = 0 ∧
      ∀ M, kwW θ x U ε β M ≤ kwW θ x U ε β ((1 - 2 * x) / (2 - 2 * x)) := by
  have h2x : 0 < 2 - 2 * x := by linarith
  have h1x : (1 - x) ≠ 0 := by linarith
  have h2x' : (2 - 2 * x) ≠ 0 := by linarith
  have hK : 0 < θ * x * (U - ε) / (1 - β) := by
    have : 0 < U - ε := by linarith
    have : 0 < 1 - β := by linarith
    positivity
  refine ⟨div_pos (by linarith) h2x, ?_, ?_, fun M ↦ ?_⟩
  · rw [div_le_iff₀ h2x]; nlinarith
  · have : 1 - 2 * ((1 - 2 * x) / (2 - 2 * x) + (1 - (1 - 2 * x) / (2 - 2 * x)) * x) = 0 := by
      field_simp; ring
    rw [this, mul_zero]
  · have h1 := kw_W_sub θ x U ε β M
    have h2 := kw_W_sub θ x U ε β ((1 - 2 * x) / (2 - 2 * x))
    have key : M * ((1 - 2 * x) - M * (1 - x)) ≤ (1 - 2 * x) / (2 - 2 * x) *
        ((1 - 2 * x) - (1 - 2 * x) / (2 - 2 * x) * (1 - x)) := by
      have e : (1 - 2 * x) / (2 - 2 * x) * ((1 - 2 * x) - (1 - 2 * x) / (2 - 2 * x) * (1 - x)) -
          M * ((1 - 2 * x) - M * (1 - x)) = (1 - x) * (M - (1 - 2 * x) / (2 - 2 * x)) ^ 2 := by
        field_simp; ring
      have : 0 ≤ (1 - x) * (M - (1 - 2 * x) / (2 - 2 * x)) ^ 2 := by
        have : 0 < 1 - x := by linarith
        positivity
      linarith
    have := mul_le_mul_of_nonneg_left key hK.le
    linarith

/-- LS, p. 1255: `M̄* = (1 − 2x)/(2 − 2x)` "varies negatively with `x`". -/
theorem kw_Mstar_anti : StrictAntiOn (fun x : ℝ ↦ (1 - 2 * x) / (2 - 2 * x)) (Set.Iio 1) := by
  intro a ha b hb hab
  have ha' : 0 < 2 - 2 * a := by have := Set.mem_Iio.1 ha; linarith
  have hb' : 0 < 2 - 2 * b := by have := Set.mem_Iio.1 hb; linarith
  simp only
  rw [div_lt_div_iff₀ hb' ha']
  nlinarith

/-- LS, p. 1255: "`M̄*` converges to `.5` when `x` goes to zero". -/
theorem kw_Mstar_tendsto :
    Tendsto (fun x : ℝ ↦ (1 - 2 * x) / (2 - 2 * x)) (𝓝 0) (𝓝 (1 / 2)) := by
  have h : Tendsto (fun x : ℝ ↦ (1 - 2 * x) / (2 - 2 * x)) (𝓝 0)
      (𝓝 ((1 - 2 * 0) / (2 - 2 * 0))) :=
    ((tendsto_const_nhds.sub (tendsto_id.const_mul 2)).div
      (tendsto_const_nhds.sub (tendsto_id.const_mul 2)) (by norm_num))
  simpa using h

end LS.SearchMatchingLotteries
