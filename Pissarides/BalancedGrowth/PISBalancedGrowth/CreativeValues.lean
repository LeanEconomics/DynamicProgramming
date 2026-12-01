/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISBalancedGrowth.RamseyClosure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# §3.5: creative job destruction — values, wages and the optimal life of a job

Pissarides, §3.5, pp. 82–86. Technology is embodied: a job created at `τ` (its vintage) produces
`p(τ)` for ever, while the frontier grows, `p(t) = e^{gt}p₀`. Values `J(τ, t)`, `W(τ, t)`,
`U(t)` solve (3.42)–(3.45); the Nash wage (3.46)–(3.47) is renegotiated at every `t`.
Write `b = βcθ/(1 − ζ)` and `ρ = r + λ`.

* `eq_3_47_gains`: the sharing rule (3.47), holding at every `t`, also holds for the capital
  gains.
* `eq_3_48`: the corrected wage `w(τ, t) = βp(τ) + βcθp(t)/(1 − ζ)`;
  `eq_3_48_printed_false`: the printed `ζ/(1 − ζ)` understates it by `βcθp(t)`.
* `eq_3_49`: `(r + λ)J = (1 − β)p(τ) − bp(t) + J̇`.
* `creative_value`: `J(t) = ∫_t^E [(1 − β)p(τ) − bp(s)]e^{−ρ(s − t)}ds` for a destruction date
  `E = τ + T`; `eq_3_50_solves`: it solves (3.49) with `J(E) = 0`;
  `eq_3_50_integrate`: every solution of (3.49) with `J(E) = 0` is this integral.
* `eq_3_51`: the value is maximised, uniquely, at the date `E*` where the firm's share of output
  equals the cost, `(1 − β)p(τ) = bp(E*)` (3.51), whatever the current date `t` (dynamic
  consistency), with derivative zero there and `J(τ, E*) = 0`.
* `eq_3_52`: with `E* = τ + T`, (3.51) is `1 − β − be^{gT} = 0`;
  `creative_life_mono`: the life `T` falls with `θ`, `g`, `ζ` and `β`.
* `creative_wages`: `w(τ, τ + T) = p(τ)`; beyond `τ + T` wages exceed the product; a worker
  moving to a new job gets a wage jump `β(p(t) − p(τ))`; wages in a job grow, but more slowly
  than `g`, the growth rate of wages in new jobs; profits become negative after `τ + T`.

Correction: (3.48)–(3.52) carry the coefficient `ζ/(1 − ζ)` of the printed (3.18); with (3.17)
the coefficient is `1/(1 − ζ)` (`b` above).
-/

namespace Pissarides.BalancedGrowth

open Filter Topology MeasureTheory

/-- Pissarides, (3.47), p. 84: "the sharing rule in (3.47) also holds for the capital gain
terms": if `βJ = (1 − β)(W − U)` near `t` and `J, W, U` are differentiable at `t`, then
`βJ̇ = (1 − β)(Ẇ − U̇)`. -/
theorem eq_3_47_gains {J W U : ℝ → ℝ} {β Jd Wd Ud t : ℝ} (hJ : HasDerivAt J Jd t)
    (hW : HasDerivAt W Wd t) (hU : HasDerivAt U Ud t)
    (h347 : ∀ᶠ s in 𝓝 t, β * J s = (1 - β) * (W s - U s)) :
    β * Jd = (1 - β) * (Wd - Ud) := by
  have h1 := hJ.const_mul β
  have h2 := (hW.sub hU).const_mul (1 - β)
  exact h1.unique (h2.congr_of_eventuallyEq h347)

/-- Pissarides, (3.42)–(3.48), p. 84, corrected: from the asset equations at `(τ, t)`,
`rJ = p(τ) − w − λJ + J̇` (3.42), `rW = w − λ(W − U) + Ẇ` (3.43),
`rU = z + θq(W₀ − U) + U̇` (3.45) with `W₀ = W(t, t)`, the sharing rule for levels and capital
gains at `(τ, t)` and for levels at `(t, t)` with `J(t, t) = cp(t)/q(θ)` (3.53), and
`z = (ζ/(1 − ζ))(β/(1 − β))cθp(t)` (3.17), the wage is `w = βp(τ) + βcθp(t)/(1 − ζ)`. -/
theorem eq_3_48 {r lam β ζ c θ qθ pτ pt z w J Jd W Wd U Ud W₀ J₀ : ℝ} (hβ1 : β < 1)
    (hζ1 : ζ < 1) (hq : qθ ≠ 0) (h342 : r * J = pτ - w - lam * J + Jd)
    (h343 : r * W = w - lam * (W - U) + Wd) (h345 : r * U = z + θ * qθ * (W₀ - U) + Ud)
    (h347 : β * J = (1 - β) * (W - U)) (h347d : β * Jd = (1 - β) * (Wd - Ud))
    (h347₀ : β * J₀ = (1 - β) * (W₀ - U)) (h353 : J₀ = c / qθ * pt)
    (h317 : z = ζ / (1 - ζ) * (β / (1 - β)) * c * θ * pt) :
    w = β * pτ + β * c * θ * pt / (1 - ζ) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1ζ : (1 - ζ) ≠ 0 := by linarith
  -- `w = βp(τ) + (1 − β)(rU − U̇)`
  have hw : w = β * pτ + (1 - β) * (r * U - Ud) := by
    have a1 : (r + lam) * J - Jd = pτ - w := by linarith
    have a2 : (r + lam) * (W - U) - (Wd - Ud) = w - (r * U - Ud) := by linarith
    have : β * (pτ - w) = (1 - β) * (w - (r * U - Ud)) := by
      rw [← a1, ← a2]; linear_combination (r + lam) * h347 - h347d
    linarith
  -- `rU − U̇ = z + βcθp(t)/(1 − β)`
  have hU : r * U - Ud = z + β / (1 - β) * c * θ * pt := by
    have hWU : W₀ - U = β / (1 - β) * J₀ := by field_simp; linarith
    rw [h345, hWU, h353]
    field_simp
    ring
  rw [hw, hU, h317]
  field_simp
  ring

/-- Pissarides, (3.48), p. 84, as printed, `w = βp(τ) + (ζ/(1 − ζ))βcθp(t)`: the corrected wage
exceeds it by `βcθp(t)`. -/
theorem eq_3_48_printed_false {β ζ c θ pτ pt w : ℝ} (hζ1 : ζ < 1)
    (h348 : w = β * pτ + β * c * θ * pt / (1 - ζ)) :
    w - (β * pτ + ζ / (1 - ζ) * β * c * θ * pt) = β * c * θ * pt := by
  have h1ζ : (1 - ζ) ≠ 0 := by linarith
  rw [h348]
  field_simp
  ring

/-- Pissarides, (3.49), p. 85: substituting the wage (3.48) into (3.42) gives
`(r + λ)J = (1 − β)p(τ) − βcθp(t)/(1 − ζ) + J̇`. -/
theorem eq_3_49 {r lam β ζ c θ pτ pt w J Jd : ℝ} (h342 : r * J = pτ - w - lam * J + Jd)
    (h348 : w = β * pτ + β * c * θ * pt / (1 - ζ)) :
    (r + lam) * J = (1 - β) * pτ - β * c * θ * pt / (1 - ζ) + Jd := by
  rw [h348] at h342; linarith

/-- Pissarides, (3.50), p. 85: the value at date `t` of a job that produces `a = (1 − β)p(τ)`
and pays the cost `bp(s) = be^{gs}p₀` until it is destroyed at `E = τ + T`,
`∫_t^E [a − be^{gs}p₀]e^{−(r + λ)(s − t)}ds`. -/
noncomputable def creative_value (ρ a b g p₀ t E : ℝ) : ℝ :=
  ∫ s in t..E, (a - b * (Real.exp (g * s) * p₀)) * Real.exp (-ρ * (s - t))

/-- Pissarides, (3.49)–(3.50), p. 85: `J(t) = creative_value` solves the asset equation (3.49),
`J̇ = ρJ − [a − be^{gt}p₀]` with `ρ = r + λ`, and vanishes at the destruction date `E`. -/
theorem eq_3_50_solves (ρ a b g p₀ E t : ℝ) :
    HasDerivAt (fun x => creative_value ρ a b g p₀ x E)
      (ρ * creative_value ρ a b g p₀ t E - (a - b * (Real.exp (g * t) * p₀))) t ∧
      creative_value ρ a b g p₀ E E = 0 := by
  refine ⟨?_, intervalIntegral.integral_same⟩
  set φ : ℝ → ℝ := fun s => (a - b * (Real.exp (g * s) * p₀)) * Real.exp (-ρ * s) with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hrep : ∀ x, creative_value ρ a b g p₀ x E = Real.exp (ρ * x) * ∫ s in x..E, φ s := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hφ]
    have : Real.exp (-ρ * (s - x)) = Real.exp (ρ * x) * Real.exp (-ρ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have hI : HasDerivAt (fun x => ∫ s in x..E, φ s) (-φ t) t :=
    intervalIntegral.integral_hasDerivAt_left (hφc.intervalIntegrable _ _)
      (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt
  have he : HasDerivAt (fun x => Real.exp (ρ * x)) (ρ * Real.exp (ρ * t)) t := by
    simpa using SargentStachurski.ContinuousTime.hasDerivAt_exp_mul ρ 1 t
  have h := he.mul hI
  simp only [funext hrep]
  refine h.congr_deriv ?_
  rw [hrep t]
  simp only [hφ]
  have : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(a - b * (Real.exp (g * t) * p₀))) * this

/-- Pissarides, p. 85: "integrate (3.49) from the current time to `τ + T`": if `J` solves
(3.49), `J̇ = ρJ − [a − be^{gs}p₀]`, on `[t, E]` and `J(E) = 0`, then
`J(t) = ∫_t^E [a − be^{gs}p₀]e^{−ρ(s − t)}ds`. -/
theorem eq_3_50_integrate {J : ℝ → ℝ} {ρ a b g p₀ t E : ℝ} (htE : t ≤ E)
    (hJ : ∀ s ∈ Set.Icc t E, HasDerivAt J (ρ * J s - (a - b * (Real.exp (g * s) * p₀))) s)
    (hE : J E = 0) : J t = creative_value ρ a b g p₀ t E := by
  set φ : ℝ → ℝ := fun s => (a - b * (Real.exp (g * s) * p₀)) * Real.exp (-ρ * s) with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hG : ∀ s ∈ Set.uIcc t E, HasDerivAt (fun x => Real.exp (-ρ * x) * J x) (-φ s) s := by
    intro s hs
    rw [Set.uIcc_of_le htE] at hs
    have he : HasDerivAt (fun x => Real.exp (-ρ * x)) (-ρ * Real.exp (-ρ * s)) s := by
      simpa using SargentStachurski.ContinuousTime.hasDerivAt_exp_mul (-ρ) 1 s
    refine (he.mul (hJ s hs)).congr_deriv ?_
    simp only [hφ]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hφc.neg.intervalIntegrable t E)
  rw [intervalIntegral.integral_neg, hE, mul_zero, zero_sub, neg_inj] at hint
  have hrep : creative_value ρ a b g p₀ t E = Real.exp (ρ * t) * ∫ s in t..E, φ s := by
    rw [creative_value, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hφ]
    have : Real.exp (-ρ * (s - t)) = Real.exp (ρ * t) * Real.exp (-ρ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [hrep, hint, ← mul_assoc, ← Real.exp_add]
  simp

/-- Pissarides, (3.50)–(3.51), p. 85: with `a, b, p₀ > 0` and `g > 0`, let `E*` satisfy
(3.51), `a = be^{gE*}p₀` (the firm's share of the product equals the costs at the end of the
horizon). Then for every current date `t` and every destruction date `E ≠ E*`,
`J(t; E) < J(t; E*)`: the optimal destruction date is `E*` whatever `t` ("dynamically
consistent"); the first-order condition holds, `∂J/∂E = 0` at `E*`; and `J(E*; E*) = 0`. -/
theorem eq_3_51 {ρ a b g p₀ Es : ℝ} (hb : 0 < b) (hp₀ : 0 < p₀) (hg : 0 < g)
    (h351 : a = b * (Real.exp (g * Es) * p₀)) (t : ℝ) :
    (∀ E, E ≠ Es → creative_value ρ a b g p₀ t E < creative_value ρ a b g p₀ t Es) ∧
      HasDerivAt (fun E => creative_value ρ a b g p₀ t E) 0 Es ∧
      creative_value ρ a b g p₀ Es Es = 0 := by
  set φ : ℝ → ℝ := fun s => (a - b * (Real.exp (g * s) * p₀)) * Real.exp (-ρ * (s - t)) with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hpos : ∀ s, s < Es → 0 < φ s := fun s hs => by
    simp only [hφ]
    have : Real.exp (g * s) < Real.exp (g * Es) := Real.exp_lt_exp.2 (by nlinarith)
    have : b * (Real.exp (g * s) * p₀) < a := by rw [h351]; gcongr
    exact mul_pos (by linarith) (Real.exp_pos _)
  have hneg : ∀ s, Es < s → φ s < 0 := fun s hs => by
    simp only [hφ]
    have : Real.exp (g * Es) < Real.exp (g * s) := Real.exp_lt_exp.2 (by nlinarith)
    have : a < b * (Real.exp (g * s) * p₀) := by rw [h351]; gcongr
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  refine ⟨fun E hE => ?_, ?_, intervalIntegral.integral_same⟩
  · have hsub : creative_value ρ a b g p₀ t E - creative_value ρ a b g p₀ t Es =
        ∫ s in Es..E, φ s :=
      intervalIntegral.integral_interval_sub_left (hφc.intervalIntegrable _ _)
        (hφc.intervalIntegrable _ _)
    rcases lt_or_gt_of_ne hE with h | h
    · have : 0 < ∫ s in E..Es, φ s :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hφc.intervalIntegrable _ _)
          (fun s hs => hpos s hs.2) h
      rw [intervalIntegral.integral_symm] at hsub
      linarith
    · have : 0 < ∫ s in Es..E, -φ s :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hφc.neg.intervalIntegrable _ _)
          (fun s hs => neg_pos.2 (hneg s hs.1)) h
      rw [intervalIntegral.integral_neg] at this
      linarith
  · have h := intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable t Es)
      (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt
    refine h.congr_deriv ?_
    simp only [hφ, h351, sub_self, zero_mul]

/-- Pissarides, (3.52), p. 86, corrected: with `p(s) = e^{gs}p₀`, `p₀ > 0`, and destruction at
`τ + T`, the first-order condition (3.51), `(1 − β)p(τ) − (βcθ/(1 − ζ))p(τ + T) = 0`, is
`1 − β − (βcθ/(1 − ζ))e^{gT} = 0`. -/
theorem eq_3_52 {β ζ c θ g p₀ τ T : ℝ} (hp₀ : 0 < p₀) :
    (1 - β) * (Real.exp (g * τ) * p₀) - β * c * θ / (1 - ζ) * (Real.exp (g * (τ + T)) * p₀) = 0 ↔
      1 - β - β * c * θ / (1 - ζ) * Real.exp (g * T) = 0 := by
  have e : (1 - β) * (Real.exp (g * τ) * p₀) -
      β * c * θ / (1 - ζ) * (Real.exp (g * (τ + T)) * p₀) =
      (Real.exp (g * τ) * p₀) * (1 - β - β * c * θ / (1 - ζ) * Real.exp (g * T)) := by
    rw [show g * (τ + T) = g * τ + g * T by ring, Real.exp_add]; ring
  rw [e, mul_eq_zero]
  have : Real.exp (g * τ) * p₀ ≠ 0 := (mul_pos (Real.exp_pos _) hp₀).ne'
  exact ⟨fun h => h.resolve_left this, Or.inr⟩

/-- Pissarides, p. 86: "From this we immediately find that the life of the job falls with
tightness ... Also, for given tightness, the optimal life is shorter when the rate of growth is
higher ... and when the value of leisure and the worker's share in the wage bargain are
higher": comparing solutions `Tᵢ` of (3.52), `1 − β = (βcθ/(1 − ζ))e^{gT}` (with `0 < β < 1`,
`c > 0`, `0 ≤ ζ < 1`, `θ > 0`, `g > 0`), a higher `θ`, `ζ` or `β` gives a shorter life, and a
higher `g` gives a shorter life when `T > 0`. -/
theorem creative_life_mono {c : ℝ} (hc : 0 < c) :
    (∀ {β ζ g θ₁ θ₂ T₁ T₂ : ℝ}, 0 < β → β < 1 → ζ < 1 → 0 < g → 0 < θ₁ → θ₁ < θ₂ →
      1 - β = β * c * θ₁ / (1 - ζ) * Real.exp (g * T₁) →
      1 - β = β * c * θ₂ / (1 - ζ) * Real.exp (g * T₂) → T₂ < T₁) ∧
    (∀ {β ζ θ g₁ g₂ T₁ T₂ : ℝ}, 0 < β → ζ < 1 → 0 < θ → 0 < g₁ → g₁ < g₂ → 0 < T₁ →
      1 - β = β * c * θ / (1 - ζ) * Real.exp (g₁ * T₁) →
      1 - β = β * c * θ / (1 - ζ) * Real.exp (g₂ * T₂) → T₂ < T₁) ∧
    (∀ {β g θ ζ₁ ζ₂ T₁ T₂ : ℝ}, 0 < β → β < 1 → 0 < g → 0 < θ → ζ₁ < ζ₂ → ζ₂ < 1 →
      1 - β = β * c * θ / (1 - ζ₁) * Real.exp (g * T₁) →
      1 - β = β * c * θ / (1 - ζ₂) * Real.exp (g * T₂) → T₂ < T₁) ∧
    (∀ {ζ g θ β₁ β₂ T₁ T₂ : ℝ}, 0 < β₁ → β₁ < β₂ → β₂ < 1 → ζ < 1 → 0 < g → 0 < θ →
      1 - β₁ = β₁ * c * θ / (1 - ζ) * Real.exp (g * T₁) →
      1 - β₂ = β₂ * c * θ / (1 - ζ) * Real.exp (g * T₂) → T₂ < T₁) := by
  -- if `A₁e^{x₁} = A₂e^{x₂}` with `0 < A₁ < A₂` (resp. equal positive left sides) then `x₂ < x₁`
  have key : ∀ {A₁ A₂ L₁ L₂ x₁ x₂ : ℝ}, 0 < A₁ → A₁ < A₂ → 0 < L₂ → L₂ ≤ L₁ →
      L₁ = A₁ * Real.exp x₁ → L₂ = A₂ * Real.exp x₂ → x₂ < x₁ := by
    intro A₁ A₂ L₁ L₂ x₁ x₂ hA₁ hA hL₂ hL h₁ h₂
    by_contra hc'
    have := Real.exp_le_exp.2 (not_lt.mp hc')
    have : A₁ * Real.exp x₁ < A₂ * Real.exp x₂ :=
      calc A₁ * Real.exp x₁ ≤ A₁ * Real.exp x₂ := by gcongr
        _ < A₂ * Real.exp x₂ := by gcongr
    linarith
  refine ⟨fun hβ hβ1 hζ hg hθ₁ hθ h₁ h₂ => ?_, fun hβ hζ hθ hg₁ hg hT₁ h₁ h₂ => ?_,
    fun hβ hβ1 hg hθ hζ hζ2 h₁ h₂ => ?_, fun hβ₁ hβ hβ2 hζ hg hθ h₁ h₂ => ?_⟩
  · have := key (div_pos (by positivity) (by linarith))
      (div_lt_div_of_pos_right (by gcongr) (by linarith)) (by linarith)
      le_rfl h₁ h₂
    exact lt_of_mul_lt_mul_left this hg.le
  · -- `θ` fixed: `g₁T₁ = g₂T₂`
    rename_i β ζ θ g₁ g₂ T₁ T₂
    have hA : β * c * θ / (1 - ζ) ≠ 0 := (div_pos (by positivity) (by linarith)).ne'
    have hx : g₁ * T₁ = g₂ * T₂ :=
      Real.exp_injective (mul_left_cancel₀ hA (h₁.symm.trans h₂))
    by_contra hc'
    nlinarith [not_lt.mp hc']
  · have := key (div_pos (by positivity) (by linarith))
      (div_lt_div_of_pos_left (by positivity) (by linarith)
      (by linarith)) (by linarith) le_rfl h₁ h₂
    exact lt_of_mul_lt_mul_left this hg.le
  · have := key (div_pos (by positivity) (by linarith))
      (div_lt_div_of_pos_right (by gcongr) (by linarith))
      (by linarith) (by linarith) h₁ h₂
    exact lt_of_mul_lt_mul_left this hg.le

/-- Pissarides, pp. 85–86: with the corrected wage `w(τ, t) = βp(τ) + bp(t)`, `b > 0`,
`p(t) = e^{gt}p₀` (`g, p₀ > 0`, `β > 0`) and `E* = τ + T` solving (3.51),
`(1 − β)p(τ) = bp(τ + T)`: (i) `w(τ, τ + T) = p(τ)` ("the wage rate has risen up to the value
of total product"); (ii) for `t > τ + T`, `w(τ, t) > p(τ)` and profits `p(τ) − w(τ, t)` are
negative; (iii) for `t > τ`, a worker moving to a new job gains `w(t, t) − w(τ, t) =
β(p(t) − p(τ)) > 0`; (iv) the wage in a job grows at `ẇ = gbp(t) < gw(τ, t)`, while wages in new
jobs `(β + b)p(t)` grow at the rate `g`. -/
theorem creative_wages {β b g p₀ τ T : ℝ} (hβ : 0 < β) (hb : 0 < b) (hg : 0 < g)
    (hp₀ : 0 < p₀)
    (h351 : (1 - β) * (Real.exp (g * τ) * p₀) = b * (Real.exp (g * (τ + T)) * p₀)) :
    β * (Real.exp (g * τ) * p₀) + b * (Real.exp (g * (τ + T)) * p₀) = Real.exp (g * τ) * p₀ ∧
      (∀ t, τ + T < t → Real.exp (g * τ) * p₀ < β * (Real.exp (g * τ) * p₀) +
        b * (Real.exp (g * t) * p₀)) ∧
      (∀ t, τ < t → 0 < (β * (Real.exp (g * t) * p₀) + b * (Real.exp (g * t) * p₀)) -
        (β * (Real.exp (g * τ) * p₀) + b * (Real.exp (g * t) * p₀))) ∧
      (∀ t, HasDerivAt (fun x => β * (Real.exp (g * τ) * p₀) + b * (Real.exp (g * x) * p₀))
          (g * (b * (Real.exp (g * t) * p₀))) t ∧
        g * (b * (Real.exp (g * t) * p₀)) <
          g * (β * (Real.exp (g * τ) * p₀) + b * (Real.exp (g * t) * p₀)) ∧
        HasDerivAt (fun x => (β + b) * (Real.exp (g * x) * p₀))
          (g * ((β + b) * (Real.exp (g * t) * p₀))) t) := by
  have hpτ : 0 < Real.exp (g * τ) * p₀ := mul_pos (Real.exp_pos _) hp₀
  refine ⟨by linarith, fun t ht => ?_, fun t ht => ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · have : Real.exp (g * (τ + T)) < Real.exp (g * t) := Real.exp_lt_exp.2 (by nlinarith)
    have : b * (Real.exp (g * (τ + T)) * p₀) < b * (Real.exp (g * t) * p₀) := by gcongr
    linarith
  · have : Real.exp (g * τ) < Real.exp (g * t) := Real.exp_lt_exp.2 (by nlinarith)
    have : β * (Real.exp (g * τ) * p₀) < β * (Real.exp (g * t) * p₀) := by gcongr
    linarith
  · have h := (SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t).const_mul b
    exact (h.const_add _).congr_deriv (by ring)
  · have : 0 < g * (β * (Real.exp (g * τ) * p₀)) := by positivity
    linarith
  · have h := (SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t).const_mul (β + b)
    exact h.congr_deriv (by ring)

end Pissarides.BalancedGrowth
