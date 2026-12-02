/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISBalancedGrowth.CreativeValues
import AKMMContinuousTime.Poisson

/-!
# §3.5: creative job destruction — job creation, equilibrium and unemployment

Pissarides, §3.5, pp. 86–89. Notation as in `CreativeValues`: `b = βcθ/(1 − ζ)`,
`ρ = r + λ`, `p(t) = e^{gt}p₀`.

* `eq_3_53`: free entry, `rV = −cp(t) + q(θ)J(t, t) = 0` iff `J(t, t) = cp(t)/q(θ)`.
* `creative_J0`: `J⁰(T) = ∫_0^T [1 − β − be^{gs}]e^{−ρs}ds`; `eq_3_54`: the value of a new job
  is `J(t, t) = p(t)J⁰(T)` (the corrected (3.54), limits `0` and `T`);
  `eq_3_54_printed_false`: the printed integral over `[t, t + T]` is strictly smaller for every
  `t > 0`.
* `eq_3_55`: the job creation condition `J⁰ = c/q(θ)`; `creative_J0_max`: `J⁰` is maximised at
  the life `T` of (3.52); `creative_envelope`: `∂J⁰/∂T = 0` there ("`J⁰` is locally independent
  of `T` by the envelope theorem"); `creative_J0_anti`: the maximised `J⁰` decreases in `θ` and in
  `g`.
* `eq_3_56_57`: substituting (3.56), `b = (1 − β)e^{−gT}`, gives (3.57),
  `(1 − β)∫_0^T (1 − e^{−g(T − s)})e^{−ρs}ds = c/q(θ)`; `creative_L_mono`: the left-hand side
  increases in `T` and in `g`.
* `creative_unique`: "(3.52) and (3.55) are uniquely solved"; `creative_statics_g`: at a higher
  `g`, tightness and the life of jobs both fall (pp. 87–88).
* `creative_survival`, `eq_3_58_59`: with job creation `C = θq(θ)u` (3.58), employment
  `N(t) = ∫_{t−T}^t C(s)e^{−λ(t − s)}ds` (the cohorts younger than `T` that survived the shocks,
  survival `e^{−λa}` at age `a`) satisfies `Ṅ = C(t) − D(t)` with
  `D(t) = e^{−λT}C(t − T) + λN(t)` (3.59).
* `eq_3_60`: in the steady state `u = λ/(λ + (1 − e^{−λT})θq(θ))`; `creative_unemployment`:
  `u` falls with `T` and `θ`, so faster growth raises unemployment.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology MeasureTheory Pissarides.LaborMarket

/-- Pissarides, (3.44) and (3.53), p. 86: "Job creation takes place until the value of a new
vacancy drops to zero": `−cp(t) + q(θ)J(t, t) = 0` iff `J(t, t) = (c/q(θ))p(t)`. -/
theorem eq_3_53 {c pt qθ J : ℝ} (hq : qθ ≠ 0) : -c * pt + qθ * J = 0 ↔ J = c / qθ * pt := by
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- Pissarides, (3.54), p. 86: the integral
`J⁰(T) = ∫_0^T [1 − β − be^{gs}]e^{−ρs}ds`, with `b = βcθ/(1 − ζ)`. -/
noncomputable def creative_J0 (ρ β b g T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s)

/-- Pissarides, (3.54), p. 86, corrected: "The value equation (3.50) for `t = τ` and an optimal
`T`": a job created at `t` and destroyed at `t + T` has value
`J(t, t) = ∫_t^{t+T}[(1 − β)p(t) − bp(s)]e^{−ρ(s − t)}ds = p(t)∫_0^T [1 − β − be^{gs}]e^{−ρs}ds`.
The book prints the limits `t` and `t + T` with the integrand in `s`. -/
theorem eq_3_54 (ρ β b g p₀ t T : ℝ) :
    creative_value ρ ((1 - β) * (Real.exp (g * t) * p₀)) b g p₀ t (t + T) =
      Real.exp (g * t) * p₀ * creative_J0 ρ β b g T := by
  rw [creative_value, creative_J0, ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := T)
    (fun s => ((1 - β) * (Real.exp (g * t) * p₀) - b * (Real.exp (g * s) * p₀)) *
      Real.exp (-ρ * (s - t))) t
  simp only [add_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show g * (t + u) = g * t + g * u by ring, Real.exp_add, show t + u - t = u by ring]
  ring

/-- Pissarides, (3.54), p. 86, as printed, `p(t)∫_t^{t+T}[1 − β − be^{gs}]e^{−ρs}ds`: for every
`t > 0`, with `ρ > 0`, `g ≥ 0`, `b ≥ 0`, `T ≥ 0` and a job of positive value `J⁰(T) > 0`, the
printed expression is strictly smaller than `J(t, t) = p(t)J⁰(T)`. -/
theorem eq_3_54_printed_false {ρ β b g p₀ t T : ℝ} (hρ : 0 < ρ) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hp₀ : 0 < p₀) (ht : 0 < t) (hT : 0 ≤ T) (hJ : 0 < creative_J0 ρ β b g T) :
    Real.exp (g * t) * p₀ *
        ∫ s in t..t + T, (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s) <
      Real.exp (g * t) * p₀ * creative_J0 ρ β b g T := by
  have hp : 0 < Real.exp (g * t) * p₀ := mul_pos (Real.exp_pos _) hp₀
  refine mul_lt_mul_of_pos_left ?_ hp
  set A : ℝ := ∫ u in (0 : ℝ)..T, (1 - β) * Real.exp (-ρ * u) with hA
  set B : ℝ := ∫ u in (0 : ℝ)..T, b * (Real.exp (g * u) * Real.exp (-ρ * u)) with hB
  have hc1 : Continuous fun u : ℝ => (1 - β) * Real.exp (-ρ * u) := by fun_prop
  have hc2 : Continuous fun u : ℝ => b * (Real.exp (g * u) * Real.exp (-ρ * u)) := by fun_prop
  have hJ0 : creative_J0 ρ β b g T = A - B := by
    rw [creative_J0, hA, hB, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  have hP : ∫ s in t..t + T, (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s) =
      Real.exp (-ρ * t) * (A - Real.exp (g * t) * B) := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := T)
      (fun s => (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s)) t
    simp only [add_zero] at h
    have e : ∀ u : ℝ, (1 - β - b * Real.exp (g * (t + u))) * Real.exp (-ρ * (t + u)) =
        Real.exp (-ρ * t) * ((1 - β) * Real.exp (-ρ * u) -
          Real.exp (g * t) * (b * (Real.exp (g * u) * Real.exp (-ρ * u)))) := fun u => by
      rw [show g * (t + u) = g * t + g * u by ring, show -ρ * (t + u) = -ρ * t + -ρ * u by ring,
        Real.exp_add, Real.exp_add]
      ring
    rw [← h, intervalIntegral.integral_congr (fun u _ => e u), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      hA, hB, intervalIntegral.integral_const_mul (1 - β),
      intervalIntegral.integral_const_mul (Real.exp (g * t))]
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact intervalIntegral.integral_nonneg hT fun u _ => by positivity
  have he1 : 1 ≤ Real.exp (g * t) := Real.one_le_exp (by positivity)
  have he2 : Real.exp (-ρ * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by have := mul_pos hρ ht; linarith)
  rw [hP, hJ0]
  rw [hJ0] at hJ
  rcases le_or_gt (A - Real.exp (g * t) * B) 0 with h | h
  · have : Real.exp (-ρ * t) * (A - Real.exp (g * t) * B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h
    linarith
  · have h1 : Real.exp (-ρ * t) * (A - Real.exp (g * t) * B) < A - Real.exp (g * t) * B := by
      have := mul_lt_mul_of_pos_right he2 h
      linarith
    have h2 : A - Real.exp (g * t) * B ≤ A - B := by nlinarith
    linarith

/-- Pissarides, (3.53)–(3.55), p. 86: with `p(t) > 0`, free entry `J(t, t) = (c/q(θ))p(t)` and
`J(t, t) = p(t)J⁰` (3.54) give the job creation condition `J⁰ = c/q(θ)` (3.55). -/
theorem eq_3_55 {c qθ pt J J0 : ℝ} (hp : 0 < pt) (h353 : J = c / qθ * pt) (h354 : J = pt * J0) :
    J0 = c / qθ := by
  rw [h353] at h354
  exact (mul_left_cancel₀ hp.ne' (by linarith : pt * J0 = pt * (c / qθ)))

/-- Pissarides, p. 86: `J⁰(T)` is maximised at the optimal life: if `1 − β = be^{gT*}` (the
corrected (3.52)) with `b, g > 0`, then `J⁰(T) < J⁰(T*)` for every `T ≠ T*` (from `eq_3_51` at
`t = τ = 0`). -/
theorem creative_J0_max {ρ β b g Ts : ℝ} (hb : 0 < b) (hg : 0 < g)
    (h352 : 1 - β = b * Real.exp (g * Ts)) (T : ℝ) (hT : T ≠ Ts) :
    creative_J0 ρ β b g T < creative_J0 ρ β b g Ts := by
  have e : ∀ x, creative_J0 ρ β b g x =
      creative_value ρ ((1 - β) * (Real.exp (g * 0) * 1)) b g 1 0 (0 + x) := fun x => by
    rw [eq_3_54]; simp
  rw [e, e]
  have h351 : (1 - β) * (Real.exp (g * 0) * 1) = b * (Real.exp (g * Ts) * 1) := by
    simp [h352]
  have h := (eq_3_51 (ρ := ρ) hb one_pos hg h351 0).1
  rw [zero_add, zero_add]
  exact h T hT

/-- Pissarides, p. 86: "`J⁰` is (locally) independent of `T` by the envelope theorem":
`∂J⁰/∂T = [1 − β − be^{gT}]e^{−ρT}`, which vanishes at the optimal life (3.52). -/
theorem creative_envelope (ρ β b g T : ℝ) :
    HasDerivAt (creative_J0 ρ β b g) ((1 - β - b * Real.exp (g * T)) * Real.exp (-ρ * T)) T ∧
      (1 - β = b * Real.exp (g * T) → HasDerivAt (creative_J0 ρ β b g) 0 T) := by
  have hc : Continuous fun s : ℝ => (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s) := by
    fun_prop
  have h : HasDerivAt (creative_J0 ρ β b g)
      ((1 - β - b * Real.exp (g * T)) * Real.exp (-ρ * T)) T :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 T)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨h, fun h352 => h.congr_deriv ?_⟩
  rw [h352, sub_self, zero_mul]

/-- Pissarides, p. 86: "It decreases in `θ`, since higher `θ` implies higher wages, and
decreases also in the growth rate": with optimal lives `Tᵢ` (corrected (3.52)), (i) for
`0 < b₁ < b₂` (`b = βcθ/(1 − ζ)` increasing in `θ`) and `T₂ > 0`, the maximised value falls,
`J⁰(b₂, T₂) < J⁰(b₁, T₁)`; (ii) for `b > 0`, `0 < g₁ < g₂` and `T₂ > 0`,
`J⁰(g₂, T₂) < J⁰(g₁, T₁)`. -/
theorem creative_J0_anti {ρ β : ℝ} :
    (∀ {g b₁ b₂ T₁ T₂ : ℝ}, 0 < g → 0 < b₁ → b₁ < b₂ → 0 < T₂ →
      1 - β = b₁ * Real.exp (g * T₁) → 1 - β = b₂ * Real.exp (g * T₂) →
      creative_J0 ρ β b₂ g T₂ < creative_J0 ρ β b₁ g T₁) ∧
    (∀ {b g₁ g₂ T₁ T₂ : ℝ}, 0 < b → 0 < g₁ → g₁ < g₂ → 0 < T₂ →
      1 - β = b * Real.exp (g₁ * T₁) → 1 - β = b * Real.exp (g₂ * T₂) →
      creative_J0 ρ β b g₂ T₂ < creative_J0 ρ β b g₁ T₁) := by
  have hle : ∀ {b g T₁ T₂ : ℝ}, 0 < b → 0 < g → 1 - β = b * Real.exp (g * T₁) →
      creative_J0 ρ β b g T₂ ≤ creative_J0 ρ β b g T₁ := by
    intro b g T₁ T₂ hb hg h
    rcases eq_or_ne T₂ T₁ with he | hne
    · rw [he]
    · exact (creative_J0_max hb hg h T₂ hne).le
  refine ⟨?_, ?_⟩
  · intro g b₁ b₂ T₁ T₂ hg hb₁ hb hT₂ h₁ _
    have hlt : creative_J0 ρ β b₂ g T₂ < creative_J0 ρ β b₁ g T₂ := by
      have hc : ∀ b' : ℝ, Continuous fun s : ℝ =>
          (1 - β - b' * Real.exp (g * s)) * Real.exp (-ρ * s) := fun b' => by fun_prop
      have hd : creative_J0 ρ β b₁ g T₂ - creative_J0 ρ β b₂ g T₂ =
          ∫ s in (0 : ℝ)..T₂, (b₂ - b₁) * Real.exp (g * s) * Real.exp (-ρ * s) := by
        rw [creative_J0, creative_J0, ← intervalIntegral.integral_sub
          ((hc b₁).intervalIntegrable _ _) ((hc b₂).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      have : 0 < ∫ s in (0 : ℝ)..T₂, (b₂ - b₁) * Real.exp (g * s) * Real.exp (-ρ * s) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          ((Continuous.intervalIntegrable (by fun_prop)) _ _)
          (fun s _ => by have : 0 < b₂ - b₁ := by linarith
                         positivity) hT₂
      linarith
    exact hlt.trans_le (hle hb₁ hg h₁)
  · intro b g₁ g₂ T₁ T₂ hb hg₁ hg hT₂ h₁ h₂
    have hlt : creative_J0 ρ β b g₂ T₂ < creative_J0 ρ β b g₁ T₂ := by
      have hc : ∀ g' : ℝ, Continuous fun s : ℝ =>
          (1 - β - b * Real.exp (g' * s)) * Real.exp (-ρ * s) := fun g' => by fun_prop
      have hd : creative_J0 ρ β b g₁ T₂ - creative_J0 ρ β b g₂ T₂ =
          ∫ s in (0 : ℝ)..T₂, b * (Real.exp (g₂ * s) - Real.exp (g₁ * s)) * Real.exp (-ρ * s) := by
        rw [creative_J0, creative_J0, ← intervalIntegral.integral_sub
          ((hc g₁).intervalIntegrable _ _) ((hc g₂).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      have : 0 < ∫ s in (0 : ℝ)..T₂,
          b * (Real.exp (g₂ * s) - Real.exp (g₁ * s)) * Real.exp (-ρ * s) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          ((Continuous.intervalIntegrable (by fun_prop)) _ _)
          (fun s hs => by
            have : Real.exp (g₁ * s) < Real.exp (g₂ * s) :=
              Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hg hs.1)
            have : 0 < Real.exp (g₂ * s) - Real.exp (g₁ * s) := by linarith
            positivity) hT₂
      linarith
    exact hlt.trans_le (hle hb hg₁ h₁)

/-- Pissarides, (3.57), p. 87: the left-hand side
`L(T, g) = (1 − β)∫_0^T (1 − e^{−g(T − s)})e^{−ρs}ds`. -/
noncomputable def creative_L (ρ β g T : ℝ) : ℝ :=
  (1 - β) * ∫ s in (0 : ℝ)..T, (1 - Real.exp (-g * (T - s))) * Real.exp (-ρ * s)

/-- Pissarides, (3.56)–(3.57), p. 87: the corrected (3.52), `1 − β = be^{gT}`, is (3.56),
`b = (1 − β)e^{−gT}`, and substituting it into (3.54) gives `J⁰(T) = L(T, g)`; with (3.55),
`L(T, g) = c/q(θ)` (3.57). -/
theorem eq_3_56_57 {ρ β b g T c qθ : ℝ} (h352 : 1 - β = b * Real.exp (g * T)) :
    b = (1 - β) * Real.exp (-g * T) ∧ creative_J0 ρ β b g T = creative_L ρ β g T ∧
      (creative_J0 ρ β b g T = c / qθ → creative_L ρ β g T = c / qθ) := by
  have hb : b = (1 - β) * Real.exp (-g * T) := by
    rw [h352, mul_assoc, ← Real.exp_add]; simp
  have hJ : creative_J0 ρ β b g T = creative_L ρ β g T := by
    rw [creative_J0, creative_L, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hb, show -g * (T - s) = -g * T + g * s by ring, Real.exp_add]
    ring
  exact ⟨hb, hJ, fun h => hJ ▸ h⟩

/-- Pissarides, p. 88: a comparison lemma for (3.57): if `0 ≤ T < T′`, `0 < β < 1`, `g′ > 0`
and `g(T − s) ≤ g′(T′ − s)` on `[0, T]`, then `L(T, g) < L(T′, g′)`. -/
theorem creative_L_lt {ρ β g g' T T' : ℝ} (hβ1 : β < 1) (hT : 0 ≤ T) (hTT : T < T')
    (hg' : 0 < g') (hpt : ∀ s ∈ Set.Icc 0 T, g * (T - s) ≤ g' * (T' - s)) :
    creative_L ρ β g T < creative_L ρ β g' T' := by
  have hc : ∀ (a A : ℝ),
      Continuous fun s : ℝ => (1 - Real.exp (-a * (A - s))) * Real.exp (-ρ * s) :=
    fun a A => by fun_prop
  have hsplit : (∫ s in (0 : ℝ)..T, (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s)) +
      (∫ s in T..T', (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s)) =
      ∫ s in (0 : ℝ)..T', (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hc g' T').intervalIntegrable 0 T) ((hc g' T').intervalIntegrable T T')
  have hmono : (∫ s in (0 : ℝ)..T, (1 - Real.exp (-g * (T - s))) * Real.exp (-ρ * s)) ≤
      ∫ s in (0 : ℝ)..T, (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s) :=
    intervalIntegral.integral_mono_on hT ((hc g T).intervalIntegrable _ _)
      ((hc g' T').intervalIntegrable _ _) fun s hs => by
        have : Real.exp (-g' * (T' - s)) ≤ Real.exp (-g * (T - s)) :=
          Real.exp_le_exp.2 (by linarith [hpt s hs])
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hpos : 0 < ∫ s in T..T', (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hc g' T').intervalIntegrable _ _)
      (fun s hs => by
        have : Real.exp (-g' * (T' - s)) < 1 :=
          Real.exp_lt_one_iff.2 (by nlinarith [hs.2])
        exact mul_pos (by linarith) (Real.exp_pos _)) hTT
  rw [creative_L, creative_L]
  have h1β : 0 < 1 - β := by linarith
  exact mul_lt_mul_of_pos_left (by linarith) h1β

/-- Pissarides, p. 88: "The left-hand side [of (3.57)] is increasing in `T` and `g`": for
`0 < β < 1`, `L(T₁, g) < L(T₂, g)` when `0 ≤ T₁ < T₂`, `g > 0`, and `L(T, g₁) < L(T, g₂)` when
`T > 0`, `g₁ < g₂`. -/
theorem creative_L_mono {ρ β : ℝ} (hβ1 : β < 1) :
    (∀ {g T₁ T₂ : ℝ}, 0 < g → 0 ≤ T₁ → T₁ < T₂ → creative_L ρ β g T₁ < creative_L ρ β g T₂) ∧
    (∀ {T g₁ g₂ : ℝ}, 0 < T → g₁ < g₂ → creative_L ρ β g₁ T < creative_L ρ β g₂ T) := by
  refine ⟨fun hg hT₁ hT => creative_L_lt hβ1 hT₁ hT hg fun s _ => by nlinarith,
    fun hT hg => ?_⟩
  rename_i T g₁ g₂
  have hc : ∀ (a : ℝ), Continuous fun s : ℝ => (1 - Real.exp (-a * (T - s))) * Real.exp (-ρ * s) :=
    fun a => by fun_prop
  have hd : (∫ s in (0 : ℝ)..T, (1 - Real.exp (-g₂ * (T - s))) * Real.exp (-ρ * s)) -
      ∫ s in (0 : ℝ)..T, (1 - Real.exp (-g₁ * (T - s))) * Real.exp (-ρ * s) =
      ∫ s in (0 : ℝ)..T, (Real.exp (-g₁ * (T - s)) - Real.exp (-g₂ * (T - s))) *
        Real.exp (-ρ * s) := by
    rw [← intervalIntegral.integral_sub ((hc g₂).intervalIntegrable _ _)
      ((hc g₁).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  have hpos : 0 < ∫ s in (0 : ℝ)..T, (Real.exp (-g₁ * (T - s)) - Real.exp (-g₂ * (T - s))) *
      Real.exp (-ρ * s) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
          ((Continuous.intervalIntegrable (by fun_prop)) _ _) (fun s hs => by
      have : Real.exp (-g₂ * (T - s)) < Real.exp (-g₁ * (T - s)) :=
        Real.exp_lt_exp.2 (by nlinarith [hs.2])
      exact mul_pos (by linarith) (Real.exp_pos _)) hT
  rw [creative_L, creative_L]
  have h1β : 0 < 1 - β := by linarith
  exact mul_lt_mul_of_pos_left (by linarith) h1β

/-- Pissarides, p. 87: "Conditions (3.52) and (3.55) are uniquely solved for the optimal life of
a job and market tightness": two solutions `(Tᵢ, θᵢ)`, `Tᵢ ≥ 0`, `θᵢ > 0`, of the corrected
(3.52), `1 − β = (βcθ/(1 − ζ))e^{gT}`, and (3.57), `L(T, g) = c/q(θ)`, at the same `g > 0`
coincide (for `0 < β < 1`, `c > 0`, `ζ < 1`, `q` positive and strictly decreasing). -/
theorem creative_unique {q : ℝ → ℝ} {ρ β ζ c g T₁ T₂ θ₁ θ₂ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hζ1 : ζ < 1) (hg : 0 < g) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : 1 - β = β * c * θ₁ / (1 - ζ) * Real.exp (g * T₁))
    (h₂ : 1 - β = β * c * θ₂ / (1 - ζ) * Real.exp (g * T₂))
    (h₁' : creative_L ρ β g T₁ = c / q θ₁) (h₂' : creative_L ρ β g T₂ = c / q θ₂) :
    θ₁ = θ₂ ∧ T₁ = T₂ := by
  have key : ∀ {θa θb Ta Tb : ℝ}, 0 < θa → 0 < θb → 0 ≤ Ta → 0 ≤ Tb → θa < θb →
      1 - β = β * c * θa / (1 - ζ) * Real.exp (g * Ta) →
      1 - β = β * c * θb / (1 - ζ) * Real.exp (g * Tb) →
      creative_L ρ β g Ta = c / q θa → creative_L ρ β g Tb = c / q θb → False := by
    intro θa θb Ta Tb hθa hθb hTa hTb hlt ha hb ha' hb'
    have hTlt : Tb < Ta := (creative_life_mono hc).1 hβ hβ1 hζ1 hg hθa hlt ha hb
    have hL := (creative_L_mono (ρ := ρ) hβ1).1 hg hTb hTlt
    have hq' : c / q θb > c / q θa := div_lt_div_of_pos_left hc (hq θb hθb) (hanti hθa hθb hlt)
    linarith
  have hθ : θ₁ = θ₂ := by
    rcases lt_trichotomy θ₁ θ₂ with h | h | h
    · exact (key hθ₁ hθ₂ hT₁ hT₂ h h₁ h₂ h₁' h₂').elim
    · exact h
    · exact (key hθ₂ hθ₁ hT₂ hT₁ h h₂ h₁ h₂' h₁').elim
  subst hθ
  refine ⟨rfl, ?_⟩
  have hA : β * c * θ₁ / (1 - ζ) ≠ 0 := (div_pos (by positivity) (by linarith)).ne'
  have := Real.exp_injective (mul_left_cancel₀ hA (h₁.symm.trans h₂))
  exact mul_left_cancel₀ hg.ne' this

/-- Pissarides, pp. 87–88: "Market tightness (and so job creation) unambiguously falls. The
effect on the optimal horizon ... will also be negative": solutions `(Tᵢ, θᵢ)` with `Tᵢ > 0`,
`θᵢ > 0` of the corrected (3.52) and (3.57) at `0 < g₁ < g₂` satisfy `θ₂ < θ₁` and `T₂ < T₁`. -/
theorem creative_statics_g {q : ℝ → ℝ} {ρ β ζ c g₁ g₂ T₁ T₂ θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hg₁ : 0 < g₁) (hg : g₁ < g₂)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : 1 - β = β * c * θ₁ / (1 - ζ) * Real.exp (g₁ * T₁))
    (h₂ : 1 - β = β * c * θ₂ / (1 - ζ) * Real.exp (g₂ * T₂))
    (h₁' : creative_L ρ β g₁ T₁ = c / q θ₁) (h₂' : creative_L ρ β g₂ T₂ = c / q θ₂) :
    θ₂ < θ₁ ∧ T₂ < T₁ := by
  have hg₂ : 0 < g₂ := hg₁.trans hg
  have hθ : θ₂ < θ₁ := by
    by_contra hc'
    have hle : θ₁ ≤ θ₂ := not_lt.mp hc'
    have hb : β * c * θ₁ / (1 - ζ) ≤ β * c * θ₂ / (1 - ζ) :=
      div_le_div_of_nonneg_right (by gcongr) (by linarith)
    have hb₁ : 0 < β * c * θ₁ / (1 - ζ) := div_pos (by positivity) (by linarith)
    have hexp : Real.exp (g₂ * T₂) ≤ Real.exp (g₁ * T₁) := by
      by_contra hc''
      have : β * c * θ₁ / (1 - ζ) * Real.exp (g₁ * T₁) <
          β * c * θ₂ / (1 - ζ) * Real.exp (g₂ * T₂) :=
        calc β * c * θ₁ / (1 - ζ) * Real.exp (g₁ * T₁)
            < β * c * θ₁ / (1 - ζ) * Real.exp (g₂ * T₂) :=
              mul_lt_mul_of_pos_left (not_le.mp hc'') hb₁
          _ ≤ β * c * θ₂ / (1 - ζ) * Real.exp (g₂ * T₂) := by gcongr
      linarith
    have hgT : g₂ * T₂ ≤ g₁ * T₁ := Real.exp_le_exp.1 hexp
    have hTT : T₂ < T₁ := by nlinarith
    have hL := creative_L_lt (ρ := ρ) (g := g₂) (g' := g₁) (T := T₂) (T' := T₁) hβ1 hT₂.le hTT
      hg₁ fun s hs => by nlinarith [hs.1]
    have hq' : c / q θ₁ ≤ c / q θ₂ := by
      rcases hle.lt_or_eq with h | h
      · exact (div_lt_div_of_pos_left hc (hq θ₂ hθ₂) (hanti hθ₁ hθ₂ h)).le
      · rw [h]
    linarith
  refine ⟨hθ, ?_⟩
  by_contra hc'
  have hle : T₁ ≤ T₂ := not_lt.mp hc'
  have h1 := (creative_L_mono (ρ := ρ) hβ1).2 hT₁ hg
  have h2 : creative_L ρ β g₂ T₁ ≤ creative_L ρ β g₂ T₂ := by
    rcases hle.lt_or_eq with h | h
    · exact ((creative_L_mono (ρ := ρ) hβ1).1 hg₂ hT₁.le h).le
    · rw [h]
  have hq' : c / q θ₂ < c / q θ₁ := div_lt_div_of_pos_left hc (hq θ₁ hθ₁) (hanti hθ₂ hθ₁ hθ)
  linarith

/-- Pissarides, p. 89: "Since the fraction of jobs of each cohort that survives to age `T` is
`e^{−λT}`, given the exogenous destruction rate `λ`": the Poisson probability of no shock in an
interval of length `T` (AKMM `poisson_survival_memoryless`). -/
theorem creative_survival (lam T : ℝ) :
    Real.exp (-(lam * T)) * (lam * T) ^ 0 / (Nat.factorial 0) = Real.exp (-lam * T) :=
  (AKMM.ContinuousTime.poisson_survival_memoryless lam 0 T).1

/-- Pissarides, (3.58)–(3.59), pp. 88–89: with job creation `C` continuous, employment is the
surviving part of the cohorts created in the last `T` years,
`N(t) = ∫_{t−T}^t C(s)e^{−λ(t − s)}ds`, and `Ṅ = C(t) − D(t)` with
`D(t) = e^{−λT}C(t − T) + λN(t)`: jobs reaching the age of obsolescence plus exogenous
destruction (3.59). With `u = 1 − N`, `u̇ = D − C`. -/
theorem eq_3_58_59 {C : ℝ → ℝ} (hC : Continuous C) (lam T t : ℝ) :
    HasDerivAt (fun x => ∫ s in x - T..x, C s * Real.exp (-lam * (x - s)))
      (C t - (Real.exp (-lam * T) * C (t - T) +
        lam * ∫ s in t - T..t, C s * Real.exp (-lam * (t - s)))) t := by
  set h : ℝ → ℝ := fun s => C s * Real.exp (lam * s) with hh
  have hc : Continuous h := by simp only [hh]; fun_prop
  set H : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, h s with hH
  have hHd : ∀ x, HasDerivAt H (h x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hrep : ∀ x, (∫ s in x - T..x, C s * Real.exp (-lam * (x - s))) =
      Real.exp (-lam * x) * (H x - H (x - T)) := by
    intro x
    rw [hH, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hh]
    rw [show -lam * (x - s) = -lam * x + lam * s by ring, Real.exp_add]
    ring
  simp only [hrep]
  have he : HasDerivAt (fun x => Real.exp (-lam * x)) (-lam * Real.exp (-lam * t)) t := by
    simpa using SargentStachurski.ContinuousTime.hasDerivAt_exp_mul (-lam) 1 t
  have hHT : HasDerivAt (fun x => H (x - T)) (h (t - T) * 1) t := by
    rw [mul_one]; exact HasDerivAt.comp_sub_const t T (hHd (t - T))
  refine (he.mul ((hHd t).sub hHT)).congr_deriv ?_
  simp only [hh, Pi.sub_apply]
  have e1 : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-lam * t) * Real.exp (lam * (t - T)) = Real.exp (-lam * T) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (C t) * e1 - C (t - T) * e2

/-- Pissarides, (3.60), p. 89: "In the steady state both `θ` and unemployment are constant.
Hence the steady-state unemployment rate that equates job creation and job destruction flows
is `u = λ/(λ + (1 − e^{−λT})θq(θ))`": from `C = θq(θ)u` (3.58) and
`C = e^{−λT}C + λ(1 − u)` (3.59 with constant flows). Also, with a constant creation flow `C`,
employment `∫_{t−T}^t Ce^{−λ(t−s)}ds` is `C(1 − e^{−λT})/λ` and the flows balance. -/
theorem eq_3_60 {lam T θ qθ u C : ℝ} (hlam : 0 < lam) (hθq : 0 ≤ θ * qθ) (hT : 0 ≤ T)
    (h358 : C = θ * qθ * u) (h359 : C = Real.exp (-lam * T) * C + lam * (1 - u)) :
    u = lam / (lam + (1 - Real.exp (-lam * T)) * (θ * qθ)) := by
  have he : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hden : 0 < lam + (1 - Real.exp (-lam * T)) * (θ * qθ) := by
    have : 0 ≤ (1 - Real.exp (-lam * T)) * (θ * qθ) := mul_nonneg (by linarith) hθq
    linarith
  rw [eq_div_iff hden.ne']
  rw [h358] at h359
  linarith

/-- Pissarides, (3.58)–(3.60), p. 89: with a constant creation flow `C`, steady-state
employment is `N = ∫_{t−T}^t Ce^{−λ(t − s)}ds = C(1 − e^{−λT})/λ`, so creation `C` equals
destruction `e^{−λT}C + λN`. -/
theorem creative_steady_flows {lam T C t : ℝ} (hlam : 0 < lam) :
    (∫ s in t - T..t, C * Real.exp (-lam * (t - s))) = C * (1 - Real.exp (-lam * T)) / lam ∧
      C = Real.exp (-lam * T) * C + lam * (C * (1 - Real.exp (-lam * T)) / lam) := by
  have hd : ∀ s ∈ Set.uIcc (t - T) t, HasDerivAt (fun x => C * Real.exp (-lam * (t - x)) / lam)
      (C * Real.exp (-lam * (t - s))) s := by
    intro s _
    have h := ((((hasDerivAt_id s).const_sub t).const_mul (-lam)).exp.const_mul C).div_const lam
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have hcont : Continuous fun s : ℝ => C * Real.exp (-lam * (t - s)) := by fun_prop
  refine ⟨?_, by field_simp; ring⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, show t - (t - T) = T by ring]
  field_simp

/-- Pissarides, p. 89: "The higher rate of obsolescence, shown by lower `T`, shifts this curve to
the right; it increases unemployment at given market tightness. Therefore the faster rate of
technological progress is unambiguously associated with higher unemployment": `u` of (3.60) is
strictly decreasing in `T` (at `θq(θ) > 0`) and in `θ` (with `θq(θ)` increasing), so `T₂ < T₁`
and `θ₂ < θ₁` (as at a higher `g`, `creative_statics_g`) give `u₁ < u₂`. -/
theorem creative_unemployment {q : ℝ → ℝ} {lam T₁ T₂ θ₁ θ₂ : ℝ} (hlam : 0 < lam)
    (hq : ∀ θ > 0, 0 < q θ) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hT₂ : 0 < T₂) (hT : T₂ ≤ T₁) (hθ₂ : 0 < θ₂) (hθ : θ₂ < θ₁) :
    lam / (lam + (1 - Real.exp (-lam * T₁)) * (θ₁ * q θ₁)) <
      lam / (lam + (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂)) := by
  have hθ₁ : 0 < θ₁ := hθ₂.trans hθ
  have h1 : Real.exp (-lam * T₁) ≤ Real.exp (-lam * T₂) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-lam * T₂) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h3 : θ₂ * q θ₂ < θ₁ * q θ₁ := hmono hθ₂ hθ₁ hθ
  have h4 : 0 < θ₂ * q θ₂ := mul_pos hθ₂ (hq θ₂ hθ₂)
  have hden : 0 < lam + (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂) := by
    have : 0 < (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂) := mul_pos (by linarith) h4
    linarith
  apply div_lt_div_of_pos_left hlam hden
  have : (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂) < (1 - Real.exp (-lam * T₁)) * (θ₁ * q θ₁) :=
    calc (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂) < (1 - Real.exp (-lam * T₂)) * (θ₁ * q θ₁) :=
          mul_lt_mul_of_pos_left h3 (by linarith)
      _ ≤ (1 - Real.exp (-lam * T₁)) * (θ₁ * q θ₁) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- Pissarides, p. 87: "Conditions (3.52) and (3.55) are uniquely solved for the optimal life of
a job and market tightness" (existence; uniqueness is `creative_unique`): for `0 < β < 1`,
`c > 0`, `ζ < 1`, `g > 0` and `q` positive and continuous on `θ > 0` with `q(θ) → ∞` as
`θ → 0⁺`, there are `T > 0` and `θ > 0` solving the corrected (3.52),
`1 − β = (βcθ/(1 − ζ))e^{gT}`, and (3.57), `L(T, g) = c/q(θ)`. -/
theorem creative_exists {q : ℝ → ℝ} {ρ β ζ c g : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hζ1 : ζ < 1) (hg : 0 < g) (hq : ∀ θ > 0, 0 < q θ) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ T θ : ℝ, 0 < T ∧ 0 < θ ∧ 1 - β = β * c * θ / (1 - ζ) * Real.exp (g * T) ∧
      creative_L ρ β g T = c / q θ := by
  set K : ℝ := (1 - β) * (1 - ζ) / (β * c) with hK
  have hK0 : 0 < K := div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  set th : ℝ → ℝ := fun T => K * Real.exp (-g * T) with hth
  have hth0 : ∀ T, 0 < th T := fun T => mul_pos hK0 (Real.exp_pos _)
  have hKe : β * c * K / (1 - ζ) = 1 - β := by
    have hζ : (1 - ζ) ≠ 0 := by linarith
    rw [hK]; field_simp
  have h352 : ∀ T, 1 - β = β * c * th T / (1 - ζ) * Real.exp (g * T) := fun T => by
    have h1 : Real.exp (-g * T) * Real.exp (g * T) = 1 := by rw [← Real.exp_add]; simp
    calc 1 - β = β * c * K / (1 - ζ) * (Real.exp (-g * T) * Real.exp (g * T)) := by
          rw [h1, mul_one, hKe]
      _ = β * c * th T / (1 - ζ) * Real.exp (g * T) := by simp only [hth]; ring
  -- continuity of `L` in `T`
  have hc1 : Continuous fun s : ℝ => Real.exp (-ρ * s) := by fun_prop
  have hc2 : Continuous fun s : ℝ => Real.exp (g * s) * Real.exp (-ρ * s) := by fun_prop
  have hP : ∀ (h : ℝ → ℝ), Continuous h → Continuous fun T => ∫ s in (0 : ℝ)..T, h s :=
    fun h hh => continuous_iff_continuousAt.2 fun T =>
      (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
        (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).continuousAt
  have hLrep : ∀ T, creative_L ρ β g T = (1 - β) * ((∫ s in (0 : ℝ)..T, Real.exp (-ρ * s)) -
      Real.exp (-g * T) * ∫ s in (0 : ℝ)..T, Real.exp (g * s) * Real.exp (-ρ * s)) := by
    intro T
    rw [creative_L]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hc1.intervalIntegrable _ _) ((hc2.const_mul _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [show -g * (T - s) = -g * T + g * s by ring, Real.exp_add]
    ring
  have hLc : Continuous (creative_L ρ β g) := by
    have : creative_L ρ β g = fun T => (1 - β) * ((∫ s in (0 : ℝ)..T, Real.exp (-ρ * s)) -
        Real.exp (-g * T) * ∫ s in (0 : ℝ)..T, Real.exp (g * s) * Real.exp (-ρ * s)) :=
      funext hLrep
    rw [this]
    exact continuous_const.mul ((hP _ hc1).sub ((by fun_prop : Continuous fun T : ℝ =>
      Real.exp (-g * T)).mul (hP _ hc2)))
  -- `c/q(θ(T)) → 0` as `T → ∞`
  have hthT : Tendsto th atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hth0⟩
    have := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hg).const_mul K
    simpa [hth] using this
  have hR : Tendsto (fun T => c / q (th T)) atTop (𝓝 0) := by
    have := ((hinada.comp hthT).inv_tendsto_atTop).const_mul c
    simpa [div_eq_mul_inv] using this
  have hL1 : 0 < creative_L ρ β g 1 := by
    have h0 : creative_L ρ β g 0 = 0 := by simp [creative_L]
    have := (creative_L_mono (ρ := ρ) hβ1).1 hg le_rfl one_pos
    linarith
  obtain ⟨M, hM, hM1⟩ := ((hR.eventually (gt_mem_nhds hL1)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  have hLM : creative_L ρ β g 1 ≤ creative_L ρ β g M := by
    rcases hM1.lt_or_eq with h | h
    · exact ((creative_L_mono (ρ := ρ) hβ1).1 hg zero_le_one h).le
    · rw [h]
  set F : ℝ → ℝ := fun T => creative_L ρ β g T - c / q (th T) with hF
  have hFc : ContinuousOn F (Set.Icc 0 M) := by
    refine hLc.continuousOn.sub (continuousOn_const.div ?_ fun T _ => (hq _ (hth0 T)).ne')
    exact hcont.comp (by fun_prop : Continuous th).continuousOn fun T _ => hth0 T
  have hF0 : F 0 < 0 := by
    have h0 : creative_L ρ β g 0 = 0 := by simp [creative_L]
    simp only [hF, h0]
    have := div_pos hc (hq _ (hth0 0))
    linarith
  have hFM : 0 < F M := by simp only [hF]; linarith
  obtain ⟨T, hT, hFT⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ M by linarith) hFc
    ⟨hF0.le, hFM.le⟩
  have hT0 : 0 < T := by
    rcases hT.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hFT; linarith
  refine ⟨T, th T, hT0, hth0 T, h352 T, ?_⟩
  simp only [hF] at hFT
  linarith

end Pissarides.BalancedGrowth
