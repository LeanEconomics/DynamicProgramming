/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Layoff taxes in a model of employment lotteries

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.7 and §29.7.1,
pp. 1234-1239.

A new job has productivity `p₀`; each period it keeps its productivity with probability `ξ` and
otherwise draws `p ∼ G`; a layoff costs the firm `τ`. With `β ∈ (0, 1)`, `βξ < 1`.

* (29.7.1): for each `p`, given `Ṽ = ∫V dG`, `V(p) = max{p − w + β[ξV(p) + (1 − ξ)Ṽ], −τ}` has
  the unique solution `max{(p − w + β(1 − ξ)Ṽ)/(1 − βξ), −τ}` (`eq_29_7_1`): a reservation
  productivity.
* (29.7.2)-(29.7.5): the break-even wage, `V(p) = (p − p₀)/(1 − βξ)` above `p̄`, the integral
  `Ṽ = −τG(p̄) + ∫_{p ≥ p̄}(p − p₀)/(1 − βξ) dG` for a probability measure `G`, and
  `p̄ = p₀ − (1 − βξ)τ`.
* (29.7.6)-(29.7.9): the stationary masses of jobs and aggregate profits gross of taxes (the
  book's "last inequality" in (29.7.9) is an equality).
* (29.7.10)-(29.7.12): with `u = log`, `ψ* = 1/A − (Π + T)/w` is optimal (`eq_29_7_12`), and
  (29.7.11).
* `G` uniform on `[0, 1]`, `p₀ = 1`: (29.7.13)-(29.7.15) by interval integrals; a verification
  that `V`, `Ṽ` and `w(τ)` solve (29.7.1) with break-even (`lay_uniform_verify`); `N(τ)`, its
  derivative and **`dN/dτ|_{τ=0} = −β(1 − ξ)/A < 0`** (`lay_N_eq`, `lay_N_deriv`,
  `lay_N_deriv_zero`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set MeasureTheory

/-- LS, (29.7.1), p. 1235: for each `p`, with `a = p − w + β(1 − ξ)Ṽ`, the equation
`V = max{a + βξV, −τ}` has exactly one solution, `V = max{a/(1 − βξ), −τ}`. -/
theorem eq_29_7_1 {b τ : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (a : ℝ) :
    max (a / (1 - b)) (-τ) = max (a + b * max (a / (1 - b)) (-τ)) (-τ) ∧
      ∀ V, V = max (a + b * V) (-τ) → V = max (a / (1 - b)) (-τ) := by
  have h1b : 0 < 1 - b := by linarith
  have key : ∀ V, V = max (a + b * V) (-τ) ↔ V = max (a / (1 - b)) (-τ) := by
    intro V
    have e : a / (1 - b) * (1 - b) = a := div_mul_cancel₀ a h1b.ne'
    constructor
    · intro hV
      rcases le_total (a + b * V) (-τ) with h | h
      · rw [max_eq_right h] at hV
        rw [hV, max_eq_right]
        rw [div_le_iff₀ h1b]; rw [hV] at h; nlinarith
      · rw [max_eq_left h] at hV
        rw [max_eq_left]
        · rw [eq_div_iff h1b.ne']; linarith
        · rw [le_div_iff₀ h1b]; nlinarith
    · intro hV
      rcases le_total (a / (1 - b)) (-τ) with h | h
      · rw [max_eq_right h] at hV
        rw [hV, max_eq_right]
        rw [div_le_iff₀ h1b] at h; nlinarith
      · rw [max_eq_left h] at hV
        rw [hV, max_eq_left]
        · field_simp; ring
        · rw [le_div_iff₀ h1b] at h; nlinarith
  exact ⟨(key _).2 rfl, fun V hV ↦ (key V).1 hV⟩

/-- LS, p. 1235: the solution of (29.7.1) has the reservation form: the job is kept
(`V(p) > −τ`) exactly when `p − w + β(1 − ξ)Ṽ > −(1 − βξ)τ`. -/
theorem lay_reservation {b τ a : ℝ} (hb1 : b < 1) :
    -τ < max (a / (1 - b)) (-τ) ↔ -(1 - b) * τ < a := by
  have h1b : 0 < 1 - b := by linarith
  rw [lt_max_iff, lt_div_iff₀ h1b]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (lt_irrefl _)
  · intro h; left; linarith

/-- LS, (29.7.2), p. 1235: if new hires exactly break even, `V(p₀) = 0` in the continuation
branch, then `w = p₀ + β(1 − ξ)Ṽ`. -/
theorem eq_29_7_2 {β ξ p₀ w Vt : ℝ} (h : p₀ - w + β * (ξ * 0 + (1 - ξ) * Vt) = 0) :
    w = p₀ + β * (1 - ξ) * Vt := by linarith

/-- LS, (29.7.3), p. 1236: above the reservation productivity,
`V(p) = p − w + β[ξV(p) + (1 − ξ)Ṽ]`, which with (29.7.2) gives `V(p) = (p − p₀)/(1 − βξ)`; the
successive substitution `V = (1 + βξ)[p − w + β(1 − ξ)Ṽ] + β²ξ²V` holds along the way. -/
theorem eq_29_7_3 {β ξ p p₀ w Vt V : ℝ} (hβξ : β * ξ < 1)
    (hV : V = p - w + β * (ξ * V + (1 - ξ) * Vt)) (h2 : w = p₀ + β * (1 - ξ) * Vt) :
    V = (1 + β * ξ) * (p - w + β * (1 - ξ) * Vt) + β ^ 2 * ξ ^ 2 * V ∧
      V = (p - p₀) / (1 - β * ξ) := by
  refine ⟨by linear_combination (1 + β * ξ) * hV, ?_⟩
  rw [eq_div_iff (by linarith)]
  rw [h2] at hV
  linarith

/-- LS, (29.7.5), p. 1236: at the reservation productivity `V(p̄) = −τ` in the continuation
branch, so with (29.7.2), `p̄ = p₀ − (1 − βξ)τ`. -/
theorem eq_29_7_5 {β ξ p₀ w Vt τ pbar : ℝ}
    (h : pbar - w + β * (ξ * -τ + (1 - ξ) * Vt) = -τ) (h2 : w = p₀ + β * (1 - ξ) * Vt) :
    pbar = p₀ - (1 - β * ξ) * τ := by
  rw [h2] at h; linarith

/-- LS, (29.7.4), p. 1236: for a probability measure `G` with a mean, `V(p) =
max{(p − p₀)/(1 − βξ), −τ}` and `p̄ = p₀ − (1 − βξ)τ`,
`Ṽ = ∫V dG = −τG(p < p̄) + ∫_{p ≥ p̄}(p − p₀)/(1 − βξ) dG`. -/
theorem eq_29_7_4 {G : Measure ℝ} [IsProbabilityMeasure G] (hint : Integrable id G)
    {β ξ p₀ τ : ℝ} (hβξ : β * ξ < 1) :
    ∫ p, max ((p - p₀) / (1 - β * ξ)) (-τ) ∂G =
      -τ * G.real (Iio (p₀ - (1 - β * ξ) * τ)) +
        ∫ p in Ici (p₀ - (1 - β * ξ) * τ), (p - p₀) / (1 - β * ξ) ∂G := by
  classical
  have h1 : 0 < 1 - β * ξ := by linarith
  set pb := p₀ - (1 - β * ξ) * τ
  have hpw : (fun p ↦ max ((p - p₀) / (1 - β * ξ)) (-τ)) =
      (Iio pb).piecewise (fun _ ↦ -τ) (fun p ↦ (p - p₀) / (1 - β * ξ)) := by
    funext p
    by_cases hp : p < pb
    · rw [Set.piecewise_eq_of_mem (Iio pb) _ _ (Set.mem_Iio.2 hp), max_eq_right]
      rw [div_le_iff₀ h1]; simp only [pb] at hp; nlinarith
    · rw [Set.piecewise_eq_of_notMem (Iio pb) _ _ (fun h ↦ hp (Set.mem_Iio.1 h)), max_eq_left]
      rw [le_div_iff₀ h1]; simp only [pb, not_lt] at hp; nlinarith
  have hint' : Integrable (fun p ↦ (p - p₀) / (1 - β * ξ)) G :=
    (hint.sub (integrable_const p₀)).div_const _
  rw [hpw, integral_piecewise measurableSet_Iio (integrable_const _).integrableOn
    hint'.integrableOn, setIntegral_const, compl_Iio, smul_eq_mul, mul_comm]

/-- LS, (29.7.6), p. 1236: the mass of jobs still at `p₀`, `μ∑ᵢξⁱ = μ/(1 − ξ)`. -/
theorem eq_29_7_6 {μ ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    μ * ∑' i : ℕ, ξ ^ i = μ / (1 - ξ) := by
  rw [tsum_geometric_of_lt_one hξ0 hξ1]; ring

/-- LS, (29.7.7), p. 1236: the mass of jobs that have redrawn and still operate,
`∑ᵢξⁱμ(1 − ξ)[1 − G(p̄)]∑ⱼ(ξ + (1 − ξ)[1 − G(p̄)])ʲ = μ[1 − G(p̄)]/((1 − ξ)G(p̄))`. -/
theorem eq_29_7_7 {μ ξ Gb : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hG0 : 0 < Gb) (hG1 : Gb ≤ 1) :
    ∑' i : ℕ, ξ ^ i * μ * (1 - ξ) * (1 - Gb) * ∑' j : ℕ, (ξ + (1 - ξ) * (1 - Gb)) ^ j =
      μ * (1 - Gb) / ((1 - ξ) * Gb) := by
  have hr0 : 0 ≤ ξ + (1 - ξ) * (1 - Gb) := by
    have : 0 ≤ 1 - ξ := by linarith
    have : 0 ≤ 1 - Gb := by linarith
    positivity
  have hr1 : ξ + (1 - ξ) * (1 - Gb) < 1 := by nlinarith
  rw [tsum_geometric_of_lt_one hr0 hr1]
  simp_rw [mul_assoc]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hξ0 hξ1]
  have : (1 - ξ) ≠ 0 := by linarith
  have : 1 - (ξ + (1 - ξ) * (1 - Gb)) = (1 - ξ) * Gb := by ring
  rw [this]
  field_simp

/-- LS, (29.7.8), p. 1237: adding (29.7.6) and (29.7.7) to the total mass `N` gives
`μ = NG(p̄)(1 − ξ)`. -/
theorem eq_29_7_8 {μ ξ Gb N : ℝ} (hξ1 : ξ < 1) (hG0 : 0 < Gb)
    (hN : N = μ / (1 - ξ) + μ * (1 - Gb) / ((1 - ξ) * Gb)) : μ = N * Gb * (1 - ξ) := by
  have : (1 - ξ) ≠ 0 := by linarith
  rw [hN]; field_simp; ring

/-- LS, (29.7.9), p. 1237: profits gross of layoff taxes,
`Π + T = μ/(1 − ξ)(p₀ − w) + μ(1 − G)/((1 − ξ)G) ∫_{p̄}(p − w)/(1 − G) dG = N[G(p₀ − w) +
∫_{p̄}(p − w) dG]`, with `I = ∫_{p̄}(p − w) dG`; the last step is an *equality* by (29.7.8). -/
theorem eq_29_7_9 {μ ξ Gb N p₀ w I : ℝ} (hξ1 : ξ < 1) (hG0 : 0 < Gb) (hG1 : Gb < 1)
    (h8 : μ = N * Gb * (1 - ξ)) :
    μ / (1 - ξ) * (p₀ - w) + μ * (1 - Gb) / ((1 - ξ) * Gb) * (I / (1 - Gb)) =
      N * (Gb * (p₀ - w) + I) := by
  have : (1 - ξ) ≠ 0 := by linarith
  have : (1 - Gb) ≠ 0 := by linarith
  rw [h8]; field_simp

/-- LS, (29.7.10)-(29.7.12), pp. 1237-1238: with `u = log`, wage `w > 0` and income `P = Π + T`,
if `ψ* = 1/A − P/w ∈ [0, 1]` then `ψ*` maximises `log(ψw + P) − ψA` over all `ψ` with positive
consumption; and `ψ*` is the solution of the interior first-order condition
`w/(ψw + P) = A`. -/
theorem eq_29_7_12 {A w P : ℝ} (hA : 0 < A) (hw : 0 < w) :
    (∀ ψ, 0 < ψ * w + P →
      Real.log (ψ * w + P) - ψ * A ≤
        Real.log ((1 / A - P / w) * w + P) - (1 / A - P / w) * A) ∧
    ∀ ψ, 0 < ψ * w + P → (w / (ψ * w + P) = A ↔ ψ = 1 / A - P / w) := by
  have hs : (1 / A - P / w) * w + P = w / A := by field_simp; ring
  refine ⟨fun ψ hψ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [hs]
    have hx : 0 < w / A := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hψ hx)
    rw [Real.log_div hψ.ne' hx.ne'] at h
    have e : (ψ * w + P) / (w / A) - 1 = (ψ - (1 / A - P / w)) * A := by field_simp; ring
    rw [e] at h
    have : (1 / A - P / w) * A = 1 - P * A / w := by field_simp
    nlinarith
  · rw [div_eq_iff hψ.ne']
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp; ring

/-- LS, (29.7.11), p. 1237: with (29.7.9), `∫_{p̄}(p − w) dG = ∫_{p̄}p dG − w(1 − G(p̄))`,
consumption is `c* = Nw + Π + T = N[G(p̄)p₀ + ∫_{p̄}p dG]`. -/
theorem eq_29_7_11 {N w Gb p₀ Ip PT : ℝ}
    (h9 : PT = N * (Gb * (p₀ - w) + (Ip - w * (1 - Gb)))) :
    N * w + PT = N * (Gb * p₀ + Ip) := by
  rw [h9]; ring

/-- The reservation productivity (29.7.5) with `p₀ = 1`: `p̄(τ) = 1 − (1 − βξ)τ`. -/
def layPbar (β ξ τ : ℝ) : ℝ := 1 - (1 - β * ξ) * τ

/-- The equilibrium wage (29.7.15): `w(τ) = 1 − β(1 − ξ)τ[1 − (1 − βξ)τ/2]`. -/
noncomputable def layW (β ξ τ : ℝ) : ℝ := 1 - β * (1 - ξ) * τ * (1 - (1 - β * ξ) * τ / 2)

/-- Equilibrium employment `N(τ) = 2w(τ)/(A[2p̄(τ) + 1 − p̄(τ)²])` (LS, p. 1239). -/
noncomputable def layN (A β ξ τ : ℝ) : ℝ :=
  2 * layW β ξ τ / (A * (2 * layPbar β ξ τ + 1 - layPbar β ξ τ ^ 2))

/-- LS, (29.7.13), p. 1239: with `G` uniform on `[0, 1]`, `p₀ = 1` and
`p̄ = 1 − (1 − βξ)τ ∈ [0, 1]`,
`Ṽ = ∫₀¹ max{(p − 1)/(1 − βξ), −τ} dp = −τp̄ + ((1 + p̄)/2 − 1)(1 − p̄)/(1 − βξ)`. -/
theorem eq_29_7_13 {β ξ τ : ℝ} (hβξ : β * ξ < 1) (hp0 : 0 ≤ layPbar β ξ τ)
    (hp1 : layPbar β ξ τ ≤ 1) :
    ∫ p in (0 : ℝ)..1, max ((p - 1) / (1 - β * ξ)) (-τ) =
      -τ * layPbar β ξ τ + ((1 + layPbar β ξ τ) / 2 - 1) * (1 - layPbar β ξ τ) /
        (1 - β * ξ) := by
  have h1 : 0 < 1 - β * ξ := by linarith
  set pb := layPbar β ξ τ with hpb
  have hcont : Continuous fun p : ℝ ↦ max ((p - 1) / (1 - β * ξ)) (-τ) :=
    ((continuous_id.sub continuous_const).div_const _).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := pb)
    (hcont.intervalIntegrable 0 pb) (hcont.intervalIntegrable pb 1)]
  have e1 : ∫ p in (0 : ℝ)..pb, max ((p - 1) / (1 - β * ξ)) (-τ) = ∫ _ in (0 : ℝ)..pb, -τ := by
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le hp0] at hp
    rw [max_eq_right]
    rw [div_le_iff₀ h1]; simp only [hpb, layPbar] at hp; nlinarith [hp.2]
  have e2 : ∫ p in pb..1, max ((p - 1) / (1 - β * ξ)) (-τ) =
      ∫ p in pb..1, (p - 1) / (1 - β * ξ) := by
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le hp1] at hp
    rw [max_eq_left]
    rw [le_div_iff₀ h1]; simp only [hpb, layPbar] at hp; nlinarith [hp.1]
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ ↦ (1 : ℝ))
      (continuous_id'.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- LS, (29.7.14), p. 1239: `∫_{p̄}^1 (p − w) dp = (1 − p̄²)/2 − w(1 − p̄)`, so (29.7.9) with
`G(p̄) = p̄` and `p₀ = 1` reads `Π + T = N[p̄ + (1 − p̄)(1 + p̄)/2 − w]`. -/
theorem eq_29_7_14 {N w pb : ℝ} :
    ∫ p in pb..1, (p - w) = (1 - pb ^ 2) / 2 - w * (1 - pb) ∧
      N * (pb * (1 - w) + ((1 - pb ^ 2) / 2 - w * (1 - pb))) =
        N * (pb + (1 - pb) * ((1 + pb) / 2) - w) := by
  refine ⟨?_, by ring⟩
  rw [intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ ↦ w)
    (continuous_id'.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- LS, (29.7.15), p. 1239: from (29.7.2) and (29.7.13),
`w = 1 + β(1 − ξ)[−τp̄ − (1 − p̄)²/(2(1 − βξ))]`, which with `p̄ = 1 − (1 − βξ)τ` is
`w(τ) = 1 − β(1 − ξ)τ[1 − (1 − βξ)τ/2]`. -/
theorem eq_29_7_15 {β ξ τ : ℝ} (hβξ : β * ξ < 1) :
    1 + β * (1 - ξ) * (-τ * layPbar β ξ τ + ((1 + layPbar β ξ τ) / 2 - 1) *
        (1 - layPbar β ξ τ) / (1 - β * ξ)) =
      1 + β * (1 - ξ) * (-τ * layPbar β ξ τ - (1 - layPbar β ξ τ) ^ 2 / (2 * (1 - β * ξ))) ∧
    1 + β * (1 - ξ) * (-τ * layPbar β ξ τ - (1 - layPbar β ξ τ) ^ 2 / (2 * (1 - β * ξ))) =
      layW β ξ τ := by
  have : (1 - β * ξ) ≠ 0 := by linarith
  refine ⟨by field_simp; ring, ?_⟩
  simp only [layW, layPbar]
  field_simp
  ring

/-- LS, pp. 1235-1239, a verification: with `G` uniform on `[0, 1]`, `p₀ = 1`, `τ ≥ 0` and
`p̄(τ) ∈ [0, 1]`, the value `V(p) = max{(p − 1)/(1 − βξ), −τ}` with `Ṽ = ∫₀¹V` and the wage
`w(τ)` solves the Bellman equation (29.7.1) at every `p`, and new hires break even, `V(1) = 0`. -/
theorem lay_uniform_verify {β ξ τ : ℝ} (hβ0 : 0 ≤ β) (hξ0 : 0 ≤ ξ) (hβξ : β * ξ < 1)
    (hτ : 0 ≤ τ) (hp0 : 0 ≤ layPbar β ξ τ) (hp1 : layPbar β ξ τ ≤ 1) (p : ℝ) :
    max ((p - 1) / (1 - β * ξ)) (-τ) =
        max (p - layW β ξ τ + β * (ξ * max ((p - 1) / (1 - β * ξ)) (-τ) +
          (1 - ξ) * ∫ p' in (0 : ℝ)..1, max ((p' - 1) / (1 - β * ξ)) (-τ))) (-τ) ∧
      max ((1 - 1) / (1 - β * ξ)) (-τ) = 0 := by
  have h1 : 0 < 1 - β * ξ := by linarith
  have hw : layW β ξ τ = 1 + β * (1 - ξ) *
      ∫ p' in (0 : ℝ)..1, max ((p' - 1) / (1 - β * ξ)) (-τ) := by
    rw [eq_29_7_13 hβξ hp0 hp1, (eq_29_7_15 hβξ).1, (eq_29_7_15 hβξ).2]
  refine ⟨?_, by rw [sub_self, zero_div, max_eq_left (by linarith)]⟩
  have hsol := (eq_29_7_1 (τ := τ) (mul_nonneg hβ0 hξ0) hβξ (p - 1)).1
  rw [hw]
  convert hsol using 2
  ring

/-- LS, p. 1239: substituting (29.7.14) into (29.7.12) with `ψ* = N`:
`N = 1/A − N[p̄ + (1 − p̄)(1 + p̄)/2 − w]/w` iff `N = 2w/(A[2p̄ + 1 − p̄²])`. -/
theorem lay_N_eq {A w pb N : ℝ} (hA : 0 < A) (hw : 0 < w) (hD : 0 < 2 * pb + 1 - pb ^ 2) :
    N = 1 / A - N * (pb + (1 - pb) * ((1 + pb) / 2) - w) / w ↔
      N = 2 * w / (A * (2 * pb + 1 - pb ^ 2)) := by
  rw [eq_div_iff (by positivity)]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- LS, p. 1239: the derivative of equilibrium employment,
`N′(τ) = (−2β(1 − ξ)p̄[2p̄ + 1 − p̄²] + 4(1 − βξ)[1 − p̄]w)/(A[2p̄ + 1 − p̄²]²)`. -/
theorem lay_N_deriv {A β ξ τ : ℝ} (hA : 0 < A)
    (hD : 2 * layPbar β ξ τ + 1 - layPbar β ξ τ ^ 2 ≠ 0) :
    HasDerivAt (layN A β ξ) ((-2 * β * (1 - ξ) * layPbar β ξ τ *
        (2 * layPbar β ξ τ + 1 - layPbar β ξ τ ^ 2) +
        4 * (1 - β * ξ) * (1 - layPbar β ξ τ) * layW β ξ τ) /
      (A * (2 * layPbar β ξ τ + 1 - layPbar β ξ τ ^ 2) ^ 2)) τ := by
  have hp : HasDerivAt (layPbar β ξ) (-(1 - β * ξ)) τ :=
    (((hasDerivAt_id' τ).const_mul (1 - β * ξ)).const_sub 1).congr_deriv (by ring)
  have hw : HasDerivAt (layW β ξ) (-(β * (1 - ξ) * layPbar β ξ τ)) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ β * (1 - ξ) * t * (1 - (1 - β * ξ) * t / 2))
        (β * (1 - ξ) * 1 * (1 - (1 - β * ξ) * τ / 2) +
          β * (1 - ξ) * τ * (-((1 - β * ξ) * 1 / 2))) τ :=
      ((hasDerivAt_id' τ).const_mul (β * (1 - ξ))).mul
        ((((hasDerivAt_id' τ).const_mul (1 - β * ξ)).div_const 2).const_sub 1)
    refine (h1.const_sub 1).congr_deriv ?_
    simp only [layPbar]; ring
  have hD' : HasDerivAt (fun t ↦ A * (2 * layPbar β ξ t + 1 - layPbar β ξ t ^ 2))
      (A * (2 * -(1 - β * ξ) - 2 * layPbar β ξ τ * -(1 - β * ξ))) τ := by
    have := (((hp.const_mul 2).add_const 1).sub (hp.pow 2)).const_mul A
    refine this.congr_deriv ?_
    push_cast; ring
  have hN := (hw.const_mul 2).div hD' (mul_ne_zero hA.ne' hD)
  refine hN.congr_deriv ?_
  field_simp
  ring

/-- LS, p. 1239: at `τ = 0`, `p̄(0) = 1`, `w(0) = 1` and
`dN/dτ|_{τ=0} = −β(1 − ξ)/A < 0`: employment falls when a layoff tax is introduced. -/
theorem lay_N_deriv_zero {A β ξ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hξ : ξ < 1) :
    HasDerivAt (layN A β ξ) (-(β * (1 - ξ)) / A) 0 ∧ -(β * (1 - ξ)) / A < 0 := by
  have hp : layPbar β ξ 0 = 1 := by simp [layPbar]
  have hw : layW β ξ 0 = 1 := by simp [layW]
  have hD : 2 * layPbar β ξ 0 + 1 - layPbar β ξ 0 ^ 2 ≠ 0 := by rw [hp]; norm_num
  refine ⟨(lay_N_deriv hA hD).congr_deriv ?_, ?_⟩
  · rw [hp, hw]; field_simp; ring
  · have : 0 < β * (1 - ξ) := mul_pos hβ (by linarith)
    exact div_neg_of_neg_of_pos (by linarith) hA

end LS.SearchMatchingLotteries
