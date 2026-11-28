/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.IslandErgodic
import LSSearchMatchingLotteries.Matching
import LSSearchUnemployment.McCall
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exercises 29.1-29.4

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., Exercises 29.1-29.4,
pp. 1257-1261.

* **29.1** (two-state island economy, `θ_L < θ_H`, persistence `p ∈ (1/2, 1)`): (a) the ergodic
  set is `{x₁, x₂} = {x⁺(θ_L), x⁻(θ_H)}`; (b) the transition matrix on the four states, its unique
  stationary distribution and `x̂ = (x₁ + x₂)/2`; (c) the value is `βv_u` at `(θ_L, x₁)` and
  `(θ_L, x₂)` (in fact at every `(θ, x)` with `x ≥ x⁺(θ)`); (d) equation (2) from the threshold
  conditions, condition (1) is necessary, and under (1) and the Inada condition (2) has exactly one
  solution `x₂ ∈ (x̂, 2x̂)`; (e) the planner's derivative vanishes iff (2) holds, and is positive at
  the equal distribution iff (1) holds.
* **29.2** (Gomes–Greenwood–Rebelo): (a) McCall with discount `β(1 − μ)` (LS Chapter 6's
  `mcVal`); (b) the reservation wage does not rise with `μ`; (c) the steady-state unemployment
  rate; (d) with booms and recessions the explicit continuation value, the reservation wages
  `w_B < w_R`, and quits in recessions for `w ∈ [w_B, w_R)`; (e) the law of motion of `(G, U, E)`
  preserves the population.
* **29.3**: (b) two draws in booms raise the outside value, `Q_B ≥ Q_R`, and with `Q_R < Q_B`
  the reservation wages satisfy `w_R < w_B`: workers with `w ∈ [w_R, w_B)` quit in booms.
* **29.4** (a): with Cobb–Douglas matching, market tightness rises and unemployment falls with the
  skill level `hᵢ`; (c) with benefits proportional to `hᵢ` they do not depend on `hᵢ`.
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set MeasureTheory

/-! ### Exercise 29.1 -/

/-- LS, Exercise 29.1(a), p. 1257: with two productivity levels and reallocation, the ergodic
set is `{x₁, x₂}` with `x₁ = x⁺(θ_L)`, `x₂ = x⁻(θ_H)`. -/
theorem exercise_29_1_a {xm xp : ℕ → ℝ} (hmp0 : xm 0 ≤ xp 0) (hmp1 : xm 1 ≤ xp 1)
    (hre : xp 0 ≤ xm 1) : (islandX 1 xm xp : Set ℝ) = {xp 0, xm 1} := by
  ext x
  simp only [islandX, Finset.coe_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, hi⟩ | ⟨i, hi⟩, h0, h1⟩ <;> fin_cases i
    · have h' : xm 0 = x := hi
      left; linarith
    · have h' : xm 1 = x := hi
      right; exact h'.symm
    · have h' : xp 0 = x := hi
      left; exact h'.symm
    · have h' : xp 1 = x := hi
      right; linarith
  · rintro (h | h) <;> subst h
    · exact ⟨Or.inr ⟨0, rfl⟩, le_rfl, hre⟩
    · exact ⟨Or.inl ⟨1, rfl⟩, hre, le_rfl⟩

/-- The two-state transition probabilities of Exercise 29.1: stay with probability `p`. -/
def ex291pi (p : ℝ) (i j : Fin 2) : ℝ := if i = j then p else 1 - p

/-- The transition matrix `Γ` of Exercise 29.1(b) on the states `(θ, x) ∈ Fin 2 × Fin 2`: a market
of type `θ_L` (index `0`) has labour force `x₁` (index `0`) next period, a market of type `θ_H`
has `x₂`, whatever its current labour force. -/
def ex291Gamma (p : ℝ) (s t : Fin 2 × Fin 2) : ℝ :=
  ex291pi p s.1 t.1 * if t.2 = s.1 then 1 else 0

/-- LS, Exercise 29.1(b), p. 1257: `Γ` is stochastic, `Ψ(θⱼ, x_b) = π(θ_b, θⱼ)/2` is its unique
stationary distribution, and the average labour force is `x̂ = (x₁ + x₂)/2`. -/
theorem exercise_29_1_b {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (x : Fin 2 → ℝ) :
    McStochastic (ex291Gamma p) ∧
      (∃! Ψ, McStationary (ex291Gamma p) Ψ) ∧
      McStationary (ex291Gamma p) (fun t ↦ ex291pi p t.2 t.1 / 2) ∧
      ∑ t : Fin 2 × Fin 2, x t.2 * (ex291pi p t.2 t.1 / 2) = (x 0 + x 1) / 2 := by
  have hst : McStochastic (ex291Gamma p) := by
    refine ⟨fun s t ↦ ?_, fun s ↦ ?_⟩
    · simp only [ex291Gamma, ex291pi]
      split_ifs <;> linarith
    · obtain ⟨i, a⟩ := s
      fin_cases i <;> simp [ex291Gamma, ex291pi, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hstat : McStationary (ex291Gamma p) (fun t ↦ ex291pi p t.2 t.1 / 2) := by
    refine ⟨fun s ↦ ?_, ?_, ?_⟩
    · simp only [ex291pi]; split_ifs <;> linarith
    · simp [ex291pi, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    · funext t
      obtain ⟨j, b⟩ := t
      fin_cases j <;> fin_cases b <;>
        simp [mcPush, ex291Gamma, ex291pi, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  refine ⟨hst, ?_, hstat, ?_⟩
  · refine mc_twoStep_existsUnique hst (t₀ := (0, 0)) (δ := (1 - p) * p)
      (mul_pos (by linarith) (by linarith)) fun s ↦ ?_
    have hterm : ex291Gamma p s (0, s.1) * ex291Gamma p (0, s.1) (0, 0) = ex291pi p s.1 0 * p := by
      simp [ex291Gamma, ex291pi]
    have hle : ex291Gamma p s (0, s.1) * ex291Gamma p (0, s.1) (0, 0) ≤
        mcSq (ex291Gamma p) s (0, 0) :=
      Finset.single_le_sum (f := fun r ↦ ex291Gamma p s r * ex291Gamma p r (0, 0))
        (fun r _ ↦ mul_nonneg (hst.1 _ _) (hst.1 _ _)) (Finset.mem_univ _)
    have hpi : 1 - p ≤ ex291pi p s.1 0 := by
      simp only [ex291pi]; split_ifs <;> linarith
    nlinarith
  · simp [ex291pi, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

/-- LS, Exercise 29.1(c), p. 1257: if `x⁺(θᵢ) = x₁` solves (29.2.4), the value is `βv_u` at
`(θᵢ, x₁)` and at every `(θᵢ, x₂)` with `x₂ > x₁` (`f′(x₂) < f′(x₁)`): "the value function
takes on the same value" `βv_u` at `(θ_L, x₁)` and `(θ_L, x₂)`. -/
theorem exercise_29_1_c {n : ℕ} {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {θ : ℕ → ℝ}
    (hθ0 : ∀ i : Fin (n + 1), 0 ≤ θ i) {β vu fx₁ fx₂ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {v₁ v₂ : Fin (n + 1) → ℝ} (hv₁ : islandT π θ fx₁ (β * vu) (β * vu) β v₁ = v₁)
    (hv₂ : islandT π θ fx₂ (β * vu) (β * vu) β v₂ = v₂) (hfx : fx₂ < fx₁) (i : Fin (n + 1))
    (hθi : 0 < θ i) (h4 : θ i * fx₁ + β * ∑ j : Fin (n + 1), π i j * v₁ j = β * vu) :
    v₁ i = β * vu ∧ v₂ i = β * vu := by
  have hle : v₂ ≤ v₁ := island_le_of_le (island_contracting hπ0 hπ1 θ fx₂ _ _ hβ0 hβ1)
    (island_monotone hπ0 θ fx₂ _ _ hβ0) (fun w k ↦ max_le_max le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left hfx.le (hθ0 k)) le_rfl)) hv₂ hv₁
  have hE : ∑ j : Fin (n + 1), π i j * v₂ j ≤ ∑ j : Fin (n + 1), π i j * v₁ j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hπ0 i j)
  refine ⟨?_, ?_⟩
  · rw [← hv₁]
    simp only [islandT]
    refine max_eq_left ?_
    have := min_le_right (β * vu) (β * ∑ j : Fin (n + 1), π i j * v₁ j)
    linarith
  · rw [← hv₂]
    simp only [islandT]
    refine max_eq_left ?_
    have := min_le_right (β * vu) (β * ∑ j : Fin (n + 1), π i j * v₂ j)
    have := mul_le_mul_of_nonneg_left hE hβ0
    have := mul_lt_mul_of_pos_left hfx hθi
    linarith

/-- LS, Exercise 29.1(d), p. 1257, equation (2): with `v(θ_L, x₁) = v(θ_L, x₂) = βv_u` (part (c))
and `v(θ_H, xₖ) = θ_Hf′(xₖ) + βv_u` (case i on p. 1210, newcomers arrive), the threshold
conditions (29.2.5) at `(θ_H, x₂)` and (29.2.4) at `(θ_L, x₁)` give
`[θ_L + β(1 − p)θ_H]f′(x₁) = βpθ_Hf′(x₂)`. -/
theorem exercise_29_1_d_eq2 {p β vu θL θH f₁ f₂ : ℝ}
    (h5 : p * (θH * f₂ + β * vu) + (1 - p) * (β * vu) = vu)
    (h4 : θL * f₁ + β * (p * (β * vu) + (1 - p) * (θH * f₁ + β * vu)) = β * vu) :
    (θL + β * (1 - p) * θH) * f₁ = β * p * θH * f₂ := by
  have e1 : p * θH * f₂ = (1 - β) * vu := by linarith
  have e2 : (θL + β * (1 - p) * θH) * f₁ = β * (1 - β) * vu := by linear_combination h4
  rw [e2]; linear_combination (-β) * e1

/-- LS, Exercise 29.1(d), p. 1257, condition (1) is necessary: if (2) holds with
`x₁ = 2x̂ − x₂ < x₂` and `f′` positive and strictly decreasing, then `β(2p − 1)θ_H > θ_L`. -/
theorem exercise_29_1_d_cond {p β θL θH f₁ f₂ : ℝ} (hβ : 0 < β) (hp : 0 < p) (hθH : 0 < θH)
    (hf₂ : 0 < f₂) (hf : f₂ < f₁) (h2 : (θL + β * (1 - p) * θH) * f₁ = β * p * θH * f₂) :
    θL < β * (2 * p - 1) * θH := by
  have : β * p * θH * f₂ < β * p * θH * f₁ := by
    have : 0 < β * p * θH := by positivity
    nlinarith
  have hf₁ : 0 < f₁ := hf₂.trans hf
  nlinarith

/-- LS, Exercise 29.1(d), p. 1258: under condition (1), with `f′` positive, continuous and
strictly decreasing on `(0, ∞)` and `f′(x) → ∞` as `x → 0⁺` (29.2.1), equation (2) with
`x₁ = 2x̂ − x₂` has exactly one solution `x₂ ∈ (x̂, 2x̂)`. -/
theorem exercise_29_1_d_exists {fp : ℝ → ℝ} (hfc : ContinuousOn fp (Ioi 0))
    (hfa : StrictAntiOn fp (Ioi 0)) (hfpos : ∀ y, 0 < y → 0 < fp y)
    (hinada : Tendsto fp (𝓝[>] 0) atTop) {p β θL θH xh : ℝ} (hβ : 0 < β) (hp1 : p < 1)
    (hθL : 0 < θL) (hθH : 0 < θH) (hxh : 0 < xh) (h1 : θL < β * (2 * p - 1) * θH) :
    ∃! x₂, xh < x₂ ∧ x₂ < 2 * xh ∧
      (θL + β * (1 - p) * θH) * fp (2 * xh - x₂) = β * p * θH * fp x₂ := by
  have hp0 : 0 < p := by nlinarith [mul_pos hβ hθH]
  set K := θL + β * (1 - p) * θH with hK
  have hK0 : 0 < K := by
    have : 0 ≤ β * (1 - p) * θH := mul_nonneg (mul_nonneg hβ.le (by linarith)) hθH.le
    linarith
  set F : ℝ → ℝ := fun x ↦ K * fp (2 * xh - x) - β * p * θH * fp x with hF
  have hFx : F xh < 0 := by
    simp only [hF, show 2 * xh - xh = xh by ring]
    have := hfpos xh hxh
    have : K < β * p * θH := by rw [hK]; linarith
    nlinarith
  -- a point near `2x̂` where `F > 0`
  have hev := (hinada.eventually (eventually_gt_atTop (β * p * θH * fp xh / K))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < xh / 2 by positivity))
  obtain ⟨y, hy, hyI⟩ := hev.exists
  set x' := 2 * xh - y with hx'
  have hx'1 : xh < x' := by rw [hx']; linarith [hyI.2]
  have hx'2 : x' < 2 * xh := by rw [hx']; linarith [hyI.1]
  have hFx' : 0 < F x' := by
    simp only [hF, hx', show 2 * xh - (2 * xh - y) = y by ring]
    rw [div_lt_iff₀ hK0] at hy
    have : fp (2 * xh - y) ≤ fp xh := (hfa.antitoneOn (mem_Ioi.2 hxh)
      (mem_Ioi.2 (by linarith [hyI.2])) (by linarith [hyI.2]))
    have : 0 < β * p * θH := by positivity
    nlinarith
  have hcont : ContinuousOn F (Icc xh x') := by
    refine ContinuousOn.sub (continuousOn_const.mul (hfc.comp (continuousOn_const.sub
      continuousOn_id) fun x hx ↦ mem_Ioi.2 ?_)) (continuousOn_const.mul (hfc.mono fun x hx ↦
        mem_Ioi.2 (hxh.trans_le hx.1)))
    linarith [hx.2]
  obtain ⟨x₂, hxI, hx₂⟩ := intermediate_value_Icc hx'1.le hcont ⟨hFx.le, hFx'.le⟩
  have hne1 : x₂ ≠ xh := fun h ↦ by rw [h] at hx₂; linarith
  have hlt1 : xh < x₂ := lt_of_le_of_ne hxI.1 (Ne.symm hne1)
  have hlt2 : x₂ < 2 * xh := hxI.2.trans_lt hx'2
  have hmono : ∀ a b, xh < a → a < b → b < 2 * xh → F a < F b := by
    intro a b ha hab hb
    simp only [hF]
    have h1' : fp (2 * xh - a) < fp (2 * xh - b) := hfa (mem_Ioi.2 (by linarith))
      (mem_Ioi.2 (by linarith)) (by linarith)
    have h2' : fp b < fp a := hfa (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hab
    have : 0 < β * p * θH := by positivity
    nlinarith
  refine ⟨x₂, ⟨hlt1, hlt2, by simp only [hF] at hx₂; linarith⟩, fun z ⟨hz1, hz2, hz⟩ ↦ ?_⟩
  have hFz : F z = 0 := by simp only [hF]; linarith
  rcases lt_trichotomy z x₂ with h | h | h
  · have := hmono z x₂ hz1 h hlt2; linarith
  · exact h
  · have := hmono x₂ z hlt1 h hz2; linarith

/-- LS, Exercise 29.1(e), p. 1258: starting from the equal distribution `x̂` the planner moves
labour so that from period 1 on the distribution is the stationary one of part (b); the present
value of output as a function of `x₂` (with `x₁ = 2x̂ − x₂`) is
`½[θ_Lf(x₁) + θ_Hf(x̂)] + β/(1 − β){(p/2)[θ_Lf(x₁) + θ_Hf(x₂)] + ((1 − p)/2)[θ_L + θ_H]f(x₁)}`.
Its derivative vanishes iff (2) holds, and is positive at `x₂ = x̂` iff (1) holds. -/
theorem exercise_29_1_e {f fp : ℝ → ℝ} (hf : ∀ y, 0 < y → HasDerivAt f (fp y) y)
    {p β θL θH xh x₂ : ℝ} (hβ1 : β < 1) (hx₁ : 0 < 2 * xh - x₂) (hx₂ : 0 < x₂) :
    HasDerivAt (fun y ↦ (θL * f (2 * xh - y) + θH * f xh) / 2 + β / (1 - β) *
        (p / 2 * (θL * f (2 * xh - y) + θH * f y) +
          (1 - p) / 2 * ((θL + θH) * f (2 * xh - y))))
      ((β * p * θH * fp x₂ - (θL + β * (1 - p) * θH) * fp (2 * xh - x₂)) / (2 * (1 - β))) x₂ ∧
    ((β * p * θH * fp x₂ - (θL + β * (1 - p) * θH) * fp (2 * xh - x₂)) / (2 * (1 - β)) = 0 ↔
      (θL + β * (1 - p) * θH) * fp (2 * xh - x₂) = β * p * θH * fp x₂) ∧
    (0 < fp xh → (0 < (β * p * θH * fp xh - (θL + β * (1 - p) * θH) * fp (2 * xh - xh)) /
      (2 * (1 - β)) ↔ θL < β * (2 * p - 1) * θH)) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, ?_, fun hfx ↦ ?_⟩
  · have hc : HasDerivAt (fun y ↦ f (2 * xh - y)) (fp (2 * xh - x₂) * -1) x₂ :=
      (hf _ hx₁).comp x₂ (((hasDerivAt_id' x₂).const_sub (2 * xh)).congr_deriv (by ring))
    have h := (((hc.const_mul θL).add_const (θH * f xh)).div_const 2).add
      ((((hc.const_mul θL).add ((hf x₂ hx₂).const_mul θH)).const_mul (p / 2)).add
        ((hc.const_mul (θL + θH)).const_mul ((1 - p) / 2)) |>.const_mul (β / (1 - β)))
    refine h.congr_deriv ?_
    field_simp
    ring
  · rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (by positivity)
    · intro h; left; linarith
  · rw [show 2 * xh - xh = xh by ring, lt_div_iff₀ (by positivity), zero_mul]
    constructor
    · intro h
      have : 0 < (β * p * θH - (θL + β * (1 - p) * θH)) * fp xh := by linarith
      have := (pos_iff_pos_of_mul_pos this).2 hfx
      linarith
    · intro h
      have : 0 < β * p * θH - (θL + β * (1 - p) * θH) := by linarith
      nlinarith

/-! ### Exercise 29.2 -/

/-- LS, Exercise 29.2(a), p. 1258: with death probability `μ`, the worker's problem is McCall's
with discount `β̂ = β(1 − μ)` and `c = b`: the value of holding a wage (offer) `w` is
`v(w) = max{w/(1 − β̂), b + β̂∫v dF}` (LS Chapter 6's `mcVal`, (6.3.1)), of reservation form:
work iff `w ≥ w̄` (6.3.2). An employed worker at an accepted wage `w ≥ w̄` faces the same
comparison every period and never quits. -/
theorem exercise_29_2_a {F : Measure ℝ} [IsProbabilityMeasure F] (hi : Integrable id F)
    (b : ℝ) {β μ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∃ hb0 : 0 ≤ β * (1 - μ), ∃ hb1 : β * (1 - μ) < 1,
      (∀ w, LS.SearchUnemployment.mcVal F hi b hb0 hb1 w = max (w / (1 - β * (1 - μ)))
        (b + β * (1 - μ) * ∫ x, LS.SearchUnemployment.mcVal F hi b hb0 hb1 x ∂F)) ∧
      ∀ w ≥ SargentStachurski.AdditionalApplications.wstar F hi b hb0 hb1,
        LS.SearchUnemployment.mcVal F hi b hb0 hb1 w = w / (1 - β * (1 - μ)) := by
  have hb0 : 0 ≤ β * (1 - μ) := mul_nonneg hβ0 (by linarith)
  have hb1 : β * (1 - μ) < 1 := by nlinarith
  exact ⟨hb0, hb1, LS.SearchUnemployment.eq_6_3_1 hi b hb0 hb1,
    (LS.SearchUnemployment.eq_6_3_2 hi b hb0 hb1).2⟩

/-- LS, Exercise 29.2(b), p. 1259: the McCall reservation wage is nondecreasing in the discount
factor; hence a higher death probability `μ` (a lower `β(1 − μ)`) does not raise, and in general
lowers, the unemployed worker's reservation wage. -/
theorem exercise_29_2_b {F : Measure ℝ} [IsProbabilityMeasure F] (hi : Integrable id F)
    (b : ℝ) {β₁ β₂ : ℝ} (h0 : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (h1 : β₂ < 1) :
    SargentStachurski.AdditionalApplications.wstar F hi b h0 (h12.trans_lt h1) ≤
      SargentStachurski.AdditionalApplications.wstar F hi b (h0.trans h12) h1 := by
  set w₁ := SargentStachurski.AdditionalApplications.wstar F hi b h0 (h12.trans_lt h1)
  set w₂ := SargentStachurski.AdditionalApplications.wstar F hi b (h0.trans h12) h1
  have e1 := LS.SearchUnemployment.eq_6_3_3 hi b h0 (h12.trans_lt h1)
  have e2 := LS.SearchUnemployment.eq_6_3_3 hi b (h0.trans h12) h1
  have hI : ∀ w, 0 ≤ ∫ x, max (x - w) 0 ∂F :=
    fun w ↦ integral_nonneg fun x ↦ le_max_right _ _
  have hk : β₁ / (1 - β₁) ≤ β₂ / (1 - β₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  by_contra hcon
  have hlt : w₂ < w₁ := not_le.1 hcon
  have hmono : ∫ x, max (x - w₁) 0 ∂F ≤ ∫ x, max (x - w₂) 0 ∂F :=
    integral_mono (LS.SearchUnemployment.mc_integrable_posPart hi _)
      (LS.SearchUnemployment.mc_integrable_posPart hi _) fun x ↦
        max_le_max (by linarith) le_rfl
  have h2 : β₁ / (1 - β₁) * ∫ x, max (x - w₁) 0 ∂F ≤ β₂ / (1 - β₂) * ∫ x, max (x - w₂) 0 ∂F :=
    mul_le_mul hk hmono (hI _) (div_nonneg (h0.trans h12) (by linarith))
  linarith

/-- LS, Exercise 29.2(c), p. 1259: unemployed workers who draw below `w̄` stay unemployed, the
survivors are `1 − μ` and entrants `μ` are unemployed: `U′ = μ + (1 − μ)F(w̄)U`. The steady-state
unemployment rate is `u = μ/(1 − (1 − μ)F(w̄))`, increasing in `F(w̄)` (so in `w̄`). -/
theorem exercise_29_2_c {μ Fw U : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hF1 : Fw ≤ 1) :
    (U = μ + (1 - μ) * Fw * U ↔ U = μ / (1 - (1 - μ) * Fw)) ∧
      ∀ Fw', Fw ≤ Fw' → Fw' ≤ 1 → μ / (1 - (1 - μ) * Fw) ≤ μ / (1 - (1 - μ) * Fw') := by
  have hden : ∀ G, G ≤ 1 → 0 < 1 - (1 - μ) * G := fun G hG ↦ by nlinarith
  refine ⟨?_, fun Fw' h h' ↦ ?_⟩
  · rw [eq_div_iff (hden Fw hF1).ne']
    constructor <;> intro h <;> linarith
  · exact div_le_div_of_nonneg_left hμ0.le (hden Fw' h') (by nlinarith)

/-- The continuation value of Exercise 29.2(d) (expected over the next state), given the outside
value `Q` of drawing a new wage, boom premium `z` and discount `b = β(1 − μ)`. -/
noncomputable def ex292e (b z Q w : ℝ) : ℝ :=
  if w ≤ (1 - b) * Q - z then Q
  else if w ≤ (1 - b) * Q - b * z / 2 then (w + z + Q) / (2 - b) else (w + z / 2) / (1 - b)

/-- LS, Exercise 29.2(d), p. 1259: with i.i.d. booms (income `w + z`) and recessions (income
`w`), the expected value `e(w)` of holding wage `w` solves
`e = ½[max{w + z + be, Q} + max{w + be, Q}]` (`b = β(1 − μ)`, `Q` the value of drawing) uniquely,
by the explicit `ex292e`. The reservation wages are `w_B = (1 − b)Q − z < w_R = (1 − b)Q − bz/2`:
a worker with `w ∈ [w_B, w_R)` works in booms and quits in recessions. -/
theorem exercise_29_2_d {b z Q : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hz : 0 < z) :
    (1 - b) * Q - z < (1 - b) * Q - b * z / 2 ∧
    (∀ w, ex292e b z Q w = (max (w + z + b * ex292e b z Q w) Q +
      max (w + b * ex292e b z Q w) Q) / 2) ∧
    (∀ w e, e = (max (w + z + b * e) Q + max (w + b * e) Q) / 2 → e = ex292e b z Q w) ∧
    ∀ w, (1 - b) * Q - z ≤ w → w < (1 - b) * Q - b * z / 2 →
      Q ≤ w + z + b * ex292e b z Q w ∧ w + b * ex292e b z Q w < Q := by
  have h1b : 0 < 1 - b := by linarith
  have h2b : 0 < 2 - b := by linarith
  have hfix : ∀ w, ex292e b z Q w = (max (w + z + b * ex292e b z Q w) Q +
      max (w + b * ex292e b z Q w) Q) / 2 := by
    intro w
    simp only [ex292e]
    split_ifs with h1 h2
    · rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]; ring
    · have e1 : Q ≤ w + z + b * ((w + z + Q) / (2 - b)) := by
        rw [← sub_nonneg]
        have : w + z + b * ((w + z + Q) / (2 - b)) - Q = 2 * (w - ((1 - b) * Q - z)) / (2 - b) := by
          field_simp; ring
        rw [this]; exact div_nonneg (by linarith) h2b.le
      have e2 : w + b * ((w + z + Q) / (2 - b)) ≤ Q := by
        rw [← sub_nonneg]
        have : Q - (w + b * ((w + z + Q) / (2 - b))) =
            2 * ((1 - b) * Q - b * z / 2 - w) / (2 - b) := by field_simp; ring
        rw [this]; exact div_nonneg (by linarith) h2b.le
      rw [max_eq_left e1, max_eq_right e2]
      field_simp; ring
    · have e1 : Q ≤ w + b * ((w + z / 2) / (1 - b)) := by
        rw [← sub_nonneg]
        have : w + b * ((w + z / 2) / (1 - b)) - Q = (w - ((1 - b) * Q - b * z / 2)) / (1 - b) := by
          field_simp; ring
        rw [this]; exact div_nonneg (by linarith) h1b.le
      rw [max_eq_left (by linarith), max_eq_left e1]
      field_simp; ring
  refine ⟨by nlinarith, hfix, fun w e he ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
  · -- uniqueness: the map is a `b`-contraction
    set e' := ex292e b z Q w
    have he' := hfix w
    have hd : |e - e'| ≤ b * |e - e'| := by
      have a1 := abs_max_sub_max_le_abs (w + z + b * e) (w + z + b * e') Q
      have a2 := abs_max_sub_max_le_abs (w + b * e) (w + b * e') Q
      have r1 : |w + z + b * e - (w + z + b * e')| = b * |e - e'| := by
        rw [show w + z + b * e - (w + z + b * e') = b * (e - e') by ring, abs_mul,
          abs_of_nonneg hb0]
      have r2 : |w + b * e - (w + b * e')| = b * |e - e'| := by
        rw [show w + b * e - (w + b * e') = b * (e - e') by ring, abs_mul, abs_of_nonneg hb0]
      rw [r1] at a1; rw [r2] at a2
      have key : e - e' = ((max (w + z + b * e) Q - max (w + z + b * e') Q) +
          (max (w + b * e) Q - max (w + b * e') Q)) / 2 := by linarith
      conv_lhs => rw [key, abs_div, abs_two]
      have := abs_add_le (max (w + z + b * e) Q - max (w + z + b * e') Q)
        (max (w + b * e) Q - max (w + b * e') Q)
      linarith
    have : |e - e'| = 0 := by nlinarith [abs_nonneg (e - e')]
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  · simp only [ex292e]
    split_ifs with h1 h2
    · have h' : w = (1 - b) * Q - z := le_antisymm h1 hw1
      constructor <;> nlinarith
    · constructor
      · rw [← sub_nonneg]
        have : w + z + b * ((w + z + Q) / (2 - b)) - Q = 2 * (w - ((1 - b) * Q - z)) / (2 - b) := by
          field_simp; ring
        rw [this]; exact div_nonneg (by linarith) h2b.le
      · rw [← sub_pos]
        have : Q - (w + b * ((w + z + Q) / (2 - b))) =
            2 * ((1 - b) * Q - b * z / 2 - w) / (2 - b) := by field_simp; ring
        rw [this]; exact div_pos (by linarith) h2b
    · exact absurd hw2.le h2

/-- LS, Exercise 29.2(e), p. 1259: the law of motion of the fractions employed at
`w ∈ [w_B, w_R)` (`G`), unemployed (`U`) and employed at `w ≥ w_R` (`E`), when next period is a
boom or a recession (`Fb = F(w_B)`, `Fr = F(w_R)`). It preserves the population. -/
theorem exercise_29_2_e {μ Fb Fr G U E : ℝ} (h : G + U + E = 1) :
    -- boom next period
    (1 - μ) * (G + U * (Fr - Fb)) + (μ + (1 - μ) * U * Fb) + (1 - μ) * (E + U * (1 - Fr)) = 1 ∧
    -- recession next period
    0 + (μ + (1 - μ) * (U * Fr + G)) + (1 - μ) * (E + U * (1 - Fr)) = 1 := by
  constructor <;> linear_combination (1 - μ) * h

/-! ### Exercise 29.3 -/

/-- LS, Exercise 29.3(b), p. 1260: two draws in booms raise the value of searching. For an
increasing continuation value `e` (integrable as needed), the value of the best of two draws is at
least that of one: `∫e(max{w₁, w₂}) d(F ⊗ F) ≥ ∫e dF`, so `Q_B ≥ Q_R`. -/
theorem exercise_29_3_b_Q {F : Measure ℝ} [IsProbabilityMeasure F] {e : ℝ → ℝ}
    (he : Monotone e) (hi2 : Integrable (fun w : ℝ × ℝ ↦ e (max w.1 w.2)) (F.prod F))
    (hi1 : Integrable e F) : ∫ w, e w ∂F ≤ ∫ w : ℝ × ℝ, e (max w.1 w.2) ∂(F.prod F) := by
  have h1 : ∫ w : ℝ × ℝ, e w.1 ∂(F.prod F) = ∫ w, e w ∂F := by
    rw [integral_fun_fst]; simp
  rw [← h1]
  refine integral_mono ?_ hi2 fun w ↦ he (le_max_left _ _)
  have := hi1.comp_fst (ν := F)
  exact this

/-- LS, Exercise 29.3(a)-(b), p. 1260: with outside values `Q_R < Q_B` and the expected
continuation `e = ½[max{w + be, Q_B} + max{w + be, Q_R}]`, the reservation wages are
`w_R = Q_R − b(Q_B + Q_R)/2 < w_B = (1 − b)Q_B`, and a worker with `w ∈ [w_R, w_B)` works in
recessions but quits in booms (continuation values `(Q_B + Q_R)/2` below `w_R` and
`(Q_B + w)/(2 − b)` on `[w_R, w_B]`). -/
theorem exercise_29_3_b {b QB QR : ℝ} (hb1 : b < 1) (hQ : QR < QB) :
    QR - b * (QB + QR) / 2 < (1 - b) * QB ∧
    (∀ w, QR - b * (QB + QR) / 2 ≤ w → w ≤ (1 - b) * QB →
      (QB + w) / (2 - b) = (max (w + b * ((QB + w) / (2 - b))) QB +
        max (w + b * ((QB + w) / (2 - b))) QR) / 2 ∧
      QR ≤ w + b * ((QB + w) / (2 - b)) ∧ w + b * ((QB + w) / (2 - b)) ≤ QB) ∧
    ∀ w, w ≤ QR - b * (QB + QR) / 2 →
      (QB + QR) / 2 =
        (max (w + b * ((QB + QR) / 2)) QB + max (w + b * ((QB + QR) / 2)) QR) / 2 := by
  have h2b : 0 < 2 - b := by linarith
  refine ⟨by nlinarith, fun w hw1 hw2 ↦ ?_, fun w hw ↦ ?_⟩
  · have e1 : QR ≤ w + b * ((QB + w) / (2 - b)) := by
      rw [← sub_nonneg]
      have : w + b * ((QB + w) / (2 - b)) - QR =
          (2 * w + b * QB - (2 - b) * QR) / (2 - b) := by field_simp; ring
      rw [this]; refine div_nonneg ?_ h2b.le; nlinarith
    have e2 : w + b * ((QB + w) / (2 - b)) ≤ QB := by
      rw [← sub_nonneg]
      have : QB - (w + b * ((QB + w) / (2 - b))) = 2 * ((1 - b) * QB - w) / (2 - b) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) h2b.le
    refine ⟨?_, e1, e2⟩
    rw [max_eq_right e2, max_eq_left e1]
    field_simp; ring
  · rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]

/-! ### Exercise 29.4 -/

/-- LS, Exercise 29.4(a), p. 1261: in skill market `i` (output `hᵢ`, vacancy cost `chᵢ`, benefit
`b > 0`), the tightness condition (29.3.14) divided by `hᵢ` reads
`1 − b/hᵢ = (r + s + φθq(θ))c/((1 − φ)q(θ))`; with Cobb–Douglas matching, a higher skill level
gives strictly higher tightness and strictly lower unemployment `u = s/(s + Aθ^{1−α})`. -/
theorem exercise_29_4_a {A α r s φ c b h h' θ θ' : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hrs : 0 < r + s) (hs : 0 < s) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hb : 0 < b)
    (hh : 0 < h) (hhh' : h < h') (hθ : 0 < θ) (hθ' : 0 < θ')
    (he : 1 - b / h = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (he' : 1 - b / h' = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) :
    θ < θ' ∧ s / (s + A * θ' ^ (1 - α)) < s / (s + A * θ ^ (1 - α)) := by
  have hlt : 1 - b / h < 1 - b / h' := by
    have : b / h' < b / h := div_lt_div_of_pos_left hb hh hhh'
    linarith
  have hθθ' : θ < θ' := mp_theta_mono_y (z := 0) hA hα0 hrs hc hφ0 hφ1 hθ hθ' hlt
    (by rw [sub_zero]; exact he) (by rw [sub_zero]; exact he')
  refine ⟨hθθ', ?_⟩
  have : θ ^ (1 - α) < θ' ^ (1 - α) := Real.rpow_lt_rpow hθ.le hθθ' (by linarith)
  have hp := Real.rpow_pos_of_pos hθ (1 - α)
  exact div_lt_div_of_pos_left hs (by positivity) (by nlinarith)

/-- LS, Exercise 29.4(c), p. 1261: if benefits are proportional to productivity, `b = ρhᵢ`, the
tightness condition `1 − ρ = …` does not involve `hᵢ`, so (by uniqueness) tightness and
unemployment are the same in every skill market. -/
theorem exercise_29_4_c {A α r s φ c ρ θ θ' : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hθ : 0 < θ) (hθ' : 0 < θ')
    (he : 1 - ρ = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (he' : 1 - ρ = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) : θ = θ' := by
  rw [mp_cd_rhs hA hφ1 hθ] at he
  rw [mp_cd_rhs hA hφ1 hθ'] at he'
  exact (mp_cd_strictMono hA hα0 hrs hφ0 hφ1 hc).injOn (mem_Ici.2 hθ.le) (mem_Ici.2 hθ'.le)
    (he.symm.trans he')

end LS.SearchMatchingLotteries
