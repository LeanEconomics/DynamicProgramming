/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Exercises2

/-!
# Exercises 6.8–6.10, 6.12 and 6.23: wage growth, finite horizons, financial income and a
career ladder (LS, pp. 209–212, 219)

* Linear acceptance values. When accepting `w` is worth `a·w` (`a > 0`), the problem is McCall's
  for the offer law of `a(1 − β)w` (`exScale`): `v(w) = max{a w, h}` solves
  `v(w) = max{a w, c + β∫v dF}` (`ex_lin_bellman`), and the reservation wage `w̄ₐ` is the unique
  root of `(1 − β)w − c/a = β∫(x − w)⁺ dF` (`ex_lin_reservation_iff`). For `c > 0` it is
  strictly decreasing in `a` (`ex_lin_antitone`); for `c = 0` it does not depend on `a`
  (`ex_lin_const`).
* Exercise 6.8: wage growth `φ` makes accepting `w` worth `w/(1 − βφ)` (`exercise_6_8_accept`);
  the Bellman equation (`exercise_6_8`); a higher growth rate gives a strictly smaller reservation
  wage when `c > 0` (`exercise_6_8_mono`).
* Exercise 6.23: with promotions `w ↦ γw` at rate `α`, the employed value is `κw`,
  `κ = 1/(1 − β(1 − α) − βαγ)` (`exercise_6_23_a`), the only solution of linear growth
  (`exercise_6_23_a_unique`); the unemployed worker's Bellman equation and reservation wage
  (`exercise_6_23_b`, `exercise_6_23_c`).
* Exercise 6.9: two periods: reservation wages `w̄₂ = c` and
  `w̄₁ = (c + β∫max{w, c} dF)/(1 + β) ≥ w̄₂` (`exercise_6_9`).
* Exercise 6.10: `T + 1` periods; with `k` periods to go after the current one the value of
  rejecting is `R₀ = c`, `R_{k+1} = c + β∫max{aₖw, Rₖ} dF`, `aₖ = ∑_{j ≤ k} βʲ`, and
  `w̄ₖ = Rₖ/aₖ` (`ex610R`). Under a mean-preserving spread (book's (i) and (iii)) the spread
  distribution gives a weakly higher reservation wage at every date (`exercise_6_10_b`); with
  `c = 0` the two coincide at `T` and `T − 1` (`exercise_6_10_a`); with `c > 0` they can differ
  at `T − 1` (`exercise_6_10_c`).
* Exercise 6.12: with financial income `ε` the continuation value is the fixed point of a
  `β`-contraction (`ex612_contracting`), and the policy is a reservation wage
  `w̄(ε) = (1 − β)(c + (1 − φ)ε + βQ) − βφEε`, strictly increasing in `ε` (`exercise_6_12`).

Departures. Exercise 6.8's "smaller reservation wage" needs `c > 0`: with `c = 0` the reservation
wage does not depend on the growth rate (`ex_lin_const`). Exercise 6.10(b)'s "higher" is weak
(degenerate case: offers above all reservation wages), and 6.10(c)'s "no longer holds" is shown
by an explicit mean-preserving spread with a strictly higher reservation wage at `T − 1`.
Exercise 6.9's "decreases" is weak (it is an equality when offers never exceed `c`).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (hstar wstar)

/-! ## Linear acceptance values -/

/-- The law of `s·w` when `w ∼ φ`. -/
noncomputable abbrev exScale (φ : Measure ℝ) (s : ℝ) : Measure ℝ := φ.map fun x => s * x

theorem exScale_measurable (s : ℝ) : Measurable fun x : ℝ => s * x := measurable_const.mul
  measurable_id

theorem exScale_integral {φ : Measure ℝ} {s : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(exScale φ s) = ∫ x, f (s * x) ∂φ :=
  integral_map (exScale_measurable s).aemeasurable hf.aestronglyMeasurable

theorem exScale_integrable {φ : Measure ℝ} (hi : Integrable id φ) (s : ℝ) :
    Integrable id (exScale φ s) :=
  (integrable_map_measure aestronglyMeasurable_id (exScale_measurable s).aemeasurable).2
    (hi.const_mul s)

/-- The value `v(w) = max{a w, h}` for an acceptance value `a w`. -/
noncomputable def exLinVal (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (a c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) : ℝ :=
  mcVal (exScale φ (a * (1 - β))) (exScale_integrable hi _) c hβ0 hβ1 (a * (1 - β) * w)

/-- The reservation wage `w̄ₐ` for an acceptance value `a w`. -/
noncomputable def exLinRes (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (a c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ℝ :=
  wstar (exScale φ (a * (1 - β))) (exScale_integrable hi _) c hβ0 hβ1 / (a * (1 - β))

theorem ex_lin_val_eq {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {a : ℝ}
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    exLinVal φ hi a c hβ0 hβ1 w =
      max (a * w) (hstar (exScale φ (a * (1 - β))) (exScale_integrable hi _) c hβ0 hβ1) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [exLinVal, mcVal]
  congr 1
  field_simp

/-- Linear acceptance values: `v(w) = max{a w, c + β∫v dF}`. -/
theorem ex_lin_bellman {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (a c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    exLinVal φ hi a c hβ0 hβ1 w = max (a * w) (c + β * ∫ x, exLinVal φ hi a c hβ0 hβ1 x ∂φ) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [exLinVal, eq_6_3_1 _ c hβ0 hβ1, exScale_integral (f := mcVal _ _ c hβ0 hβ1)
    ((continuous_id.div_const _).max continuous_const).measurable]
  congr 1
  field_simp

/-- Linear acceptance values: for `a > 0` the reservation wage is the unique root of
`(1 − β)w − c/a = β∫(x − w)⁺ dF`. -/
theorem ex_lin_reservation_iff {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {a : ℝ} (ha : 0 < a) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    (1 - β) * w - c / a = β * ∫ x, max (x - w) 0 ∂φ ↔ w = exLinRes φ hi a c hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hs : 0 < a * (1 - β) := mul_pos ha hp
  have key := mc_eq_6_3_3_iff (exScale_integrable hi (a * (1 - β))) c hβ0 hβ1 (a * (1 - β) * w)
  rw [exScale_integral (f := fun x => max (x - a * (1 - β) * w) 0)
    ((measurable_id.sub_const _).max measurable_const)] at key
  have hpt : ∀ x, max (a * (1 - β) * x - a * (1 - β) * w) 0 = a * (1 - β) * max (x - w) 0 :=
    fun x => by rw [← mul_sub, mul_max_of_nonneg _ _ hs.le, mul_zero]
  simp_rw [hpt] at key
  rw [integral_const_mul] at key
  set I := ∫ x, max (x - w) 0 ∂φ
  have e2 : β / (1 - β) * (a * (1 - β) * I) = a * β * I := by field_simp
  rw [e2] at key
  have e1 : (1 - β) * w - c / a = β * I ↔ a * (1 - β) * w - c = a * β * I := by
    rw [← mul_right_inj' ha.ne']
    have : a * ((1 - β) * w - c / a) = a * (1 - β) * w - c := by field_simp
    rw [this, ← mul_assoc]
  rw [e1, key, exLinRes, eq_div_iff hs.ne', mul_comm w]

theorem ex_lin_root {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {a : ℝ}
    (ha : 0 < a) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - β) * exLinRes φ hi a c hβ0 hβ1 - c / a =
      β * ∫ x, max (x - exLinRes φ hi a c hβ0 hβ1) 0 ∂φ :=
  (ex_lin_reservation_iff hi ha c hβ0 hβ1 _).2 rfl

/-- Linear acceptance values: for `c > 0` the reservation wage is strictly decreasing in `a`. -/
theorem ex_lin_antitone {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {a₁ a₂ : ℝ} (ha₂ : 0 < a₂)
    (ha : a₂ < a₁) : exLinRes φ hi a₁ c hβ0 hβ1 < exLinRes φ hi a₂ c hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have e₁ := ex_lin_root hi (ha₂.trans ha) c hβ0 hβ1
  have e₂ := ex_lin_root hi ha₂ c hβ0 hβ1
  have hca : c / a₁ < c / a₂ := div_lt_div_of_pos_left hc ha₂ ha
  by_contra hle
  have hle' := not_lt.1 hle
  have hI : ∫ x, max (x - exLinRes φ hi a₁ c hβ0 hβ1) 0 ∂φ ≤
      ∫ x, max (x - exLinRes φ hi a₂ c hβ0 hβ1) 0 ∂φ :=
    integral_mono (mc_integrable_posPart hi _) (mc_integrable_posPart hi _) fun x =>
      max_le_max (by linarith) le_rfl
  nlinarith [mul_le_mul_of_nonneg_left hI hβ0, mul_le_mul_of_nonneg_left hle' hp.le]

/-- Linear acceptance values: for `c = 0` the reservation wage does not depend on `a`. -/
theorem ex_lin_const {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    exLinRes φ hi a₁ 0 hβ0 hβ1 = exLinRes φ hi a₂ 0 hβ0 hβ1 := by
  refine (ex_lin_reservation_iff hi ha₂ 0 hβ0 hβ1 _).1 ?_
  have := ex_lin_root hi ha₁ 0 hβ0 hβ1
  rw [zero_div] at this ⊢
  exact this

/-! ## Exercise 6.8 -/

/-- LS, Exercise 6.8, p. 209: with wages growing at rate `φ` on the job, `0 ≤ βφ < 1`, accepting
`w` is worth `∑ βᵗφᵗw = w/(1 − βφ)`. -/
theorem exercise_6_8_accept {β φg : ℝ} (h0 : 0 ≤ β * φg) (h1 : β * φg < 1) (w : ℝ) :
    ∑' t : ℕ, β ^ t * (φg ^ t * w) = w / (1 - β * φg) := by
  have : ∀ t : ℕ, β ^ t * (φg ^ t * w) = (β * φg) ^ t * w := fun t => by rw [mul_pow]; ring
  simp_rw [this]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, div_eq_inv_mul]

/-- LS, Exercise 6.8, p. 209: the Bellman equation `v(w) = max{w/(1 − βφ), c + β∫v dF}`, solved
by `v(w) = max{w/(1 − βφ), h}` with reservation wage `w̄(φ) = exLinRes (1/(1 − βφ))`. -/
theorem exercise_6_8 {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β φg : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    exLinVal φ hi (1 / (1 - β * φg)) c hβ0 hβ1 w = max (w / (1 - β * φg))
      (c + β * ∫ x, exLinVal φ hi (1 / (1 - β * φg)) c hβ0 hβ1 x ∂φ) := by
  rw [ex_lin_bellman hi _ c hβ0 hβ1 w, one_div_mul_eq_div]

/-- LS, Exercise 6.8, p. 210: if `φ₁ > φ₂` with `βφ₁ < 1` and `c > 0`, the economy with the
higher wage growth has the strictly smaller reservation wage. -/
theorem exercise_6_8_mono {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {c : ℝ}
    (hc : 0 < c) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {φ₁ φ₂ : ℝ} (hφ : φ₂ < φ₁)
    (h1 : β * φ₁ < 1) :
    exLinRes φ hi (1 / (1 - β * φ₁)) c hβ0.le hβ1 <
      exLinRes φ hi (1 / (1 - β * φ₂)) c hβ0.le hβ1 := by
  have h2 : β * φ₂ < β * φ₁ := mul_lt_mul_of_pos_left hφ hβ0
  refine ex_lin_antitone hi hc hβ0.le hβ1 (by have := sub_pos.2 (h2.trans h1); positivity) ?_
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-! ## Exercise 6.23 -/

/-- LS, Exercise 6.23(a), p. 219: with promotion `w ↦ γw` at rate `α` and
`ρ = β(1 − α + αγ) < 1`, the employed value `E(w) = κw`, `κ = 1/(1 − β(1 − α) − βαγ)`, solves
`E(w) = w + β[αE(γw) + (1 − α)E(w)]`. -/
theorem exercise_6_23_a {β α γ : ℝ} (hρ : β * (1 - α + α * γ) < 1) (w : ℝ) :
    let κ := 1 / (1 - β * (1 - α) - β * α * γ)
    κ * w = w + β * (α * (κ * (γ * w)) + (1 - α) * (κ * w)) := by
  intro κ
  have hD : 1 - β * (1 - α) - β * α * γ ≠ 0 := by nlinarith
  simp only [κ]
  field_simp
  ring

/-- LS, Exercise 6.23(a), p. 219: the employed value is the only solution with
`|E(w)| ≤ K|w|`, for `0 ≤ α ≤ 1`, `γ > 0`, `0 ≤ β`. -/
theorem exercise_6_23_a_unique {β α γ : ℝ} (hβ0 : 0 ≤ β) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hγ : 0 < γ) (hρ : β * (1 - α + α * γ) < 1) {E₁ E₂ : ℝ → ℝ} {K : ℝ}
    (h₁ : ∀ w, E₁ w = w + β * (α * E₁ (γ * w) + (1 - α) * E₁ w))
    (h₂ : ∀ w, E₂ w = w + β * (α * E₂ (γ * w) + (1 - α) * E₂ w))
    (hK : ∀ w, |E₁ w - E₂ w| ≤ K * |w|) : E₁ = E₂ := by
  set ρ := β * (1 - α + α * γ) with hρdef
  have hρ0 : 0 ≤ ρ := mul_nonneg hβ0 (by nlinarith)
  have hstep : ∀ n : ℕ, ∀ w, |E₁ w - E₂ w| ≤ ρ ^ n * K * |w| := by
    intro n
    induction n with
    | zero => simpa using hK
    | succ n ih =>
      intro w
      have hd : E₁ w - E₂ w = β * (α * (E₁ (γ * w) - E₂ (γ * w)) + (1 - α) * (E₁ w - E₂ w)) := by
        linear_combination h₁ w - h₂ w
      rw [hd, abs_mul, abs_of_nonneg hβ0]
      have t1 : |α * (E₁ (γ * w) - E₂ (γ * w))| ≤ α * (ρ ^ n * K * (γ * |w|)) := by
        rw [abs_mul, abs_of_nonneg hα0]
        refine mul_le_mul_of_nonneg_left ?_ hα0
        have := ih (γ * w)
        rwa [abs_mul, abs_of_pos hγ] at this
      have t2 : |(1 - α) * (E₁ w - E₂ w)| ≤ (1 - α) * (ρ ^ n * K * |w|) := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (ih w) (by linarith)
      calc β * |α * (E₁ (γ * w) - E₂ (γ * w)) + (1 - α) * (E₁ w - E₂ w)|
          ≤ β * (α * (ρ ^ n * K * (γ * |w|)) + (1 - α) * (ρ ^ n * K * |w|)) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add t1 t2)) hβ0
        _ = ρ ^ (n + 1) * K * |w| := by rw [hρdef, pow_succ]; ring
  funext w
  have hlim : Tendsto (fun n : ℕ => ρ ^ n * K * |w|) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).mul_const (K * |w|)
    simpa [mul_assoc] using this
  have : |E₁ w - E₂ w| ≤ 0 := ge_of_tendsto' hlim fun n => hstep n w
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- LS, Exercise 6.23(b), p. 219: an unemployed worker's Bellman equation
`v(w) = max{κw, c + β∫v dF}`, solved by `v(w) = max{κw, h}`. -/
theorem exercise_6_23_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β α γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    let κ := 1 / (1 - β * (1 - α) - β * α * γ)
    exLinVal φ hi κ c hβ0 hβ1 w = max (κ * w) (c + β * ∫ x, exLinVal φ hi κ c hβ0 hβ1 x ∂φ) :=
  ex_lin_bellman hi _ c hβ0 hβ1 w

/-- LS, Exercise 6.23(c), p. 219: an unemployed worker accepts `w` iff `w ≥ w̄`, where `w̄`
solves `(1 − β)w̄ − c/κ = β∫(x − w̄)⁺ dF`; a previously employed worker has no decision (6.23(d)):
quits are not available and his wage only rises. Better promotion prospects (larger `κ`) lower
`w̄` when `c > 0`. -/
theorem exercise_6_23_c {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {c : ℝ}
    {β α γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 < 1 - β * (1 - α) - β * α * γ) (w : ℝ) :
    let κ := 1 / (1 - β * (1 - α) - β * α * γ)
    (hstar (exScale φ (κ * (1 - β))) (exScale_integrable hi _) c hβ0 hβ1 ≤ κ * w ↔
      exLinRes φ hi κ c hβ0 hβ1 ≤ w) := by
  intro κ
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hk : 0 < κ := by positivity
  rw [exLinRes, wstar, div_le_iff₀ (mul_pos hk hp)]
  constructor <;> intro h <;> nlinarith

/-! ## Exercise 6.9 -/

/-- LS, Exercise 6.9, p. 210: in the last period the worker accepts iff `w ≥ w̄₂ = c`; in the
first, accepting `w` is worth `(1 + β)w` and rejecting `c + β∫max{w′, c} dF`, so she accepts iff
`w ≥ w̄₁ = (c + β∫max{w′, c} dF)/(1 + β)`; and `w̄₁ ≥ w̄₂`: the reservation wage decreases. -/
theorem exercise_6_9 {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) :
    let wb₁ := (c + β * ∫ x, max x c ∂φ) / (1 + β)
    (∀ w, c ≤ w ↔ c ≤ w) ∧ (∀ w, c + β * ∫ x, max x c ∂φ ≤ (1 + β) * w ↔ wb₁ ≤ w) ∧
      c ≤ wb₁ := by
  intro wb₁
  have hb : 0 < 1 + β := by linarith
  refine ⟨fun _ => Iff.rfl, fun w => ?_, ?_⟩
  · rw [div_le_iff₀ hb, mul_comm w (1 + β)]
  · have : c ≤ ∫ x, max x c ∂φ := by
      have := integral_mono (integrable_const c) (hi.sup (integrable_const c))
        fun x => le_max_right x c
      simpa using this
    rw [le_div_iff₀ hb]
    nlinarith

/-! ## Exercise 6.10 -/

/-- The annuity factor `aₖ = ∑_{j ≤ k} βʲ`. -/
noncomputable def ex610a (β : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), β ^ j

/-- Exercise 6.10: the value `Rₖ` of rejecting with `k` periods to go after the current one:
`R₀ = c`, `R_{k+1} = c + β∫max{aₖw, Rₖ} dF`. -/
noncomputable def ex610R (φ : Measure ℝ) (c β : ℝ) : ℕ → ℝ
  | 0 => c
  | k + 1 => c + β * ∫ x, max (ex610a β k * x) (ex610R φ c β k) ∂φ

theorem ex610a_pos {β : ℝ} (hβ0 : 0 ≤ β) (k : ℕ) : 0 < ex610a β k := by
  rw [ex610a, Finset.sum_range_succ']
  simp only [pow_zero]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => pow_nonneg hβ0 _) one_pos

/-- The book's mean-preserving spread (i) and (iii) on `[0, B]` gives equal means and
`∫ max{x, w} dF₁ ≤ ∫ max{x, w} dF₂` for every `w`, `F₂` the spread. -/
theorem ex_mps_max_le {φ₁ φ₂ : Measure ℝ} [IsProbabilityMeasure φ₁] [IsProbabilityMeasure φ₂]
    (hi₁ : Integrable id φ₁) (hi₂ : Integrable id φ₂) {B : ℝ} (hB0 : 0 ≤ B)
    (hB₁ : ∀ᵐ x ∂φ₁, x ∈ Icc 0 B) (hB₂ : ∀ᵐ x ∂φ₂, x ∈ Icc 0 B)
    (hM : IsMPSCdf (lsCdf φ₁) (lsCdf φ₂) B) :
    ∫ x, x ∂φ₁ = ∫ x, x ∂φ₂ ∧ ∀ w, ∫ x, max x w ∂φ₁ ≤ ∫ x, max x w ∂φ₂ := by
  have hn₁ : ∀ᵐ x ∂φ₁, 0 ≤ x := by filter_upwards [hB₁] with x hx using hx.1
  have hn₂ : ∀ᵐ x ∂φ₂, 0 ≤ x := by filter_upwards [hB₂] with x hx using hx.1
  have hE : ∫ x, x ∂φ₁ = ∫ x, x ∂φ₂ := by
    have h1 := (eq_6_2_2 hB0 hB₁).2
    have h2 := (eq_6_2_2 hB0 hB₂).2
    have := hM.1
    rw [IdenticalMeans, intervalIntegral.integral_sub (mc_lsCdf_intervalIntegrable 0 B)
      (mc_lsCdf_intervalIntegrable 0 B)] at this
    linarith
  have hsplit : ∀ {ψ : Measure ℝ} [IsProbabilityMeasure ψ], Integrable id ψ →
      (∀ᵐ x ∂ψ, 0 ≤ x) → ∀ w, 0 ≤ w → ∫ x, max x w ∂ψ = (∫ x, x ∂ψ) + mcG ψ w := by
    intro ψ _ hi hn w hw
    have hpt : ∀ x : ℝ, max x w = x + max (w - x) 0 := fun x => by
      rcases le_total x w with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
    simp_rw [hpt]
    have hid : Integrable (fun x : ℝ => x) ψ := hi
    have hI2 : Integrable (fun x : ℝ => max (w - x) 0) ψ :=
      ((integrable_const w).sub hi).sup (integrable_const 0)
    rw [integral_add hid hI2, mc_integral_posPart_left hw hn]
  refine ⟨hE, fun w => ?_⟩
  rcases le_total w 0 with hw | hw
  · have e : ∀ {ψ : Measure ℝ}, (∀ᵐ x ∂ψ, 0 ≤ x) → ∫ x, max x w ∂ψ = ∫ x, x ∂ψ :=
      fun hn => integral_congr_ae (by
        filter_upwards [hn] with x hx using max_eq_left (hw.trans hx))
    rw [e hn₁, e hn₂, hE]
  rcases le_total w B with hwB | hwB
  · rw [hsplit hi₁ hn₁ w hw, hsplit hi₂ hn₂ w hw, hE]
    have := hM.2 w ⟨hw, hwB⟩
    rw [intervalIntegral.integral_sub (mc_lsCdf_intervalIntegrable 0 w)
      (mc_lsCdf_intervalIntegrable 0 w)] at this
    simp only [mcG]
    linarith
  · have e : ∀ {ψ : Measure ℝ} [IsProbabilityMeasure ψ], (∀ᵐ x ∂ψ, x ∈ Icc 0 B) →
        ∫ x, max x w ∂ψ = w := fun hb => by
      rw [integral_congr_ae (g := fun _ => w) (by
        filter_upwards [hb] with x hx using max_eq_right (hx.2.trans hwB))]
      simp
    rw [e hB₁, e hB₂]

theorem ex610_scale {φ : Measure ℝ} {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∫ x, max (a * x) R ∂φ = a * ∫ x, max x (R / a) ∂φ := by
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [mul_max_of_nonneg _ _ ha.le, mul_div_cancel₀ _ ha.ne']

/-- LS, Exercise 6.10(b), p. 210: if `F₂` is a mean-preserving spread of `F₁` (book's (i) and
(iii); in the book's labels the spread is called `F₁`), the value of rejecting and hence the
reservation wage `Rₖ/aₖ` is at least as high under the spread at every date; this holds for any
`c`. -/
theorem exercise_6_10_b {φ₁ φ₂ : Measure ℝ} [IsProbabilityMeasure φ₁] [IsProbabilityMeasure φ₂]
    (hi₁ : Integrable id φ₁) (hi₂ : Integrable id φ₂) {B : ℝ} (hB0 : 0 ≤ B)
    (hB₁ : ∀ᵐ x ∂φ₁, x ∈ Icc 0 B) (hB₂ : ∀ᵐ x ∂φ₂, x ∈ Icc 0 B)
    (hM : IsMPSCdf (lsCdf φ₁) (lsCdf φ₂) B) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (k : ℕ) :
    ex610R φ₁ c β k ≤ ex610R φ₂ c β k ∧
      ex610R φ₁ c β k / ex610a β k ≤ ex610R φ₂ c β k / ex610a β k := by
  have hkey := (ex_mps_max_le hi₁ hi₂ hB0 hB₁ hB₂ hM).2
  have hR : ∀ k, ex610R φ₁ c β k ≤ ex610R φ₂ c β k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [ex610R]
      have ha := ex610a_pos hβ0 k
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
      rw [ex610_scale ha, ex610_scale ha]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      exact (integral_mono (hi₁.sup (integrable_const _)) (hi₁.sup (integrable_const _))
        fun x => max_le_max le_rfl (div_le_div_of_nonneg_right ih ha.le)).trans (hkey _)
  exact ⟨hR k, div_le_div_of_nonneg_right (hR k) (ex610a_pos hβ0 k).le⟩

/-- LS, Exercise 6.10(a), p. 210: with `c = 0` and equal means, the reservation wages coincide at
`t = T` (`k = 0`) and `t = T − 1` (`k = 1`). -/
theorem exercise_6_10_a {φ₁ φ₂ : Measure ℝ} (hn₁ : ∀ᵐ x ∂φ₁, 0 ≤ x) (hn₂ : ∀ᵐ x ∂φ₂, 0 ≤ x)
    (hE : ∫ x, x ∂φ₁ = ∫ x, x ∂φ₂) (β : ℝ) :
    ex610R φ₁ 0 β 0 / ex610a β 0 = ex610R φ₂ 0 β 0 / ex610a β 0 ∧
      ex610R φ₁ 0 β 1 / ex610a β 1 = ex610R φ₂ 0 β 1 / ex610a β 1 := by
  have e : ∀ {ψ : Measure ℝ}, (∀ᵐ x ∂ψ, 0 ≤ x) → ex610R ψ 0 β 1 = β * ∫ x, x ∂ψ := fun hn => by
    simp only [ex610R, ex610a, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_mul]
    congr 1
    exact integral_congr_ae (by filter_upwards [hn] with x hx using max_eq_left hx)
  refine ⟨rfl, ?_⟩
  rw [e hn₁, e hn₂, hE]

/-- LS, Exercise 6.10(c), p. 210: with `c > 0` part (a) fails at `T − 1`. For `c = 1/2`, `β > 0`,
the offer `1` and its mean-preserving spread `½δ₀ + ½δ₂` (book's (i) and (iii) on `[0, 2]`) give
`R₁ = c + β` and `R₁ = c + 5β/4`: the spread has the strictly higher reservation wage. -/
theorem exercise_6_10_c {β : ℝ} (hβ0 : 0 < β) :
    let φ₂ : Measure ℝ := (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 2
    IsMPSCdf (lsCdf (Measure.dirac (1 : ℝ))) (lsCdf φ₂) 2 ∧
      ex610R (Measure.dirac 1) (1 / 2) β 1 / ex610a β 1 < ex610R φ₂ (1 / 2) β 1 / ex610a β 1 := by
  intro φ₂
  have hcd : ∀ a t : ℝ, lsCdf (Measure.dirac a) t = mpsStep a t := fun a t => by
    rw [lsCdf, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, mpsStep]
    by_cases h : a ≤ t
    · simp [h, Set.indicator, Set.mem_Iic]
    · simp [h, Set.indicator, Set.mem_Iic]
  have hc2 : ∀ t, lsCdf φ₂ t = (mpsStep 0 t + mpsStep 2 t) / 2 := fun t => by
    rw [lsCdf, measureReal_def]
    simp only [φ₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    rw [← lsCdf, ← lsCdf, hcd, hcd]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    ring
  have I := mpsStep_integrable
  have hint : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → ∫ θ in (0)..y, mpsStep a θ = max (y - a) 0 := by
    intro a y ha hy
    rcases le_or_gt a y with hay | hay
    · rw [mpsStep_integral ha hay, max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), intervalIntegral.integral_of_le hy]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) fun θ hθ => ?_]
      · simp
      · have : ¬ a ≤ θ := by linarith [hθ.2]
        simp [mpsStep, this]
  refine ⟨⟨?_, fun y hy => ?_⟩, ?_⟩
  · rw [IdenticalMeans]
    simp_rw [hc2, hcd]
    rw [intervalIntegral.integral_sub (I 1 0 2) (((I 0 0 2).add (I 2 0 2)).div_const 2),
      intervalIntegral.integral_div, intervalIntegral.integral_add (I 0 0 2) (I 2 0 2),
      hint 1 2 zero_le_one zero_le_two, hint 0 2 le_rfl zero_le_two,
      hint 2 2 zero_le_two zero_le_two]
    norm_num
  · simp_rw [hc2, hcd]
    rw [intervalIntegral.integral_sub (((I 0 0 y).add (I 2 0 y)).div_const 2) (I 1 0 y),
      intervalIntegral.integral_div, intervalIntegral.integral_add (I 0 0 y) (I 2 0 y),
      hint 1 y zero_le_one hy.1, hint 0 y le_rfl hy.1, hint 2 y zero_le_two hy.1]
    rcases le_total y 1 with h1 | h1
    · rw [max_eq_right (by linarith : y - 1 ≤ 0), max_eq_right (by linarith : y - 2 ≤ 0),
        max_eq_left (by linarith [hy.1] : 0 ≤ y - 0)]
      linarith [hy.1]
    · rw [max_eq_left (by linarith : 0 ≤ y - 1), max_eq_right (by linarith [hy.2] : y - 2 ≤ 0),
        max_eq_left (by linarith : 0 ≤ y - 0)]
      linarith [hy.2]
  · have ha : 0 < ex610a β 1 := ex610a_pos hβ0.le 1
    refine div_lt_div_of_pos_right ?_ ha
    simp only [ex610R, ex610a, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_mul]
    simp only [φ₂]
    rw [integral_add_measure (by
        exact (integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      integral_dirac]
    norm_num
    nlinarith

/-! ## Exercise 6.12 -/

/-- Exercise 6.12: the value of accepting `w` when current financial income is `ε`,
`(w + φε) + β(w + φEε)/(1 − β)`. -/
noncomputable def ex612A (β φf μ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + φf * p.2 + β * (p.1 + φf * μ) / (1 - β)

/-- Exercise 6.12: `T(Q) = ∫∫ max{A(w, ε), c + ε + βQ} dF dG`. -/
noncomputable def ex612T (F G : Measure ℝ) (c β φf : ℝ) (Q : ℝ) : ℝ :=
  ∫ p, max (ex612A β φf (∫ e, e ∂G) p) (c + p.2 + β * Q) ∂(F.prod G)

theorem ex612_integrable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) (c β φf Q : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (ex612A β φf (∫ e, e ∂G) p) (c + p.2 + β * Q)) (F.prod G) := by
  have h1 : Integrable (fun p : ℝ × ℝ => p.1) (F.prod G) := hF.comp_fst G
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (F.prod G) := hG.comp_snd F
  refine Integrable.sup ?_ (((integrable_const c).add h2).add (integrable_const _))
  exact (h1.add (h2.const_mul φf)).add (((h1.add (integrable_const _)).const_mul β).div_const _)

/-- LS, Exercise 6.12, p. 212: the Bellman map is a `β`-contraction. -/
theorem ex612_contracting {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (φf : ℝ) : ContractingWith ⟨β, hβ0⟩ (ex612T F G c β φf) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, ex612T, ex612T,
    ← integral_sub (ex612_integrable hF hG c β φf Q) (ex612_integrable hF hG c β φf Q')]
  change _ ≤ β * _
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ p, |max (ex612A β φf (∫ e, e ∂G) p) (c + p.2 + β * Q) -
      max (ex612A β φf (∫ e, e ∂G) p) (c + p.2 + β * Q')| ∂(F.prod G) ≤
      ∫ _p, β * |Q - Q'| ∂(F.prod G) :=
    integral_mono (((ex612_integrable hF hG c β φf Q).sub
      (ex612_integrable hF hG c β φf Q')).abs) (integrable_const _) fun p => by
      rw [max_comm (ex612A β φf _ p), max_comm (ex612A β φf _ p)]
      refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      rw [show c + p.2 + β * Q - (c + p.2 + β * Q') = β * (Q - Q') by ring, abs_mul,
        abs_of_nonneg hβ0]
  simpa using this

/-- LS, Exercise 6.12, p. 212: with `Q` the fixed point (the value before the draws), the worker
holding offer `w` and financial income `ε` accepts iff
`w ≥ w̄(ε) = (1 − β)(c + (1 − φ)ε + βQ) − βφEε`, and for `φ < 1` the reservation wage is
strictly increasing in financial income `ε`. -/
theorem exercise_6_12 {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {φf : ℝ} (hφ : φf < 1) :
    let Q := ContractingWith.fixedPoint _ (ex612_contracting hF hG c hβ0 hβ1 φf)
    let wb := fun ε : ℝ => (1 - β) * (c + (1 - φf) * ε + β * Q) - β * φf * ∫ e, e ∂G
    ex612T F G c β φf Q = Q ∧
      (∀ w ε, c + ε + β * Q ≤ ex612A β φf (∫ e, e ∂G) (w, ε) ↔ wb ε ≤ w) ∧ StrictMono wb := by
  intro Q wb
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨ContractingWith.fixedPoint_isFixedPt _, fun w ε => ?_, fun ε ε' h => ?_⟩
  · simp only [ex612A, wb]
    have e : w + φf * ε + β * (w + φf * ∫ e, e ∂G) / (1 - β) =
        (w + β * φf * (∫ e, e ∂G) + (1 - β) * φf * ε) / (1 - β) := by
      field_simp
      ring
    rw [e, le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  · simp only [wb]
    have : (1 - φf) * ε < (1 - φf) * ε' := mul_lt_mul_of_pos_left h (by linarith)
    nlinarith

end LS.SearchUnemployment
