/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Exercises4
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Interval

/-!
# Exercise 6.19: value function iteration and policy improvement (LS, p. 217)

McCall's model with offers in `[0, ∞)`.

* (a) The Bellman equation, the reservation form and the reservation-wage equation are
  `eq_6_3_1`, `eq_6_3_2` and `eq_6_3_3` of `McCall.lean`, collected in `exercise_6_19_a`.
* (b) Value function iteration: every iterate has the reservation form; if `vₙ` has reservation
  wage `wₙ`, then `vₙ₊₁` has `wₙ₊₁ = f(wₙ) = c(1 − β) + β∫max{w′, wₙ} dF`; and
  `|wₙ − w*| ≤ βⁿ|w₀ − w*|`: convergence at rate `β` (`exercise_6_19_b`).
* (c) Howard's policy improvement: evaluating the policy "accept iff `w ≥ wₙ`" gives the value
  of rejecting `V = (c + β/(1 − β)∫_{w ≥ wₙ} w dF)/(1 − βF(wₙ⁻))` (`exercise_6_19_c_eval`); the
  improved policy is again a reservation wage, `wₙ₊₁ = (1 − β)V`. With no atom at `wₙ` this is
  exactly the Newton step `wₙ − k(wₙ)/k′(wₙ)` for `k(w) = w − f(w)`, `k′(w) = 1 − βF(w)`
  (`exercise_6_19_c_newton`, `ex619_k_deriv`). If `F` is `L`-Lipschitz (a density bounded by `L`)
  and `c > 0`, the step satisfies `|wₙ₊₁ − w*| ≤ βL/(1 − β) · (wₙ − w*)²`: local quadratic
  convergence (`exercise_6_19_c`).

Departure. The book's "`wₙ₊₁ − w* ≅ K(wₙ − w*)²`" is proved as the inequality
`|wₙ₊₁ − w*| ≤ K(wₙ − w*)²` with the explicit `K = βL/(1 − β)`, under a Lipschitz c.d.f. (the
book's Taylor argument needs `F` differentiable).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (hstar wstar ffun ffun_contracting
  wstar_eq_fixedPoint)

/-- LS, Exercise 6.19(a), p. 217: the Bellman equation, its reservation-wage solution and the
reservation-wage equation (from §6.3). -/
theorem exercise_6_19_a {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ w, mcVal φ hi c hβ0 hβ1 w =
      max (w / (1 - β)) (c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ)) ∧
    (∀ w ≥ wstar φ hi c hβ0 hβ1, mcVal φ hi c hβ0 hβ1 w = w / (1 - β)) ∧
    wstar φ hi c hβ0 hβ1 - c = β / (1 - β) * ∫ x, max (x - wstar φ hi c hβ0 hβ1) 0 ∂φ :=
  ⟨eq_6_3_1 hi c hβ0 hβ1, (eq_6_3_2 hi c hβ0 hβ1).2, eq_6_3_3 hi c hβ0 hβ1⟩

theorem ex619_fixed {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ffun φ id c β (wstar φ hi c hβ0 hβ1) = wstar φ hi c hβ0 hβ1 := by
  rw [wstar_eq_fixedPoint hi c hβ0 hβ1]
  exact ContractingWith.fixedPoint_isFixedPt _

/-- LS, Exercise 6.19(b), p. 217: value function iteration. For any integrable `v`, the iterate
`Tv(w) = max{w/(1 − β), c + β∫v dF}` accepts iff `w ≥ (1 − β)(c + β∫v dF)`; if `v` has the
reservation form with wage `wₙ`, `Tv` has the reservation form with
`wₙ₊₁ = f(wₙ) = c(1 − β) + β∫max{w′, wₙ} dF`; and `|fⁿ(w₀) − w*| ≤ βⁿ|w₀ − w*|`. -/
theorem exercise_6_19_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ (v : ℝ → ℝ) (w : ℝ), c + β * ∫ x, v x ∂φ ≤ w / (1 - β) ↔
      (1 - β) * (c + β * ∫ x, v x ∂φ) ≤ w) ∧
    (∀ wn w : ℝ, max (w / (1 - β)) (c + β * ∫ x, max (x / (1 - β)) (wn / (1 - β)) ∂φ) =
      max (w / (1 - β)) (ffun φ id c β wn / (1 - β))) ∧
    ∀ (w₀ : ℝ) (n : ℕ), |(ffun φ id c β)^[n] w₀ - wstar φ hi c hβ0 hβ1| ≤
      β ^ n * |w₀ - wstar φ hi c hβ0 hβ1| := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨fun v w => by rw [le_div_iff₀ hp, mul_comm], fun wn w => ?_, fun w₀ n => ?_⟩
  · congr 1
    have : ∀ x, max (x / (1 - β)) (wn / (1 - β)) = max x wn / (1 - β) := fun x =>
      (max_div_div_right hp.le x wn)
    simp_rw [this]
    rw [integral_div, ffun]
    field_simp
    rfl
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ex619_fixed hi c hβ0 hβ1, pow_succ]
      have h := (ffun_contracting hi c hβ0 hβ1).2.dist_le_mul ((ffun φ id c β)^[n] w₀)
        (wstar φ hi c hβ0 hβ1)
      rw [Real.dist_eq, Real.dist_eq] at h
      have h' : |ffun φ id c β ((ffun φ id c β)^[n] w₀) -
          ffun φ id c β (wstar φ hi c hβ0 hβ1)| ≤ β * |(ffun φ id c β)^[n] w₀ -
            wstar φ hi c hβ0 hβ1| := h
      rw [ex619_fixed hi c hβ0 hβ1] at h' ⊢
      calc _ ≤ β * |(ffun φ id c β)^[n] w₀ - wstar φ hi c hβ0 hβ1| := h'
        _ ≤ β * (β ^ n * |w₀ - wstar φ hi c hβ0 hβ1|) := mul_le_mul_of_nonneg_left ih hβ0
        _ = _ := by ring

/-- Exercise 6.19(c): policy evaluation for the reservation wage `w`: the value of rejecting,
`V = (c + β/(1 − β)∫_{x ≥ w} x dF)/(1 − βF(w⁻))`. -/
noncomputable def ex619V (φ : Measure ℝ) (c β w : ℝ) : ℝ :=
  (c + β / (1 - β) * ∫ x in Ici w, x ∂φ) / (1 - β * φ.real (Iio w))

/-- LS, Exercise 6.19(c), p. 217: policy evaluation. With `V = ex619V`, the value of the policy
"accept iff `x ≥ w`", `v^π(x) = x/(1 − β)` for `x ≥ w` and `V` otherwise, satisfies
`V = c + β∫v^π dF`; the improved policy accepts iff `x ≥ (1 − β)V`, again a reservation wage. -/
theorem exercise_6_19_c_eval {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    let V := ex619V φ c β w
    V = c + β * ∫ x, (if w ≤ x then x / (1 - β) else V) ∂φ ∧
      ∀ x, V ≤ x / (1 - β) ↔ (1 - β) * V ≤ x := by
  intro V
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hq : 0 < 1 - β * φ.real (Iio w) := by
    have : φ.real (Iio w) ≤ 1 := measureReal_le_one
    nlinarith
  have hsplit : (fun x => if w ≤ x then x / (1 - β) else V) =
      fun x => (Ici w).indicator (fun x => x / (1 - β)) x + (Iio w).indicator (fun _ => V) x := by
    funext x
    by_cases h : w ≤ x
    · simp [h, Set.indicator]
    · simp [h, Set.indicator, not_le.1 h]
  have hint : ∫ x, (if w ≤ x then x / (1 - β) else V) ∂φ =
      (∫ x in Ici w, x ∂φ) / (1 - β) + φ.real (Iio w) * V := by
    rw [hsplit, integral_add (f := (Ici w).indicator fun x => x / (1 - β))
      (g := (Iio w).indicator fun _ => V) ((hi.div_const _).indicator measurableSet_Ici)
      ((integrable_const V).indicator measurableSet_Iio), integral_indicator measurableSet_Ici,
      integral_indicator measurableSet_Iio, setIntegral_const, integral_div, smul_eq_mul]
  refine ⟨?_, fun x => by rw [le_div_iff₀ hp, mul_comm]⟩
  rw [hint]
  change ex619V φ c β w = c + β * ((∫ x in Ici w, x ∂φ) / (1 - β) + φ.real (Iio w) * ex619V φ c β w)
  rw [ex619V]
  field_simp
  ring

/-- Exercise 6.19: `k(w) = w − f(w) = w − c(1 − β) − β∫max{x, w} dF`. -/
noncomputable def ex619k (φ : Measure ℝ) (c β w : ℝ) : ℝ := w - ffun φ id c β w

theorem ex619_max_split {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (w : ℝ) :
    ∫ x, max x w ∂φ = w * φ.real (Iic w) + ∫ x in Ioi w, x ∂φ := by
  have hs : (fun x => max x w) = fun x => (Iic w).indicator (fun _ => w) x +
      (Ioi w).indicator (fun x => x) x := by
    funext x
    by_cases h : x ≤ w
    · simp [h, Set.indicator]
    · simp [h, Set.indicator, max_eq_left (not_le.1 h).le, not_le.1 h]
  rw [hs, integral_add (f := (Iic w).indicator fun _ => w) (g := (Ioi w).indicator fun x => x)
    ((integrable_const w).indicator measurableSet_Iic)
    (Integrable.indicator hi measurableSet_Ioi), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]

/-- LS, Exercise 6.19(c), p. 217: policy improvement is Newton's method. If `F` has no atom at
`w`, the improved reservation wage `(1 − β)V(w)` equals `w − k(w)/(1 − βF(w))`. -/
theorem exercise_6_19_c_newton {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {w : ℝ} (hw : φ {w} = 0) :
    (1 - β) * ex619V φ c β w = w - ex619k φ c β w / (1 - β * lsCdf φ w) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hF : φ.real (Iio w) = lsCdf φ w := measureReal_congr (Iio_ae_eq_Iic' hw)
  have hI : ∫ x in Ici w, x ∂φ = ∫ x in Ioi w, x ∂φ :=
    setIntegral_congr_set (Ioi_ae_eq_Ici' hw).symm
  have hq : 0 < 1 - β * lsCdf φ w := by
    have : lsCdf φ w ≤ 1 := lsCdf_le_one φ w
    nlinarith
  have hk : ex619k φ c β w = w - (c * (1 - β) + β * (w * lsCdf φ w + ∫ x in Ioi w, x ∂φ)) := by
    rw [ex619k, ffun]
    change w - (c * (1 - β) + β * ∫ x, max x w ∂φ) = _
    rw [ex619_max_split hi w]
    rfl
  rw [ex619V, hF, hI, hk]
  field_simp
  ring

/-- LS, Exercise 6.19(c), p. 217: for nonnegative offers and `t > 0` where `F` is continuous,
`k′(t) = 1 − βF(t)`. -/
theorem ex619_k_deriv {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (hnn : ∀ᵐ x ∂φ, 0 ≤ x) (c β : ℝ) {t : ℝ} (ht : 0 < t) (hF : ContinuousAt (lsCdf φ) t) :
    HasDerivAt (ex619k φ c β) (1 - β * lsCdf φ t) t := by
  have he : ex619k φ c β = fun s => s - (c * (1 - β) + β * (s + mcH φ (1 / 2) s)) := by
    funext s
    have hsplit : ∫ x, max x s ∂φ = s + ∫ x, max (x - s) 0 ∂φ := by
      have : (fun x => max x s) = fun x => s + max (x - s) 0 := by
        funext x
        rcases le_total x s with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]
          ring
        · rw [max_eq_left h, max_eq_left (by linarith)]
          ring
      rw [this, integral_add (integrable_const s) (mc_integrable_posPart hi s)]
      simp
    rw [ex619k, ffun, mcH]
    change s - (c * (1 - β) + β * ∫ x, max x s ∂φ) = _
    rw [hsplit]
    norm_num
  rw [he]
  have hd := mc_h_deriv (β := 1 / 2) hi hnn ht hF
  refine ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).add hd).const_mul β).const_add
    (c * (1 - β)))).congr_deriv ?_
  norm_num

/-- LS, Exercise 6.19(c), p. 217: local quadratic convergence of policy improvement. For
nonnegative offers, `c > 0` and an `L`-Lipschitz c.d.f. `F`, every `w > 0` satisfies
`|N(w) − w*| ≤ βL/(1 − β) · (w − w*)²`, where `N(w) = w − k(w)/(1 − βF(w))` is the
policy-improvement (Newton) step. -/
theorem exercise_6_19_c {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (hnn : ∀ᵐ x ∂φ, 0 ≤ x) {L : NNReal} (hL : LipschitzWith L (lsCdf φ)) {c : ℝ} (hc : 0 < c)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {w : ℝ} (hw : 0 < w) :
    |w - ex619k φ c β w / (1 - β * lsCdf φ w) - wstar φ hi c hβ0 hβ1| ≤
      β * L / (1 - β) * (w - wstar φ hi c hβ0 hβ1) ^ 2 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set ws := wstar φ hi c hβ0 hβ1 with hws
  have hws0 : 0 < ws := by
    have e := eq_6_3_3 hi c hβ0 hβ1
    have : 0 ≤ β / (1 - β) * ∫ x, max (x - ws) 0 ∂φ :=
      mul_nonneg (div_nonneg hβ0 hp.le) (integral_nonneg fun _ => le_max_right _ _)
    linarith
  have hk0 : ex619k φ c β ws = 0 := by rw [ex619k, ex619_fixed hi c hβ0 hβ1, sub_self]
  have hFle : lsCdf φ w ≤ 1 := lsCdf_le_one φ w
  have hq : 1 - β ≤ 1 - β * lsCdf φ w := by nlinarith
  have hq0 : 0 < 1 - β * lsCdf φ w := hp.trans_le hq
  set kw := 1 - β * lsCdf φ w with hkw
  set h : ℝ → ℝ := fun t => ex619k φ c β t - kw * t
  have hpos : ∀ t ∈ uIcc w ws, 0 < t := fun t ht =>
    lt_of_lt_of_le (lt_min hw hws0) ht.1
  have hderiv : ∀ t ∈ uIcc w ws, HasDerivWithinAt h (β * (lsCdf φ w - lsCdf φ t)) (uIcc w ws) t :=
    fun t ht => by
      refine (((ex619_k_deriv hi hnn c β (hpos t ht) hL.continuous.continuousAt).sub
        ((hasDerivAt_id' t).const_mul kw)).congr_deriv ?_).hasDerivWithinAt
      rw [hkw]
      ring
  have hbound : ∀ t ∈ uIcc w ws, ‖β * (lsCdf φ w - lsCdf φ t)‖ ≤ β * L * |ws - w| :=
    fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      have h1 := hL.dist_le_mul w t
      rw [Real.dist_eq, Real.dist_eq] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
      rw [abs_sub_comm]
      exact Set.abs_sub_left_of_mem_uIcc ht
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_uIcc w ws)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hnum : w - ex619k φ c β w / kw - ws = (h ws - h w) / kw := by
    simp only [h, hk0]
    field_simp
    ring
  rw [hnum, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  have hsq : |ws - w| * |ws - w| = (w - ws) ^ 2 := by
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    ring
  calc |h ws - h w| ≤ β * L * |ws - w| * |ws - w| := hmvt
    _ = β * L * (w - ws) ^ 2 := by rw [mul_assoc, hsq]
    _ = β * L / (1 - β) * (w - ws) ^ 2 * (1 - β) := by field_simp
    _ ≤ β * L / (1 - β) * (w - ws) ^ 2 * kw :=
      mul_le_mul_of_nonneg_left hq (by positivity)

end LS.SearchUnemployment
