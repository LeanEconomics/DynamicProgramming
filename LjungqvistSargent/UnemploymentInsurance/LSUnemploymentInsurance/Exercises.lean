/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSUnemploymentInsurance.HiddenEffort
import LSUnemploymentInsurance.WageOffers
import JobSearch.BellmanOperator
import JobSearch.ContinuationValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exercises 23.2–23.6

LS, pp. 1005–1009. Exercise 23.1 is computational (programs for the autarky calibration and for
`C(V)`); the analytic ingredients it uses are `eq_23_2_3`, `eq_23_2_10` and `eq_23_2_11`.

* **23.2** (taxation after employment): the employed worker's value and the agency's revenue from
  a permanent tax, and the reduction to (23.2.5)–(23.2.6) without a tax (`exercise_23_2_a`);
  delivering `V^e` to an employed worker at least cost means constant consumption, so a permanent
  tax is optimal (`exercise_23_2_b`).
* **23.3** (unobservable wage offers, uniform on `[w_L, w_H]`): (a) the reservation-wage equation
  solves the Bellman equation (`exercise_23_3_a`), has at most one root (`exercise_23_3_a_unique`)
  and has one under a sign condition (`exercise_23_3_a_exists`); for finitely many offers the
  optimal policy is a reservation-wage rule by Sargent and Stachurski's job-search results
  (`exercise_23_3_a_discrete`, `exercise_23_3_a_discrete_mono`). (b) Full information: the
  first-order conditions (`exercise_23_3_b_foc`), constant consumption and reservation wage and a
  reservation wage below the worker's own choice (`exercise_23_3_b`, `exercise_23_3_b_constant`).
  (c) Hidden offers: first-order conditions (`exercise_23_3_c_foc`), `η > 0`
  (`exercise_23_3_c_eta_pos`), falling consumption and reservation wage
  (`exercise_23_3_c_duration`, instance `exercise_23_3_c_instance`).
* **23.4** (full insurance with a tax): the first-order conditions (`exercise_23_4_a`) and full
  smoothing `c = w − τ`, `V^u = V` (`exercise_23_4_smoothing`).
* **23.5** (two effort levels): (a) the incentive constraint is `β(π(a) − π(0))(V^e − V^u) ≥ a`,
  i.e. `V^u ≤ V̄` (`exercise_23_5_a`); (b) first-order conditions (`exercise_23_5_b_foc`), falling
  benefits when `ν > 0` (`exercise_23_5_b`), and the correction that they fall at most once
  (`exercise_23_5_b_once`, instance `exercise_23_5_b_instance`); (c) with `π(a) = π(0)` no
  contract induces search and benefits are constant (`exercise_23_5_c`); (d) the tax version
  (`exercise_23_5_d`); (e) the multiplier is positive in every period and the tax rises strictly
  with duration (`exercise_23_5_e_nu_pos`, `exercise_23_5_e`, instance `exercise_23_5_e_instance`).
* **23.6** (partially observed effort): (a) the Bellman objects, the `d = 0` case
  (`exercise_23_6_a`) and monotonicity of the incentive constraint in `d`
  (`exercise_23_6_a_mono`); (b) under the first-order approach a slope of the observed-effort
  continuation schedule satisfies the local incentive condition at any allocation
  (`exercise_23_6_b_local`), and harsher punishments relax the global constraint
  (`exercise_23_6_b_punish`).
-/

namespace LS.UnemploymentInsurance

open MeasureTheory intervalIntegral

/-! ## Exercise 23.2 -/

/-- The agency's objective when it can tax the employed worker: the employed worker consumes
`c^e = w − τ` forever, costing the agency `(c^e − w)/(1 − β)`. -/
noncomputable def ex_taxObj (β : ℝ) (p C : ℝ → ℝ) (c a Vu ce w : ℝ) : ℝ :=
  c + β * ((1 - p a) * C Vu + p a * ((ce - w) / (1 - β)))

/-- Promise keeping with a tax: `u(c) − a + β[p(a)u(c^e)/(1 − β) + (1 − p(a))V^u]`. -/
noncomputable def ex_taxPK (β : ℝ) (p u : ℝ → ℝ) (c a Vu ce : ℝ) : ℝ :=
  u c - a + β * (p a * (u ce / (1 - β)) + (1 - p a) * Vu)

/-- LS, Exercise 23.2, p. 1005: with a permanent tax `τ = w − c^e` the employed worker's value
is `∑ βᵗu(c^e) = u(c^e)/(1 − β)` and the agency's net cost is `∑ βᵗ(c^e − w) = (c^e − w)/(1 − β)`;
the functional equation becomes `min {c + β[(1 − p(a))C(V^u) + p(a)(c^e − w)/(1 − β)]}` with
promise keeping `ex_taxPK`, and with no tax (`c^e = w`) it is (23.2.5)–(23.2.6). -/
theorem exercise_23_2_a {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p C u : ℝ → ℝ) (c a Vu ce w : ℝ) :
    HasSum (fun t : ℕ => β ^ t * (ce - w)) ((ce - w) / (1 - β)) ∧
      HasSum (fun t : ℕ => β ^ t * u ce) (u ce / (1 - β)) ∧
      ex_taxObj β p C c a Vu w w = c + β * (1 - p a) * C Vu ∧
      ex_taxPK β p u c a Vu w = u c - a + β * (p a * ui_Ve u w β + (1 - p a) * Vu) := by
  have hne : (1 - β) ≠ 0 := by linarith
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hg.mul_right (ce - w) using 1
    field_simp
  · convert hg.mul_right (u ce) using 1
    field_simp
  · simp only [ex_taxObj, sub_self, zero_div, mul_zero, add_zero]
    ring
  · simp only [ex_taxPK, ui_Ve]

/-- LS, Exercise 23.2, p. 1005: after reemployment it is optimal to give constant consumption.
If `u` is concave on `S` and differentiable at `c̄ ∈ S` with `u′(c̄) > 0`, any consumption path
`c_t ∈ S` that delivers `V^e = u(c̄)/(1 − β)` costs at least `c̄/(1 − β)`; so delivering `V^e` by a
constant tax `τ = w − c̄` is cheapest. -/
theorem exercise_23_2_b {S : Set ℝ} {u : ℝ → ℝ} {β cbar du X : ℝ} (hβ0 : 0 ≤ β)
    (hu : ConcaveOn ℝ S u) (hcbar : cbar ∈ S) (hdu : HasDerivAt u du cbar) (hdupos : 0 < du)
    (c : ℕ → ℝ) (hc : ∀ t, c t ∈ S)
    (hval : HasSum (fun t => β ^ t * u (c t)) (u cbar / (1 - β)))
    (hcost : HasSum (fun t => β ^ t * c t) X) (hβ1 : β < 1) : cbar / (1 - β) ≤ X := by
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  have hrhs : HasSum (fun t => β ^ t * u cbar + du * (β ^ t * c t - β ^ t * cbar))
      ((1 - β)⁻¹ * u cbar + du * (X - (1 - β)⁻¹ * cbar)) :=
    (hg.mul_right (u cbar)).add ((hcost.sub (hg.mul_right cbar)).mul_left du)
  have hle := hasSum_le (fun t => by
    have htan := ui_concave_tangent hu hcbar (hc t) hdu
    have hbt : 0 ≤ β ^ t := pow_nonneg hβ0 t
    have := mul_le_mul_of_nonneg_left htan hbt
    nlinarith) hval hrhs
  have hk : 0 ≤ du * (X - (1 - β)⁻¹ * cbar) := by
    rw [div_eq_mul_inv, mul_comm] at hle
    linarith
  have := (mul_nonneg_iff_of_pos_left hdupos).1 hk
  rw [div_eq_mul_inv, mul_comm]
  linarith

/-! ## Exercise 23.3 -/

/-- LS, Exercise 23.3(a), p. 1006: the reservation-wage equation. If `w̄ ∈ [w_L, w_H]` solves
`u(w̄) − u(b) = β/((1 − β)(w_H − w_L)) ∫_{w̄}^{w_H} (u(w) − u(w̄)) dw`, then `Q = u(w̄)/(1 − β)`
solves the Bellman equation for the value of continuing to search with benefit `b`,
`Q = u(b) + β ∫ max{u(w)/(1 − β), Q} dF(w)`, and an offer is accepted iff `w ≥ w̄`. -/
theorem exercise_23_3_a {u : ℝ → ℝ} {β wL wH b wb : ℝ} (hlt : wL < wH) (hβ1 : β < 1)
    (hu : ContinuousOn u (Set.Icc wL wH)) (hum : StrictMonoOn u (Set.Icc wL wH))
    (hwb : wb ∈ Set.Icc wL wH) (hG : wo_G u β wL wH b wb = 0) :
    u wb / (1 - β) = u b + β * (1 / (wH - wL)) *
        ∫ w in wL..wH, max (u w / (1 - β)) (u wb / (1 - β)) ∧
      ∀ w ∈ Set.Icc wL wH, (u wb / (1 - β) ≤ u w / (1 - β) ↔ wb ≤ w) := by
  have hpos : 0 < 1 - β := by linarith
  have hD : 0 < wH - wL := by linarith
  refine ⟨?_, fun w hw => ?_⟩
  · rw [wo_integral_max_split hβ1 hu hum.monotoneOn hwb]
    simp only [wo_G] at hG
    rw [wo_integral_sub hu hwb] at hG
    set I := ∫ w in wb..wH, u w
    field_simp at hG ⊢
    linear_combination hG
  · rw [div_le_div_iff_of_pos_right hpos]
    exact hum.le_iff_le hwb hw

/-- LS, Exercise 23.3(a): the reservation wage is unique, since the reservation-wage function is
strictly increasing on `[w_L, w_H]`. -/
theorem exercise_23_3_a_unique {u : ℝ → ℝ} {β wL wH b w₁ w₂ : ℝ} (hlt : wL < wH)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hu : ContinuousOn u (Set.Icc wL wH))
    (hum : StrictMonoOn u (Set.Icc wL wH)) (h₁ : w₁ ∈ Set.Icc wL wH)
    (h₂ : w₂ ∈ Set.Icc wL wH) (hG₁ : wo_G u β wL wH b w₁ = 0) (hG₂ : wo_G u β wL wH b w₂ = 0) :
    w₁ = w₂ :=
  (wo_G_strictMonoOn (b := b) hlt hβ0 hβ1 hu hum).injOn h₁ h₂ (hG₁.trans hG₂.symm)

/-- LS, Exercise 23.3(a): a reservation wage in `[w_L, w_H]` exists when the reservation-wage
function changes sign, `G(w_L) ≤ 0 ≤ G(w_H)` (here `G(w_H) = u(w_H) − u(b)`). -/
theorem exercise_23_3_a_exists {u : ℝ → ℝ} {β wL wH b : ℝ} (hle : wL ≤ wH)
    (hu : ContinuousOn u (Set.Icc wL wH)) (hL : wo_G u β wL wH b wL ≤ 0)
    (hH : 0 ≤ wo_G u β wL wH b wH) :
    (∃ wb ∈ Set.Icc wL wH, wo_G u β wL wH b wb = 0) ∧ wo_G u β wL wH b wH = u wH - u b := by
  refine ⟨?_, by simp [wo_G]⟩
  obtain ⟨wb, hwb, h⟩ := intermediate_value_Icc hle (wo_G_continuousOn hle hu) ⟨hL, hH⟩
  exact ⟨wb, hwb, h⟩

/-- LS, Exercise 23.3(a) with finitely many offers, by Sargent and Stachurski's McCall model: if
the utility of offer `w` is `u(o(w))` with `u` strictly increasing and the flow utility while
searching is `u(b)` (so the `JobSearch` model has `wage = u ∘ o`, `c = u(b)`), then a policy is
optimal iff it accepts exactly the offers with `o(w) ≥ ŵ`, where `u(ŵ)` is the reservation
utility `(1 − β)h*`. -/
theorem exercise_23_3_a_discrete {W : Type*} [Fintype W] (m : SargentStachurski.JobSearch.Model W)
    {u : ℝ → ℝ} (o : W → ℝ) (hum : StrictMono u) (hw : ∀ w, m.wage w = u (o w)) {wh : ℝ}
    (hwh : u wh = m.reservationWage) (σ : SargentStachurski.JobSearch.Model.Policy W) :
    m.IsGreedy m.vstar σ ↔ ∀ w, σ w = true ↔ wh ≤ o w := by
  rw [m.isGreedy_vstar_iff]
  refine forall_congr' fun w => ?_
  rw [hw, ← hwh, hum.le_iff_le]

/-- LS, Exercise 23.3(a): a higher benefit raises the reservation utility (Sargent and
Stachurski's comparative static, applied with `c = u(b)`). -/
theorem exercise_23_3_a_discrete_mono {W : Type*} [Fintype W]
    (m m' : SargentStachurski.JobSearch.Model W) (hw : m.wage = m'.wage) (hφ : m.φ = m'.φ)
    (hβ : m.β = m'.β) (hc : m.c ≤ m'.c) : m.reservationWage ≤ m'.reservationWage :=
  m.reservationWage_le_of_c_le m' hw hφ hβ hc

/-- The full-information Lagrangian of Exercise 23.3(b): the agency chooses consumption `c`, the
reservation wage `x` and the continuation value `V^u`; the worker stays unemployed with
probability `F(x)`. -/
noncomputable def ex_wbLagr (β wL wH V θ : ℝ) (u C : ℝ → ℝ) (c x Vu : ℝ) : ℝ :=
  c + β * wo_F wL wH x * C Vu -
    θ * (u c + β * (wo_F wL wH x * Vu + wo_E u β wL wH x) - V)

/-- LS, Exercise 23.3(b): the first-order conditions under full information. At an interior
reservation wage `x ∈ (w_L, w_H)`, the derivatives of the Lagrangian in `c`, `x`, `V^u` vanish
iff `θ = 1/u′(c)`, `C(V^u) = θ[V^u − u(x)/(1 − β)]` and `C′(V^u) = θ`. -/
theorem exercise_23_3_b_foc {u C : ℝ → ℝ} {β wL wH V θ c x Vu du dC : ℝ} (hlt : wL < wH)
    (hβ0 : β ≠ 0) (hβ1 : β < 1) (hu : ContinuousOn u (Set.Icc wL wH)) (hx : x ∈ Set.Ioo wL wH)
    (huc : HasDerivAt u du c) (hdu : du ≠ 0) (hC : HasDerivAt C dC Vu) :
    HasDerivAt (fun y => ex_wbLagr β wL wH V θ u C y x Vu) (1 - θ * du) c ∧
      HasDerivAt (fun y => ex_wbLagr β wL wH V θ u C c y Vu)
        (1 / (wH - wL) * (β * C Vu) -
          θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL))))) x ∧
      HasDerivAt (fun y => ex_wbLagr β wL wH V θ u C c x y)
        (β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x)) Vu ∧
      (1 - θ * du = 0 ↔ θ = 1 / du) ∧
      (1 / (wH - wL) * (β * C Vu) -
          θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)))) = 0 ↔
        C Vu = θ * (Vu - u x / (1 - β))) ∧
      (β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x) = 0 ↔ dC = θ) := by
  have hD : wH - wL ≠ 0 := by linarith
  have hb : 1 - β ≠ 0 := by linarith
  have hF : wo_F wL wH x ≠ 0 := by
    unfold wo_F
    exact div_ne_zero (by linarith [hx.1]) hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id c).add_const (β * wo_F wL wH x * C Vu)).sub
      ((huc.add_const (β * (wo_F wL wH x * Vu + wo_E u β wL wH x) - V)).const_mul θ)
    convert h using 1
    funext y
    simp only [ex_wbLagr, id, Pi.sub_apply]
    ring
  · have h := (((wo_F_hasDerivAt wL wH x).mul_const (β * C Vu)).const_add c).sub
      (((((wo_F_hasDerivAt wL wH x).mul_const Vu).add (wo_E_hasDerivAt (β := β) hu hx)).const_mul
        β).const_add (u c) |>.sub_const V |>.const_mul θ)
    convert h using 1
    funext y
    simp only [ex_wbLagr, Pi.sub_apply, Pi.add_apply]
    ring
  · have h := ((hC.const_mul (β * wo_F wL wH x)).const_add c).sub
      ((((hasDerivAt_id Vu).const_mul (β * wo_F wL wH x)).add_const
        (u c + β * wo_E u β wL wH x - V)).const_mul θ)
    convert h using 1
    · funext y
      simp only [ex_wbLagr, id, Pi.sub_apply]
      ring
    · ring
  · constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  · have e : 1 / (wH - wL) * (β * C Vu) -
        θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)))) =
        β / (wH - wL) * (C Vu - θ * (Vu - u x / (1 - β))) := by
      field_simp
      ring
    rw [e, mul_eq_zero, sub_eq_zero]
    have : β / (wH - wL) ≠ 0 := div_ne_zero hβ0 hD
    simp [this]
  · have e : β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x) = β * wo_F wL wH x * (dC - θ) := by
      ring
    rw [e, mul_eq_zero, sub_eq_zero]
    simp [hβ0, hF]

/-- LS, Exercise 23.3(b): under full information `V^u = V` (envelope condition, (b)'s first-order
condition for `V^u` and strict convexity of `C`), and when the scheme is costly the agency sets a
reservation wage below the worker's own: `u(x)/(1 − β) < V^u`, while a worker with continuation
value `V^u` would accept only offers with `u(w)/(1 − β) ≥ V^u`. -/
theorem exercise_23_3_b {S : Set ℝ} {C dC u : ℝ → ℝ} {β V Vu θ x : ℝ}
    (hC : StrictConvexOn ℝ S C) (hd : ∀ y ∈ S, HasDerivAt C (dC y) y) (hV : V ∈ S)
    (hVu : Vu ∈ S) (henv : dC V = θ) (hfoc : dC Vu = θ) (hθ : 0 < θ)
    (hres : C Vu = θ * (Vu - u x / (1 - β))) (hcost : 0 < C Vu) :
    Vu = V ∧ u x / (1 - β) < Vu := by
  refine ⟨ui_fi_Vu_eq_V hC hd hV hVu henv hfoc, ?_⟩
  rw [hres] at hcost
  have := pos_of_mul_pos_right hcost hθ.le
  linarith

/-- LS, Exercise 23.3(b): under full information consumption and the reservation wage are
constant over the spell. -/
theorem exercise_23_3_b_constant {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β wL wH : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hdupos : ∀ y ∈ U, 0 < du y) (hum : StrictMonoOn u (Set.Icc wL wH)) (hβ1 : β < 1)
    (V c x θ : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U) (hx : ∀ t, x t ∈ Set.Icc wL wH)
    (hθdef : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (hfoc : ∀ t, dC (V (t + 1)) = θ t)
    (hres : ∀ t, C (V (t + 1)) = θ t * (V (t + 1) - u (x t) / (1 - β))) :
    ∀ t, V t = V 0 ∧ c t = c 0 ∧ x t = x 0 := by
  have hVc : ∀ t, V t = V 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih => rw [← ih]; exact ui_fi_Vu_eq_V hC hdC (hV n) (hV (n + 1)) (henv n) (hfoc n)
  have hθ : ∀ t, θ t = θ 0 := fun t => by rw [← henv t, ← henv 0, hVc t]
  have hθ0 : θ 0 ≠ 0 := by rw [hθdef 0]; exact (one_div_pos.2 (hdupos _ (hc 0))).ne'
  intro t
  refine ⟨hVc t, ui_eq_of_inv_deriv_eq hu hdu (hc t) (hc 0) (by rw [← hθdef, ← hθdef, hθ t]), ?_⟩
  have h1 := hres t
  have h2 := hres 0
  rw [hVc (t + 1), hθ t] at h1
  rw [hVc 1] at h2
  have h3 := mul_left_cancel₀ hθ0 (h1.symm.trans h2)
  have hb : 1 - β ≠ 0 := by linarith
  have h4 : u (x t) = u (x 0) := by
    have : u (x t) / (1 - β) = u (x 0) / (1 - β) := by linarith
    rwa [div_left_inj' hb] at this
  exact hum.injOn (hx t) (hx 0) h4

/-- The asymmetric-information Lagrangian of Exercise 23.3(c): the worker sets his own
reservation wage, `u(x) = (1 − β)V^u`, with multiplier `η`. -/
noncomputable def ex_wcLagr (β wL wH V θ η : ℝ) (u C : ℝ → ℝ) (c x Vu : ℝ) : ℝ :=
  ex_wbLagr β wL wH V θ u C c x Vu - η * (u x - (1 - β) * Vu)

/-- LS, Exercise 23.3(c): the first-order conditions in `x` and `V^u` with hidden offers: the
derivatives are those of (b) minus `ηu′(x)` and plus `η(1 − β)`; the second vanishes iff
`C′(V^u) = θ − η(1 − β)/(βF(x))`. -/
theorem exercise_23_3_c_foc {u C : ℝ → ℝ} {β wL wH V θ η c x Vu dux dC : ℝ} (hlt : wL < wH)
    (hβ0 : β ≠ 0) (hu : ContinuousOn u (Set.Icc wL wH)) (hx : x ∈ Set.Ioo wL wH)
    (hux : HasDerivAt u dux x) (hC : HasDerivAt C dC Vu) :
    HasDerivAt (fun y => ex_wcLagr β wL wH V θ η u C c y Vu)
        (1 / (wH - wL) * (β * C Vu) -
          θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)))) - η * dux) x ∧
      HasDerivAt (fun y => ex_wcLagr β wL wH V θ η u C c x y)
        (β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x) + η * (1 - β)) Vu ∧
      (β * wo_F wL wH x * dC - θ * (β * wo_F wL wH x) + η * (1 - β) = 0 ↔
        dC = θ - η * (1 - β) / (β * wo_F wL wH x)) := by
  have hD : wH - wL ≠ 0 := by linarith
  have hF : wo_F wL wH x ≠ 0 := by
    unfold wo_F
    exact div_ne_zero (by linarith [hx.1]) hD
  refine ⟨?_, ?_, ?_⟩
  · have hF' := (wo_F_hasDerivAt wL wH x)
    have hE := wo_E_hasDerivAt (β := β) hu hx
    have h := ((((hF'.mul_const (β * C Vu)).const_add c).sub
      (((((hF'.mul_const Vu).add hE).const_mul β).const_add (u c)).sub_const V |>.const_mul θ))).sub
      ((hux.sub_const ((1 - β) * Vu)).const_mul η)
    convert h using 1
    funext y
    simp only [ex_wcLagr, ex_wbLagr, Pi.sub_apply, Pi.add_apply]
    ring
  · have h := (((hC.const_mul (β * wo_F wL wH x)).const_add c).sub
      ((((hasDerivAt_id Vu).const_mul (β * wo_F wL wH x)).add_const
        (u c + β * wo_E u β wL wH x - V)).const_mul θ)).sub
      ((((hasDerivAt_id Vu).const_mul (1 - β)).const_sub (u x)).const_mul η)
    convert h using 1
    · funext y
      simp only [ex_wcLagr, ex_wbLagr, id, Pi.sub_apply]
      ring
    · ring
  · have hk : β * wo_F wL wH x ≠ 0 := mul_ne_zero hβ0 hF
    have e : θ - η * (1 - β) / (β * wo_F wL wH x) =
        (θ * (β * wo_F wL wH x) - η * (1 - β)) / (β * wo_F wL wH x) := by
      field_simp
    rw [e, eq_div_iff hk]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

/-- LS, Exercise 23.3(c): with hidden offers the incentive constraint `u(x) = (1 − β)V^u` kills the
`θ` term of the first-order condition for `x`, leaving `βC(V^u)/(w_H − w_L) = ηu′(x)`; a costly
scheme `C(V^u) > 0` therefore has `η > 0`. -/
theorem exercise_23_3_c_eta_pos {u C : ℝ → ℝ} {β wL wH θ η x Vu dux : ℝ} (hlt : wL < wH)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hdux : 0 < dux) (hcost : 0 < C Vu)
    (hIC : u x = (1 - β) * Vu)
    (hfoc : 1 / (wH - wL) * (β * C Vu) -
      θ * (β * (1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)))) - η * dux = 0) :
    0 < η := by
  have hD : 0 < wH - wL := by linarith
  have hb : 0 < 1 - β := by linarith
  have h0 : 1 / (wH - wL) * Vu + -u x / ((1 - β) * (wH - wL)) = 0 := by
    rw [hIC]
    field_simp
    ring
  rw [h0, mul_zero, mul_zero, sub_zero] at hfoc
  have hpos : 0 < 1 / (wH - wL) * (β * C Vu) := by positivity
  have : 0 < η * dux := by linarith
  exact pos_of_mul_pos_left this hdux.le

/-- LS, Exercise 23.3(c): "the optimal time profile of the unemployed worker's consumption".
Along a spell with the envelope condition, the first-order condition for `V^u` of
`exercise_23_3_c_foc`, `η_t > 0` (`exercise_23_3_c_eta_pos`) and the incentive constraint
`u(x_t) = (1 − β)V_{t+1}`, with `C` convex, `u` strictly concave in consumption and strictly
increasing on the offers: promised values, consumption and the reservation wage all fall
strictly. -/
theorem exercise_23_3_c_duration {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β wL wH : ℝ}
    (hC : ConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hdupos : ∀ y ∈ U, 0 < du y) (hum : StrictMonoOn u (Set.Icc wL wH)) (hβ0 : 0 < β)
    (hβ1 : β < 1) (V c x θ η : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U)
    (hx : ∀ t, x t ∈ Set.Icc wL wH) (hθdef : ∀ t, θ t = 1 / du (c t))
    (henv : ∀ t, dC (V t) = θ t)
    (hfoc : ∀ t, dC (V (t + 1)) = θ t - η t * (1 - β) / (β * wo_F wL wH (x t)))
    (hη : ∀ t, 0 < η t) (hF : ∀ t, 0 < wo_F wL wH (x t))
    (hIC : ∀ t, u (x t) = (1 - β) * V (t + 1)) :
    ∀ t, V (t + 1) < V t ∧ c (t + 1) < c t ∧ x (t + 1) < x t := by
  have hb : 0 < 1 - β := by linarith
  have hstep : ∀ t, dC (V (t + 1)) < dC (V t) := by
    intro t
    rw [hfoc t, henv t]
    have : 0 < η t * (1 - β) / (β * wo_F wL wH (x t)) :=
      div_pos (mul_pos (hη t) hb) (mul_pos hβ0 (hF t))
    linarith
  have hVd : ∀ t, V (t + 1) < V t := fun t => ui_lt_of_deriv_lt hC hdC (hV _) (hV _) (hstep t)
  intro t
  refine ⟨hVd t, ?_, ?_⟩
  · have h := hstep t
    rw [henv, henv, hθdef, hθdef] at h
    exact ui_lt_of_inv_deriv_lt hu hdu hdupos (hc _) (hc _) h
  · have h : u (x (t + 1)) < u (x t) := by
      rw [hIC, hIC]
      exact mul_lt_mul_of_pos_left (hVd (t + 1)) hb
    exact (hum.lt_iff_lt (hx _) (hx _)).1 h

/-- Non-vacuity of `exercise_23_3_c_duration`: `u = log`, `β = 1/2`, offers uniform on `[1, 2]`,
`C = exp`, `V_t = 1/(t + 1)`, `x_t = e^{V_{t+1}/2}`, `c_t = θ_t = e^{V_t}` and
`η_t = (e^{V_t} − e^{V_{t+1}})(x_t − 1)` satisfy every hypothesis. -/
theorem exercise_23_3_c_instance :
    let V : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1)
    let x : ℕ → ℝ := fun t => Real.exp (V (t + 1) / 2)
    let η : ℕ → ℝ := fun t => (Real.exp (V t) - Real.exp (V (t + 1))) * (x t - 1)
    StrictMonoOn Real.log (Set.Icc 1 2) ∧ ∀ t : ℕ, x t ∈ Set.Icc (1 : ℝ) 2 ∧
      Real.exp (V t) ∈ Set.Ioi (0 : ℝ) ∧ Real.exp (V t) = 1 / (Real.exp (V t))⁻¹ ∧
      Real.exp (V (t + 1)) = Real.exp (V t) - η t * (1 - 1 / 2) / (1 / 2 * wo_F 1 2 (x t)) ∧
      0 < η t ∧ 0 < wo_F 1 2 (x t) ∧ Real.log (x t) = (1 - 1 / 2) * V (t + 1) := by
  intro V x η
  have hVpos : ∀ t, 0 < V t := fun t => by
    change 0 < 1 / ((t : ℝ) + 1)
    positivity
  have hVle : ∀ t, V (t + 1) ≤ 1 / 2 := by
    intro t
    change 1 / (((t + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  have hVlt : ∀ t, V (t + 1) < V t := by
    intro t
    change 1 / (((t + 1 : ℕ) : ℝ) + 1) < 1 / ((t : ℝ) + 1)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  have hx1 : ∀ t, 1 < x t := fun t => by
    change 1 < Real.exp (V (t + 1) / 2)
    exact Real.one_lt_exp_iff.2 (by linarith [hVpos (t + 1)])
  have hx2 : ∀ t, x t ≤ 2 := by
    intro t
    change Real.exp (V (t + 1) / 2) ≤ 2
    have h2 : Real.exp (V (t + 1) / 2) ≤ Real.exp (Real.log 2) :=
      Real.exp_le_exp.2 (by linarith [hVle t, Real.log_two_gt_d9])
    rwa [Real.exp_log (by norm_num)] at h2
  refine ⟨Real.strictMonoOn_log.mono fun y hy => lt_of_lt_of_le one_pos hy.1, fun t => ?_⟩
  have hF : wo_F 1 2 (x t) = x t - 1 := by unfold wo_F; norm_num
  have hηpos : 0 < η t :=
    mul_pos (by linarith [Real.exp_lt_exp.2 (hVlt t)]) (by linarith [hx1 t])
  refine ⟨⟨(hx1 t).le, hx2 t⟩, Real.exp_pos _, by simp, ?_, hηpos, by rw [hF]; linarith [hx1 t],
    ?_⟩
  · rw [hF]
    have : x t - 1 ≠ 0 := by linarith [hx1 t]
    change Real.exp (V (t + 1)) = Real.exp (V t) -
      (Real.exp (V t) - Real.exp (V (t + 1))) * (x t - 1) * (1 - 1 / 2) / (1 / 2 * (x t - 1))
    field_simp
    ring
  · change Real.log (Real.exp (V (t + 1) / 2)) = _
    rw [Real.log_exp]
    ring

/-! ## Exercise 23.4 -/

/-- The full-information Lagrangian of Exercise 23.4: the agency also chooses the tax `τ` paid
by the worker once employed, who then consumes `w − τ` forever. -/
noncomputable def ex_fullTaxLagr (β V θ w : ℝ) (u p C : ℝ → ℝ) (c a τ Vu : ℝ) : ℝ :=
  c + β * ((1 - p a) * C Vu - p a * τ / (1 - β)) -
    θ * (u c - a + β * (p a * (u (w - τ) / (1 - β)) + (1 - p a) * Vu) - V)

/-- LS, Exercise 23.4(a), p. 1007: the Bellman equation is
`C(V) = min_{c, a, τ, V^u} {c + β[(1 − p(a))C(V^u) − p(a)τ/(1 − β)]}` subject to
`V ≤ u(c) − a + β[p(a)u(w − τ)/(1 − β) + (1 − p(a))V^u]`. Its Lagrangian is the full-information
Lagrangian with `V^e = u(w − τ)/(1 − β)` less the tax revenue, so the conditions for `c`, `a`,
`V^u` are (23.2.7a)–(23.2.7c); the derivative in `τ` is
`−βp(a)/(1 − β) + θβp(a)u′(w − τ)/(1 − β)`, which vanishes iff `θ = 1/u′(w − τ)`. -/
theorem exercise_23_4_a {β V θ w c a τ Vu du : ℝ} {u p C : ℝ → ℝ} (hβ1 : β < 1)
    (hu : HasDerivAt u du (w - τ)) (hdu : du ≠ 0) (hk : β * p a ≠ 0) :
    ex_fullTaxLagr β V θ w u p C c a τ Vu =
        ui_fiLagr β (u (w - τ) / (1 - β)) V θ u p C c a Vu - β * p a * τ / (1 - β) ∧
      HasDerivAt (fun t => ex_fullTaxLagr β V θ w u p C c a t Vu)
        (-(β * p a / (1 - β)) + θ * (β * p a / (1 - β) * du)) τ ∧
      (-(β * p a / (1 - β)) + θ * (β * p a / (1 - β) * du) = 0 ↔ θ = 1 / du) := by
  have hb : 1 - β ≠ 0 := by linarith
  have hk' : β * p a / (1 - β) ≠ 0 := div_ne_zero hk hb
  refine ⟨?_, ?_, ?_⟩
  · simp only [ex_fullTaxLagr, ui_fiLagr]
    ring
  · have hcomp : HasDerivAt (fun t => u (w - t)) (-du) τ := by
      have := HasDerivAt.comp τ (h₂ := u) hu ((hasDerivAt_id τ).const_sub w)
      rw [mul_neg_one] at this
      exact this
    have h := (((hasDerivAt_id τ).const_mul (β * p a / (1 - β))).const_sub
      (c + β * (1 - p a) * C Vu)).sub (((hcomp.const_mul (β * p a / (1 - β))).const_add
        (u c - a + β * (1 - p a) * Vu - V)).const_mul θ)
    convert h using 1
    · funext t
      simp only [ex_fullTaxLagr, id, Pi.sub_apply]
      ring
    · ring
  · constructor
    · intro h
      have : β * p a / (1 - β) * (θ * du - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hk'
      · field_simp
        linarith
    · intro h
      rw [h]
      field_simp
      ring

/-- LS, Exercise 23.4: full insurance. The first-order conditions `θ = 1/u′(c)` and
`θ = 1/u′(w − τ)` give `c = w − τ` (consumption fully smoothed across employment states), and the
envelope condition with `C′(V^u) = θ` gives `V^u = V`. -/
theorem exercise_23_4_smoothing {S U : Set ℝ} {C dC u du : ℝ → ℝ} {w τ c θ V Vu : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y) (hc : c ∈ U)
    (hτ : w - τ ∈ U) (hV : V ∈ S) (hVu : Vu ∈ S) (hθc : θ = 1 / du c)
    (hθτ : θ = 1 / du (w - τ)) (henv : dC V = θ) (hfoc : dC Vu = θ) : c = w - τ ∧ Vu = V :=
  ⟨ui_eq_of_inv_deriv_eq hu hdu hc hτ (hθc.symm.trans hθτ), ui_fi_Vu_eq_V hC hdC hV hVu henv hfoc⟩

/-! ## Exercise 23.5 -/

/-- LS, Exercise 23.5(a), p. 1008: with two effort levels `{0, a}`, the incentive constraint
`u(c) − a + β[π(a)V^e + (1 − π(a))V^u] ≥ u(c) + β[π(0)V^e + (1 − π(0))V^u]` is equivalent to
`β(π(a) − π(0))(V^e − V^u) ≥ a`, and, when `β(π(a) − π(0)) > 0`, to
`V^u ≤ V̄ = V^e − a/(β(π(a) − π(0)))`: it bounds the continuation value and does not involve `c`. -/
theorem exercise_23_5_a {β πa π0 a Ve Vu uc : ℝ} :
    (uc + β * (π0 * Ve + (1 - π0) * Vu) ≤ uc - a + β * (πa * Ve + (1 - πa) * Vu) ↔
      a ≤ β * (πa - π0) * (Ve - Vu)) ∧
      (0 < β * (πa - π0) → (a ≤ β * (πa - π0) * (Ve - Vu) ↔ Vu ≤ Ve - a / (β * (πa - π0)))) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun hk => ?_⟩
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hk]
  constructor <;> intro h <;> linarith

/-- The Lagrangian of Exercise 23.5(b): the full-information Lagrangian with `p ≡ π(a)` less
`ν[β(π(a) − π(0))(V^e − V^u) − a]`. -/
def ex_twoLagr (β πa π0 a Ve V θ ν : ℝ) (u C : ℝ → ℝ) (c Vu : ℝ) : ℝ :=
  ui_fiLagr β Ve V θ u (fun _ => πa) C c a Vu - ν * (β * (πa - π0) * (Ve - Vu) - a)

/-- LS, Exercise 23.5(b): the first-order conditions. The derivative in `c` vanishes iff
`θ = 1/u′(c)`, and the derivative in `V^u`, `β(1 − π(a))(C′(V^u) − θ) + νβ(π(a) − π(0))`,
vanishes iff `C′(V^u) = θ − ν(π(a) − π(0))/(1 − π(a))`. -/
theorem exercise_23_5_b_foc {β πa π0 a Ve V θ ν c Vu du dC : ℝ} {u C : ℝ → ℝ}
    (huc : HasDerivAt u du c) (hdu : du ≠ 0) (hC : HasDerivAt C dC Vu) (hβ : β ≠ 0)
    (hπ1 : πa ≠ 1) :
    HasDerivAt (fun y => ex_twoLagr β πa π0 a Ve V θ ν u C y Vu) (1 - θ * du) c ∧
      (1 - θ * du = 0 ↔ θ = 1 / du) ∧
      HasDerivAt (fun y => ex_twoLagr β πa π0 a Ve V θ ν u C c y)
        (β * (1 - πa) * (dC - θ) + ν * (β * (πa - π0))) Vu ∧
      (β * (1 - πa) * (dC - θ) + ν * (β * (πa - π0)) = 0 ↔
        dC = θ - ν * ((πa - π0) / (1 - πa))) := by
  have hb : 1 - πa ≠ 0 := sub_ne_zero.2 (Ne.symm hπ1)
  have hk : β * (1 - πa) ≠ 0 := mul_ne_zero hβ hb
  obtain ⟨h1, e1⟩ := eq_23_2_7a (β := β) (Ve := Ve) (V := V) (θ := θ) (a := a) (Vu := Vu)
    (p := fun _ => πa) (C := C) huc hdu
  obtain ⟨h3, -⟩ := eq_23_2_7c (Ve := Ve) (V := V) (θ := θ) (c := c) (a := a) (u := u)
    (p := fun _ => πa) hC hk
  refine ⟨by simpa [ex_twoLagr] using h1.sub_const (ν * (β * (πa - π0) * (Ve - Vu) - a)), e1,
    ?_, ?_⟩
  · have h := h3.sub ((((hasDerivAt_id Vu).const_mul (-(β * (πa - π0)))).add_const
      (β * (πa - π0) * Ve - a)).const_mul ν)
    convert h using 1
    · funext y
      simp only [ex_twoLagr, id, Pi.sub_apply]
      ring
    · ring
  · have e : θ - ν * ((πa - π0) / (1 - πa)) =
        (β * (1 - πa) * θ - ν * (β * (πa - π0))) / (β * (1 - πa)) := by
      field_simp
    rw [e, eq_div_iff hk]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

/-- LS, Exercise 23.5(b): if the incentive multiplier is positive, `C′(V^u) < C′(V)`, so
`V^u < V` and next period's consumption is lower: benefits decline. -/
theorem exercise_23_5_b {S U : Set ℝ} {C dC u du : ℝ → ℝ} {πa π0 V Vu θ θ' ν c c' : ℝ}
    (hC : ConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hdupos : ∀ y ∈ U, 0 < du y) (hV : V ∈ S) (hVu : Vu ∈ S) (hc : c ∈ U) (hc' : c' ∈ U)
    (hπ : π0 < πa) (hπ1 : πa < 1) (hν : 0 < ν) (hθ : θ = 1 / du c) (henv : dC V = θ)
    (hfoc : dC Vu = θ - ν * ((πa - π0) / (1 - πa))) (hθ' : θ' = 1 / du c') (henv' : dC Vu = θ') :
    Vu < V ∧ c' < c := by
  have hlt : dC Vu < dC V := by
    rw [hfoc, henv]
    have : 0 < ν * ((πa - π0) / (1 - πa)) := mul_pos hν (div_pos (by linarith) (by linarith))
    linarith
  refine ⟨ui_lt_of_deriv_lt hC hdC hVu hV hlt, ?_⟩
  rw [henv', hθ', henv, hθ] at hlt
  exact ui_lt_of_inv_deriv_lt hu hdu hdupos hc' hc hlt

/-- LS, Exercise 23.5(b), corrected: benefits fall at most once. Since the incentive constraint is
`V^u ≤ V̄` and does not involve consumption, along a spell satisfying the envelope condition,
the first-order condition `C′(V_{t+1}) = θ_t − ν_tκ` (`κ = (π(a) − π(0))/(1 − π(a)) > 0`), the
constraint and complementary slackness, with `C` strictly convex: the multiplier is zero from
period 1 on, the promised value and consumption are constant from period 1 on, `c_1 ≤ c_0`, and
`c_1 < c_0` iff `ν_0 > 0`. "Benefits decline as the duration of unemployment grows" holds only in
this weak sense. -/
theorem exercise_23_5_b_once {S U : Set ℝ} {C dC u du : ℝ → ℝ} {κ Vbar : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hdupos : ∀ y ∈ U, 0 < du y) (hκ : 0 < κ) (V c θ ν : ℕ → ℝ) (hV : ∀ t, V t ∈ S)
    (hc : ∀ t, c t ∈ U) (hθ : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (hfoc : ∀ t, dC (V (t + 1)) = θ t - ν t * κ) (hν : ∀ t, 0 ≤ ν t)
    (hcs : ∀ t, ν t * (Vbar - V (t + 1)) = 0) (hIC : ∀ t, V (t + 1) ≤ Vbar) :
    (∀ t, 1 ≤ t → V t = V 1 ∧ c t = c 1) ∧ c 1 ≤ c 0 ∧ (c 1 < c 0 ↔ 0 < ν 0) := by
  have hν0 : ∀ t, 1 ≤ t → ν t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < ν t := lt_of_le_of_ne (hν t) (Ne.symm hne)
    have hbind : V (t + 1) = Vbar := by
      rcases mul_eq_zero.1 (hcs t) with h | h
      · exact absurd h hne
      · linarith
    have hlt : dC (V (t + 1)) < dC (V t) := by
      rw [hfoc, henv]
      have := mul_pos hpos hκ
      linarith
    have h1 := ui_lt_of_deriv_lt hC.convexOn hdC (hV _) (hV _) hlt
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have := hIC k
    linarith
  have hstep : ∀ t, 1 ≤ t → V (t + 1) = V t := fun t ht =>
    ui_fi_Vu_eq_V hC hdC (hV t) (hV (t + 1)) (henv t) (by rw [hfoc, hν0 t ht]; ring)
  have hVc : ∀ t, 1 ≤ t → V t = V 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstep n hn, ih]
  have hθ10 : θ 1 = θ 0 - ν 0 * κ := by rw [← henv 1, hfoc 0]
  refine ⟨fun t ht => ⟨hVc t ht, ui_eq_of_inv_deriv_eq hu hdu (hc t) (hc 1)
    (by rw [← hθ, ← hθ, ← henv, ← henv, hVc t ht])⟩, ?_, ?_⟩
  · refine ui_le_of_inv_deriv_le hu hdu hdupos (hc 1) (hc 0) ?_
    rw [← hθ, ← hθ, hθ10]
    have := mul_nonneg (hν 0) hκ.le
    linarith
  · constructor
    · intro hlt
      by_contra hn
      have h0 : ν 0 = 0 := le_antisymm (not_lt.1 hn) (hν 0)
      have : c 1 = c 0 := ui_eq_of_inv_deriv_eq hu hdu (hc 1) (hc 0)
        (by rw [← hθ, ← hθ, hθ10, h0]; ring)
      linarith
    · intro hpos
      refine ui_lt_of_inv_deriv_lt hu hdu hdupos (hc 1) (hc 0) ?_
      rw [← hθ, ← hθ, hθ10]
      have := mul_pos hpos hκ
      linarith

/-- Non-vacuity of `exercise_23_5_b_once`, and the single drop: `C(V) = V²/2`, `u = log`,
`κ = 1`, `V̄ = 1`, `V_t = c_t = θ_t` equal to `2` at `t = 0` and `1` afterwards, `ν_0 = 1`,
`ν_t = 0` for `t ≥ 1`; consumption falls from `2` to `1` and then stays at `1`. -/
theorem exercise_23_5_b_instance :
    let c : ℕ → ℝ := fun t => if t = 0 then 2 else 1
    let ν : ℕ → ℝ := fun t => if t = 0 then 1 else 0
    StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2 / 2) ∧
      (∀ x ∈ (Set.univ : Set ℝ), HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x) ∧
      (∀ t, c t ∈ Set.Ioi (0 : ℝ) ∧ c t = 1 / (c t)⁻¹ ∧ c (t + 1) = c t - ν t * 1 ∧
        0 ≤ ν t ∧ ν t * (1 - c (t + 1)) = 0 ∧ c (t + 1) ≤ 1) ∧ c 1 < c 0 ∧ c 2 = c 1 := by
  intro c ν
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
    intro x
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1
    simp
  refine ⟨?_, fun x _ => hd x, fun t => ?_, by simp [c], by simp [c]⟩
  · refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) ?_
    intro x y hxy
    rw [(hd x).deriv, (hd y).deriv]
    exact hxy
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp [c, ν]
      norm_num
    · have h1 : t ≠ 0 := Nat.pos_iff_ne_zero.1 h
      simp [c, ν, h1]

/-- LS, Exercise 23.5(c): if `π(a) = π(0)`, the incentive constraint `β(π(a) − π(0))(V^e − V^u)
≥ a` fails for every `V^u` since `a > 0`: no contract induces search. With no effort to induce
(`ν = 0`), the first-order and envelope conditions give `V^u = V` and constant benefits. -/
theorem exercise_23_5_c {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β πa π0 a Ve κ V Vu θ θ' c c' : ℝ}
    (hπ : πa = π0) (ha : 0 < a) (hC : StrictConvexOn ℝ S C)
    (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y) (hu : StrictConcaveOn ℝ U u)
    (hdu : ∀ y ∈ U, HasDerivAt u (du y) y) (hV : V ∈ S) (hVu : Vu ∈ S) (hc : c ∈ U)
    (hc' : c' ∈ U) (hθ : θ = 1 / du c) (henv : dC V = θ) (hfoc : dC Vu = θ - 0 * κ)
    (hθ' : θ' = 1 / du c') (henv' : dC Vu = θ') :
    ¬ a ≤ β * (πa - π0) * (Ve - Vu) ∧ Vu = V ∧ c' = c := by
  refine ⟨?_, ui_fi_Vu_eq_V hC hdC hV hVu henv (by rw [hfoc]; ring), ?_⟩
  · rw [hπ, sub_self, mul_zero, zero_mul]
    exact not_le.2 ha
  · exact ui_eq_of_inv_deriv_eq hu hdu hc' hc (by rw [← hθ', ← hθ, ← henv', hfoc]; ring)

/-- The Lagrangian of Exercise 23.5(d): the agency also sets the tax `τ`, so the value of
employment is `u(w − τ)/(1 − β)` and enters both promise keeping and the incentive constraint. -/
noncomputable def ex_twoTaxLagr (β πa π0 a V θ ν w : ℝ) (u C : ℝ → ℝ) (c τ Vu : ℝ) : ℝ :=
  c + β * ((1 - πa) * C Vu - πa * τ / (1 - β)) -
    θ * (u c - a + β * (πa * (u (w - τ) / (1 - β)) + (1 - πa) * Vu) - V) -
    ν * (β * (πa - π0) * (u (w - τ) / (1 - β) - Vu) - a)

/-- LS, Exercise 23.5(d), p. 1008: the Bellman equation with a tax is
`C(V) = min {c + β[(1 − π(a))C(V^u) − π(a)τ/(1 − β)]}` subject to promise keeping with
`V^e = u(w − τ)/(1 − β)` and the incentive constraint `β(π(a) − π(0))(u(w − τ)/(1 − β) − V^u) ≥ a`
(the equivalence is `exercise_23_5_a` with this `V^e`). The derivative of the Lagrangian in `τ`
vanishes iff `1/u′(w − τ) = θ + ν(π(a) − π(0))/π(a)`. -/
theorem exercise_23_5_d {β πa π0 a V θ ν w c τ Vu du : ℝ} {u C : ℝ → ℝ} (hβ0 : β ≠ 0)
    (hβ1 : β < 1) (hπa : πa ≠ 0) (hu : HasDerivAt u du (w - τ)) (hdu : du ≠ 0) :
    HasDerivAt (fun t => ex_twoTaxLagr β πa π0 a V θ ν w u C c t Vu)
        (-(β * πa / (1 - β)) + θ * (β * πa / (1 - β) * du) +
          ν * (β * (πa - π0) / (1 - β) * du)) τ ∧
      (-(β * πa / (1 - β)) + θ * (β * πa / (1 - β) * du) +
          ν * (β * (πa - π0) / (1 - β) * du) = 0 ↔
        1 / du = θ + ν * ((πa - π0) / πa)) := by
  have hb : 1 - β ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have hcomp : HasDerivAt (fun t => u (w - t)) (-du) τ := by
      have := HasDerivAt.comp τ (h₂ := u) hu ((hasDerivAt_id τ).const_sub w)
      rw [mul_neg_one] at this
      exact this
    have h := ((((hasDerivAt_id τ).const_mul (β * πa / (1 - β))).const_sub
      (c + β * (1 - πa) * C Vu)).sub (((hcomp.const_mul (β * πa / (1 - β))).const_add
        (u c - a + β * (1 - πa) * Vu - V)).const_mul θ)).sub
      (((hcomp.const_mul (β * (πa - π0) / (1 - β))).sub_const
        (β * (πa - π0) * Vu + a)).const_mul ν)
    convert h using 1
    · funext t
      simp only [ex_twoTaxLagr, id, Pi.sub_apply]
      ring
    · ring
  · have e1 : -(β * πa / (1 - β)) + θ * (β * πa / (1 - β) * du) +
        ν * (β * (πa - π0) / (1 - β) * du) =
        β / (1 - β) * (du * (θ * πa + ν * (πa - π0)) - πa) := by ring
    have e2 : θ + ν * ((πa - π0) / πa) = (θ * πa + ν * (πa - π0)) / πa := by
      field_simp
    have hk : β / (1 - β) ≠ 0 := div_ne_zero hβ0 hb
    rw [e1, e2, mul_eq_zero, div_eq_div_iff hdu hπa]
    constructor
    · rintro (h | h)
      · exact absurd h hk
      · linarith
    · intro h
      right
      linarith

/-- LS, Exercise 23.5(e): with a tax the incentive multiplier is positive in every period. If
`ν = 0`, the first-order conditions would give `w − τ = c` and `V^u = V`, and promise keeping
would give `(1 − β + βπ(a))(V^e − V) = a`; the incentive constraint
`β(π(a) − π(0))(V^e − V) ≥ a` would then need `β(π(a) − π(0)) ≥ 1 − β + βπ(a)`, which fails. -/
theorem exercise_23_5_e_nu_pos {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β πa π0 a w V Vu c τ θ ν : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hπ0 : 0 ≤ π0) (hπa : π0 < πa) (ha : 0 < a) (hV : V ∈ S) (hVu : Vu ∈ S)
    (hc : c ∈ U) (hτ : w - τ ∈ U) (hθ : θ = 1 / du c) (henv : dC V = θ)
    (hfτ : 1 / du (w - τ) = θ + ν * ((πa - π0) / πa))
    (hfV : dC Vu = θ - ν * ((πa - π0) / (1 - πa))) (hν : 0 ≤ ν)
    (hIC : a ≤ β * (πa - π0) * (u (w - τ) / (1 - β) - Vu))
    (hPK : V = u c - a + β * (πa * (u (w - τ) / (1 - β)) + (1 - πa) * Vu)) : 0 < ν := by
  by_contra hn
  have h0 : ν = 0 := le_antisymm (not_lt.1 hn) hν
  rw [h0, zero_mul, add_zero] at hfτ
  rw [h0, zero_mul, sub_zero] at hfV
  have hce : w - τ = c := ui_eq_of_inv_deriv_eq hu hdu hτ hc (by rw [hfτ, hθ])
  have hVV : Vu = V := ui_fi_Vu_eq_V hC hdC hV hVu henv hfV
  rw [hce, hVV] at hIC
  rw [hce, hVV] at hPK
  set E := u c / (1 - β) with hE
  have hb : 0 < 1 - β := by linarith
  have huc : u c = (1 - β) * E := by rw [hE]; field_simp
  have hD : 0 < 1 - β + β * πa := by nlinarith
  have hkey : (1 - β + β * πa) * (E - V) = a := by rw [huc] at hPK; linarith
  have hEV : 0 < E - V := by
    by_contra h
    have : (1 - β + β * πa) * (E - V) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD.le (not_lt.1 h)
    linarith
  have hlt : β * (πa - π0) < 1 - β + β * πa := by nlinarith
  have := mul_lt_mul_of_pos_right hlt hEV
  linarith

/-- LS, Exercise 23.5(e), p. 1008: "show how the tax `τ` responds to the duration of
unemployment": it rises strictly. Along a spell satisfying the first-order conditions of (d),
the envelope condition, promise keeping, the incentive constraint and complementary slackness,
with `C` strictly convex and `u` strictly concave and increasing: in every period `ν_t > 0`, the
incentive constraint binds, `V_{t+1} < V_t`, and `τ_t < τ_{t+1}`. -/
theorem exercise_23_5_e {S U : Set ℝ} {C dC u du : ℝ → ℝ} {β πa π0 a w : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ y ∈ S, HasDerivAt C (dC y) y)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ y ∈ U, HasDerivAt u (du y) y)
    (hum : StrictMonoOn u U) (hβ0 : 0 < β) (hβ1 : β < 1) (hπ0 : 0 ≤ π0) (hπa : π0 < πa)
    (hπ1 : πa < 1) (ha : 0 < a) (V c τ θ ν : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U)
    (hτ : ∀ t, w - τ t ∈ U) (hθ : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (hfτ : ∀ t, 1 / du (w - τ t) = θ t + ν t * ((πa - π0) / πa))
    (hfV : ∀ t, dC (V (t + 1)) = θ t - ν t * ((πa - π0) / (1 - πa))) (hν : ∀ t, 0 ≤ ν t)
    (hcs : ∀ t, ν t * (β * (πa - π0) * (u (w - τ t) / (1 - β) - V (t + 1)) - a) = 0)
    (hIC : ∀ t, a ≤ β * (πa - π0) * (u (w - τ t) / (1 - β) - V (t + 1)))
    (hPK : ∀ t, V t = u (c t) - a + β * (πa * (u (w - τ t) / (1 - β)) + (1 - πa) * V (t + 1))) :
    ∀ t, 0 < ν t ∧ V (t + 1) < V t ∧ τ t < τ (t + 1) := by
  have hνpos : ∀ t, 0 < ν t := fun t =>
    exercise_23_5_e_nu_pos hC hdC hu hdu hβ0 hβ1 hπ0 hπa ha (hV t) (hV (t + 1)) (hc t) (hτ t)
      (hθ t) (henv t) (hfτ t) (hfV t) (hν t) (hIC t) (hPK t)
  have hk : 0 < β * (πa - π0) := mul_pos hβ0 (by linarith)
  have hbind : ∀ t, u (w - τ t) / (1 - β) = V (t + 1) + a / (β * (πa - π0)) := by
    intro t
    rcases mul_eq_zero.1 (hcs t) with h | h
    · exact absurd h (hνpos t).ne'
    · have : β * (πa - π0) * (u (w - τ t) / (1 - β) - V (t + 1)) = a := by linarith
      have h2 : u (w - τ t) / (1 - β) - V (t + 1) = a / (β * (πa - π0)) := by
        rw [eq_div_iff hk.ne']
        linear_combination this
      linarith
  have hVd : ∀ t, V (t + 1) < V t := by
    intro t
    refine ui_lt_of_deriv_lt hC.convexOn hdC (hV _) (hV _) ?_
    rw [hfV, henv]
    have : 0 < ν t * ((πa - π0) / (1 - πa)) :=
      mul_pos (hνpos t) (div_pos (by linarith) (by linarith))
    linarith
  intro t
  refine ⟨hνpos t, hVd t, ?_⟩
  have hb : 0 < 1 - β := by linarith
  have h1 : u (w - τ (t + 1)) < u (w - τ t) := by
    have := hbind t
    have := hbind (t + 1)
    have h2 : u (w - τ (t + 1)) / (1 - β) < u (w - τ t) / (1 - β) := by
      linarith [hVd (t + 1)]
    exact (div_lt_div_iff_of_pos_right hb).1 h2
  have := (hum.lt_iff_lt (hτ _) (hτ _)).1 h1
  linarith

/-- Non-vacuity of `exercise_23_5_e`, a closed-form path with a rising tax: `β = π(a) = 1/2`,
`π(0) = 0`, `a = (log 6)/2`, `w = 1`, `u = log`, `C(V) = 4e^{V/2}`, `c_t = θ_t = 2^{−t}`,
`ν_t = c_t/2`, employed consumption `w − τ_t = 3c_t/2` and `V_t = 2 log c_t − 2 log 2`. Every
hypothesis of `exercise_23_5_e` holds (the incentive constraint binds), and
`τ_t = 1 − (3/2)2^{−t}` rises. -/
theorem exercise_23_5_e_instance :
    let c : ℕ → ℝ := fun t => (1 / 2) ^ t
    let V : ℕ → ℝ := fun t => 2 * Real.log (c t) - 2 * Real.log 2
    let τ : ℕ → ℝ := fun t => 1 - 3 / 2 * c t
    let a : ℝ := Real.log 6 / 2
    StrictConvexOn ℝ Set.univ (fun x : ℝ => 4 * Real.exp (x / 2)) ∧
      (∀ x ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun x : ℝ => 4 * Real.exp (x / 2)) (2 * Real.exp (x / 2)) x) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt Real.log (x⁻¹) x) ∧
      StrictMonoOn Real.log (Set.Ioi 0) ∧ 0 < a ∧
      ∀ t : ℕ, c t ∈ Set.Ioi (0 : ℝ) ∧ 1 - τ t ∈ Set.Ioi (0 : ℝ) ∧ c t = 1 / (c t)⁻¹ ∧
        2 * Real.exp (V t / 2) = c t ∧
        1 / (1 - τ t)⁻¹ = c t + c t / 2 * ((1 / 2 - 0) / (1 / 2)) ∧
        2 * Real.exp (V (t + 1) / 2) = c t - c t / 2 * ((1 / 2 - 0) / (1 - 1 / 2)) ∧
        0 ≤ c t / 2 ∧
        c t / 2 * (1 / 2 * (1 / 2 - 0) * (Real.log (1 - τ t) / (1 - 1 / 2) - V (t + 1)) - a) = 0 ∧
        a ≤ 1 / 2 * (1 / 2 - 0) * (Real.log (1 - τ t) / (1 - 1 / 2) - V (t + 1)) ∧
        V t = Real.log (c t) - a + 1 / 2 * (1 / 2 * (Real.log (1 - τ t) / (1 - 1 / 2)) +
          (1 - 1 / 2) * V (t + 1)) ∧
        τ t < τ (t + 1) := by
  intro c V τ a
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 4 * Real.exp (x / 2)) (2 * Real.exp (x / 2)) x := by
    intro x
    have := (((hasDerivAt_id' x).div_const 2).exp).const_mul 4
    convert this using 1
    ring
  have hcpos : ∀ t, 0 < c t := fun t => by positivity
  have hcs : ∀ t, c (t + 1) = c t / 2 := fun t => by
    change (1 / 2 : ℝ) ^ (t + 1) = (1 / 2) ^ t / 2
    rw [pow_succ]
    ring
  have hVt : ∀ t, V t = 2 * Real.log (c t) - 2 * Real.log 2 := fun t => rfl
  have hτt : ∀ t, 1 - τ t = 3 / 2 * c t := fun t => by
    change 1 - (1 - 3 / 2 * c t) = _
    ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have ha : a = (Real.log 2 + Real.log 3) / 2 := by
    change Real.log 6 / 2 = _
    rw [h6]
  refine ⟨?_, fun x _ => hd x, strictConcaveOn_log_Ioi,
    fun x hx => Real.hasDerivAt_log (Set.mem_Ioi.1 hx).ne', Real.strictMonoOn_log,
    by rw [ha]; positivity, fun t => ?_⟩
  · refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) ?_
    intro x y hxy
    rw [(hd x).deriv, (hd y).deriv]
    have : Real.exp (x / 2) < Real.exp (y / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  · have hc0 := hcpos t
    have hL1 : Real.log (c (t + 1)) = Real.log (c t) - Real.log 2 := by
      rw [hcs, Real.log_div hc0.ne' (by norm_num)]
    have hL32 : Real.log (1 - τ t) = Real.log 3 - Real.log 2 + Real.log (c t) := by
      rw [hτt, Real.log_mul (by norm_num) hc0.ne', Real.log_div (by norm_num) (by norm_num)]
    have hexpV' : ∀ r, Real.exp (V r / 2) = c r / 2 := by
      intro r
      rw [hVt, show (2 * Real.log (c r) - 2 * Real.log 2) / 2 = Real.log (c r) - Real.log 2 by
        ring, Real.exp_sub, Real.exp_log (hcpos r), Real.exp_log (by norm_num)]
    have hexpV := hexpV' t
    have hexpV1 : Real.exp (V (t + 1) / 2) = c t / 4 := by
      rw [hexpV', hcs]
      ring
    have hτlt : τ t < τ (t + 1) := by
      change 1 - 3 / 2 * c t < 1 - 3 / 2 * c (t + 1)
      rw [hcs]
      linarith
    refine ⟨hc0, by rw [hτt]; exact Set.mem_Ioi.2 (by positivity), by simp, by rw [hexpV]; ring,
      by rw [hτt]; field_simp; ring, by rw [hexpV1]; ring, by positivity, ?_, ?_, ?_, hτlt⟩
    · rw [hL32, hVt (t + 1), hL1, ha]
      ring
    · rw [hL32, hVt (t + 1), hL1, ha]
      apply le_of_eq
      ring
    · rw [hL32, hVt (t + 1), hL1, ha, hVt t]
      ring

/-! ## Exercise 23.6 -/

/-- Exercise 23.6: the worker's payoff from search effort `b` (net of `u(c)`) when the agency,
with probability `d`, observes the effort of an unsuccessful searcher and then awards the
effort-contingent continuation value `V_o(b)`; otherwise the continuation value is `V^u`. -/
def ex_detPayoff (β Ve d Vu : ℝ) (p Vo : ℝ → ℝ) (b : ℝ) : ℝ :=
  -b + β * (p b * Ve + (1 - p b) * (d * Vo b + (1 - d) * Vu))

/-- Exercise 23.6: the agency's cost `c + β(1 − p(a))[dC(V_o(a)) + (1 − d)C(V^u)]`. -/
def ex_detCost (β d : ℝ) (p C Vo : ℝ → ℝ) (c a Vu : ℝ) : ℝ :=
  c + β * (1 - p a) * (d * C (Vo a) + (1 - d) * C Vu)

/-- LS, Exercise 23.6(a), p. 1009: the Bellman equation is `C(V) = min ex_detCost` over
`(c, a, V^u, V_o(·))` subject to promise keeping `V = u(c) + ex_detPayoff(a)` and the incentive
constraint `ex_detPayoff(b) ≤ ex_detPayoff(a)` for all `b ≥ 0`. With `d = 0` it is the
Hopenhayn–Nicolini problem: the payoff is the objective of (23.2.3) and the cost that of
(23.2.5). -/
theorem exercise_23_6_a (β Ve Vu c a b : ℝ) (p C Vo : ℝ → ℝ) :
    ex_detPayoff β Ve 0 Vu p Vo b = ui_searchObj 0 β Ve p Vu b ∧
      ex_detCost β 0 p C Vo c a Vu = c + β * (1 - p a) * C Vu := by
  constructor
  · simp only [ex_detPayoff, ui_searchObj]
    ring
  · simp only [ex_detCost]
    ring

/-- LS, Exercise 23.6(a): detection helps. If observed searchers get at most `V^u` and a
compliant one gets exactly `V^u` (`V_o ≤ V^u`, `V_o(a) = V^u`), then a contract that is incentive
compatible with detection probability `d` stays so for every `d′ ≥ d`; in particular every
contract feasible without detection (`d = 0`) is feasible with detection. -/
theorem exercise_23_6_a_mono {β Ve Vu a d d' : ℝ} {p Vo : ℝ → ℝ} (hβ : 0 ≤ β)
    (hp1 : ∀ b, 0 ≤ b → p b ≤ 1) (hpun : ∀ b, Vo b ≤ Vu) (hrec : Vo a = Vu) (hdd : d ≤ d')
    (hIC : ∀ b, 0 ≤ b → ex_detPayoff β Ve d Vu p Vo b ≤ ex_detPayoff β Ve d Vu p Vo a) :
    ∀ b, 0 ≤ b → ex_detPayoff β Ve d' Vu p Vo b ≤ ex_detPayoff β Ve d' Vu p Vo a := by
  intro b hb
  have hdiff : ∀ x, ex_detPayoff β Ve d' Vu p Vo x =
      ex_detPayoff β Ve d Vu p Vo x + β * (1 - p x) * ((d' - d) * (Vo x - Vu)) := by
    intro x
    simp only [ex_detPayoff]
    ring
  rw [hdiff, hdiff, hrec, sub_self, mul_zero, mul_zero, add_zero]
  have h1 : 0 ≤ β * (1 - p b) := mul_nonneg hβ (by linarith [hp1 b hb])
  have h2 : (d' - d) * (Vo b - Vu) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hpun b])
  have := mul_nonpos_of_nonneg_of_nonpos h1 h2
  linarith [hIC b hb]

/-- LS, Exercise 23.6(b): the first-order approach breaks down with partial observation. The
payoff has derivative `−1 + β[p′(a)(V^e − dV_o(a) − (1 − d)V^u) + (1 − p(a))dV_o′(a)]`, so for
any `d > 0` and any `(a, V^u)` with `p(a) < 1` an affine schedule `V_o(b) = V^u + s(b − a)`
(no reward on the equilibrium path) satisfies the local incentive condition at `a`: under the
first-order approach the agency could implement any effort, including the full-information
allocation, at no cost, so the local condition cannot characterise the optimal contract. -/
theorem exercise_23_6_b_local {β Ve d Vu a dp : ℝ} {p : ℝ → ℝ} (hp : HasDerivAt p dp a)
    (hβ : β ≠ 0) (hd : d ≠ 0) (hpa : p a ≠ 1) :
    ∃ s : ℝ, HasDerivAt (ex_detPayoff β Ve d Vu p (fun b => Vu + s * (b - a))) 0 a := by
  have hk : β * (1 - p a) * d ≠ 0 := mul_ne_zero (mul_ne_zero hβ (sub_ne_zero.2 (Ne.symm hpa))) hd
  refine ⟨(1 - β * dp * (Ve - Vu)) / (β * (1 - p a) * d), ?_⟩
  set s := (1 - β * dp * (Ve - Vu)) / (β * (1 - p a) * d) with hs
  have hVo : HasDerivAt (fun b => Vu + s * (b - a)) s a := by
    have := (((hasDerivAt_id a).sub_const a).const_mul s).const_add Vu
    simpa using this
  have h := (hasDerivAt_id a).neg.add (((hp.mul_const Ve).add
    (((hp.const_sub 1).mul ((hVo.const_mul d).add_const ((1 - d) * Vu))))).const_mul β)
  have hval : -1 + β * (dp * Ve + (-dp * (d * (Vu + s * (a - a)) + (1 - d) * Vu) +
      (1 - p a) * (d * s))) = 0 := by
    rw [hs]
    field_simp
    ring
  rw [← hval]
  convert h using 1
  funext b
  simp only [ex_detPayoff, id, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]

/-- LS, Exercise 23.6(b): harsher punishment of detected deviations relaxes the incentive
constraint. If `V_o′ ≤ V_o` everywhere, with equality at the recommended effort, and `d ≥ 0`,
every contract incentive compatible under `V_o` is incentive compatible under `V_o′`. -/
theorem exercise_23_6_b_punish {β Ve d Vu a : ℝ} {p Vo Vo' : ℝ → ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d)
    (hp1 : ∀ b, 0 ≤ b → p b ≤ 1) (hon : Vo' a = Vo a) (hoff : ∀ b, Vo' b ≤ Vo b)
    (hIC : ∀ b, 0 ≤ b → ex_detPayoff β Ve d Vu p Vo b ≤ ex_detPayoff β Ve d Vu p Vo a) :
    ∀ b, 0 ≤ b → ex_detPayoff β Ve d Vu p Vo' b ≤ ex_detPayoff β Ve d Vu p Vo' a := by
  intro b hb
  have hdiff : ∀ x, ex_detPayoff β Ve d Vu p Vo' x =
      ex_detPayoff β Ve d Vu p Vo x + β * (1 - p x) * (d * (Vo' x - Vo x)) := by
    intro x
    simp only [ex_detPayoff]
    ring
  rw [hdiff, hdiff, hon, sub_self, mul_zero, mul_zero, add_zero]
  have h1 : 0 ≤ β * (1 - p b) := mul_nonneg hβ (by linarith [hp1 b hb])
  have h2 : d * (Vo' b - Vo b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd (by linarith [hoff b])
  have := mul_nonpos_of_nonneg_of_nonpos h1 h2
  linarith [hIC b hb]

end LS.UnemploymentInsurance
