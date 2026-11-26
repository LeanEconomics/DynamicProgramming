/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Exercises3
import LSSearchUnemployment.Firing

/-!
# Exercises 6.11, 6.14, 6.16 and 6.22: effort and taxes, temporary insurance, seasonal firing,
reclassification (LS, pp. 211–219)

* Exercise 6.11 (Pissarides): with net wage `n(w) = w − T(w)`, firing rate `α` and value `U` of
  unemployment, the employed value is `E(w) = (n(w) + βαU)/(1 − β(1 − α))`
  (`exercise_6_11_a_employed`); the acceptance decision `E(w) ≥ 1 + z + βU` does not involve the
  effort `e`, and is an upper set when `n` is nondecreasing (`exercise_6_11_a_accept`); the
  interior effort condition is `π′(e)∫(E(w) − R)⁺ dF = 1` (`exercise_6_11_a_foc`). For
  `T(w) = t(w − a)`: the reservation wage falls with `a`, the surplus `∫(E − R)⁺` rises with `a`,
  and so effort rises (`exercise_6_11_b`, `exercise_6_11_b_effort`); a rise in `t` raises the
  reservation wage iff the reservation wage exceeds `a` (`exercise_6_11_c`).
* Exercise 6.14: temporary compensation `γ` in the first period of unemployment. Without quits
  the values are McCall's with `c = 0` and the reservation wages are
  `w̄₁ = w̄₊ + (1 − β)γ > w̄₊` (`exercise_6_14_a`, `exercise_6_14_b`), so the hazard of leaving
  unemployment rises after the first period (`exercise_6_14_c`). With quits, the pair (value of
  quitting `A`, value `Q₊` of the ineligible unemployed) is the fixed point of a
  `β`-contraction (`ex614_contracting`); `vᵉ(w) = max{w/(1 − β), A}` solves the employed Bellman
  equation (`exercise_6_14_d`); the three reservation wages satisfy
  `w^{u+} ≤ w^{u1} ≤ wᵉ = (1 − β)A` (`exercise_6_14_e`).
* Exercise 6.16: firing with probability `π` at the start of odd periods only. The employed
  values are affine and increasing in `w` (`exercise_6_16_a`); the pair of unemployed values is
  the fixed point of a `β`-contraction (`ex616_contracting`); the policy is a pair of
  reservation wages, one for odd and one for even periods (`exercise_6_16_b`).
* Exercise 6.22: reclassification at rate `α` (a new draw that may be refused by quitting). The
  continuation value is the fixed point of a `β`-contraction (`ex622_contracting`); the employed
  value is `E(w) = (w + βαm)/(1 − β(1 − α))` (`exercise_6_22_a`); the same reservation wage
  governs acceptance by the unemployed and quitting by reclassified workers
  (`exercise_6_22_bc`), and the per-period quit probability is `αF(w̄⁻)` (`exercise_6_22_d`).

Departures. Exercise 6.11(b)–(c): the comparative statics are proved holding the value of
unemployment `U` fixed (the effect through the reservation-wage and surplus equations), as in the
book's suggested argument; the general-equilibrium response of `U` is not signed.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set
open SargentStachurski.AdditionalApplications (hstar wstar)

/-- Integrals of functions within `K` of each other are within `K`. -/
theorem ex_abs_integral_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {K : ℝ}
    (h : ∀ x, |f x - g x| ≤ K) : |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ K := by
  rw [← integral_sub hf hg]
  refine (abs_integral_le_integral_abs).trans ?_
  have := integral_mono (f := fun x => |f x - g x|) (hf.sub hg).abs (integrable_const K) h
  simpa using this

/-! ## Exercise 6.11 -/

/-- Exercise 6.11: the value of employment at `w`, `E(w) = (n(w) + βαU)/(1 − β(1 − α))`. -/
noncomputable def ex611E (n : ℝ → ℝ) (β α U w : ℝ) : ℝ := (n w + β * α * U) / (1 - β * (1 - α))

/-- LS, Exercise 6.11(a), p. 211: `E(w) = n(w) + β[(1 − α)E(w) + αU]`. -/
theorem exercise_6_11_a_employed (n : ℝ → ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) (U w : ℝ) :
    ex611E n β α U w = n w + β * ((1 - α) * ex611E n β α U w + α * U) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  rw [ex611E]
  field_simp
  ring

/-- LS, Exercise 6.11(a), p. 211: accepting (worth `−e + E(w)`) beats rejecting (worth
`1 − e + z + βU`) iff `E(w) ≥ R = 1 + z + βU`, whatever the effort `e`; for a nondecreasing net
wage the acceptance set is an upper set (the reservation-wage property). -/
theorem exercise_6_11_a_accept {n : ℝ → ℝ} (hn : Monotone n) {β α : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hα0 : 0 ≤ α) (U z e : ℝ) :
    (∀ w, 1 - e + z + β * U ≤ -e + ex611E n β α U w ↔ 1 + z + β * U ≤ ex611E n β α U w) ∧
      Monotone (ex611E n β α U) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  refine ⟨fun w => ⟨fun h => by linarith, fun h => by linarith⟩, fun w w' h => ?_⟩
  exact div_le_div_of_nonneg_right (by linarith [hn h]) hD.le

/-- LS, Exercise 6.11(a), p. 211: at an interior optimum, effort solves
`π′(e) S = 1` with `S = ∫ (E(w) − R)⁺ dF` the expected surplus of an offer. -/
theorem exercise_6_11_a_foc {π' dπ : ℝ → ℝ} (hπ : ∀ e, HasDerivAt π' (dπ e) e) {R S e₀ : ℝ}
    (hmax : IsLocalMax (fun e => -e + R + π' e * S) e₀) : dπ e₀ * S = 1 := by
  have hd : HasDerivAt (fun e => -e + R + π' e * S) (-1 + 0 + dπ e₀ * S) e₀ :=
    (((hasDerivAt_neg e₀).add (hasDerivAt_const e₀ R))).add ((hπ e₀).mul_const S)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, Exercise 6.11(b), p. 211: with `T(w) = t(w − a)`, `0 < t < 1`, the reservation wage
solving `(1 − t)w̄ + ta = K` (`K = (1 − β(1 − α))R − βαU`) is strictly decreasing in `a`, and
the surplus `S(a) = ∫ (E(w) − R)⁺ dF` is nondecreasing in `a`. -/
theorem exercise_6_11_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {β α t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (ht1 : t < 1) (ht0 : 0 < t)
    (K U R : ℝ) :
    (∀ a, (1 - t) * ((K - t * a) / (1 - t)) + t * a = K) ∧
      StrictAnti (fun a => (K - t * a) / (1 - t)) ∧
      Monotone (fun a => ∫ w, max (ex611E (fun w => (1 - t) * w + t * a) β α U w - R) 0 ∂φ) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  have ht : 0 < 1 - t := sub_pos.2 ht1
  refine ⟨fun a => by field_simp; ring, fun a a' h => ?_, fun a a' h => ?_⟩
  · exact div_lt_div_of_pos_right (by nlinarith) ht
  · have hI : ∀ b, Integrable (fun w => max (ex611E (fun w => (1 - t) * w + t * b) β α U w - R) 0)
        φ := fun b => by
      simp only [ex611E]
      exact (((((hi.const_mul (1 - t)).add (integrable_const _)).add
        (integrable_const _)).div_const _).sub (integrable_const R)).sup (integrable_const 0)
    refine integral_mono (hI a) (hI a') fun w => max_le_max ?_ le_rfl
    simp only [ex611E]
    have := mul_le_mul_of_nonneg_left h ht0.le
    have := div_le_div_of_nonneg_right (by linarith : (1 - t) * w + t * a + β * α * U ≤
      (1 - t) * w + t * a' + β * α * U) hD.le
    linarith

/-- LS, Exercise 6.11(b), p. 211: with `π′` strictly decreasing (`π″ < 0`), a larger surplus
`S` gives strictly larger effort: if `π′(e₁)S₁ = 1 = π′(e₂)S₂` and `0 < S₁ < S₂` then `e₁ < e₂`.
Higher effort and a lower reservation wage both raise the probability of accepting employment. -/
theorem exercise_6_11_b_effort {dπ : ℝ → ℝ} (hd : StrictAnti dπ) {S₁ S₂ e₁ e₂ : ℝ}
    (hS₁ : 0 < S₁) (hS : S₁ < S₂) (h₁ : dπ e₁ * S₁ = 1) (h₂ : dπ e₂ * S₂ = 1) : e₁ < e₂ := by
  by_contra hle
  have h := hd.antitone (not_lt.1 hle)
  have hp : 0 < dπ e₁ := by
    by_contra hneg
    nlinarith [not_lt.1 hneg]
  nlinarith

/-- LS, Exercise 6.11(c), p. 211: the reservation wage `(K − ta)/(1 − t)` rises with the tax
rate `t` iff `K > a`, i.e. iff the reservation wage exceeds `a`: then a rise in `t` has the
opposite effect to a rise in `a`. -/
theorem exercise_6_11_c {K a t₁ t₂ : ℝ} (ht : t₁ < t₂) (ht₂ : t₂ < 1) :
    (K - t₁ * a) / (1 - t₁) < (K - t₂ * a) / (1 - t₂) ↔ a < K := by
  have h1 : 0 < 1 - t₁ := by linarith
  have h2 : 0 < 1 - t₂ := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-! ## Exercise 6.14 -/

/-- LS, Exercise 6.14(a), p. 213: without quits, the ineligible unemployed worker has McCall's
value with `c = 0`, `v₊(w) = max{w/(1 − β), β∫v₊ dF}`, and the eligible one has
`v₁(w) = max{w/(1 − β), γ + β∫v₊ dF}`; each policy is a reservation wage, `w̄₊ = (1 − β)h₊` and
`w̄₁ = (1 − β)(γ + h₊)` with `h₊ = β∫v₊`: a time-varying reservation-wage strategy. -/
theorem exercise_6_14_a {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (γ : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    mcVal φ hi 0 hβ0 hβ1 w = max (w / (1 - β)) (β * ∫ x, mcVal φ hi 0 hβ0 hβ1 x ∂φ) ∧
      (β * ∫ x, mcVal φ hi 0 hβ0 hβ1 x ∂φ ≤ w / (1 - β) ↔ wstar φ hi 0 hβ0 hβ1 ≤ w) ∧
      (γ + β * ∫ x, mcVal φ hi 0 hβ0 hβ1 x ∂φ ≤ w / (1 - β) ↔
        (1 - β) * (γ + hstar φ hi 0 hβ0 hβ1) ≤ w) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hh : β * ∫ x, mcVal φ hi 0 hβ0 hβ1 x ∂φ = hstar φ hi 0 hβ0 hβ1 := by
    rw [mc_hstar_eq hi 0 hβ0 hβ1, zero_add]
    rfl
  refine ⟨by rw [eq_6_3_1 hi 0 hβ0 hβ1 w, zero_add], ?_, ?_⟩
  · rw [hh, wstar, le_div_iff₀ hp, mul_comm]
  · rw [hh, le_div_iff₀ hp, mul_comm]

/-- LS, Exercise 6.14(b), p. 213: the reservation wage is `w̄₁ = w̄₊ + (1 − β)γ` in the first
period of unemployment and `w̄₊` thereafter: it falls with duration, then stays constant. -/
theorem exercise_6_14_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {γ : ℝ}
    (hγ : 0 < γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - β) * (γ + hstar φ hi 0 hβ0 hβ1) = wstar φ hi 0 hβ0 hβ1 + (1 - β) * γ ∧
      wstar φ hi 0 hβ0 hβ1 < (1 - β) * (γ + hstar φ hi 0 hβ0 hβ1) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨by rw [wstar]; ring, ?_⟩
  rw [wstar]
  nlinarith

/-- LS, Exercise 6.14(c), p. 213: the hazard of leaving unemployment (the probability of an
acceptable offer) is weakly higher after the first period. -/
theorem exercise_6_14_c {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {γ : ℝ}
    (hγ : 0 < γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    φ (Ici ((1 - β) * (γ + hstar φ hi 0 hβ0 hβ1))) ≤ φ (Ici (wstar φ hi 0 hβ0 hβ1)) :=
  measure_mono (Ici_subset_Ici.2 (exercise_6_14_b hi hγ hβ0 hβ1).2.le)

/-- Exercise 6.14(d): the value of accepting `w′` when quits are allowed,
`w′ + β max{w′/(1 − β), A}`. -/
noncomputable def ex614g (β A x : ℝ) : ℝ := x + β * max (x / (1 - β)) A

/-- Exercise 6.14(d): the map `(A, Q₊) ↦ (∫ max{g, γ + βQ₊} dF, ∫ max{g, βQ₊} dF)`. -/
noncomputable def ex614S (φ : Measure ℝ) (γ β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (∫ x, max (ex614g β p.1 x) (γ + β * p.2) ∂φ, ∫ x, max (ex614g β p.1 x) (β * p.2) ∂φ)

theorem ex614g_integrable {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (β A : ℝ) : Integrable (ex614g β A) φ :=
  hi.add (((hi.div_const _).sup (integrable_const A)).const_mul β)

theorem ex614g_lip {β : ℝ} (hβ0 : 0 ≤ β) (A A' x : ℝ) :
    |ex614g β A x - ex614g β A' x| ≤ β * |A - A'| := by
  rw [ex614g, ex614g, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  rw [max_comm _ A, max_comm _ A']
  exact abs_max_sub_max_le_abs _ _ _

/-- LS, Exercise 6.14(d), p. 213: the map of the two scalar values is a `β`-contraction. -/
theorem ex614_contracting {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (γ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ContractingWith ⟨β, hβ0⟩ (ex614S φ γ β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, ex614S]
  change max _ _ ≤ β * _
  have hm : ∀ b b' : ℝ, |b - b'| ≤ β * max |p.1 - p'.1| |p.2 - p'.2| → ∀ x,
      |max (ex614g β p.1 x) b - max (ex614g β p'.1 x) b'| ≤
        β * max |p.1 - p'.1| |p.2 - p'.2| := fun b b' hb x =>
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((ex614g_lip hβ0 _ _ x).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ0)) hb)
  have h2 : |β * p.2 - β * p'.2| ≤ β * max |p.1 - p'.1| |p.2 - p'.2| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hβ0
  have h1 : |γ + β * p.2 - (γ + β * p'.2)| ≤ β * max |p.1 - p'.1| |p.2 - p'.2| := by
    rw [add_sub_add_left_eq_sub]
    exact h2
  refine max_le (ex_abs_integral_sub_le ?_ ?_ (hm _ _ h1))
    (ex_abs_integral_sub_le ?_ ?_ (hm _ _ h2))
  · exact (ex614g_integrable hi β _).sup (integrable_const _)
  · exact (ex614g_integrable hi β _).sup (integrable_const _)
  · exact (ex614g_integrable hi β _).sup (integrable_const _)
  · exact (ex614g_integrable hi β _).sup (integrable_const _)

/-- LS, Exercise 6.14(d), p. 213: with `(A, Q₊)` the fixed point, `vᵉ(w) = max{w/(1 − β), A}`,
`v₁ᵘ(w′) = max{w′ + βvᵉ(w′), γ + βQ₊}` and `v₊ᵘ(w′) = max{w′ + βvᵉ(w′), βQ₊}` solve the Bellman
equations `vᵉ(w) = max{w + βvᵉ(w), ∫v₁ᵘ dF}`, `Q₊ = ∫v₊ᵘ dF`. -/
theorem exercise_6_14_d {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (γ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let p := ContractingWith.fixedPoint _ (ex614_contracting hi γ hβ0 hβ1)
    let ve := fun w : ℝ => max (w / (1 - β)) p.1
    (∀ w, ve w = max (w + β * ve w) (∫ x, max (x + β * ve x) (γ + β * p.2) ∂φ)) ∧
      p.2 = ∫ x, max (x + β * ve x) (β * p.2) ∂φ := by
  intro p ve
  have hfix : ex614S φ γ β p = p :=
    ContractingWith.fixedPoint_isFixedPt (ex614_contracting hi γ hβ0 hβ1)
  have hA : ∫ x, max (x + β * ve x) (γ + β * p.2) ∂φ = p.1 := by
    conv_rhs => rw [← hfix]
    rfl
  refine ⟨fun w => ?_, ?_⟩
  · rw [hA]
    exact (fire_scalar hβ1).2 rfl
  · conv_lhs => rw [← hfix]
    rfl

/-- LS, Exercise 6.14(e), p. 214: the three reservation wages. An employed worker stays iff
`w ≥ wᵉ = (1 − β)A`; acceptance by the unemployed is an upper set (the acceptance value
`w′ + βvᵉ(w′)` is increasing); an eligible unemployed worker accepts `wᵉ`, and whatever she
accepts an ineligible one accepts: `w^{u+} ≤ w^{u1} ≤ wᵉ`. The value of quitting is at least
`γ + βQ₊`. -/
theorem exercise_6_14_e {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let p := ContractingWith.fixedPoint _ (ex614_contracting hi γ hβ0 hβ1)
    (∀ w, p.1 ≤ w / (1 - β) ↔ (1 - β) * p.1 ≤ w) ∧ StrictMono (ex614g β p.1) ∧
      γ + β * p.2 ≤ ex614g β p.1 ((1 - β) * p.1) ∧
      (∀ x, γ + β * p.2 ≤ ex614g β p.1 x → β * p.2 ≤ ex614g β p.1 x) ∧ γ + β * p.2 ≤ p.1 := by
  intro p
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hfix : ex614S φ γ β p = p :=
    ContractingWith.fixedPoint_isFixedPt (ex614_contracting hi γ hβ0 hβ1)
  have hA : p.1 = ∫ x, max (ex614g β p.1 x) (γ + β * p.2) ∂φ := by
    conv_lhs => rw [← hfix]
    rfl
  have hAge : γ + β * p.2 ≤ p.1 := by
    have h := integral_mono (integrable_const (γ + β * p.2))
      ((ex614g_integrable hi β p.1).sup (integrable_const _))
      fun x => le_max_right (ex614g β p.1 x) (γ + β * p.2)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    change γ + β * p.2 ≤ ∫ x, max (ex614g β p.1 x) (γ + β * p.2) ∂φ at h
    linarith
  refine ⟨fun w => by rw [le_div_iff₀ hp, mul_comm], fun x y h => ?_, ?_,
    fun x h => le_trans (by linarith) h, hAge⟩
  · simp only [ex614g]
    have := mul_le_mul_of_nonneg_left
      (max_le_max (div_le_div_of_nonneg_right h.le hp.le) (le_refl p.1)) hβ0
    linarith
  · have e : ex614g β p.1 ((1 - β) * p.1) = p.1 := by
      simp only [ex614g]
      rw [mul_div_cancel_left₀ _ hp.ne', max_self]
      ring
    rw [e]
    exact hAge

/-! ## Exercise 6.16 -/

/-- Exercise 6.16: `D = 1 − β²(1 − π)`. -/
noncomputable def ex616D (β π' : ℝ) : ℝ := 1 - β ^ 2 * (1 - π')

/-- Exercise 6.16: the employed value at the start of an even period (no firing this period),
`Jₑ(w) = (w(1 + β(1 − π)) + βπUₒ)/D`. -/
noncomputable def ex616Je (β π' Uo w : ℝ) : ℝ :=
  (w * (1 + β * (1 - π')) + β * π' * Uo) / ex616D β π'

/-- Exercise 6.16: the employed value in an odd period after surviving the firing draw,
`Jₒ(w) = w + βJₑ(w)`. -/
noncomputable def ex616Jo (β π' Uo w : ℝ) : ℝ := w + β * ex616Je β π' Uo w

theorem ex616D_pos {β π' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hπ0 : 0 ≤ π') :
    0 < ex616D β π' := by
  rw [ex616D]
  nlinarith [mul_nonneg (mul_nonneg hβ0 hβ0) hπ0]

/-- LS, Exercise 6.16(a), p. 214: the employed values solve
`Jₒ(w) = w + βJₑ(w)` and `Jₑ(w) = w + β[(1 − π)Jₒ(w) + πUₒ]`, where `Uₒ` is the value of an
unemployed worker at the start of an odd period (a fired worker draws at once). -/
theorem exercise_6_16_a {β π' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hπ0 : 0 ≤ π') (Uo w : ℝ) :
    ex616Jo β π' Uo w = w + β * ex616Je β π' Uo w ∧
      ex616Je β π' Uo w = w + β * ((1 - π') * ex616Jo β π' Uo w + π' * Uo) := by
  have hD := ex616D_pos hβ0 hβ1 hπ0
  refine ⟨rfl, ?_⟩
  simp only [ex616Jo, ex616Je]
  rw [ex616D] at hD ⊢
  field_simp
  ring

/-- Exercise 6.16: the map of the unemployed values at the start of odd and even periods,
`Uₒ = ∫ max{Jₒ, c + βUₑ} dF`, `Uₑ = ∫ max{Jₑ, c + βUₒ} dF`. -/
noncomputable def ex616S (φ : Measure ℝ) (c β π' : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (∫ x, max (ex616Jo β π' p.1 x) (c + β * p.2) ∂φ, ∫ x, max (ex616Je β π' p.1 x) (c + β * p.1) ∂φ)

/-- LS, Exercise 6.16(a), p. 214: the seasonal-firing Bellman map is a `β`-contraction. -/
theorem ex616_contracting {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β π' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hπ0 : 0 ≤ π') (hπ1 : π' ≤ 1) :
    ContractingWith ⟨β, hβ0⟩ (ex616S φ c β π') := by
  have hD := ex616D_pos hβ0 hβ1 hπ0
  have hke : β * π' / ex616D β π' ≤ β := by
    rw [div_le_iff₀ hD, ex616D]
    have hb2 : 0 ≤ 1 - β ^ 2 := by nlinarith
    nlinarith [mul_nonneg hβ0 (mul_nonneg (sub_nonneg.2 hπ1) hb2)]
  have hkn : 0 ≤ β * π' / ex616D β π' := div_nonneg (mul_nonneg hβ0 hπ0) hD.le
  have hJe : ∀ U U' x, |ex616Je β π' U x - ex616Je β π' U' x| ≤ β * |U - U'| := fun U U' x => by
    have : ex616Je β π' U x - ex616Je β π' U' x = β * π' / ex616D β π' * (U - U') := by
      simp only [ex616Je]
      field_simp
      ring
    rw [this, abs_mul, abs_of_nonneg hkn]
    exact mul_le_mul_of_nonneg_right hke (abs_nonneg _)
  have hJo : ∀ U U' x, |ex616Jo β π' U x - ex616Jo β π' U' x| ≤ β * |U - U'| := fun U U' x => by
    rw [ex616Jo, ex616Jo, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
    calc β * |ex616Je β π' U x - ex616Je β π' U' x| ≤ 1 * (β * |U - U'|) :=
          mul_le_mul (by linarith) (hJe U U' x) (abs_nonneg _) zero_le_one
      _ = β * |U - U'| := one_mul _
  have hIe : ∀ U, Integrable (ex616Je β π' U) φ := fun U =>
    ((hi.mul_const _).add (integrable_const _)).div_const _
  have hIo : ∀ U, Integrable (ex616Jo β π' U) φ := fun U => hi.add ((hIe U).const_mul β)
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, ex616S]
  change max _ _ ≤ β * _
  have hc : ∀ a a' : ℝ, |c + β * a - (c + β * a')| = β * |a - a'| := fun a a' => by
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  set m := max |p.1 - p'.1| |p.2 - p'.2|
  have b1 : β * |p.1 - p'.1| ≤ β * m := mul_le_mul_of_nonneg_left (le_max_left _ _) hβ0
  have b2 : β * |p.2 - p'.2| ≤ β * m := mul_le_mul_of_nonneg_left (le_max_right _ _) hβ0
  refine max_le (ex_abs_integral_sub_le ((hIo _).sup (integrable_const _))
    ((hIo _).sup (integrable_const _)) fun x => ?_) (ex_abs_integral_sub_le
    ((hIe _).sup (integrable_const _)) ((hIe _).sup (integrable_const _)) fun x => ?_)
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((hJo _ _ x).trans b1)
      ((hc _ _).le.trans b2))
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((hJe _ _ x).trans b1)
      ((hc _ _).le.trans b1))

/-- An affine function with positive slope crosses a level once. -/
theorem ex_affine_iff {s t b w : ℝ} (hs : 0 < s) : b ≤ s * w + t ↔ (b - t) / s ≤ w := by
  rw [div_le_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 6.16(b), p. 215: the optimal policy is a pair of reservation wages: with
`(Uₒ, Uₑ)` the fixed point, an odd-period offer is accepted iff `w ≥ w̄ₒ` and an even-period
offer iff `w ≥ w̄ₑ`, where `w̄ₒ`, `w̄ₑ` are the crossing points of the increasing affine values
`Jₒ`, `Jₑ` with `c + βUₑ`, `c + βUₒ`. -/
theorem exercise_6_16_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β π' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hπ0 : 0 ≤ π') (hπ1 : π' ≤ 1) :
    let p := ContractingWith.fixedPoint _ (ex616_contracting hi c hβ0 hβ1 hπ0 hπ1)
    ex616S φ c β π' p = p ∧ ∃ wo we : ℝ, ∀ w,
      (c + β * p.2 ≤ ex616Jo β π' p.1 w ↔ wo ≤ w) ∧
        (c + β * p.1 ≤ ex616Je β π' p.1 w ↔ we ≤ w) := by
  intro p
  have hD := ex616D_pos hβ0 hβ1 hπ0
  have hse : 0 < (1 + β * (1 - π')) / ex616D β π' :=
    div_pos (by nlinarith [mul_nonneg hβ0 (sub_nonneg.2 hπ1)]) hD
  have hso : 0 < 1 + β * ((1 + β * (1 - π')) / ex616D β π') :=
    by nlinarith [mul_nonneg hβ0 hse.le]
  have ee : ∀ w, ex616Je β π' p.1 w =
      (1 + β * (1 - π')) / ex616D β π' * w + β * π' * p.1 / ex616D β π' := fun w => by
    simp only [ex616Je]
    field_simp
  have eo : ∀ w, ex616Jo β π' p.1 w = (1 + β * ((1 + β * (1 - π')) / ex616D β π')) * w +
      β * (β * π' * p.1 / ex616D β π') := fun w => by
    rw [ex616Jo, ee]
    ring
  refine ⟨ContractingWith.fixedPoint_isFixedPt _,
    (c + β * p.2 - β * (β * π' * p.1 / ex616D β π')) /
      (1 + β * ((1 + β * (1 - π')) / ex616D β π')),
    (c + β * p.1 - β * π' * p.1 / ex616D β π') / ((1 + β * (1 - π')) / ex616D β π'),
    fun w => ⟨?_, ?_⟩⟩
  · rw [eo]
    exact ex_affine_iff hso
  · rw [ee]
    exact ex_affine_iff hse

/-! ## Exercise 6.22 -/

/-- Exercise 6.22: `G(m) = ∫ max{(w + βαm)/(1 − β(1 − α)), c + βm} dF`, the value of an
unemployed worker (or of a reclassified one) before the draw. -/
noncomputable def ex622G (φ : Measure ℝ) (c β α m : ℝ) : ℝ :=
  ∫ x, max ((x + β * α * m) / (1 - β * (1 - α))) (c + β * m) ∂φ

/-- LS, Exercise 6.22(a), p. 218: for `0 ≤ α ≤ 1`, `G` is a `β`-contraction. -/
theorem ex622_contracting {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ContractingWith ⟨β, hβ0⟩ (ex622G φ c β α) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  have hk : β * α / (1 - β * (1 - α)) ≤ β := by
    rw [div_le_iff₀ hD]
    nlinarith [mul_nonneg hβ0 (mul_nonneg (sub_nonneg.2 hα1) (sub_nonneg.2 hβ1.le))]
  have hk0 : 0 ≤ β * α / (1 - β * (1 - α)) := div_nonneg (mul_nonneg hβ0 hα0) hD.le
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun m m' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ β * _
  refine ex_abs_integral_sub_le (((hi.add (integrable_const _)).div_const _).sup
    (integrable_const _)) (((hi.add (integrable_const _)).div_const _).sup
    (integrable_const _)) fun x => (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · change |(x + β * α * m) / (1 - β * (1 - α)) - (x + β * α * m') / (1 - β * (1 - α))| ≤ _
    have : (x + β * α * m) / (1 - β * (1 - α)) - (x + β * α * m') / (1 - β * (1 - α)) =
        β * α / (1 - β * (1 - α)) * (m - m') := by
      field_simp
      ring
    rw [this, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]

/-- LS, Exercise 6.22(a), p. 218: with `m` the fixed point, the employed value
`E(w) = (w + βαm)/(1 − β(1 − α))` solves `E(w) = w + β[(1 − α)E(w) + α∫ max{E(w′), c + βm} dF]`,
and the unemployed value `v(w) = max{E(w), c + βm}` has `∫ v dF = m`. -/
theorem exercise_6_22_a {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let m := ContractingWith.fixedPoint _ (ex622_contracting hi c hβ0 hβ1 hα0 hα1)
    let E := fun w : ℝ => (w + β * α * m) / (1 - β * (1 - α))
    (∫ x, max (E x) (c + β * m) ∂φ = m) ∧
      ∀ w, E w = w + β * ((1 - α) * E w + α * ∫ x, max (E x) (c + β * m) ∂φ) := by
  intro m E
  have hD := fire_D_pos hβ0 hβ1 hα0
  have hm : ∫ x, max (E x) (c + β * m) ∂φ = m :=
    ContractingWith.fixedPoint_isFixedPt (ex622_contracting hi c hβ0 hβ1 hα0 hα1)
  refine ⟨hm, fun w => ?_⟩
  rw [hm]
  simp only [E]
  field_simp
  ring

/-- LS, Exercise 6.22(b)–(c), p. 219: a previously unemployed worker accepts `w` iff
`w ≥ w̄ = (1 − β(1 − α))(c + βm) − βαm`, and a reclassified worker offered `w′` stays iff
`w′ ≥ w̄`: the same comparison `E(w) ≥ c + βm`. -/
theorem exercise_6_22_bc {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (c m w : ℝ) :
    c + β * m ≤ (w + β * α * m) / (1 - β * (1 - α)) ↔
      (1 - β * (1 - α)) * (c + β * m) - β * α * m ≤ w := by
  rw [le_div_iff₀ (fire_D_pos hβ0 hβ1 hα0)]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 6.22(d), p. 219: a previously employed worker quits next period iff he is
reclassified (probability `α`) and draws `w′ < w̄`; the set of such draws is `(−∞, w̄)`, so the
quit probability is `αF(w̄⁻) = α φ((−∞, w̄))`. -/
theorem exercise_6_22_d {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (c m : ℝ) :
    {w : ℝ | (w + β * α * m) / (1 - β * (1 - α)) < c + β * m} =
      Iio ((1 - β * (1 - α)) * (c + β * m) - β * α * m) := by
  ext w
  change (w + β * α * m) / (1 - β * (1 - α)) < c + β * m ↔ w < _
  rw [← not_le, exercise_6_22_bc hβ0 hβ1 hα0, not_le]

end LS.SearchUnemployment
