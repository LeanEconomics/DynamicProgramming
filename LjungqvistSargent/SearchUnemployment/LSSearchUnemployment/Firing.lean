/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.McCall

/-!
# Firing (LS §6.3.5, pp. 169–171)

Each period after the first on a job, the worker is fired with probability `α ∈ (0, 1)`. With
`k = c + βEv̂`, the Bellman equation is
`v̂(w) = max{w + β(1 − α)v̂(w) + βαk, k}`.

* The scalar equation `x = max{a + γx, b}`, `0 ≤ γ < 1`, has the unique solution
  `max{a/(1 − γ), b}` (`fire_scalar`). So for each `w`,
  `v̂(w) = max{(w + βαk)/(1 − β(1 − α)), k}`, the form in the text, and footnote 5's variant `ṽ`
  has the analogous form (`footnote_5`).
* `k` is the unique fixed point of the `β`-contraction
  `G(k) = c + β∫ max{(w + βαk)/(1 − β(1 − α)), k} dF` (`fireG_contracting`, `fireK`); the
  resulting `v̂` solves the Bellman equation (`fire_bellman`) and is its only integrable solution
  (`fire_bellman_unique`).
* (6.3.8): the reservation wage `w̄ = (1 − β)k` satisfies `(w̄ + βαk)/(1 − β(1 − α)) = k`, i.e.
  `w̄/(1 − β) = c + β∫v̂ dF`; `v̂` has the reservation form (`eq_6_3_8`) and is nondecreasing
  (`footnote_6`).
* `v̂ ≤ v` and the reservation wage is lower with firing (`fire_le`); strictly, `v̂ < v`
  everywhere and `w̄_fire < w̄`, when `β > 0` and offers above the no-firing reservation wage have
  positive probability (`fire_lt`).

Departure. The text says `v̂ < v` everywhere and the reservation wage is strictly lower without
qualification. That needs a positive probability of acceptable offers: if every offer is `0`,
the worker never works and `v̂ = v`, `w̄_fire = w̄` (`fire_not_strict`).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set
open SargentStachurski.AdditionalApplications (gfun hstar wstar hstar_eq hstar_unique
  gfun_contracting gfun_mono fixedPoint_ge_of_le)

/-- The scalar equation `x = max{a + γx, b}` with `0 ≤ γ < 1` has the unique solution
`x = max{a/(1 − γ), b}`. -/
theorem fire_scalar {a b γ x : ℝ} (hγ1 : γ < 1) :
    x = max (a + γ * x) b ↔ x = max (a / (1 - γ)) b := by
  have hp : 0 < 1 - γ := sub_pos.2 hγ1
  constructor
  · intro h
    rcases le_total (a + γ * x) b with hab | hab
    · rw [max_eq_right hab] at h
      have : a / (1 - γ) ≤ b := by
        rw [div_le_iff₀ hp]
        subst h
        linarith
      rw [max_eq_right this, h]
    · rw [max_eq_left hab] at h
      have hx : x = a / (1 - γ) := by
        rw [eq_div_iff hp.ne']
        linarith
      rw [hx, max_eq_left]
      rw [← hx]
      linarith
  · intro h
    rcases le_total (a / (1 - γ)) b with hab | hab
    · rw [max_eq_right hab] at h
      subst h
      rw [div_le_iff₀ hp] at hab
      rw [max_eq_right (by linarith)]
    · rw [max_eq_left hab] at h
      have : a + γ * x = x := by
        rw [h]
        field_simp
        ring
      rw [this, max_eq_left (by rw [h]; exact hab)]

variable {φ : Measure ℝ} [IsProbabilityMeasure φ]

/-- The map `G(k) = c + β∫ max{(w + βαk)/(1 − β(1 − α)), k} dF` whose fixed point is
`k = c + βEv̂`. -/
noncomputable def fireG (φ : Measure ℝ) (c β α k : ℝ) : ℝ :=
  c + β * ∫ x, max ((x + β * α * k) / (1 - β * (1 - α))) k ∂φ

theorem fire_integrable (hi : Integrable id φ) (β α k : ℝ) :
    Integrable (fun x => max ((x + β * α * k) / (1 - β * (1 - α))) k) φ :=
  ((hi.add (integrable_const _)).div_const _).sup (integrable_const k)

theorem fire_D_pos {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) :
    0 < 1 - β * (1 - α) := by
  nlinarith

/-- LS, p. 170: `G` is a `β`-contraction. -/
theorem fireG_contracting (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) : ContractingWith ⟨β, hβ0⟩ (fireG φ c β α) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun k k' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, fireG, fireG, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hβ0, ← integral_sub (fire_integrable hi β α k) (fire_integrable hi β α k')]
  refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans ?_) hβ0
  have hcoef : β * α / (1 - β * (1 - α)) ≤ 1 := by
    rw [div_le_one hD]
    nlinarith
  calc ∫ x, |max ((x + β * α * k) / (1 - β * (1 - α))) k -
        max ((x + β * α * k') / (1 - β * (1 - α))) k'| ∂φ
      ≤ ∫ _, |k - k'| ∂φ := integral_mono
        ((fire_integrable hi β α k).sub (fire_integrable hi β α k')).abs
        (integrable_const _) fun x => by
          refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ le_rfl)
          have : (x + β * α * k) / (1 - β * (1 - α)) - (x + β * α * k') / (1 - β * (1 - α)) =
              β * α / (1 - β * (1 - α)) * (k - k') := by
            field_simp
            ring
          rw [this, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg hβ0 hα0) hD.le)]
          exact mul_le_of_le_one_left (abs_nonneg _) hcoef
    _ = |k - k'| := by simp

theorem fireG_mono (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) : Monotone (fireG φ c β α) := fun k k' hk => by
  have hD := fire_D_pos hβ0 hβ1 hα0
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
    (fire_integrable hi β α k) (fire_integrable hi β α k') fun x => max_le_max ?_ hk) hβ0)
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hβ0 hα0]) hD.le

/-- The value of search with firing, `k = c + βEv̂`, the fixed point of `G`. -/
noncomputable def fireK (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) : ℝ :=
  ContractingWith.fixedPoint _ (fireG_contracting hi c hβ0 hβ1 hα0)

/-- The value function with firing, `v̂(w) = max{(w + βαk)/(1 − β(1 − α)), k}`. -/
noncomputable def fireVal (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (w : ℝ) : ℝ :=
  max ((w + β * α * fireK φ hi c hβ0 hβ1 hα0) / (1 - β * (1 - α)))
    (fireK φ hi c hβ0 hβ1 hα0)

theorem fireK_eq (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) :
    fireK φ hi c hβ0 hβ1 hα0 = c + β * ∫ x, fireVal φ hi c hβ0 hβ1 hα0 x ∂φ :=
  (ContractingWith.fixedPoint_isFixedPt (fireG_contracting hi c hβ0 hβ1 hα0)).symm

/-- LS, p. 170: `v̂` solves the Bellman equation
`v̂(w) = max{w + β(1 − α)v̂(w) + βα[c + βEv̂], c + βEv̂}`. -/
theorem fire_bellman (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) (w : ℝ) :
    fireVal φ hi c hβ0 hβ1 hα0 w =
      max (w + β * (1 - α) * fireVal φ hi c hβ0 hβ1 hα0 w +
        β * α * (c + β * ∫ x, fireVal φ hi c hβ0 hβ1 hα0 x ∂φ))
        (c + β * ∫ x, fireVal φ hi c hβ0 hβ1 hα0 x ∂φ) := by
  rw [← fireK_eq]
  have h := (fire_scalar (a := w + β * α * fireK φ hi c hβ0 hβ1 hα0)
    (b := fireK φ hi c hβ0 hβ1 hα0) (x := fireVal φ hi c hβ0 hβ1 hα0 w)
    (by nlinarith)).2 rfl
  refine h.trans ?_
  congr 1
  ring

/-- LS, p. 170: the Bellman equation with firing has no other integrable solution. -/
theorem fire_bellman_unique (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hα0 : 0 ≤ α) {v : ℝ → ℝ}
    (hb : ∀ w, v w = max (w + β * (1 - α) * v w + β * α * (c + β * ∫ x, v x ∂φ))
      (c + β * ∫ x, v x ∂φ)) : v = fireVal φ hi c hβ0 hβ1 hα0 := by
  set k := c + β * ∫ x, v x ∂φ with hk
  have hγ1 : β * (1 - α) < 1 := by nlinarith
  have hv : v = fun w => max ((w + β * α * k) / (1 - β * (1 - α))) k := funext fun w => by
    have h := hb w
    rw [show w + β * (1 - α) * v w + β * α * k = (w + β * α * k) + β * (1 - α) * v w by ring]
      at h
    exact (fire_scalar (a := w + β * α * k) (b := k) (x := v w) hγ1).1 h
  have hfix : fireG φ c β α k = k := by
    rw [fireG]
    conv_rhs => rw [hk, hv]
  have hkK : k = fireK φ hi c hβ0 hβ1 hα0 :=
    ContractingWith.fixedPoint_unique (fireG_contracting hi c hβ0 hβ1 hα0) hfix
  rw [hv]
  funext w
  rw [fireVal, ← hkK]

/-- **(6.3.8)** (LS, p. 170): with `w̄ = (1 − β)k`, `(w̄ + βα[c + βEv̂])/(1 − β(1 − α)) = c + βEv̂`,
i.e. `w̄/(1 − β) = c + β∫v̂ dF`; and `v̂(w) = (w + βα[c + βEv̂])/(1 − β(1 − α))` for `w ≥ w̄`,
`v̂(w) = c + βEv̂` for `w ≤ w̄`. -/
theorem eq_6_3_8 (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) :
    let k := fireK φ hi c hβ0 hβ1 hα0
    let wb := (1 - β) * k
    (wb + β * α * k) / (1 - β * (1 - α)) = k ∧
      wb / (1 - β) = c + β * ∫ x, fireVal φ hi c hβ0 hβ1 hα0 x ∂φ ∧
        (∀ w, wb ≤ w → fireVal φ hi c hβ0 hβ1 hα0 w = (w + β * α * k) / (1 - β * (1 - α))) ∧
          ∀ w, w ≤ wb → fireVal φ hi c hβ0 hβ1 hα0 w = k := by
  intro k wb
  have hD := fire_D_pos hβ0 hβ1 hα0
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h1 : (wb + β * α * k) / (1 - β * (1 - α)) = k := by
    rw [div_eq_iff hD.ne']
    ring
  refine ⟨h1, ?_, fun w hw => max_eq_left ?_, fun w hw => max_eq_right ?_⟩
  · rw [mul_div_cancel_left₀ _ hp.ne']
    exact fireK_eq hi c hβ0 hβ1 hα0
  · calc k = (wb + β * α * k) / (1 - β * (1 - α)) := h1.symm
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hD.le
  · calc (w + β * α * k) / (1 - β * (1 - α)) ≤ (wb + β * α * k) / (1 - β * (1 - α)) :=
        div_le_div_of_nonneg_right (by linarith) hD.le
      _ = k := h1

/-- **Footnote 6** (LS, p. 170): `v̂` is nondecreasing in `w`. -/
theorem footnote_6 (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) : Monotone (fireVal φ hi c hβ0 hβ1 hα0) := fun w w' h =>
  max_le_max (div_le_div_of_nonneg_right (by linarith) (fire_D_pos hβ0 hβ1 hα0).le) le_rfl

/-- **Footnote 5** (LS, p. 170): if a fired worker draws a new offer at once, the Bellman equation
`ṽ(w) = max{w + β(1 − α)ṽ(w) + βα∫ṽ dF, c + β∫ṽ dF}` is solved pointwise by
`ṽ(w) = max{(w + βα∫ṽ dF)/(1 − β(1 − α)), c + β∫ṽ dF}`. -/
theorem footnote_5 {β α m c x w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) :
    x = max (w + β * (1 - α) * x + β * α * m) (c + β * m) ↔
      x = max ((w + β * α * m) / (1 - β * (1 - α))) (c + β * m) := by
  rw [← fire_scalar (by nlinarith)]
  constructor <;> intro h <;> refine h.trans ?_ <;> congr 1 <;> ring

/-- The firing map lies below the no-firing map: `(w + βαk)/(1 − β(1 − α))` is a convex
combination of `w/(1 − β)` and `k`. -/
theorem fire_comb_le {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α)
    (w k : ℝ) : max ((w + β * α * k) / (1 - β * (1 - α))) k ≤ max (w / (1 - β)) k := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine max_le ?_ (le_max_right _ _)
  rw [div_le_iff₀ hD]
  rcases le_total (w / (1 - β)) k with h | h
  · have hw : w ≤ (1 - β) * k := by rw [div_le_iff₀ hp] at h; linarith
    have := le_max_right (w / (1 - β)) k
    nlinarith
  · have hw : (1 - β) * k ≤ w := by rw [le_div_iff₀ hp] at h; linarith
    have e : w / (1 - β) * (1 - β * (1 - α)) = w + β * α * (w / (1 - β)) := by
      field_simp
      ring
    have := le_max_left (w / (1 - β)) k
    nlinarith [mul_nonneg hβ0 hα0]

/-- LS, pp. 170–171: with firing the value is lower, `v̂ ≤ v`, and so is the reservation wage,
`(1 − β)k ≤ w̄`. -/
theorem fire_le (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) :
    fireK φ hi c hβ0 hβ1 hα0 ≤ hstar φ hi c hβ0 hβ1 ∧
      (1 - β) * fireK φ hi c hβ0 hβ1 hα0 ≤ wstar φ hi c hβ0 hβ1 ∧
        ∀ w, fireVal φ hi c hβ0 hβ1 hα0 w ≤ mcVal φ hi c hβ0 hβ1 w := by
  have hk : fireK φ hi c hβ0 hβ1 hα0 ≤ hstar φ hi c hβ0 hβ1 :=
    fixedPoint_ge_of_le (g₁ := fireG φ c β α) (gfun_contracting hi c hβ0 hβ1)
      (gfun_mono hi c hβ0) (fun k => add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (integral_mono (fire_integrable hi β α k) ((hi.div_const _).sup (integrable_const k))
          fun x => fire_comb_le hβ0 hβ1 hα0 x k) hβ0))
      (ContractingWith.fixedPoint_isFixedPt _)
  refine ⟨hk, mul_le_mul_of_nonneg_left hk (sub_pos.2 hβ1).le, fun w => ?_⟩
  exact (fire_comb_le hβ0 hβ1 hα0 w _).trans (max_le_max le_rfl hk)

/-- LS, pp. 170–171: if `β > 0`, `α > 0` and offers above the no-firing reservation wage `w̄`
have positive probability, then `k < h*`, the reservation wage is strictly lower with firing,
and `v̂ < v` everywhere. -/
theorem fire_lt (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα0 : 0 < α) (hpos : φ (Ioi (wstar φ hi c hβ0.le hβ1)) ≠ 0) :
    fireK φ hi c hβ0.le hβ1 hα0.le < hstar φ hi c hβ0.le hβ1 ∧
      (1 - β) * fireK φ hi c hβ0.le hβ1 hα0.le < wstar φ hi c hβ0.le hβ1 ∧
        ∀ w, fireVal φ hi c hβ0.le hβ1 hα0.le w < mcVal φ hi c hβ0.le hβ1 w := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hD := fire_D_pos hβ0.le hβ1 hα0.le
  obtain ⟨hle, -, -⟩ := fire_le hi c hβ0.le hβ1 hα0.le
  set h := hstar φ hi c hβ0.le hβ1
  set k := fireK φ hi c hβ0.le hβ1 hα0.le
  have hstrict : ∀ x, h < x / (1 - β) →
      max ((x + β * α * h) / (1 - β * (1 - α))) h < max (x / (1 - β)) h := fun x hx => by
    rw [max_eq_left hx.le]
    refine max_lt ?_ hx
    rw [div_lt_iff₀ hD]
    have e : x / (1 - β) * (1 - β * (1 - α)) = x + β * α * (x / (1 - β)) := by
      field_simp
      ring
    rw [e]
    have := mul_lt_mul_of_pos_left hx (mul_pos hβ0 hα0)
    linarith
  have hk : k < h := by
    refine lt_of_le_of_ne hle fun hkh => ?_
    have hfixK : fireG φ c β α k = k := ContractingWith.fixedPoint_isFixedPt _
    rw [hkh] at hfixK
    have hfixH : gfun φ id c β h = h := hstar_eq φ hi c hβ0.le hβ1
    have hlt : ∫ x, max ((x + β * α * h) / (1 - β * (1 - α))) h ∂φ <
        ∫ x, max (x / (1 - β)) h ∂φ := by
      have hf := fire_integrable hi β α h
      have hg : Integrable (fun x => max (x / (1 - β)) h) φ :=
        (hi.div_const _).sup (integrable_const h)
      have hnn : 0 ≤ᵐ[φ] fun x => max (x / (1 - β)) h -
          max ((x + β * α * h) / (1 - β * (1 - α))) h :=
        Filter.Eventually.of_forall fun x => sub_nonneg.2 (fire_comb_le hβ0.le hβ1 hα0.le x h)
      have hpos' := (integral_pos_iff_support_of_nonneg_ae hnn (hg.sub hf)).2 (by
        refine lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_mono fun x hx => ?_)
        have hx' : h < x / (1 - β) := by
          rw [lt_div_iff₀ hp]
          have : wstar φ hi c hβ0.le hβ1 = (1 - β) * h := rfl
          rw [mem_Ioi, this] at hx
          linarith
        exact sub_ne_zero.2 (hstrict x hx').ne')
      rw [integral_sub hg hf] at hpos'
      linarith
    have := mul_lt_mul_of_pos_left hlt hβ0
    rw [fireG] at hfixK
    rw [gfun] at hfixH
    change c + β * ∫ x, max (x / (1 - β)) h ∂φ = h at hfixH
    linarith
  refine ⟨hk, mul_lt_mul_of_pos_left hk hp, fun w => ?_⟩
  rw [fireVal, mcVal]
  refine max_lt ?_ (hk.trans_le (le_max_right _ _))
  rcases le_or_gt (w / (1 - β)) k with hw | hw
  · refine lt_of_le_of_lt ?_ (hk.trans_le (le_max_right _ _))
    have := (max_le_iff.1 ((fire_comb_le hβ0.le hβ1 hα0.le w k).trans
      (max_eq_right hw).le)).1
    exact this
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [div_lt_iff₀ hD]
    have e : w / (1 - β) * (1 - β * (1 - α)) = w + β * α * (w / (1 - β)) := by
      field_simp
      ring
    rw [e]
    have := mul_lt_mul_of_pos_left hw (mul_pos hβ0 hα0)
    linarith

/-- Correction (LS, p. 171): without acceptable offers, firing changes nothing. If every offer is
`0` and `c = 1`, then `k = h* = 1/(1 − β)`, the two reservation wages coincide and
`v̂(0) = v(0)`. -/
theorem fire_not_strict {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α)
    (hi : Integrable id (Measure.dirac (0 : ℝ))) :
    fireK (Measure.dirac 0) hi 1 hβ0 hβ1 hα0 = hstar (Measure.dirac 0) hi 1 hβ0 hβ1 ∧
      (1 - β) * fireK (Measure.dirac 0) hi 1 hβ0 hβ1 hα0 = wstar (Measure.dirac 0) hi 1 hβ0 hβ1 ∧
        fireVal (Measure.dirac 0) hi 1 hβ0 hβ1 hα0 0 = mcVal (Measure.dirac 0) hi 1 hβ0 hβ1 0 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hD := fire_D_pos hβ0 hβ1 hα0
  set k0 := 1 / (1 - β)
  have hk0 : 0 < k0 := by positivity
  have e : (1 - β) * k0 = 1 := by simp only [k0]; field_simp
  have hh : hstar (Measure.dirac 0) hi 1 hβ0 hβ1 = k0 := by
    refine (hstar_unique _ hi 1 hβ0 hβ1 ?_).symm
    rw [gfun, integral_dirac]
    simp only [id, zero_div]
    rw [max_eq_right hk0.le]
    linear_combination (-1 : ℝ) * e
  have hk : fireK (Measure.dirac 0) hi 1 hβ0 hβ1 hα0 = k0 := by
    refine (ContractingWith.fixedPoint_unique (fireG_contracting hi 1 hβ0 hβ1 hα0) ?_).symm
    change fireG (Measure.dirac 0) 1 β α k0 = k0
    rw [fireG, integral_dirac, zero_add]
    have : β * α * k0 / (1 - β * (1 - α)) ≤ k0 := by
      rw [div_le_iff₀ hD]
      nlinarith
    rw [max_eq_right this]
    linear_combination (-1 : ℝ) * e
  refine ⟨hk.trans hh.symm, by rw [hk, wstar, hh], ?_⟩
  rw [fireVal, mcVal, hk, hh, zero_div]
  rw [zero_add, max_eq_right (by rw [div_le_iff₀ hD]; nlinarith), max_eq_right hk0.le]

end LS.SearchUnemployment
