/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISParticipationHours.WorkerHours
import PISLaborMarket.Equilibrium
import SearchAndMatching.DMBellman
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.LocalExtr

/-!
# §7.3: wages and hours set by a Nash bargain

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §7.3, pp. 176–179. Wages `w` (hourly)
and hours `h` in a job maximise the Nash product (7.23) `(W − U)^β (J − V)^{1−β}`, with `U` and `V`
taken as given. By (7.19) and (7.22), `W − U = (w·hφ(1 − h) − rU)/(r + λ)` and
`J − V = h(p − w)/(r + λ) − V` (`eq_7_19_22`). Hypotheses on `φ` as in `WorkerHours`.

* `hours_nash_foc`: at an interior local maximum of `a(t)^β b(t)^{1−β}` with `a, b > 0`,
  `βa′b + (1 − β)ab′ = 0`. (7.24)–(7.25) (`eq_7_24_25`): the first-order conditions at a local
  maximum of the Nash product in `(w, h)` jointly (via one-dimensional restrictions).
* `eq_7_24_global`: for fixed hours, (7.24) characterises the GLOBAL maximiser of the Nash product
  over wages with both surpluses nonnegative (Miao's `dm_nash_solution`).
* (7.26)–(7.29) (`eq_7_26`, `eq_7_27`, `eq_7_28`, `eq_7_29`): free entry, the job creation
  condition, the worker's surplus and the hourly wage `w = βp(1 + cθ/h)`;
  `nash_jobCreation`: (7.27) with (7.29) is the Chapter 1 condition (1.24) with `z = 0` and hiring
  cost `c/h` per hour (Chapter 1, `eq_1_24`).
* (7.30)–(7.31) (`eq_7_30`, `eq_7_31`): the elasticity equals `p/w > 1`;
  `nash_hours_exceed`: bargained hours exceed the worker's choice (7.20); `nash_hours_eq_iff`:
  they coincide iff `w = p`.
* (7.32) (`eq_7_32`): `φ′(1 − h)h/φ(1 − h) = 1/(β(1 + cθ/h))`, equivalently
  `φ′(1 − h)/φ(1 − h) = 1/(β(h + cθ))`; `nash_eq_7_32_unique`: at most one solution;
  `nash_eq_7_32_statics`: hours fall strictly with `θ` and with `β`; `nash_example_linear`: for
  `φ(x) = x` the solution is `h = (1 − βcθ)/(1 + β)`.
-/

namespace Pissarides.ParticipationHours

open Set

/-- Pissarides, (7.19) and (7.22), p. 176: given `U`, the asset equations
`rW = w·hφ(1 − h) + λ(U − W)` and `rJ = hp − hw − λJ` give
`W − U = (w·hφ(1 − h) − rU)/(r + λ)` and `J = h(p − w)/(r + λ)`. -/
theorem eq_7_19_22 {r lam w h φh p U W J : ℝ} (hrl : 0 < r + lam)
    (h19 : r * W = w * (h * φh) + lam * (U - W)) (h22 : r * J = h * p - h * w - lam * J) :
    W - U = (w * (h * φh) - r * U) / (r + lam) ∧ J = h * (p - w) / (r + lam) := by
  refine ⟨?_, ?_⟩ <;> rw [eq_div_iff hrl.ne'] <;> linarith

/-- Pissarides, (7.24)–(7.25), p. 177, the one-dimensional first-order condition of a Nash
product: if `a`, `b` are differentiable at `t` with `a(t), b(t) > 0` and `t` is a local maximum
of `a^β b^{1−β}`, then `βa′(t)b(t) + (1 − β)a(t)b′(t) = 0`. -/
theorem hours_nash_foc {a b : ℝ → ℝ} {a' b' β t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (ha0 : 0 < a t) (hb0 : 0 < b t)
    (hmax : IsLocalMax (fun s => a s ^ β * b s ^ (1 - β)) t) :
    β * a' * b t + (1 - β) * a t * b' = 0 := by
  have hA := ha.rpow_const (p := β) (Or.inl ha0.ne')
  have hB := hb.rpow_const (p := 1 - β) (Or.inl hb0.ne')
  have hz := hmax.hasDerivAt_eq_zero (hA.mul hB)
  rw [Real.rpow_sub_one ha0.ne', Real.rpow_sub_one hb0.ne'] at hz
  have hApos : 0 < a t ^ β := Real.rpow_pos_of_pos ha0 β
  have hBpos : 0 < b t ^ (1 - β) := Real.rpow_pos_of_pos hb0 (1 - β)
  have e : a' * β * (a t ^ β / a t) * b t ^ (1 - β) +
      a t ^ β * (b' * (1 - β) * (b t ^ (1 - β) / b t)) =
      a t ^ β * b t ^ (1 - β) / (a t * b t) * (β * a' * b t + (1 - β) * a t * b') := by
    field_simp
  rw [e] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact absurd h (by positivity)
  · exact h

/-- Pissarides, (7.24)–(7.25), p. 177: let `(w₀, h₀)`, `h₀ ∈ (0, 1)`, be a local maximum (in
`ℝ²`) of the Nash product (7.23) `(W − U)^β (J − V)^{1−β}` with
`W − U = (w·hφ(1 − h) − rU)/(r + λ) > 0` and `J − V = h(p − w)/(r + λ) − V > 0` at `(w₀, h₀)`.
Then (7.24) `β(J − V)φ(1 − h) − (1 − β)(W − U) = 0` and
(7.25) `β(J − V)wφ(1 − h)(1 − φ′(1 − h)h/φ(1 − h)) + (1 − β)(W − U)(p − w) = 0`. -/
theorem eq_7_24_25 {φ dφ : ℝ → ℝ} {r lam β p U V w₀ h₀ : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hrl : 0 < r + lam) (hh : h₀ ∈ Ioo (0 : ℝ) 1)
    (hW : 0 < (w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam))
    (hJ : 0 < h₀ * (p - w₀) / (r + lam) - V)
    (hmax : IsLocalMax (fun x : ℝ × ℝ => ((x.1 * (x.2 * φ (1 - x.2)) - r * U) / (r + lam)) ^ β *
      (x.2 * (p - x.1) / (r + lam) - V) ^ (1 - β)) (w₀, h₀)) :
    β * (h₀ * (p - w₀) / (r + lam) - V) * φ (1 - h₀) -
        (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) = 0 ∧
      β * (h₀ * (p - w₀) / (r + lam) - V) * w₀ * φ (1 - h₀) * (1 - hours_elast φ dφ h₀) +
        (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) * (p - w₀) = 0 := by
  have hφ0 : 0 < φ (1 - h₀) := hpos _ ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hh0 : 0 < h₀ := hh.1
  refine ⟨?_, ?_⟩
  · -- the wage direction
    have hmw : IsLocalMax (fun w => ((w * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) ^ β *
        (h₀ * (p - w) / (r + lam) - V) ^ (1 - β)) w₀ :=
      hmax.comp_continuous (g := fun w : ℝ => (w, h₀))
        (continuous_id.prodMk continuous_const).continuousAt
    have ha : HasDerivAt (fun w => (w * (h₀ * φ (1 - h₀)) - r * U) / (r + lam))
        (1 * (h₀ * φ (1 - h₀)) / (r + lam)) w₀ :=
      (((hasDerivAt_id' w₀).mul_const (h₀ * φ (1 - h₀))).sub_const (r * U)).div_const _
    have hb : HasDerivAt (fun w => h₀ * (p - w) / (r + lam) - V) (h₀ * (-1) / (r + lam)) w₀ :=
      ((((hasDerivAt_id' w₀).const_sub p).const_mul h₀).div_const _).sub_const V
    have hF := hours_nash_foc ha hb hW hJ hmw
    have e : β * (1 * (h₀ * φ (1 - h₀)) / (r + lam)) * (h₀ * (p - w₀) / (r + lam) - V) +
        (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) * (h₀ * (-1) / (r + lam)) =
        h₀ / (r + lam) * (β * (h₀ * (p - w₀) / (r + lam) - V) * φ (1 - h₀) -
          (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam))) := by ring
    rw [e] at hF
    rcases mul_eq_zero.mp hF with h | h
    · exact absurd h (div_pos hh0 hrl).ne'
    · exact h
  · -- the hours direction
    have hmh : IsLocalMax (fun h => ((w₀ * (h * φ (1 - h)) - r * U) / (r + lam)) ^ β *
        (h * (p - w₀) / (r + lam) - V) ^ (1 - β)) h₀ :=
      hmax.comp_continuous (g := fun h : ℝ => (w₀, h))
        (continuous_const.prodMk continuous_id).continuousAt
    have ha : HasDerivAt (fun h => (w₀ * (h * φ (1 - h)) - r * U) / (r + lam))
        (w₀ * (φ (1 - h₀) - h₀ * dφ (1 - h₀)) / (r + lam)) h₀ :=
      (((hours_g_hasDerivAt hφ h₀).const_mul w₀).sub_const (r * U)).div_const _
    have hb : HasDerivAt (fun h => h * (p - w₀) / (r + lam) - V) (1 * (p - w₀) / (r + lam)) h₀ :=
      (((hasDerivAt_id' h₀).mul_const (p - w₀)).div_const _).sub_const V
    have hF := hours_nash_foc ha hb hW hJ hmh
    have e : β * (w₀ * (φ (1 - h₀) - h₀ * dφ (1 - h₀)) / (r + lam)) *
          (h₀ * (p - w₀) / (r + lam) - V) +
        (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) * (1 * (p - w₀) / (r + lam)) =
        1 / (r + lam) * (β * (h₀ * (p - w₀) / (r + lam) - V) * w₀ * φ (1 - h₀) *
          (1 - hours_elast φ dφ h₀) +
            (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) * (p - w₀)) := by
      simp only [hours_elast]
      field_simp
    rw [e] at hF
    rcases mul_eq_zero.mp hF with h | h
    · exact absurd h (div_pos one_pos hrl).ne'
    · exact h

/-- Pissarides, (7.24), p. 177, globally: fix hours `h > 0` with `φ(1 − h) = φh > 0`, and suppose
the match has positive joint surplus (`0 < −rU/(hφh) + p − (r + λ)V/h`). Then `w` maximises the
Nash product `(W − U)^β (J − V)^{1−β}` over the wages with both surpluses nonnegative (and is
itself such a wage) iff (7.24) `β(J − V)φh − (1 − β)(W − U) = 0`. Reduces to Miao's
`dm_nash_solution` by rescaling. -/
theorem eq_7_24_global {r lam β p U V h φh w : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hh : 0 < h) (hφh : 0 < φh)
    (hS : 0 < -(r * U) / (h * φh) + (p - (r + lam) * V / h)) :
    (0 ≤ (w * (h * φh) - r * U) / (r + lam) ∧ 0 ≤ h * (p - w) / (r + lam) - V ∧
      IsMaxOn (fun w' => ((w' * (h * φh) - r * U) / (r + lam)) ^ β *
          (h * (p - w') / (r + lam) - V) ^ (1 - β))
        {w' | 0 ≤ (w' * (h * φh) - r * U) / (r + lam) ∧ 0 ≤ h * (p - w') / (r + lam) - V} w) ↔
      β * (h * (p - w) / (r + lam) - V) * φh -
        (1 - β) * ((w * (h * φh) - r * U) / (r + lam)) = 0 := by
  set x₀ : ℝ := -(r * U) / (h * φh) with hx₀
  set y₀ : ℝ := p - (r + lam) * V / h with hy₀
  set kW : ℝ := h * φh / (r + lam) with hkW
  set kJ : ℝ := h / (r + lam) with hkJ
  have hkW0 : 0 < kW := by positivity
  have hkJ0 : 0 < kJ := by positivity
  have eW : ∀ w', (w' * (h * φh) - r * U) / (r + lam) = kW * (x₀ + w') := fun w' => by
    rw [hkW, hx₀]; field_simp; ring
  have eJ : ∀ w', h * (p - w') / (r + lam) - V = kJ * (y₀ - w') := fun w' => by
    rw [hkJ, hy₀]; field_simp; ring
  simp only [eW, eJ]
  have hset : {w' | 0 ≤ kW * (x₀ + w') ∧ 0 ≤ kJ * (y₀ - w')} =
      {w' | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'} := by
    ext w'
    change (0 ≤ kW * (x₀ + w') ∧ 0 ≤ kJ * (y₀ - w')) ↔ (0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w')
    rw [mul_nonneg_iff_of_pos_left hkW0, mul_nonneg_iff_of_pos_left hkJ0]
  rw [hset, mul_nonneg_iff_of_pos_left hkW0, mul_nonneg_iff_of_pos_left hkJ0]
  set C : ℝ := kW ^ β * kJ ^ (1 - β) with hC
  have hC0 : 0 < C := by positivity
  have eN : ∀ w' ∈ {w' : ℝ | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'},
      (kW * (x₀ + w')) ^ β * (kJ * (y₀ - w')) ^ (1 - β) =
        C * ((x₀ + w') ^ β * (y₀ - w') ^ (1 - β)) := fun w' hw' => by
    rw [Real.mul_rpow hkW0.le hw'.1, Real.mul_rpow hkJ0.le hw'.2, hC]; ring
  have hiff : ∀ w ∈ {w' : ℝ | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'},
      (IsMaxOn (fun w' => (kW * (x₀ + w')) ^ β * (kJ * (y₀ - w')) ^ (1 - β))
        {w' | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'} w ↔
      IsMaxOn (fun w' => (x₀ + w') ^ β * (y₀ - w') ^ (1 - β))
        {w' | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'} w) := fun w hw => by
    simp only [isMaxOn_iff]
    constructor
    · intro H w' hw'
      have := H w' hw'
      rw [eN w' hw', eN w hw] at this
      exact le_of_mul_le_mul_left this hC0
    · intro H w' hw'
      rw [eN w' hw', eN w hw]
      exact mul_le_mul_of_nonneg_left (H w' hw') hC0.le
  have hM := Miao.SearchAndMatching.dm_nash_solution (w := w) hβ0 hβ1 hS
  have efoc : β * (kJ * (y₀ - w)) * φh - (1 - β) * (kW * (x₀ + w)) =
      kW * (β * (y₀ - w) - (1 - β) * (x₀ + w)) := by
    rw [hkW, hkJ]; field_simp
  rw [efoc, mul_eq_zero, or_iff_right hkW0.ne', sub_eq_zero, ← hM]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (hiff w ⟨h1, h2⟩).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (hiff w ⟨h1, h2⟩).mpr h3⟩

/-- Pissarides, (7.26), p. 177: "in equilibrium `V = 0`, so from (7.21) `J = pc/q(θ)`"
(Chapter 1, `eq_1_7`). -/
theorem eq_7_26 {r qθ p c J : ℝ} (hq : 0 < qθ) (h21 : r * 0 = -(p * c) + qθ * (J - 0)) :
    J = p * c / qθ :=
  (LaborMarket.eq_1_7 hq).1 h21

/-- Pissarides, (7.27), p. 177: substituting (7.26) into (7.22),
`h(p − w) − (r + λ)pc/q(θ) = 0`. -/
theorem eq_7_27 {r lam qθ p c h w J : ℝ} (hq : 0 < qθ)
    (h21 : r * 0 = -(p * c) + qθ * (J - 0)) (h22 : r * J = h * p - h * w - lam * J) :
    h * (p - w) - (r + lam) / qθ * (p * c) = 0 := by
  have h26 := eq_7_26 hq h21
  rw [h26] at h22
  field_simp at h22 ⊢
  linarith

/-- Pissarides, (7.28), p. 177: from (7.18) `rU = θq(θ)(W − U)` and (7.19)
`rW = w·hφ(1 − h) + λ(U − W)`, `W − U = w·hφ(1 − h)/(r + λ + θq(θ))` (Chapter 1, `eq_1_12_13`
with `z = 0` and flow income `w·hφ(1 − h)`). -/
theorem eq_7_28 {r lam θ qθ w h φh U W : ℝ} (hs : 0 < r + lam + θ * qθ)
    (h18 : r * U = θ * qθ * (W - U)) (h19 : r * W = w * (h * φh) + lam * (U - W)) :
    W - U = w * (h * φh) / (r + lam + θ * qθ) := by
  have h10 : r * U = 0 + θ * qθ * (W - U) := by rw [zero_add]; exact h18
  have := (LaborMarket.eq_1_12_13 hs h10 h19).1
  rw [this, sub_zero]

/-- Pissarides, (7.29), p. 177: substituting `V = 0`, (7.26), (7.28) and `r + λ` from (7.27)
into (7.24) gives the hourly wage `w = βp(1 + cθ/h)` (`h, φ(1 − h) > 0`). -/
theorem eq_7_29 {r lam β θ qθ p c h w φh J W U : ℝ} (hq : 0 < qθ) (hh : 0 < h) (hφh : 0 < φh)
    (hs : 0 < r + lam + θ * qθ) (h24 : β * (J - 0) * φh - (1 - β) * (W - U) = 0)
    (h26 : J = p * c / qθ) (h27 : h * (p - w) - (r + lam) / qθ * (p * c) = 0)
    (h28 : W - U = w * (h * φh) / (r + lam + θ * qθ)) :
    w = β * p * (1 + c / h * θ) := by
  rw [h26, h28, sub_zero] at h24
  have E1 : β * (p * c) * (r + lam + θ * qθ) = (1 - β) * w * h * qθ := by
    have hD : (r + lam + θ * qθ) ≠ 0 := hs.ne'
    have k1 : β * (p * c / qθ) * φh * (qθ * (r + lam + θ * qθ)) =
        φh * (β * (p * c) * (r + lam + θ * qθ)) := by field_simp
    have k2 : (1 - β) * (w * (h * φh) / (r + lam + θ * qθ)) * (qθ * (r + lam + θ * qθ)) =
        φh * ((1 - β) * w * h * qθ) := by field_simp
    have : φh * (β * (p * c) * (r + lam + θ * qθ)) = φh * ((1 - β) * w * h * qθ) := by
      rw [← k1, ← k2, sub_eq_zero.mp h24]
    exact mul_left_cancel₀ hφh.ne' this
  have E2 : (r + lam) * (p * c) = qθ * h * (p - w) := by
    field_simp at h27; linarith
  have E3 : qθ * (β * h * p + β * p * c * θ - w * h) = 0 := by
    linear_combination E1 - β * E2
  have E4 : β * h * p + β * p * c * θ - w * h = 0 :=
    (mul_eq_zero.mp E3).resolve_left hq.ne'
  field_simp
  linarith

/-- Pissarides, p. 179: "the Beveridge curve and the job creation curve ... are given by the same
equations as before": the job creation condition (7.27) together with the wage equation (7.29)
holds iff (7.29) holds and `θ` solves the Chapter 1 equilibrium condition (1.24) with `z = 0` and
the hourly hiring cost `c/h` (Chapter 1, `eq_1_24`). -/
theorem nash_jobCreation {q : ℝ → ℝ} {r lam β p c h θ w : ℝ} (hh : 0 < h) (hq : q θ ≠ 0) :
    (h * (p - w) - (r + lam) / q θ * (p * c) = 0 ∧ w = β * p * (1 + c / h * θ)) ↔
      (w = β * p * (1 + c / h * θ) ∧
        LaborMarket.equilibrium_gap q r lam β p 0 (p * (c / h)) θ = 0) := by
  have key := LaborMarket.eq_1_24 (q := q) (r := r) (lam := lam) (β := β) (p := p) (z := 0)
    (c := c / h) (θ := θ) (w := w) hq
  simp only [mul_zero, zero_add] at key
  have e : h * (p - w) - (r + lam) / q θ * (p * c) =
      h * (p - w - (r + lam) * (p * (c / h)) / q θ) := by
    field_simp
  rw [e, mul_eq_zero, or_iff_right hh.ne']
  exact key

/-- Pissarides, (7.30), p. 177: "after substitution of `W − U` from (7.24) into (7.25)", with
`β(J − V)φ(1 − h) ≠ 0` and `w ≠ 0`, the elasticity equals the ratio of the marginal product of
labour to the wage: `φ′(1 − h)h/φ(1 − h) = p/w`. -/
theorem eq_7_30 {φ dφ : ℝ → ℝ} {β p w h S T : ℝ} (hβ : β ≠ 0) (hT : T ≠ 0) (hφ : φ (1 - h) ≠ 0)
    (hw : w ≠ 0) (h24 : β * T * φ (1 - h) - (1 - β) * S = 0)
    (h25 : β * T * w * φ (1 - h) * (1 - hours_elast φ dφ h) + (1 - β) * S * (p - w) = 0) :
    hours_elast φ dφ h = p / w := by
  have e : β * T * φ (1 - h) * (p - w * hours_elast φ dφ h) = 0 := by
    have hS : (1 - β) * S = β * T * φ (1 - h) := by linarith
    have : β * T * w * φ (1 - h) * (1 - hours_elast φ dφ h) + (1 - β) * S * (p - w) =
        β * T * φ (1 - h) * (p - w * hours_elast φ dφ h) := by
      rw [mul_assoc (1 - β) S, ← mul_assoc, hS]; ring
    rw [← this, h25]
  have hne : β * T * φ (1 - h) ≠ 0 := mul_ne_zero (mul_ne_zero hβ hT) hφ
  have := (mul_eq_zero.mp e).resolve_left hne
  rw [eq_div_iff hw]
  linarith

/-- Pissarides, (7.31), p. 178: "in equilibrium the marginal product of labor must be strictly
greater than the wage rate, as (7.27) implies": with `h, c, p, q(θ) > 0`, `r + λ > 0`, (7.27)
gives `p > w`, and with `w > 0` (7.30) gives `φ′(1 − h)h/φ(1 − h) = p/w > 1`. -/
theorem eq_7_31 {φ dφ : ℝ → ℝ} {r lam qθ p c h w : ℝ} (hrl : 0 < r + lam) (hq : 0 < qθ)
    (hp : 0 < p) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (h27 : h * (p - w) - (r + lam) / qθ * (p * c) = 0) (h30 : hours_elast φ dφ h = p / w) :
    w < p ∧ 1 < hours_elast φ dφ h := by
  have hpos : 0 < (r + lam) / qθ * (p * c) := by positivity
  have hpw : w < p := by
    have : 0 < h * (p - w) := by linarith
    have := (pos_iff_pos_of_mul_pos this).mp hh
    linarith
  exact ⟨hpw, by rw [h30, one_lt_div hw]; exact hpw⟩

/-- Pissarides, p. 178: "hours are now higher than implied by the worker's choice rule, (7.20)":
if `h_W ∈ [0, 1)` satisfies (7.20) (elasticity `1`) and `h_N ∈ [0, 1)` has elasticity `> 1`
(7.31), then `h_W < h_N`. -/
theorem nash_hours_exceed {φ dφ : ℝ → ℝ} {hW hN : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) (hWm : hW ∈ Ico (0 : ℝ) 1) (hNm : hN ∈ Ico (0 : ℝ) 1)
    (h20 : hours_elast φ dφ hW = 1) (h31 : 1 < hours_elast φ dφ hN) : hW < hN := by
  have hE := hours_elast_strictMono hφ hpos hd hconc
  rw [← h20] at h31
  exact (hE.lt_iff_lt hWm hNm).mp h31

/-- Pissarides, p. 178: "the two methods of determining hours give the same result only when the
wage rate is equal to the marginal product of labor": with `h_W` satisfying (7.20) and `h_N`
satisfying (7.30), `h_N = h_W` iff `w = p` (`w > 0`). -/
theorem nash_hours_eq_iff {φ dφ : ℝ → ℝ} {p w hW hN : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) (hWm : hW ∈ Ico (0 : ℝ) 1) (hNm : hN ∈ Ico (0 : ℝ) 1)
    (hw : 0 < w) (h20 : hours_elast φ dφ hW = 1) (h30 : hours_elast φ dφ hN = p / w) :
    hN = hW ↔ w = p := by
  have hE := hours_elast_strictMono hφ hpos hd hconc
  constructor
  · intro h
    rw [h, h20, eq_comm, div_eq_one_iff_eq hw.ne'] at h30
    exact h30.symm
  · intro h
    rw [h, div_self (by linarith : p ≠ 0), ← h20] at h30
    exact hE.injOn hNm hWm h30

/-- Pissarides, (7.32), p. 178: substituting (7.29) `w = βp(1 + cθ/h)` into (7.30) gives
`φ′(1 − h)h/φ(1 − h) = 1/(β(1 + cθ/h))`, equivalently `φ′(1 − h)/φ(1 − h) = 1/(β(h + cθ))`
(`β, p, h > 0`, `cθ ≥ 0`, `φ(1 − h) ≠ 0`). -/
theorem eq_7_32 {φ dφ : ℝ → ℝ} {β p c θ h w : ℝ} (hβ : 0 < β) (hp : 0 < p) (hh : 0 < h)
    (hcθ : 0 ≤ c * θ) (hφ : φ (1 - h) ≠ 0) (h29 : w = β * p * (1 + c / h * θ))
    (h30 : hours_elast φ dφ h = p / w) :
    hours_elast φ dφ h = 1 / (β * (1 + c * θ / h)) ∧
      dφ (1 - h) / φ (1 - h) = 1 / (β * (h + c * θ)) := by
  have hpos : 0 < 1 + c * θ / h := by positivity
  have hpos2 : 0 < h + c * θ := by positivity
  have e1 : hours_elast φ dφ h = 1 / (β * (1 + c * θ / h)) := by
    rw [h30, h29]
    field_simp
  refine ⟨e1, ?_⟩
  have : dφ (1 - h) / φ (1 - h) = hours_elast φ dφ h / h := by
    rw [hours_elast]; field_simp
  rw [this, e1]
  field_simp

/-- Pissarides, (7.32), p. 178: (7.32) has at most one solution in `(0, 1)`: its left-hand side
`φ′(1 − h)/φ(1 − h)` is strictly increasing and its right-hand side `1/(β(h + cθ))` strictly
decreasing (`β > 0`, `cθ ≥ 0`). -/
theorem nash_eq_7_32_unique {φ dφ : ℝ → ℝ} {β c θ h₁ h₂ : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) (hβ : 0 < β) (hcθ : 0 ≤ c * θ)
    (hh₁ : h₁ ∈ Ioo (0 : ℝ) 1) (hh₂ : h₂ ∈ Ioo (0 : ℝ) 1)
    (e₁ : dφ (1 - h₁) / φ (1 - h₁) = 1 / (β * (h₁ + c * θ)))
    (e₂ : dφ (1 - h₂) / φ (1 - h₂) = 1 / (β * (h₂ + c * θ))) : h₁ = h₂ := by
  have hG := hours_ratio_strictMono hφ hpos hd hconc
  have key : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a < b →
      dφ (1 - a) / φ (1 - a) = 1 / (β * (a + c * θ)) →
      dφ (1 - b) / φ (1 - b) = 1 / (β * (b + c * θ)) → False := by
    intro a b ha hb hab ea eb
    have h1 := hG (Ioo_subset_Ico_self ha) (Ioo_subset_Ico_self hb) hab
    simp only at h1
    rw [ea, eb] at h1
    have hA : 0 < β * (a + c * θ) := mul_pos hβ (by linarith [ha.1])
    have hlt : β * (a + c * θ) < β * (b + c * θ) := by nlinarith
    have := one_div_lt_one_div_of_lt hA hlt
    linarith
  rcases lt_trichotomy h₁ h₂ with h | h | h
  · exact (key h₁ h₂ hh₁ hh₂ h e₁ e₂).elim
  · exact h
  · exact (key h₂ h₁ hh₂ hh₁ h e₂ e₁).elim

/-- Pissarides, p. 178: "Higher tightness or share of labor reduce the wedge, so they also
reduce hours toward the level chosen by the utility-maximizing worker" and p. 179: "Any parameter
that increases equilibrium tightness reduces equilibrium hours". If `h₁` solves (7.32) at
`(β₁, θ₁)` and `h₂` at `(β₂, θ₂)` with `0 < β₁ ≤ β₂`, `0 ≤ θ₁ ≤ θ₂`, `c ≥ 0`, and
`β₁ < β₂` or `cθ₁ < cθ₂`, then `h₂ < h₁`. -/
theorem nash_eq_7_32_statics {φ dφ : ℝ → ℝ} {β₁ β₂ c θ₁ θ₂ h₁ h₂ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x) (hconc : AntitoneOn dφ (Icc 0 1)) (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) (hc : 0 ≤ c) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂)
    (hstrict : β₁ < β₂ ∨ c * θ₁ < c * θ₂) (hh₁ : h₁ ∈ Ioo (0 : ℝ) 1) (hh₂ : h₂ ∈ Ioo (0 : ℝ) 1)
    (e₁ : dφ (1 - h₁) / φ (1 - h₁) = 1 / (β₁ * (h₁ + c * θ₁)))
    (e₂ : dφ (1 - h₂) / φ (1 - h₂) = 1 / (β₂ * (h₂ + c * θ₂))) : h₂ < h₁ := by
  by_contra hcon'
  have hcon := not_lt.mp hcon'
  have hG := (hours_ratio_strictMono hφ hpos hd hconc).monotoneOn
    (Ioo_subset_Ico_self hh₁) (Ioo_subset_Ico_self hh₂) hcon
  rw [e₁, e₂] at hG
  have hcθ : c * θ₁ ≤ c * θ₂ := mul_le_mul_of_nonneg_left hθ hc
  have hcθ₁ : 0 ≤ c * θ₁ := mul_nonneg hc hθ₁
  have hA : 0 < β₁ * (h₁ + c * θ₁) := mul_pos hβ₁ (by linarith [hh₁.1])
  have hs : h₁ + c * θ₁ ≤ h₂ + c * θ₂ := by linarith
  have hlt : β₁ * (h₁ + c * θ₁) < β₂ * (h₂ + c * θ₂) := by
    rcases hstrict with h | h
    · calc β₁ * (h₁ + c * θ₁) < β₂ * (h₁ + c * θ₁) :=
            mul_lt_mul_of_pos_right h (by linarith [hh₁.1])
        _ ≤ β₂ * (h₂ + c * θ₂) := mul_le_mul_of_nonneg_left hs (by linarith)
    · calc β₁ * (h₁ + c * θ₁) < β₁ * (h₂ + c * θ₂) :=
            mul_lt_mul_of_pos_left (by linarith) hβ₁
        _ ≤ β₂ * (h₂ + c * θ₂) := mul_le_mul_of_nonneg_right hβ (by linarith [hh₂.1])
  have := one_div_lt_one_div_of_lt hA hlt
  linarith

/-- Pissarides, (7.32), p. 178, an instance: for `φ(x) = x` (`hours_example_linear`), with
`β > 0`, `cθ ≥ 0` and `βcθ < 1`, `h = (1 − βcθ)/(1 + β)` lies in `(0, 1)` and solves (7.32),
`φ′(1 − h)/φ(1 − h) = 1/(β(h + cθ))`. -/
theorem nash_example_linear {β c θ : ℝ} (hβ : 0 < β) (hcθ : 0 ≤ c * θ) (h1 : β * (c * θ) < 1) :
    (1 - β * (c * θ)) / (1 + β) ∈ Ioo (0 : ℝ) 1 ∧
      (fun _ : ℝ => (1 : ℝ)) (1 - (1 - β * (c * θ)) / (1 + β)) /
          (1 - (1 - β * (c * θ)) / (1 + β)) =
        1 / (β * ((1 - β * (c * θ)) / (1 + β) + c * θ)) := by
  have hb : 0 < 1 + β := by linarith
  refine ⟨⟨div_pos (by linarith) hb, (div_lt_one hb).mpr (by nlinarith)⟩, ?_⟩
  have hne : 1 - (1 - β * (c * θ)) / (1 + β) = β * ((1 - β * (c * θ)) / (1 + β) + c * θ) := by
    field_simp; ring
  rw [hne]

end Pissarides.ParticipationHours
