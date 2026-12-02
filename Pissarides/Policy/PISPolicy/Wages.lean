/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Instruments
import SearchAndMatching.JDBasics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# §9.2: wage determination with policy

Pissarides, §9.2, pp. 207–212. With the wage tax (9.1), the employment subsidy `a`, the hiring
subsidy `pH` and the firing tax `pF`, the asset values are (9.6)–(9.9). The outside wage `w₀`
maximises the Nash product (9.10) `(W − U)^β(J + pH − V)^{1−β}` and the inside wage `w` maximises
(9.11) `(W − U)^β(J + pF − V)^{1−β}`.

* `wages_W_value`, `wages_J_value`, `wages_partials`, `wages_T_hasDerivAt`: the stationary
  solutions of (9.7) and (9.9) and their derivatives in the wage, `∂W/∂w = (1 − T′)/(r + λ)`,
  `∂J/∂w = −1/(r + λ)` (p. 209).
* `wages_nash`, `eq_9_12_13`, `wages_foc_iff`: a feasible wage maximises the Nash product iff
  `(1 − β)(W − U) = β(1 − t)(J + pX)` (`X = H` outside, `X = F` inside), which is (9.12)–(9.13)
  (Miao's `jd_nash_iff`).
* `wages_share`, `wages_share_lt`: labour's share of the total surplus is
  `β(1 − T′)/(1 − βT′)`, below `β` iff `T′ > 0` (p. 210).
* `wages_rU`: (9.6) with the outside bargain and free entry gives
  `rU = z + b + β(1 − t)pcθ/(1 − β)`.
* `eq_9_14`, `eq_9_15`: the outside and inside wages (`wages_w0`, `wages_w`).
* `wages_two_tier`: `w₀ − w = β(r + λ)(H − F)p/(1 − ρ(1 − β))`, so `w₀ < w` iff `F > H` (p. 211).
* `wages_HF`, `wages_a`, `wages_tau`, `wages_t`, `wages_rho`: the partial effects of p. 211 and
  p. 212 (for given `θ`).
* `wages_proportional_leisure`: a reading of the omitted claim on pp. 211–212.

Departures (`docs/corrections.md`). As printed, (9.14) imposes `b = ρ[w₀ − T(w₀)]` in the outside
bargain and (9.15) imposes `b = ρ[w − T(w)]` in the inside bargain, so the two equations use
different benefits. With one common benefit the two-tier gap is `β(r + λ)(H − F)p`
(`wages_common_benefit`); its sign is the same. The worker's return to search (9.6) uses the
value of a new match, as (9.14), (9.15) and (9.42) require.
-/

namespace Pissarides.Policy

open Miao.SearchAndMatching

/-- Pissarides, (9.7), p. 208: with `r + λ ≠ 0`, `rW = w − T(w) + λ(U − W)` iff
`W − U = ((1 − t)(w + τ) − rU)/(r + λ)`. -/
theorem wages_W_value {r lam t τ w U W : ℝ} (hrl : r + lam ≠ 0) :
    r * W = w - instruments_T t τ w + lam * (U - W) ↔
      W - U = ((1 - t) * (w + τ) - r * U) / (r + lam) := by
  rw [eq_9_1, eq_div_iff hrl]
  constructor <;> intro h <;> linarith

/-- Pissarides, (9.9), p. 208: with `r + λ ≠ 0`, `rJ = p + a − w − λ(J + pF)` iff
`J + pF = (p + a − w + rpF)/(r + λ)`. -/
theorem wages_J_value {r lam p a w F J : ℝ} (hrl : r + lam ≠ 0) :
    r * J = p + a - w - lam * (J + p * F) ↔ J + p * F = (p + a - w + r * p * F) / (r + lam) := by
  rw [eq_div_iff hrl]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 209: the marginal tax rate of (9.1) is `T′(w) = t`. -/
theorem wages_T_hasDerivAt (t τ w : ℝ) : HasDerivAt (instruments_T t τ) t w := by
  change HasDerivAt (fun w => t * w - (1 - t) * τ) t w
  simpa using ((hasDerivAt_id w).const_mul t).sub_const ((1 - t) * τ)

/-- Pissarides, p. 209: "`∂W/∂w = (1 − T′(w))/(r + λ)`, `∂J/∂w = −1/(r + λ)`", for the stationary
values of (9.7) and (9.9) as functions of the wage. -/
theorem wages_partials (r lam t τ p a F U w : ℝ) :
    HasDerivAt (fun w => U + ((1 - t) * (w + τ) - r * U) / (r + lam)) ((1 - t) / (r + lam)) w ∧
      HasDerivAt (fun w => (p + a - w - lam * p * F) / (r + lam)) (-1 / (r + lam)) w := by
  constructor
  · have h := ((((hasDerivAt_id w).add_const τ).const_mul (1 - t)).sub_const (r * U)).div_const
      (r + lam)
    have h2 := h.const_add U
    simpa using h2
  · have h := (((hasDerivAt_id w).const_sub (p + a)).sub_const (lam * p * F)).div_const (r + lam)
    simpa [neg_div] using h

/-- Pissarides, (9.10)–(9.13), pp. 208–209: with worker surplus `(A + kw)/D` (`k = 1 − t > 0`,
`D = r + λ > 0`) and firm surplus `(C − w)/D`, a feasible `w` maximises the Nash product
`((A + kw)/D)^β((C − w)/D)^{1−β}` over feasible wages iff
`(1 − β)(A + kw)/D = βk(C − w)/D` (Miao's `jd_nash_iff`). -/
theorem wages_nash {β k D A C w : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) (hD : 0 < D)
    (hW : 0 ≤ A + k * w) (hF : 0 ≤ C - w) :
    (∀ w', 0 ≤ A + k * w' → 0 ≤ C - w' →
      ((A + k * w') / D) ^ β * ((C - w') / D) ^ (1 - β) ≤
        ((A + k * w) / D) ^ β * ((C - w) / D) ^ (1 - β)) ↔
      (1 - β) * ((A + k * w) / D) = β * k * ((C - w) / D) := by
  have hDD : D ^ β * D ^ (1 - β) = D := by
    rw [← Real.rpow_add hD]; simp
  have e : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (x / D) ^ β * (y / D) ^ (1 - β) = x ^ β * y ^ (1 - β) / D := by
    intro x y hx hy
    rw [Real.div_rpow hx hD.le, Real.div_rpow hy hD.le, div_mul_div_comm, hDD]
  have key := jd_nash_iff (η := β) (a := A) (c := C) hβ0 hβ1 hk hW hF
  have hfoc : (1 - β) * ((A + k * w) / D) = β * k * ((C - w) / D) ↔
      (1 - β) * (A + k * w) = β * k * (C - w) := by
    constructor
    · intro h; field_simp at h; linarith
    · intro h; field_simp; linarith
  rw [hfoc, ← key]
  constructor
  · intro h w' h1 h2
    have := h w' h1 h2
    rw [e _ _ h1 h2, e _ _ hW hF] at this
    exact (div_le_div_iff_of_pos_right hD).mp this
  · intro h w' h1 h2
    rw [e _ _ h1 h2, e _ _ hW hF]
    exact div_le_div_of_nonneg_right (h w' h1 h2) hD.le

/-- Pissarides, (9.10)–(9.13), pp. 208–209: with the stationary values of (9.7) and (9.9),
`W(w) − U = ((1 − t)(w + τ) − rU)/(r + λ)` and `J(w) = (p + a − w − λpF)/(r + λ)`, and `V = 0`,
a feasible wage maximises `(W − U)^β(J + pX − V)^{1−β}` iff
`(1 − β)(W − U) = β(1 − t)(J + pX)`; `X = H` gives the outside wage (9.10), (9.12) and `X = F`
the inside wage (9.11), (9.13). -/
theorem eq_9_12_13 {r lam β t τ p a F X U w : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : t < 1)
    (hW : 0 ≤ ((1 - t) * (w + τ) - r * U) / (r + lam))
    (hF : 0 ≤ (p + a - w - lam * p * F) / (r + lam) + p * X - 0) :
    (∀ w', 0 ≤ ((1 - t) * (w' + τ) - r * U) / (r + lam) →
      0 ≤ (p + a - w' - lam * p * F) / (r + lam) + p * X - 0 →
      (((1 - t) * (w' + τ) - r * U) / (r + lam)) ^ β *
          ((p + a - w' - lam * p * F) / (r + lam) + p * X - 0) ^ (1 - β) ≤
        (((1 - t) * (w + τ) - r * U) / (r + lam)) ^ β *
          ((p + a - w - lam * p * F) / (r + lam) + p * X - 0) ^ (1 - β)) ↔
      (1 - β) * (((1 - t) * (w + τ) - r * U) / (r + lam)) =
        β * (1 - t) * ((p + a - w - lam * p * F) / (r + lam) + p * X - 0) := by
  set A : ℝ := (1 - t) * τ - r * U
  set C : ℝ := p + a - lam * p * F + (r + lam) * p * X
  have eW : ∀ w', ((1 - t) * (w' + τ) - r * U) / (r + lam) = (A + (1 - t) * w') / (r + lam) :=
    fun w' => by simp only [A]; ring
  have eJ : ∀ w', (p + a - w' - lam * p * F) / (r + lam) + p * X - 0 = (C - w') / (r + lam) :=
    fun w' => by simp only [C]; field_simp; ring
  simp only [eW, eJ] at hW hF ⊢
  have hW' : 0 ≤ A + (1 - t) * w := by
    have := mul_nonneg hW hrl.le; rwa [div_mul_cancel₀ _ hrl.ne'] at this
  have hF' : 0 ≤ C - w := by
    have := mul_nonneg hF hrl.le; rwa [div_mul_cancel₀ _ hrl.ne'] at this
  have key := wages_nash hβ0 hβ1 (by linarith : 0 < 1 - t) hrl hW' hF'
  constructor
  · intro h
    refine key.mp fun w' h1 h2 => h w' (div_nonneg h1 hrl.le) (div_nonneg h2 hrl.le)
  · intro h w' h1 h2
    have h1' : 0 ≤ A + (1 - t) * w' := by
      have := mul_nonneg h1 hrl.le; rwa [div_mul_cancel₀ _ hrl.ne'] at this
    have h2' : 0 ≤ C - w' := by
      have := mul_nonneg h2 hrl.le; rwa [div_mul_cancel₀ _ hrl.ne'] at this
    exact key.mpr h w' h1' h2'

/-- Pissarides, (9.12)–(9.13), p. 209: the first-order condition
`β(∂W/∂w)(J + pX − V) + (1 − β)(∂J/∂w)(W − U) = 0` with `∂W/∂w = (1 − T′)/(r + λ)` and
`∂J/∂w = −1/(r + λ)` is the sharing rule `(1 − β)(W − U) = β(1 − T′)(J + pX − V)`. -/
theorem wages_foc_iff {β T' D SW SF : ℝ} (hD : D ≠ 0) :
    β * ((1 - T') / D) * SF + (1 - β) * (-1 / D) * SW = 0 ↔ (1 - β) * SW = β * (1 - T') * SF := by
  have e : β * ((1 - T') / D) * SF + (1 - β) * (-1 / D) * SW =
      (β * (1 - T') * SF - (1 - β) * SW) / D := by field_simp; ring
  rw [e, div_eq_zero_iff, or_iff_left hD]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 210: "labor's share of the total surplus now is `β[1 − T′]/[1 − βT′]`": if
`(1 − β)S_W = β(1 − T′)S_F` and `1 − βT′ ≠ 0`, then `S_W = β(1 − T′)/(1 − βT′)·(S_W + S_F)`. -/
theorem wages_share {β T' SW SF : ℝ} (h : 1 - β * T' ≠ 0) (hN : (1 - β) * SW = β * (1 - T') * SF) :
    SW = β * (1 - T') / (1 - β * T') * (SW + SF) := by
  field_simp
  linear_combination hN

/-- Pissarides, p. 210: "If the marginal tax rate is positive, labor's share falls": for
`0 < β < 1` and `T′ < 1`, `β(1 − T′)/(1 − βT′) < β` iff `T′ > 0` (and it equals `β` at `T′ = 0`).
-/
theorem wages_share_lt {β T' : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hT : T' < 1) :
    (β * (1 - T') / (1 - β * T') < β ↔ 0 < T') ∧ β * (1 - 0) / (1 - β * 0) = β := by
  have hD : 0 < 1 - β * T' := by
    rcases le_or_gt T' 0 with h | h
    · nlinarith
    · nlinarith
  refine ⟨?_, by ring⟩
  rw [div_lt_iff₀ hD]
  have e : β * (1 - β * T') - β * (1 - T') = β * (1 - β) * T' := by ring
  have hb : 0 < β * (1 - β) := mul_pos hβ0 (by linarith)
  constructor
  · intro h
    by_contra hc
    have : β * (1 - β) * T' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (not_lt.mp hc)
    linarith
  · intro h
    have := mul_pos hb h
    linarith

/-- Pissarides, (9.6), (9.8) and (9.10), pp. 208–210: with `V = 0`, free entry
`q(θ)(J₀ + pH) = pc` and the outside sharing rule `(1 − β)(W₀ − U) = β(1 − t)(J₀ + pH)`, the
return to search (9.6) `rU = z + b + θq(θ)(W₀ − U)` is `rU = z + b + β(1 − t)pcθ/(1 − β)` (the
equation used in (9.42)). -/
theorem wages_rU {r β p c z t b θ qθ U W₀ J₀ H : ℝ} (hβ1 : β < 1)
    (h6 : r * U = z + b + θ * qθ * (W₀ - U)) (h8 : r * 0 = -(p * c) + qθ * (J₀ + p * H - 0))
    (h12 : (1 - β) * (W₀ - U) = β * (1 - t) * (J₀ + p * H - 0)) :
    r * U = z + b + β * (1 - t) / (1 - β) * p * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hS : qθ * (J₀ + p * H) = p * c := by linarith
  have : (1 - β) * (θ * qθ * (W₀ - U)) = β * (1 - t) * p * c * θ := by
    have := congrArg (fun x => θ * qθ * x) h12
    simp only [sub_zero] at this
    linear_combination this + β * (1 - t) * θ * hS
  rw [h6]
  field_simp
  linear_combination this

/-- Pissarides, (9.14), p. 210: the outside wage
`w₀ = (1 − β)/(1 − ρ(1 − β))[z/(1 − t) − (1 − ρ)τ]
  + β/(1 − ρ(1 − β))[(1 + cθ − λF + (r + λ)H)p + a]`. -/
noncomputable def wages_w0 (r lam β p c z t ρ τ a F H θ : ℝ) : ℝ :=
  (1 - β) / (1 - ρ * (1 - β)) * (z / (1 - t) - (1 - ρ) * τ) +
    β / (1 - ρ * (1 - β)) * ((1 + c * θ - lam * F + (r + lam) * H) * p + a)

/-- Pissarides, (9.15), p. 211: the inside wage
`w = (1 − β)/(1 − ρ(1 − β))[z/(1 − t) − (1 − ρ)τ] + β/(1 − ρ(1 − β))[(1 + cθ + rF)p + a]`. -/
noncomputable def wages_w (r β p c z t ρ τ a F θ : ℝ) : ℝ :=
  (1 - β) / (1 - ρ * (1 - β)) * (z / (1 - t) - (1 - ρ) * τ) +
    β / (1 - ρ * (1 - β)) * ((1 + c * θ + r * F) * p + a)

/-- `1 − ρ(1 − β) > 0` for `ρ < 1` and `β < 1`. -/
theorem wages_denom_pos {β ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hρ1 : ρ < 1) :
    0 < 1 - ρ * (1 - β) := by
  rcases le_or_gt ρ 0 with h | h
  · nlinarith
  · nlinarith

/-- Pissarides, (9.14), p. 210: from (9.6)–(9.9) with `V = 0` and the outside Nash rule (9.12),
with the benefit (9.2) evaluated at the outside wage, `b = ρ[w₀ − T(w₀)]`, the outside wage is
`wages_w0`. -/
theorem eq_9_14 {r lam β p c z t ρ τ a F H θ qθ U W₀ J₀ w₀ b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : t < 1) (hρ1 : ρ < 1)
    (h6 : r * U = z + b + θ * qθ * (W₀ - U))
    (h7 : r * W₀ = w₀ - instruments_T t τ w₀ + lam * (U - W₀))
    (h8 : r * 0 = -(p * c) + qθ * (J₀ + p * H - 0))
    (h9 : r * J₀ = p + a - w₀ - lam * (J₀ + p * F))
    (h12 : (1 - β) * (W₀ - U) = β * (1 - t) * (J₀ + p * H - 0))
    (h2 : b = ρ * (w₀ - instruments_T t τ w₀)) :
    w₀ = wages_w0 r lam β p c z t ρ τ a F H θ := by
  have hU := wages_rU hβ1 h6 h8 h12
  rw [eq_9_1] at h7 h2
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have hD := (wages_denom_pos hβ0 hβ1 hρ1).ne'
  have A2 : (r + lam) * (W₀ - U) = (1 - t) * (w₀ + τ) - r * U := by linarith
  have A3 : (r + lam) * (J₀ + p * H) = p + a - w₀ - lam * p * F + (r + lam) * p * H := by
    linarith
  have A4 : (1 - β) * ((1 - t) * (w₀ + τ) - r * U) =
      β * (1 - t) * (p + a - w₀ - lam * p * F + (r + lam) * p * H) := by
    rw [← A2, ← A3]; simp only [sub_zero] at h12
    linear_combination (r + lam) * h12
  have A1 : (1 - β) * (r * U) = (1 - β) * (z + b) + β * (1 - t) * p * c * θ := by
    rw [hU]; field_simp
  have E : (1 - t) * ((1 - ρ * (1 - β)) * w₀ - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ) +
      β * ((1 + c * θ - lam * F + (r + lam) * H) * p + a))) = 0 := by
    have ez : (1 - t) * (z / (1 - t)) = z := by field_simp
    linear_combination A4 + A1 + (1 - β) * h2 - (1 - β) * ez
  have E' := (mul_eq_zero.mp E).resolve_left h1t
  have hw : w₀ * (1 - ρ * (1 - β)) = (1 - β) * (z / (1 - t) - (1 - ρ) * τ) +
      β * ((1 + c * θ - lam * F + (r + lam) * H) * p + a) := by linear_combination E'
  rw [show wages_w0 r lam β p c z t ρ τ a F H θ = ((1 - β) * (z / (1 - t) - (1 - ρ) * τ) +
      β * ((1 + c * θ - lam * F + (r + lam) * H) * p + a)) / (1 - ρ * (1 - β)) by
    unfold wages_w0; ring, eq_div_iff hD]
  exact hw

/-- Pissarides, (9.15), p. 211: from (9.6)–(9.9) with `V = 0`, the outside rule (9.12), which
fixes `rU`, the inside Nash rule (9.13), and the benefit (9.2) at the inside wage,
`b = ρ[w − T(w)]`, the inside wage is `wages_w`. -/
theorem eq_9_15 {r lam β p c z t ρ τ a F H θ qθ U W₀ J₀ W J w b : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : t < 1) (hρ1 : ρ < 1)
    (h6 : r * U = z + b + θ * qθ * (W₀ - U))
    (h8 : r * 0 = -(p * c) + qθ * (J₀ + p * H - 0))
    (h12 : (1 - β) * (W₀ - U) = β * (1 - t) * (J₀ + p * H - 0))
    (h7 : r * W = w - instruments_T t τ w + lam * (U - W))
    (h9 : r * J = p + a - w - lam * (J + p * F))
    (h13 : (1 - β) * (W - U) = β * (1 - t) * (J + p * F - 0))
    (h2 : b = ρ * (w - instruments_T t τ w)) :
    w = wages_w r β p c z t ρ τ a F θ := by
  have hU := wages_rU hβ1 h6 h8 h12
  rw [eq_9_1] at h7 h2
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have hD := (wages_denom_pos hβ0 hβ1 hρ1).ne'
  have A2 : (r + lam) * (W - U) = (1 - t) * (w + τ) - r * U := by linarith
  have A3 : (r + lam) * (J + p * F) = p + a - w + r * p * F := by linarith
  have A4 : (1 - β) * ((1 - t) * (w + τ) - r * U) = β * (1 - t) * (p + a - w + r * p * F) := by
    rw [← A2, ← A3]; simp only [sub_zero] at h13
    linear_combination (r + lam) * h13
  have A1 : (1 - β) * (r * U) = (1 - β) * (z + b) + β * (1 - t) * p * c * θ := by
    rw [hU]; field_simp
  have E : (1 - t) * ((1 - ρ * (1 - β)) * w - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ) +
      β * ((1 + c * θ + r * F) * p + a))) = 0 := by
    have ez : (1 - t) * (z / (1 - t)) = z := by field_simp
    linear_combination A4 + A1 + (1 - β) * h2 - (1 - β) * ez
  have E' := (mul_eq_zero.mp E).resolve_left h1t
  have hw : w * (1 - ρ * (1 - β)) = (1 - β) * (z / (1 - t) - (1 - ρ) * τ) +
      β * ((1 + c * θ + r * F) * p + a) := by linear_combination E'
  rw [show wages_w r β p c z t ρ τ a F θ = ((1 - β) * (z / (1 - t) - (1 - ρ) * τ) +
      β * ((1 + c * θ + r * F) * p + a)) / (1 - ρ * (1 - β)) by
    unfold wages_w; ring, eq_div_iff hD]
  exact hw

/-- Pissarides, p. 211: "The outside wage is lower than the inside wage if `F > H`":
`w₀ − w = β(r + λ)(H − F)p/(1 − ρ(1 − β))`, so for `β, p, r + λ > 0`, `w₀ < w` iff `H < F`. -/
theorem wages_two_tier {r lam β p c z t ρ τ a F H θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hρ1 : ρ < 1) (hp : 0 < p) (hrl : 0 < r + lam) :
    wages_w0 r lam β p c z t ρ τ a F H θ - wages_w r β p c z t ρ τ a F θ =
        β * (r + lam) * (H - F) * p / (1 - ρ * (1 - β)) ∧
      (wages_w0 r lam β p c z t ρ τ a F H θ < wages_w r β p c z t ρ τ a F θ ↔ H < F) := by
  have hD := wages_denom_pos hβ0 hβ1 hρ1
  have e : wages_w0 r lam β p c z t ρ τ a F H θ - wages_w r β p c z t ρ τ a F θ =
      β * (r + lam) * (H - F) * p / (1 - ρ * (1 - β)) := by
    unfold wages_w0 wages_w; field_simp; ring
  refine ⟨e, ?_⟩
  rw [← sub_neg, e, div_neg_iff]
  have hk : 0 < β * (r + lam) * p := by positivity
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · linarith
    · by_contra hc
      have : 0 ≤ β * (r + lam) * (H - F) * p := by
        have := mul_nonneg hk.le (show 0 ≤ H - F by linarith); nlinarith
      linarith
  · intro h
    refine Or.inr ⟨?_, hD⟩
    have := mul_pos hk (show 0 < F - H by linarith); nlinarith

/-- Pissarides, p. 211 (with one common benefit): if both bargains face the same return to search
`rU` (whatever the benefit), the outside rule (9.12) and inside rule (9.13) with the values (9.7),
(9.9) give `w₀ − w = β(r + λ)(H − F)p`. The printed pair (9.14)–(9.15) has the extra factor
`1/(1 − ρ(1 − β))` because it evaluates `b` at `w₀` in (9.14) and at `w` in (9.15). -/
theorem wages_common_benefit {r lam β p a F H t τ U W₀ J₀ W J w₀ w : ℝ} (ht : t < 1)
    (h7₀ : r * W₀ = w₀ - instruments_T t τ w₀ + lam * (U - W₀))
    (h9₀ : r * J₀ = p + a - w₀ - lam * (J₀ + p * F))
    (h12 : (1 - β) * (W₀ - U) = β * (1 - t) * (J₀ + p * H - 0))
    (h7 : r * W = w - instruments_T t τ w + lam * (U - W))
    (h9 : r * J = p + a - w - lam * (J + p * F))
    (h13 : (1 - β) * (W - U) = β * (1 - t) * (J + p * F - 0)) :
    w₀ - w = β * (r + lam) * (H - F) * p := by
  rw [eq_9_1] at h7₀ h7
  have h1t : (1 - t) ≠ 0 := by linarith
  simp only [sub_zero] at h12 h13
  have B0 : (1 - β) * ((1 - t) * (w₀ + τ) - r * U) =
      β * (1 - t) * (p + a - w₀ - lam * p * F + (r + lam) * p * H) := by
    have A2 : (r + lam) * (W₀ - U) = (1 - t) * (w₀ + τ) - r * U := by linarith
    have A3 : (r + lam) * (J₀ + p * H) = p + a - w₀ - lam * p * F + (r + lam) * p * H := by
      linarith
    rw [← A2, ← A3]; linear_combination (r + lam) * h12
  have B1 : (1 - β) * ((1 - t) * (w + τ) - r * U) = β * (1 - t) * (p + a - w + r * p * F) := by
    have A2 : (r + lam) * (W - U) = (1 - t) * (w + τ) - r * U := by linarith
    have A3 : (r + lam) * (J + p * F) = p + a - w + r * p * F := by linarith
    rw [← A2, ← A3]; linear_combination (r + lam) * h13
  have E : (1 - t) * ((w₀ - w) - β * (r + lam) * (H - F) * p) = 0 := by
    linear_combination B0 - B1
  linarith [(mul_eq_zero.mp E).resolve_left h1t]

/-- Pissarides, p. 211: "The outside wage increases by a fraction of the hiring subsidy ... But it
decreases by a fraction of the firing tax ... the inside wage is independent of the hiring
subsidy ... but now increases in the firing tax": for `F₁ < F₂`, `H₁ < H₂` (`β, p > 0`,
`λ > 0`, `r > 0`). -/
theorem wages_HF {r lam β p c z t ρ τ a F F₁ F₂ H H₁ H₂ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hρ1 : ρ < 1) (hp : 0 < p) (hr : 0 < r) (hlam : 0 < lam) (hF : F₁ < F₂) (hH : H₁ < H₂) :
    wages_w0 r lam β p c z t ρ τ a F H₁ θ < wages_w0 r lam β p c z t ρ τ a F H₂ θ ∧
      wages_w0 r lam β p c z t ρ τ a F₂ H θ < wages_w0 r lam β p c z t ρ τ a F₁ H θ ∧
      wages_w r β p c z t ρ τ a F₁ θ < wages_w r β p c z t ρ τ a F₂ θ := by
  have hk : 0 < β / (1 - ρ * (1 - β)) := div_pos hβ0 (wages_denom_pos hβ0 hβ1 hρ1)
  have hrl : 0 < r + lam := by linarith
  unfold wages_w0 wages_w
  refine ⟨?_, ?_, ?_⟩
  · have : (1 + c * θ - lam * F + (r + lam) * H₂) * p + a -
        ((1 + c * θ - lam * F + (r + lam) * H₁) * p + a) = (r + lam) * (H₂ - H₁) * p := by ring
    have h2 : 0 < (r + lam) * (H₂ - H₁) * p := mul_pos (mul_pos hrl (by linarith)) hp
    nlinarith
  · have : (1 + c * θ - lam * F₁ + (r + lam) * H) * p + a -
        ((1 + c * θ - lam * F₂ + (r + lam) * H) * p + a) = lam * (F₂ - F₁) * p := by ring
    have h2 : 0 < lam * (F₂ - F₁) * p := mul_pos (mul_pos hlam (by linarith)) hp
    nlinarith
  · have : (1 + c * θ + r * F₂) * p + a - ((1 + c * θ + r * F₁) * p + a) =
        r * (F₂ - F₁) * p := by ring
    have h2 : 0 < r * (F₂ - F₁) * p := mul_pos (mul_pos hr (by linarith)) hp
    nlinarith

/-- Pissarides, pp. 211–212: "The employment subsidy also raises wages but reduces the net cost of
labor, since the firm and worker share it": for `a₁ < a₂`, `w(a₁) < w(a₂)` and
`w(a₂) − a₂ < w(a₁) − a₁` (`0 < β < 1`, `ρ < 1`). -/
theorem wages_a {r β p c z t ρ τ F θ a₁ a₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hρ1 : ρ < 1)
    (ha : a₁ < a₂) :
    wages_w r β p c z t ρ τ a₁ F θ < wages_w r β p c z t ρ τ a₂ F θ ∧
      wages_w r β p c z t ρ τ a₂ F θ - a₂ < wages_w r β p c z t ρ τ a₁ F θ - a₁ := by
  have hD := wages_denom_pos hβ0 hβ1 hρ1
  have e : wages_w r β p c z t ρ τ a₂ F θ - wages_w r β p c z t ρ τ a₁ F θ =
      β / (1 - ρ * (1 - β)) * (a₂ - a₁) := by unfold wages_w; ring
  have hk : β / (1 - ρ * (1 - β)) < 1 := by
    rw [div_lt_one hD]; nlinarith
  have hk0 : 0 < β / (1 - ρ * (1 - β)) := div_pos hβ0 hD
  constructor
  · nlinarith
  · nlinarith

/-- Pissarides, p. 212: "The tax subsidy reduces the cost of labor to the firm, by reducing the
negotiated wage, and raises net wages": for `τ₁ < τ₂`, `w(τ₂) < w(τ₁)` and
`w(τ₁) + τ₁ < w(τ₂) + τ₂` (`0 < β < 1`, `ρ < 1`), so the net wage `(1 − t)(w + τ)` rises. -/
theorem wages_tau {r β p c z t ρ a F θ τ₁ τ₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hρ1 : ρ < 1)
    (hτ : τ₁ < τ₂) :
    wages_w r β p c z t ρ τ₂ a F θ < wages_w r β p c z t ρ τ₁ a F θ ∧
      wages_w r β p c z t ρ τ₁ a F θ + τ₁ < wages_w r β p c z t ρ τ₂ a F θ + τ₂ := by
  have hD := wages_denom_pos hβ0 hβ1 hρ1
  have e : wages_w r β p c z t ρ τ₂ a F θ - wages_w r β p c z t ρ τ₁ a F θ =
      -((1 - β) * (1 - ρ) / (1 - ρ * (1 - β))) * (τ₂ - τ₁) := by
    unfold wages_w; field_simp; ring
  have hk0 : 0 < (1 - β) * (1 - ρ) / (1 - ρ * (1 - β)) :=
    div_pos (mul_pos (by linarith) (by linarith)) hD
  have hk1 : (1 - β) * (1 - ρ) / (1 - ρ * (1 - β)) < 1 := by
    rw [div_lt_one hD]; nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- Pissarides, p. 211: "The marginal tax rate influences equilibrium wages because the imputed
value of leisure ... is not taxed": for `z > 0` and `t₁ < t₂ < 1`, `w(t₁) < w(t₂)`. -/
theorem wages_t {r β p c z ρ τ a F θ t₁ t₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hρ1 : ρ < 1)
    (hz : 0 < z) (ht : t₁ < t₂) (ht₂ : t₂ < 1) :
    wages_w r β p c z t₁ ρ τ a F θ < wages_w r β p c z t₂ ρ τ a F θ := by
  have hD := wages_denom_pos hβ0 hβ1 hρ1
  have hzz : z / (1 - t₁) < z / (1 - t₂) := div_lt_div_of_pos_left hz (by linarith) (by linarith)
  have hk : 0 < (1 - β) / (1 - ρ * (1 - β)) := div_pos (by linarith) hD
  unfold wages_w
  nlinarith

/-- Pissarides, pp. 211–212: "The replacement rate raises wages": `w + τ = N/(1 − ρ(1 − β))` with
`N = (1 − β)z/(1 − t) + β((1 + cθ + rF)p + a + τ)` independent of `ρ`; hence, when the net wage
is positive at `ρ₁` (`w(ρ₁) + τ > 0`, i.e. benefits (9.2) are positive), `ρ₁ < ρ₂ < 1` gives
`w(ρ₁) < w(ρ₂)`. -/
theorem wages_rho {r β p c z t τ a F θ ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : ρ₁ < ρ₂)
    (hρ₂ : ρ₂ < 1) (hnet : 0 < wages_w r β p c z t ρ₁ τ a F θ + τ) :
    wages_w r β p c z t ρ₁ τ a F θ < wages_w r β p c z t ρ₂ τ a F θ := by
  have hD₁ := wages_denom_pos hβ0 hβ1 (hρ.trans hρ₂)
  have hD₂ := wages_denom_pos hβ0 hβ1 hρ₂
  set N : ℝ := (1 - β) * (z / (1 - t)) + β * ((1 + c * θ + r * F) * p + a + τ)
  have e : ∀ ρ, 1 - ρ * (1 - β) ≠ 0 →
      wages_w r β p c z t ρ τ a F θ + τ = N / (1 - ρ * (1 - β)) := by
    intro ρ hρ
    rw [eq_div_iff hρ]
    unfold wages_w
    calc ((1 - β) / (1 - ρ * (1 - β)) * (z / (1 - t) - (1 - ρ) * τ) +
          β / (1 - ρ * (1 - β)) * ((1 + c * θ + r * F) * p + a) + τ) * (1 - ρ * (1 - β))
        = (1 - β) / (1 - ρ * (1 - β)) * (1 - ρ * (1 - β)) * (z / (1 - t) - (1 - ρ) * τ) +
          β / (1 - ρ * (1 - β)) * (1 - ρ * (1 - β)) * ((1 + c * θ + r * F) * p + a) +
          τ * (1 - ρ * (1 - β)) := by ring
      _ = N := by rw [div_mul_cancel₀ _ hρ, div_mul_cancel₀ _ hρ]; simp only [N]; ring
  rw [e ρ₁ hD₁.ne'] at hnet
  have hN : 0 < N := by
    have := mul_pos hnet hD₁; rwa [div_mul_cancel₀ _ hD₁.ne'] at this
  have hlt : N / (1 - ρ₁ * (1 - β)) < N / (1 - ρ₂ * (1 - β)) :=
    div_lt_div_of_pos_left hN hD₂ (by nlinarith)
  have h1 := e ρ₁ hD₁.ne'
  have h2 := e ρ₂ hD₂.ne'
  linarith

/-- Pissarides, pp. 211–212 (the omitted demonstration; a reading). "The marginal tax rate in the
case where the imputed value of leisure is proportional to productivity is absorbed entirely by
workers." Read as: with proportional taxation (`τ = 0`) and untaxed leisure proportional to net
productivity, `z = ζ(1 − t)p`, the gross wage (9.15) does not depend on `t`, so the whole tax
falls on the net wage `(1 − t)w`. -/
theorem wages_proportional_leisure {r β p c ζ ρ a F θ t₁ t₂ : ℝ} (ht₁ : t₁ < 1) (ht₂ : t₂ < 1) :
    wages_w r β p c (ζ * (1 - t₁) * p) t₁ ρ 0 a F θ =
      wages_w r β p c (ζ * (1 - t₂) * p) t₂ ρ 0 a F θ := by
  have h1 : (1 - t₁) ≠ 0 := by linarith
  have h2 : (1 - t₂) ≠ 0 := by linarith
  unfold wages_w
  rw [show ζ * (1 - t₁) * p / (1 - t₁) = ζ * p by field_simp,
    show ζ * (1 - t₂) * p / (1 - t₂) = ζ * p by field_simp]

end Pissarides.Policy
