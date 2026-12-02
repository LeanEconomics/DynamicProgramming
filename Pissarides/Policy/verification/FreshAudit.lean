import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import SearchAndMatching.JDBasics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import PISLaborMarket.Equilibrium
import PISLaborMarket.Matching
import PISJobDestruction.Equilibrium
import PISJobDestruction.Distribution
import PISSearchIntensity.Equilibrium
import PISSearchIntensity.Unemployment
import PISStochasticMatchings.Statics
import PISStochasticMatchings.Matching
import PISEfficiency.Destruction
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.1: the policy instruments

Pissarides, §9.1, pp. 205–207. The worker pays the linear wage tax (9.1),
`T(w) = tw − (1 − t)τ` (marginal rate `t`, tax subsidy `τ`), so the net wage is `(1 − t)(w + τ)`.
Unemployment benefits are the net replacement `b = ρ[w − T(w)]` (9.2), or, in the models with
a wage distribution, `b = ρ[p − T(p)] = ρ(1 − t)(p + τ)` (9.3), (9.22).

* `instruments_T`, `eq_9_1`: the tax schedule and the net wage `w − T(w) = (1 − t)(w + τ)`.
* `instruments_avgRate`: the average tax rate is `T(w)/w = t − (1 − t)τ/w`.
* `instruments_progressive`, `instruments_regressive`, `instruments_proportional`: for `t < 1` the
  average tax rate rises with `w > 0` iff `τ > 0`, falls iff `τ < 0`, and is the constant `t`
  when `τ = 0` (p. 206).
* `eq_9_2`, `eq_9_3`, `eq_9_21`, `eq_9_22`: the benefit definitions.

The firing tax is written `pF` throughout. The book prints `pT` once on p. 206; this is a misprint
for `pF` (`docs/corrections.md`).
-/

namespace Pissarides.Policy

/-- Pissarides, (9.1), p. 205: the net transfer from a worker earning `w` to the tax authorities,
`T(w) = tw − (1 − t)τ`. -/
def instruments_T (t τ w : ℝ) : ℝ := t * w - (1 - t) * τ

/-- Pissarides, (9.1), p. 205: "the net wage received by the worker is `(1 − t)(w + τ)`":
`w − T(w) = (1 − t)(w + τ)`. -/
theorem eq_9_1 (t τ w : ℝ) : w - instruments_T t τ w = (1 - t) * (w + τ) := by
  unfold instruments_T; ring

/-- Pissarides, p. 206: the average tax rate is `T(w)/w = t − (1 − t)τ/w` for `w ≠ 0`. -/
theorem instruments_avgRate {t τ w : ℝ} (hw : w ≠ 0) :
    instruments_T t τ w / w = t - (1 - t) * τ / w := by
  unfold instruments_T; field_simp

/-- Pissarides, p. 206: "If `τ > 0`, taxation is progressive, since the average tax rate rises
with the wage": for `t < 1`, `w ↦ T(w)/w` is strictly increasing on `w > 0` iff `τ > 0`. -/
theorem instruments_progressive {t τ : ℝ} (ht : t < 1) :
    StrictMonoOn (fun w => instruments_T t τ w / w) (Set.Ioi 0) ↔ 0 < τ := by
  have h1t : 0 < 1 - t := by linarith
  constructor
  · intro h
    have h12 := h (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    simp only [instruments_avgRate one_ne_zero, instruments_avgRate two_ne_zero] at h12
    nlinarith
  · intro hτ w₁ hw₁ w₂ hw₂ hlt
    simp only [Set.mem_Ioi] at hw₁ hw₂
    simp only [instruments_avgRate hw₁.ne', instruments_avgRate hw₂.ne']
    have hk : 0 < (1 - t) * τ := mul_pos h1t hτ
    have : (1 - t) * τ / w₂ < (1 - t) * τ / w₁ := div_lt_div_of_pos_left hk hw₁ hlt
    linarith

/-- Pissarides, p. 206: "if `τ < 0`, taxation is regressive": for `t < 1`, `w ↦ T(w)/w` is
strictly decreasing on `w > 0` iff `τ < 0`. -/
theorem instruments_regressive {t τ : ℝ} (ht : t < 1) :
    StrictAntiOn (fun w => instruments_T t τ w / w) (Set.Ioi 0) ↔ τ < 0 := by
  have h1t : 0 < 1 - t := by linarith
  constructor
  · intro h
    have h12 := h (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    simp only [instruments_avgRate one_ne_zero, instruments_avgRate two_ne_zero] at h12
    nlinarith
  · intro hτ w₁ hw₁ w₂ hw₂ hlt
    simp only [Set.mem_Ioi] at hw₁ hw₂
    simp only [instruments_avgRate hw₁.ne', instruments_avgRate hw₂.ne']
    have hk : 0 < (1 - t) * (-τ) := mul_pos h1t (by linarith)
    have : (1 - t) * (-τ) / w₂ < (1 - t) * (-τ) / w₁ := div_lt_div_of_pos_left hk hw₁ hlt
    have e : ∀ w, (1 - t) * (-τ) / w = -((1 - t) * τ / w) := fun w => by ring
    rw [e, e] at this
    linarith

/-- Pissarides, p. 206: "if `τ = 0`, it is proportional": the average tax rate is `t` at every
`w ≠ 0`. -/
theorem instruments_proportional {t w : ℝ} (hw : w ≠ 0) : instruments_T t 0 w / w = t := by
  unfold instruments_T; field_simp; ring

/-- Pissarides, (9.2), p. 206: the net unemployment benefit `b = ρ[w − T(w)] = ρ(1 − t)(w + τ)`. -/
theorem eq_9_2 {ρ t τ w b : ℝ} (h : b = ρ * (w - instruments_T t τ w)) :
    b = ρ * (1 - t) * (w + τ) := by
  rw [h, eq_9_1]; ring

/-- Pissarides, (9.3), p. 207: benefits defined on general productivity,
`b = ρ[p − T(p)] = ρ(1 − t)(p + τ)`. -/
theorem eq_9_3 {ρ t τ p b : ℝ} (h : b = ρ * (p - instruments_T t τ p)) :
    b = ρ * (1 - t) * (p + τ) :=
  eq_9_2 h

/-- Pissarides, (9.21), p. 214: with a wage distribution, `b = ρ(1 − t)[E(w(x) | x ≥ R) + τ]` is
(9.2) evaluated at the mean wage `E`. -/
theorem eq_9_21 {ρ t τ E b : ℝ} (h : b = ρ * (E - instruments_T t τ E)) :
    b = ρ * (1 - t) * (E + τ) :=
  eq_9_2 h

/-- Pissarides, (9.22), p. 214: "`b = ρ(1 − t)(p + τ)`" is (9.3); benefits are positive iff
`p + τ > 0` (for `0 < ρ`, `t < 1`). -/
theorem eq_9_22 {ρ t τ p : ℝ} (hρ : 0 < ρ) (ht : t < 1) :
    ρ * (p - instruments_T t τ p) = ρ * (1 - t) * (p + τ) ∧
      (0 < ρ * (1 - t) * (p + τ) ↔ 0 < p + τ) := by
  refine ⟨by rw [eq_9_1]; ring, ?_⟩
  have h : 0 < ρ * (1 - t) := mul_pos hρ (by linarith)
  constructor
  · intro hb; by_contra hc; nlinarith
  · intro hb; exact mul_pos h hb

end Pissarides.Policy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.3: equilibrium with policy (no idiosyncratic shocks)

Pissarides, §9.3, pp. 212–213. Free entry `V = 0` in (9.8) with the job value (9.9) gives the job
creation condition (9.16); substituting the outside wage (9.14) gives (9.17), written here as
`L = RHS(θ)` with `L = p + a + τ − λpF + (r + λ)pH` (`jobcreation_lhs`) and
`RHS(θ) = z/((1 − ρ)(1 − t)) + pc/((1 − ρ)(1 − β))(βθ + [1 − (1 − β)ρ](r + λ)/q(θ))`
(`jobcreation_rhs`). Unemployment is (9.18).

* `eq_9_16`, `eq_9_16_free`: (9.16), and (9.4) at `a = H = F = 0`.
* `eq_9_17`, `jobcreation_free`: (9.17), and Chapter 1's (1.24) without policy.
* `jobcreation_rhs_strictMono`, `jobcreation_theta_lt`, `jobcreation_lhs_mono`: `RHS` is strictly
  increasing, so `θ` rises with `L`: employment subsidies `a`, hiring subsidies `H` and the tax
  subsidy `τ` raise `θ`, firing taxes `F` lower it (p. 213).
* `jobcreation_t`, `jobcreation_rho`, `jobcreation_net_wage`: the marginal tax rate (with `z > 0`)
  and the replacement rate (when the net outside wage `w₀ + τ` is positive) lower `θ`.
* `eq_9_18`, `jobcreation_u`: the Beveridge curve; unemployment falls with `θ`.
* `jobcreation_proportional_leisure`: with `τ = 0` and `z = ζ(1 − t)p`, (9.17) does not involve
  `t` (the reading of pp. 211–212 in `wages_proportional_leisure`).

Departures: the book states the signs of the instruments without hypotheses; the marginal tax rate
needs `z > 0` and the replacement rate needs a positive net wage (positive benefits).
-/

namespace Pissarides.Policy

open Pissarides.LaborMarket

/-- Pissarides, (9.17), p. 213: the left-hand side `p + a + τ − λpF + (r + λ)pH`. -/
def jobcreation_lhs (r lam p a τ F H : ℝ) : ℝ := p + a + τ - lam * p * F + (r + lam) * p * H

/-- Pissarides, (9.17), p. 213: the right-hand side
`z/((1 − ρ)(1 − t)) + pc/((1 − ρ)(1 − β))(βθ + [1 − (1 − β)ρ](r + λ)/q(θ))`. -/
noncomputable def jobcreation_rhs (q : ℝ → ℝ) (r lam β p c z t ρ θ : ℝ) : ℝ :=
  z / ((1 - ρ) * (1 - t)) +
    p * c / ((1 - ρ) * (1 - β)) * (β * θ + (1 - (1 - β) * ρ) * (r + lam) / q θ)

/-- Pissarides, (9.16), p. 212: from (9.8) with `V = 0` and (9.9) at the outside wage,
`p − w₀ + a + p[(r + λ)H − λF − (r + λ)c/q(θ)] = 0`. -/
theorem eq_9_16 {r lam p c a F H qθ J₀ w₀ : ℝ} (hq : qθ ≠ 0)
    (h8 : r * 0 = -(p * c) + qθ * (J₀ + p * H - 0))
    (h9 : r * J₀ = p + a - w₀ - lam * (J₀ + p * F)) :
    p - w₀ + a + p * ((r + lam) * H - lam * F - (r + lam) / qθ * c) = 0 := by
  have hJ : J₀ = p * c / qθ - p * H := by
    field_simp; linarith
  rw [hJ] at h9
  have e : p * ((r + lam) * H - lam * F - (r + lam) / qθ * c) =
      -(r + lam) * (p * c / qθ - p * H) - lam * p * F := by ring
  rw [e]
  linarith

/-- Pissarides, p. 212: "This condition generalizes (9.4) as substitution of `a = H = F = 0`
makes clear": (9.16) becomes `p − w − (r + λ)pc/q(θ) = 0`. -/
theorem eq_9_16_free {r lam p c w qθ : ℝ} :
    p - w + 0 + p * ((r + lam) * 0 - lam * 0 - (r + lam) / qθ * c) = 0 ↔
      p - w - (r + lam) * (p * c) / qθ = 0 := by
  have e : p - w + 0 + p * ((r + lam) * 0 - lam * 0 - (r + lam) / qθ * c) =
      p - w - (r + lam) * (p * c) / qθ := by ring
  rw [e]

/-- Pissarides, (9.17), p. 213: "Substitution of wages from (9.14) into (9.16) gives the job
creation condition" `L = RHS(θ)`. -/
theorem eq_9_17 {q : ℝ → ℝ} {r lam β p c z t ρ τ a F H θ w₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : t < 1) (hρ1 : ρ < 1)
    (h16 : p - w₀ + a + p * ((r + lam) * H - lam * F - (r + lam) / q θ * c) = 0)
    (h14 : w₀ = wages_w0 r lam β p c z t ρ τ a F H θ) :
    jobcreation_lhs r lam p a τ F H = jobcreation_rhs q r lam β p c z t ρ θ := by
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have h1β : (1 - β) ≠ 0 := by linarith
  have hD := (wages_denom_pos hβ0 hβ1 hρ1).ne'
  have hK : (r + lam) * p * c / q θ = p + a - w₀ - lam * p * F + (r + lam) * p * H := by
    have e : p * ((r + lam) * H - lam * F - (r + lam) / q θ * c) =
        (r + lam) * p * H - lam * p * F - (r + lam) * p * c / q θ := by ring
    rw [e] at h16; linarith
  have e1 : jobcreation_rhs q r lam β p c z t ρ θ = z / ((1 - ρ) * (1 - t)) +
      p * c * β * θ / ((1 - ρ) * (1 - β)) +
        (1 - (1 - β) * ρ) / ((1 - ρ) * (1 - β)) * ((r + lam) * p * c / q θ) := by
    unfold jobcreation_rhs; ring
  rw [e1, hK, h14]
  unfold wages_w0 jobcreation_lhs
  field_simp
  ring

/-- Pissarides, (9.17) and (1.24), pp. 19 and 213: without policy (`a = τ = F = H = ρ = t = 0`),
(9.17) is Chapter 1's job creation condition `(1 − β)(p − z) − (r + λ)pc/q(θ) − βpcθ = 0`
(`equilibrium_gap`). -/
theorem jobcreation_free {q : ℝ → ℝ} {r lam β p c z θ : ℝ} (hβ1 : β < 1) (hq : q θ ≠ 0) :
    jobcreation_lhs r lam p 0 0 0 0 = jobcreation_rhs q r lam β p c z 0 0 θ ↔
      equilibrium_gap q r lam β p z (p * c) θ = 0 := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [equilibrium_gap_eq hq]
  have e : jobcreation_rhs q r lam β p c z 0 0 θ - jobcreation_lhs r lam p 0 0 0 0 =
      -((1 - β) * (p - z) - (r + lam) * (p * c) / q θ - β * (p * c) * θ) / (1 - β) := by
    unfold jobcreation_lhs jobcreation_rhs
    field_simp
    ring
  constructor
  · intro h
    rw [h, sub_self, eq_comm, div_eq_zero_iff, or_iff_left h1β, neg_eq_zero] at e
    exact e
  · intro h
    rw [h, neg_zero, zero_div, sub_eq_zero] at e
    exact e.symm

/-- Pissarides, p. 213 ("(9.17) a line through the origin"; the job creation condition can be
solved uniquely): for `0 ≤ β < 1`, `ρ < 1`, `t < 1`, `p, c > 0`, `r + λ > 0` and `q` positive and
strictly decreasing on `θ > 0`, the right-hand side of (9.17) is strictly increasing on `θ > 0`. -/
theorem jobcreation_rhs_strictMono {q : ℝ → ℝ} {r lam β p c z t ρ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hρ1 : ρ < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictMonoOn (fun θ => jobcreation_rhs q r lam β p c z t ρ θ) (Set.Ioi 0) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  simp only [Set.mem_Ioi] at h₁ h₂
  have hk : 0 < p * c / ((1 - ρ) * (1 - β)) :=
    div_pos (mul_pos hp hc) (mul_pos (by linarith) (by linarith))
  have hm : 0 < (1 - (1 - β) * ρ) * (r + lam) := by
    refine mul_pos ?_ hrl
    rcases le_or_gt ρ 0 with h | h
    · nlinarith
    · nlinarith
  have hqq : q θ₂ < q θ₁ := hanti h₁ h₂ hlt
  have h1 : (1 - (1 - β) * ρ) * (r + lam) / q θ₁ < (1 - (1 - β) * ρ) * (r + lam) / q θ₂ :=
    div_lt_div_of_pos_left hm (hq θ₂ h₂) hqq
  have h2 : β * θ₁ ≤ β * θ₂ := mul_le_mul_of_nonneg_left hlt.le hβ0
  unfold jobcreation_rhs
  have := mul_lt_mul_of_pos_left (show β * θ₁ + (1 - (1 - β) * ρ) * (r + lam) / q θ₁ <
    β * θ₂ + (1 - (1 - β) * ρ) * (r + lam) / q θ₂ by linarith) hk
  linarith

/-- Pissarides, p. 213: with `RHS` strictly increasing on `θ > 0`, if `θ₁, θ₂ > 0` solve
`L₁ = RHS(θ₁)`, `L₂ = RHS(θ₂)` with `L₁ < L₂`, then `θ₁ < θ₂`. -/
theorem jobcreation_theta_lt {f : ℝ → ℝ} {L₁ L₂ θ₁ θ₂ : ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : L₁ = f θ₁) (h₂ : L₂ = f θ₂) (hL : L₁ < L₂) :
    θ₁ < θ₂ := by
  by_contra hc
  have := hf.monotoneOn hθ₂ hθ₁ (not_lt.mp hc)
  linarith

/-- Pissarides, p. 213: "employment subsidies, hiring subsidies, and the implicit tax subsidy
`τ` ... all increase job creation ...; firing taxes ... reduce job creation": the left-hand side
of (9.17) is strictly increasing in `a`, `τ` and `H` (for `p > 0`, `r + λ > 0`) and strictly
decreasing in `F` (for `λ > 0`). With `jobcreation_theta_lt` these give the signs on `θ`. -/
theorem jobcreation_lhs_mono {r lam p a τ F H a' τ' F' H' : ℝ} (hp : 0 < p)
    (hrl : 0 < r + lam) (hlam : 0 < lam) :
    (a < a' → jobcreation_lhs r lam p a τ F H < jobcreation_lhs r lam p a' τ F H) ∧
      (τ < τ' → jobcreation_lhs r lam p a τ F H < jobcreation_lhs r lam p a τ' F H) ∧
      (H < H' → jobcreation_lhs r lam p a τ F H < jobcreation_lhs r lam p a τ F H') ∧
      (F < F' → jobcreation_lhs r lam p a τ F' H < jobcreation_lhs r lam p a τ F H) := by
  unfold jobcreation_lhs
  refine ⟨fun h => by linarith, fun h => by linarith, fun h => ?_, fun h => ?_⟩
  · have := mul_lt_mul_of_pos_left h (mul_pos hrl hp); nlinarith
  · have := mul_lt_mul_of_pos_left h (mul_pos hlam hp); nlinarith

/-- Pissarides, p. 213: "wage taxes reduce job creation": with untaxed leisure `z > 0` and
`t₁ < t₂ < 1`, the solutions `θᵢ > 0` of (9.17) satisfy `θ₂ < θ₁`. -/
theorem jobcreation_t {q : ℝ → ℝ} {r lam β p c z ρ L t₁ t₂ θ₁ θ₂ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hρ1 : ρ < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam) (hz : 0 < z)
    (ht : t₁ < t₂) (ht₂ : t₂ < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : L = jobcreation_rhs q r lam β p c z t₁ ρ θ₁)
    (h₂ : L = jobcreation_rhs q r lam β p c z t₂ ρ θ₂) : θ₂ < θ₁ := by
  have hmono := jobcreation_rhs_strictMono (z := z) (t := t₂) hβ0 hβ1 hρ1 hp hc hrl hq hanti
  have hshift : jobcreation_rhs q r lam β p c z t₁ ρ θ₁ <
      jobcreation_rhs q r lam β p c z t₂ ρ θ₁ := by
    unfold jobcreation_rhs
    have : z / ((1 - ρ) * (1 - t₁)) < z / ((1 - ρ) * (1 - t₂)) :=
      div_lt_div_of_pos_left hz (mul_pos (by linarith) (by linarith))
        (mul_lt_mul_of_pos_left (by linarith) (by linarith))
    linarith
  by_contra hcon
  have := hmono.monotoneOn hθ₁ hθ₂ (not_lt.mp hcon)
  linarith

/-- Pissarides, (9.16), p. 212: at a solution of (9.16), `L − (r + λ)pc/q(θ) = w₀ + τ`, the net
outside wage per `1 − t`; so `(r + λ)pc/q(θ) < L` iff `w₀ + τ > 0`, i.e. iff the benefit
`ρ[w₀ − T(w₀)]` of (9.14) is positive. -/
theorem jobcreation_net_wage {r lam p c a τ F H qθ w₀ : ℝ}
    (h16 : p - w₀ + a + p * ((r + lam) * H - lam * F - (r + lam) / qθ * c) = 0) :
    jobcreation_lhs r lam p a τ F H - (r + lam) * p * c / qθ = w₀ + τ := by
  unfold jobcreation_lhs
  have e : p * ((r + lam) * H - lam * F - (r + lam) / qθ * c) =
      (r + lam) * p * H - lam * p * F - (r + lam) * p * c / qθ := by ring
  rw [e] at h16; linarith

/-- Pissarides, p. 213: "unemployment compensation ... reduce[s] job creation": for
`ρ₁ < ρ₂ < 1`, if `θᵢ > 0` solve (9.17) at `ρᵢ` and the net outside wage at the first solution is
positive (`(r + λ)pc/q(θ₁) < L`, see `jobcreation_net_wage`), then `θ₂ < θ₁`. -/
theorem jobcreation_rho {q : ℝ → ℝ} {r lam β p c z t L ρ₁ ρ₂ θ₁ θ₂ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (ht : t < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam)
    (hρ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : L = jobcreation_rhs q r lam β p c z t ρ₁ θ₁)
    (h₂ : L = jobcreation_rhs q r lam β p c z t ρ₂ θ₂)
    (hnet : (r + lam) * p * c / q θ₁ < L) : θ₂ < θ₁ := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have h1β : (1 - β) ≠ 0 := by linarith
  set m : ℝ := (r + lam) * p * c
  -- `Ψ(θ, ρ) = z/(1 − t) + pcβθ/(1 − β) + (m/q(θ))(1/(1 − β) − ρ) + ρL`
  set Ψ : ℝ → ℝ → ℝ := fun θ ρ =>
    z / (1 - t) + p * c * β * θ / (1 - β) + m / q θ * (1 / (1 - β) - ρ) + ρ * L
  have key : ∀ θ ρ, 0 < θ → ρ < 1 → L = jobcreation_rhs q r lam β p c z t ρ θ → Ψ θ ρ = L := by
    intro θ ρ hθ hρ h
    have hq0 := (hq θ hθ).ne'
    have h1ρ : (1 - ρ) ≠ 0 := by linarith
    simp only [Ψ, m]
    unfold jobcreation_rhs at h
    rw [h]
    field_simp
    ring
  have e₁ := key θ₁ ρ₁ hθ₁ (hρ.trans hρ₂) h₁
  have e₂ := key θ₂ ρ₂ hθ₂ hρ₂ h₂
  have hcoef : 0 < 1 / (1 - β) - ρ₂ := by
    have : 1 ≤ 1 / (1 - β) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have hgap : Ψ θ₁ ρ₂ - Ψ θ₁ ρ₁ = (ρ₂ - ρ₁) * (L - m / q θ₁) := by simp only [Ψ]; ring
  have hm0 : 0 < m := by simp only [m]; positivity
  by_contra hcon
  have hle : θ₁ ≤ θ₂ := not_lt.mp hcon
  have hqq : q θ₂ ≤ q θ₁ := by
    rcases hle.lt_or_eq with h | h
    · exact (hanti hθ₁ hθ₂ h).le
    · rw [h]
  have hmq : m / q θ₁ ≤ m / q θ₂ := div_le_div_of_nonneg_left hm0.le (hq θ₂ hθ₂) hqq
  have hmono : Ψ θ₁ ρ₂ ≤ Ψ θ₂ ρ₂ := by
    simp only [Ψ]
    have h1 : p * c * β * θ₁ / (1 - β) ≤ p * c * β * θ₂ / (1 - β) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hmq hcoef.le
    linarith
  have hpos : 0 < (ρ₂ - ρ₁) * (L - m / q θ₁) := mul_pos (by linarith) (by linarith)
  linarith

/-- Pissarides, (9.18), p. 213: the Beveridge curve `u = λ/(λ + θq(θ))` (Chapter 1's (1.5)). -/
theorem eq_9_18 {lam θ qθ u : ℝ} (hlam : 0 < lam) (hf : 0 < θ * qθ) :
    (lam * (1 - u) = θ * qθ * u ↔ u = lam / (lam + θ * qθ)) ∧ 0 < lam / (lam + θ * qθ) ∧
      lam / (lam + θ * qθ) < 1 :=
  eq_1_5 hlam hf

/-- Pissarides, p. 213: "policy does not influence the rate of job matchings, for given `θ`";
policies that raise `θ` "reduce unemployment": with `θq(θ)` strictly increasing, `θ₁ < θ₂` gives
`λ/(λ + θ₂q(θ₂)) < λ/(λ + θ₁q(θ₁))`. -/
theorem jobcreation_u {q : ℝ → ℝ} {lam θ₁ θ₂ : ℝ} (hlam : 0 < lam)
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hpos : 0 < θ₁ * q θ₁)
    (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    lam / (lam + θ₂ * q θ₂) < lam / (lam + θ₁ * q θ₁) := by
  have h := hmono hθ₁ (hθ₁.trans hθ) hθ
  simp only at h
  exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)

/-- Pissarides, pp. 211–213 (with `wages_proportional_leisure`): with `τ = 0` and leisure
proportional to net productivity, `z = ζ(1 − t)p`, the job creation condition (9.17) does not
depend on `t`. -/
theorem jobcreation_proportional_leisure {q : ℝ → ℝ} {r lam β p c ζ ρ θ t₁ t₂ : ℝ}
    (hρ1 : ρ < 1) (ht₁ : t₁ < 1) (ht₂ : t₂ < 1) :
    jobcreation_rhs q r lam β p c (ζ * (1 - t₁) * p) t₁ ρ θ =
      jobcreation_rhs q r lam β p c (ζ * (1 - t₂) * p) t₂ ρ θ := by
  have h1 : (1 - t₁) ≠ 0 := by linarith
  have h2 : (1 - t₂) ≠ 0 := by linarith
  have h3 : (1 - ρ) ≠ 0 := by linarith
  unfold jobcreation_rhs
  rw [show ζ * (1 - t₁) * p / ((1 - ρ) * (1 - t₁)) = ζ * p / (1 - ρ) by field_simp,
    show ζ * (1 - t₂) * p / ((1 - ρ) * (1 - t₂)) = ζ * p / (1 - ρ) by field_simp]

end Pissarides.Policy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.4: job destruction with policy

Pissarides, §9.4, pp. 213–217. Idiosyncratic productivity `x` is redrawn from `G` (a probability
measure `μ` on `ℝ`, `G(R) = μ(−∞, R]`) at rate `λ`; jobs with `x < R` are destroyed and the firm
pays the firing tax `pF`. The benefit is (9.22), `b = ρ(1 − t)(p + τ)`.

* `eq_9_23`, `eq_9_24`: the outside and inside wages, from the asset values (9.25) and the
  worker's analogue, the Nash rules with shocks and `rU = z + b + β(1 − t)pcθ/(1 − β)`
  (`wages_rU`). The integral terms cancel as in Chapter 2.
* `eq_9_27_28`, `destruction_wage_diff`, `eq_9_29`: the reservation rule `J(R) + pF = 0`, (9.28),
  `w(x) − w(R) = βp(x − R)` and `J(x) = (1 − β)p(x − R)/(r + λ) − pF`.
* `eq_9_30`: the job destruction rule (`destruction_JD`).
* `eq_9_31`, `eq_9_32`, `eq_9_33`: the job creation rule (`destruction_JC`).
* `destruction_JD_iff`, `destruction_JC_iff`, `destruction_free`: (9.30) is Chapter 2's (2.15)
  with `z` replaced by `−k`, `k = a + (1 − ρ)τ − ρp + rpF − z/(1 − t)` (`destruction_k`); (9.33)
  is (2.14) at `R − (r + λ)(H − F)`; without policy they are (2.14)–(2.15) (pp. 216–217).
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.49), p. 226: the policy term of the job destruction rule,
`k = a + (1 − ρ)τ − ρp + rpF − z/(1 − t)`. -/
noncomputable def destruction_k (r p z t ρ τ a F : ℝ) : ℝ :=
  a + (1 - ρ) * τ - ρ * p + r * p * F - z / (1 - t)

/-- Pissarides, (9.30), p. 216: the job destruction rule
`R + (a + (1 − ρ)τ)/p − ρ + rF − z/(p(1 − t)) − βcθ/(1 − β) + (λ/(r + λ))∫_R^1 (s − R)dG(s) = 0`.
-/
def destruction_JD (μ : Measure ℝ) (r lam β p c z t ρ τ a F R θ : ℝ) : Prop :=
  R + (a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) - β * c / (1 - β) * θ +
    lam / (r + lam) * jd_Phi μ R = 0

/-- Pissarides, (9.33), p. 216: the job creation rule
`(1 − β)((1 − R)/(r + λ) − F + H) = c/q(θ)`. -/
def destruction_JC (q : ℝ → ℝ) (r lam β c F H R θ : ℝ) : Prop :=
  (1 - β) * ((1 - R) / (r + lam) - F + H) = c / q θ

/-- The integral identity behind (9.23)–(9.24): if `(1 − β)(W(s) − U) = β(1 − t)(J(s) + pF)` for
all `s`, then `(1 − β)∫_R W dG = (1 − β)Uμ(R, ∞) + β(1 − t)(∫_R J dG + pFμ(R, ∞))`. -/
theorem destruction_int_W {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W : ℝ → ℝ}
    {β t p F R U : ℝ} (hJ : IntegrableOn J (Set.Ioi R) μ)
    (hN : ∀ s, (1 - β) * (W s - U) = β * (1 - t) * (J s + p * F - 0)) :
    (1 - β) * ∫ s in Set.Ioi R, W s ∂μ = (1 - β) * U * μ.real (Set.Ioi R) +
      β * (1 - t) * ((∫ s in Set.Ioi R, J s ∂μ) + p * F * μ.real (Set.Ioi R)) := by
  rw [← integral_const_mul]
  have e : (fun s => (1 - β) * W s) =
      fun s => ((1 - β) * U + β * (1 - t) * p * F) + β * (1 - t) * J s := by
    funext s; linear_combination hN s
  rw [e, integral_add (integrable_const _) (hJ.const_mul _), setIntegral_const,
    integral_const_mul, smul_eq_mul]
  ring

/-- Pissarides, (9.24), p. 215: with the job value (9.25)
`rJ(x) = px + a − w(x) + λ∫_R J dG − λG(R)pF − λJ(x)`, the worker's value
`rW(x) = w(x) − T(w(x)) + λ∫_R W dG + λG(R)U − λW(x)`, the inside Nash rule
`(1 − β)(W − U) = β(1 − t)(J + pF)` at every productivity, `rU = z + b + β(1 − t)pcθ/(1 − β)` and
the benefit (9.22), the inside wage is
`w(x) = (1 − β)[z/(1 − t) − (1 − ρ)τ + ρp] + β[x + cθ + rF]p + βa`. -/
theorem eq_9_24 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w : ℝ → ℝ}
    {r lam β p c z t ρ τ a F θ R U b x : ℝ} (hβ1 : β < 1) (ht : t < 1)
    (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h25 : r * J x = p * x + a - w x + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J x)
    (hW : r * W x = w x - instruments_T t τ (w x) + lam * ∫ s in Set.Ioi R, W s ∂μ +
      lam * jd_G μ R * U - lam * W x)
    (hN : ∀ s, (1 - β) * (W s - U) = β * (1 - t) * (J s + p * F - 0))
    (hU : r * U = z + b + β * (1 - t) / (1 - β) * p * c * θ)
    (h22 : b = ρ * (1 - t) * (p + τ)) :
    w x = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (x + c * θ + r * F) * p +
      β * a := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have hI := destruction_int_W hJ hN
  have hG := distribution_G_add μ R
  rw [eq_9_1] at hW
  have K : (1 - β) * ((1 - t) * (w x + τ) - r * U) =
      β * (1 - t) * (p * x + a - w x + r * p * F) := by
    linear_combination -(1 - β) * hW + β * (1 - t) * h25 + (r + lam) * hN x - lam * hI -
      (lam * (1 - β) * U + lam * β * (1 - t) * p * F) * hG
  have A1 : (1 - β) * (r * U) = (1 - β) * (z + b) + β * (1 - t) * p * c * θ := by
    rw [hU]; field_simp
  have ez : (1 - t) * (z / (1 - t)) = z := by field_simp
  have T : (1 - t) * (w x - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (x + c * θ + r * F) * p + β * a)) = 0 := by
    linear_combination K + A1 + (1 - β) * h22 - (1 - β) * ez
  linarith [(mul_eq_zero.mp T).resolve_left h1t]

/-- Pissarides, (9.23), p. 215: the outside wage at `x = 1`, with the value `J⁰` of a new job
(9.25) at the outside wage (the continuation values are the inside ones) and the outside Nash
rule `(1 − β)(W⁰ − U) = β(1 − t)(J⁰ + pH)`:
`w₀ = (1 − β)[z/(1 − t) − (1 − ρ)τ + ρp] + β[1 + cθ − λF + (r + λ)H]p + βa`. -/
theorem eq_9_23 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W : ℝ → ℝ}
    {r lam β p c z t ρ τ a F H θ R U b J₀ W₀ w₀ : ℝ} (hβ1 : β < 1) (ht : t < 1)
    (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h25 : r * J₀ = p * 1 + a - w₀ + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J₀)
    (hW : r * W₀ = w₀ - instruments_T t τ w₀ + lam * ∫ s in Set.Ioi R, W s ∂μ +
      lam * jd_G μ R * U - lam * W₀)
    (hN₀ : (1 - β) * (W₀ - U) = β * (1 - t) * (J₀ + p * H - 0))
    (hN : ∀ s, (1 - β) * (W s - U) = β * (1 - t) * (J s + p * F - 0))
    (hU : r * U = z + b + β * (1 - t) / (1 - β) * p * c * θ)
    (h22 : b = ρ * (1 - t) * (p + τ)) :
    w₀ = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (1 + c * θ - lam * F + (r + lam) * H) * p + β * a := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have hI := destruction_int_W hJ hN
  have hG := distribution_G_add μ R
  rw [eq_9_1] at hW
  have K : (1 - β) * ((1 - t) * (w₀ + τ) - r * U) =
      β * (1 - t) * (p + a - w₀ - lam * p * F + (r + lam) * p * H) := by
    linear_combination -(1 - β) * hW + β * (1 - t) * h25 + (r + lam) * hN₀ - lam * hI -
      (lam * (1 - β) * U + lam * β * (1 - t) * p * F) * hG
  have A1 : (1 - β) * (r * U) = (1 - β) * (z + b) + β * (1 - t) * p * c * θ := by
    rw [hU]; field_simp
  have ez : (1 - t) * (z / (1 - t)) = z := by field_simp
  have T : (1 - t) * (w₀ - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (1 + c * θ - lam * F + (r + lam) * H) * p + β * a)) = 0 := by
    linear_combination K + A1 + (1 - β) * h22 - (1 - β) * ez
  linarith [(mul_eq_zero.mp T).resolve_left h1t]

/-- Pissarides, (9.27)–(9.28), p. 215: "a job ... will be destroyed if `J(x) < −pF`, giving the
reservation productivity equation `J(R) + pF = 0`"; substituting `J(R)` from (9.25) gives
`pR + a − w(R) + λ∫_R J dG + [r + λ(1 − G(R))]pF = 0`. -/
theorem eq_9_27_28 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam p a F R : ℝ}
    (h25 : r * J R = p * R + a - w R + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J R)
    (h27 : J R + p * F = 0) :
    p * R + a - w R + lam * (∫ s in Set.Ioi R, J s ∂μ) +
      (r + lam * (1 - jd_G μ R)) * (p * F) = 0 := by
  have hJR : J R = -(p * F) := by linarith
  rw [hJR] at h25
  linear_combination -h25

/-- Pissarides, p. 215: "`w(x) − w(R) = βp(x − R)`", from (9.24). -/
theorem destruction_wage_diff {w : ℝ → ℝ} {β p c z t ρ τ a F θ r x R : ℝ}
    (hw : ∀ y, w y = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (y + c * θ + r * F) * p + β * a) :
    w x - w R = β * p * (x - R) := by
  rw [hw x, hw R]; ring

/-- Pissarides, (9.29), p. 216: "(9.25) and (9.27) imply that `(r + λ)[J(x) − J(R)] =
(1 − β)p(x − R)`, so `J(x) = (1 − β)p(x − R)/(r + λ) − pF`". -/
theorem eq_9_29 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p a F R x : ℝ} (hrl : r + lam ≠ 0)
    (h25 : ∀ y, r * J y = p * y + a - w y + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J y)
    (hdiff : w x - w R = β * p * (x - R)) (h27 : J R + p * F = 0) :
    (r + lam) * (J x - J R) = (1 - β) * p * (x - R) ∧
      J x = (1 - β) * (p * (x - R) / (r + lam)) - p * F := by
  have h1 : (r + lam) * (J x - J R) = (1 - β) * p * (x - R) := by
    linear_combination h25 x - h25 R - hdiff
  refine ⟨h1, ?_⟩
  have hJR : J R = -(p * F) := by linarith
  rw [hJR] at h1
  field_simp
  linear_combination h1

/-- Pissarides, (9.30), p. 216: "substitution of `w(R)` from (9.24) into (9.28) and of `J(s)` from
(9.29) into (9.28) gives the job destruction rule" (9.30). -/
theorem eq_9_30 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {J w : ℝ → ℝ} {r lam β p c z t ρ τ a F R θ : ℝ} (hp : 0 < p) (hβ1 : β < 1) (ht : t < 1)
    (hrl : 0 < r + lam)
    (h28 : p * R + a - w R + lam * (∫ s in Set.Ioi R, J s ∂μ) +
      (r + lam * (1 - jd_G μ R)) * (p * F) = 0)
    (hwR : w R = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (R + c * θ + r * F) * p +
      β * a)
    (h29 : ∀ s, J s = (1 - β) * (p * (s - R) / (r + lam)) - p * F) :
    destruction_JD μ r lam β p c z t ρ τ a F R θ := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have hint' : IntegrableOn (fun s => s - R) (Set.Ioi R) μ :=
    (hint.sub (integrable_const R)).integrableOn
  have hIJ : ∫ s in Set.Ioi R, J s ∂μ =
      (1 - β) * p / (r + lam) * jd_Phi μ R - p * F * μ.real (Set.Ioi R) := by
    have e : (fun s => J s) = fun s => (1 - β) * p / (r + lam) * (s - R) + -(p * F) := by
      funext s; rw [h29 s]; ring
    rw [e, integral_add (hint'.const_mul _) (integrable_const _), integral_const_mul,
      setIntegral_const, smul_eq_mul, ← jd_Phi_eq_setIntegral]
    ring
  have hG := distribution_G_add μ R
  rw [hIJ, hwR] at h28
  have key : p * R + a - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (R + c * θ + r * F) * p + β * a) + lam * ((1 - β) * p / (r + lam) * jd_Phi μ R) +
        r * p * F = 0 := by
    linear_combination h28 + lam * p * F * hG
  unfold destruction_JD
  have e : R + (a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) - β * c / (1 - β) * θ +
      lam / (r + lam) * jd_Phi μ R = (p * R + a - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ +
        ρ * p) + β * (R + c * θ + r * F) * p + β * a) +
          lam * ((1 - β) * p / (r + lam) * jd_Phi μ R) + r * p * F) / ((1 - β) * p) := by
    field_simp
    ring
  rw [e, key, zero_div]

/-- Pissarides, (9.31), p. 216: "Noting from (9.23) and (9.24) that
`w₀ − w(R) = β[1 − R + (r + λ)(H − F)]p`, we obtain from (9.25)
`(r + λ)[J⁰ − J(R)] = (1 − β)(1 − R)p − β(r + λ)(H − F)p`". -/
theorem eq_9_31 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p c z t ρ τ a F H θ R J₀ w₀ : ℝ}
    (h25₀ : r * J₀ = p * 1 + a - w₀ + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J₀)
    (h25 : r * J R = p * R + a - w R + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J R)
    (h23 : w₀ = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (1 + c * θ - lam * F + (r + lam) * H) * p + β * a)
    (hwR : w R = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (R + c * θ + r * F) * p +
      β * a) :
    w₀ - w R = β * (1 - R + (r + lam) * (H - F)) * p ∧
      (r + lam) * (J₀ - J R) = (1 - β) * (1 - R) * p - β * (r + lam) * (H - F) * p := by
  have hd : w₀ - w R = β * (1 - R + (r + lam) * (H - F)) * p := by rw [h23, hwR]; ring
  refine ⟨hd, ?_⟩
  linear_combination h25₀ - h25 - hd

/-- Pissarides, (9.32), p. 216: (9.26) `rV = −pc + q(θ)(J⁰ + pH − V)` with `V = 0` gives
`J⁰ = pc/q(θ) − pH`. -/
theorem eq_9_32 {r p c H qθ J₀ : ℝ} (hq : qθ ≠ 0)
    (h26 : r * 0 = -(p * c) + qθ * (J₀ + p * H - 0)) : J₀ = p * c / qθ - p * H := by
  field_simp; linarith

/-- Pissarides, (9.33), p. 216: from (9.31), (9.32) and (9.27), the job creation condition
`(1 − β)((1 − R)/(r + λ) − F + H) = c/q(θ)` (for `p > 0`, `r + λ ≠ 0`). -/
theorem eq_9_33 {q : ℝ → ℝ} {r lam β p c F H R θ J₀ JR : ℝ} (hp : 0 < p) (hrl : r + lam ≠ 0)
    (hq : q θ ≠ 0)
    (h31 : (r + lam) * (J₀ - JR) = (1 - β) * (1 - R) * p - β * (r + lam) * (H - F) * p)
    (h32 : J₀ = p * c / q θ - p * H) (h27 : JR + p * F = 0) :
    destruction_JC q r lam β c F H R θ := by
  unfold destruction_JC
  have hJR : JR = -(p * F) := by linarith
  rw [h32, hJR] at h31
  have hp' := hp.ne'
  field_simp
  field_simp at h31
  linear_combination -h31

/-- Pissarides, p. 216: "The job destruction rule (9.30) generalizes the rule without policy
derived in chapter 2, (2.15)": (9.30) is (2.15) with `z` replaced by `−k`,
`k = a + (1 − ρ)τ − ρp + rpF − z/(1 − t)`. -/
theorem destruction_JD_iff {μ : Measure ℝ} {r lam β p c z t ρ τ a F R θ : ℝ} (hp : p ≠ 0)
    (ht : t < 1) :
    destruction_JD μ r lam β p c z t ρ τ a F R θ ↔
      equilibrium_JD μ r lam β p c (-destruction_k r p z t ρ τ a F) R θ := by
  have h1t : (1 - t) ≠ 0 := by linarith
  unfold destruction_JD equilibrium_JD destruction_k
  have e : R + (a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) =
      R - -(a + (1 - ρ) * τ - ρ * p + r * p * F - z / (1 - t)) / p := by
    field_simp; ring
  rw [e]

/-- Pissarides, p. 216: "Condition (9.33) generalizes the job creation condition in the absence
of policy, (2.14)": (9.33) at `R` is (2.14) at `R − (r + λ)(H − F)`. -/
theorem destruction_JC_iff {q : ℝ → ℝ} {r lam β c F H R θ : ℝ} (hrl : r + lam ≠ 0) :
    destruction_JC q r lam β c F H R θ ↔
      equilibrium_JC q r lam β c (R - (r + lam) * (H - F)) θ := by
  unfold destruction_JC equilibrium_JC
  have e : (1 - β) * ((1 - R) / (r + lam) - F + H) =
      (1 - β) * (1 - (R - (r + lam) * (H - F))) / (r + lam) := by field_simp; ring
  rw [e]

/-- Pissarides, pp. 216–217: without policy (`a = τ = ρ = F = H = t = 0`), (9.30) and (9.33) are
Chapter 2's (2.15) and (2.14). -/
theorem destruction_free {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z R θ : ℝ} (hp : p ≠ 0)
    (hrl : r + lam ≠ 0) :
    (destruction_JD μ r lam β p c z 0 0 0 0 0 R θ ↔ equilibrium_JD μ r lam β p c z R θ) ∧
      (destruction_JC q r lam β c 0 0 R θ ↔ equilibrium_JC q r lam β c R θ) := by
  constructor
  · rw [destruction_JD_iff hp (by norm_num)]
    unfold destruction_k
    simp only [sub_zero, zero_add, mul_zero, zero_mul, div_one, sub_self]
    rw [show (0 : ℝ) - z = -z by ring, neg_neg]
  · rw [destruction_JC_iff hrl]
    simp

end Pissarides.Policy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.4: comparative statics of policy (Figures 9.1 and 9.2)

Pissarides, §9.4, pp. 216–219. Write (9.30) as `R + (λ/(r + λ))Φ(R) = βcθ/(1 − β) − k/p`
(`statics_JD_form`, `k` = `destruction_k`) and (9.33) as `(1 − β)((1 − R)/(r + λ) + h) = c/q(θ)`
with `h = H − F`. The book differentiates the two equations; here every comparison is global
(two equilibria compared directly), with `G` any probability distribution with a mean.

* `statics_k_mono`: `k` rises with `a`, `τ` (`ρ < 1`) and, when `F = H` rise together, with
  `F` (`r > 0`); it falls with `ρ` (when `p + τ > 0`) and `t` (when `z > 0`).
* `statics_JD_shift`: a higher `k` at the same `h` lowers `R` and raises `θ` (employment
  subsidies, tax subsidies, `F = H`; the opposite for `ρ` and `t`).
* `statics_JC_shift`: a higher `h` at the same `k` raises `θ` and `R` (hiring subsidies).
* `statics_F`: firing taxes lower `R` and do not raise `θ`; `θ` falls strictly when
  `λG(R) > 0` at the new equilibrium (the book's "differentiation ... easily establishes that job
  creation falls as well"); `statics_F_dirac`: without mass below `R` (`G` the point mass at `1`)
  `θ` does not change.
* `statics_unique`: the system (9.30), (9.33) has at most one solution.
* `statics_Phi_sub_le`, `statics_D_gap`: the bound behind `statics_F` (the Leibniz rule
  `Φ′ = −(1 − G)` in integrated form).
* `eq_9_34`, `statics_u_falls`, `statics_u_ambiguous`: the Beveridge curve (9.34); unemployment
  falls when `R` does not rise and `θ` rises (`a`, `τ`, `F = H`), and rises in the opposite case
  (`ρ`, `t`); when both rise (`H`) or both fall (`F`) the sign is not determined.

Departures (`docs/corrections.md`): the effect of `F` on `θ` is strictly negative only when
`λG(R) > 0`; the effects of `ρ` and `t` need `p + τ > 0` and `z > 0`.
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.30), p. 216: the job destruction rule is
`R + (λ/(r + λ))Φ(R) = βcθ/(1 − β) − k/p`. -/
theorem statics_JD_form {μ : Measure ℝ} {r lam β p c z t ρ τ a F R θ : ℝ} (hp : p ≠ 0)
    (ht : t < 1) :
    destruction_JD μ r lam β p c z t ρ τ a F R θ ↔
      R + lam / (r + lam) * jd_Phi μ R =
        β * c / (1 - β) * θ - destruction_k r p z t ρ τ a F / p := by
  rw [destruction_JD_iff hp ht, equilibrium_JD_iff, neg_div]
  constructor <;> intro h <;> linarith

/-- Pissarides, pp. 216–219: the policy term `k = a + (1 − ρ)τ − ρp + rpF − z/(1 − t)` of (9.30)
rises with `a`, with `τ` (for `ρ < 1`), and with a common rise of `F` (for `r, p > 0`); it falls
with `ρ` when `p + τ > 0` and with `t` when `z > 0` (`t < 1`). -/
theorem statics_k_mono {r p z t ρ τ a F a' τ' ρ' t' F' : ℝ} :
    (a < a' → destruction_k r p z t ρ τ a F < destruction_k r p z t ρ τ a' F) ∧
      (ρ < 1 → τ < τ' → destruction_k r p z t ρ τ a F < destruction_k r p z t ρ τ' a F) ∧
      (0 < r → 0 < p → F < F' → destruction_k r p z t ρ τ a F < destruction_k r p z t ρ τ a F') ∧
      (0 < p + τ → ρ < ρ' → destruction_k r p z t ρ' τ a F < destruction_k r p z t ρ τ a F) ∧
      (0 < z → t < t' → t' < 1 →
        destruction_k r p z t' ρ τ a F < destruction_k r p z t ρ τ a F) := by
  unfold destruction_k
  refine ⟨fun h => by linarith, fun h1 h2 => by nlinarith, fun h1 h2 h3 => ?_,
    fun h1 h2 => by nlinarith, fun h1 h2 h3 => ?_⟩
  · have := mul_pos (mul_pos h1 h2) (sub_pos.mpr h3); nlinarith
  · have : z / (1 - t) < z / (1 - t') := div_lt_div_of_pos_left h1 (by linarith) (by linarith)
    linarith

/-- `c/q(θ)` is strictly increasing on `θ > 0` when `c > 0` and `q` is positive and strictly
decreasing. -/
theorem statics_cost_strictMono {q : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) : StrictMonoOn (fun θ => c / q θ) (Set.Ioi 0) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  exact div_lt_div_of_pos_left hc (hq θ₂ h₂) (hanti h₁ h₂ hlt)

/-- Pissarides, pp. 216–218 (Figure 9.1, the job destruction curve shifts): let `(Rᵢ, θᵢ)`,
`θᵢ > 0`, solve (9.30) and (9.33) with policy terms `kᵢ` and the same `h = H − F`. If
`k₁ < k₂` then `R₂ < R₁` and `θ₁ < θ₂`. -/
theorem statics_JD_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c h k₁ k₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hk : k₁ < k₂)
    (hD₁ : R₁ + lam / (r + lam) * jd_Phi μ R₁ = β * c / (1 - β) * θ₁ - k₁ / p)
    (hD₂ : R₂ + lam / (r + lam) * jd_Phi μ R₂ = β * c / (1 - β) * θ₂ - k₂ / p)
    (hC₁ : (1 - β) * ((1 - R₁) / (r + lam) + h) = c / q θ₁)
    (hC₂ : (1 - β) * ((1 - R₂) / (r + lam) + h) = c / q θ₂) :
    R₂ < R₁ ∧ θ₁ < θ₂ := by
  have hrl : 0 < r + lam := by linarith
  have hD := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hcost := statics_cost_strictMono hc hq hanti
  have hκ : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have hkp : k₁ / p < k₂ / p := div_lt_div_of_pos_right hk hp
  have hJC : ∀ Ra Rb, Ra ≤ Rb → (1 - β) * ((1 - Rb) / (r + lam) + h) ≤
      (1 - β) * ((1 - Ra) / (r + lam) + h) := fun Ra Rb hab =>
    mul_le_mul_of_nonneg_left (by
      have := div_le_div_of_nonneg_right (show 1 - Rb ≤ 1 - Ra by linarith) hrl.le; linarith)
      (by linarith)
  have hR : R₂ < R₁ := by
    by_contra hcon
    have hle : R₁ ≤ R₂ := not_lt.mp hcon
    have hθ : θ₂ ≤ θ₁ := by
      have := hJC R₁ R₂ hle
      rw [hC₁, hC₂] at this
      exact (hcost.le_iff_le hθ₂ hθ₁).mp this
    have := hD.monotone hle
    have := mul_le_mul_of_nonneg_left hθ hκ.le
    linarith
  refine ⟨hR, ?_⟩
  have := hJC R₂ R₁ hR.le
  rw [hC₁, hC₂] at this
  rcases ((hcost.le_iff_le hθ₁ hθ₂).mp this).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    subst h'
    have e := mul_left_cancel₀ (show (1 - β) ≠ 0 by linarith) (hC₁.trans hC₂.symm)
    have e2 : (1 - R₁) / (r + lam) = (1 - R₂) / (r + lam) := by linarith
    rw [div_left_inj' hrl.ne'] at e2
    linarith

/-- Pissarides, pp. 217–218 (Figure 9.1, the job creation curve shifts): let `(Rᵢ, θᵢ)`,
`θᵢ > 0`, solve (9.30) and (9.33) with the same policy term `k` and `hᵢ = Hᵢ − Fᵢ`. If
`h₁ < h₂` ("The hiring subsidy `H` shifts the job creation curve to the right and so increases
both job creation and job destruction"), then `θ₁ < θ₂` and `R₁ < R₂`. -/
theorem statics_JC_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c k h₁ h₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hh : h₁ < h₂)
    (hD₁ : R₁ + lam / (r + lam) * jd_Phi μ R₁ = β * c / (1 - β) * θ₁ - k / p)
    (hD₂ : R₂ + lam / (r + lam) * jd_Phi μ R₂ = β * c / (1 - β) * θ₂ - k / p)
    (hC₁ : (1 - β) * ((1 - R₁) / (r + lam) + h₁) = c / q θ₁)
    (hC₂ : (1 - β) * ((1 - R₂) / (r + lam) + h₂) = c / q θ₂) :
    θ₁ < θ₂ ∧ R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  have hD := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hcost := statics_cost_strictMono hc hq hanti
  have hκ : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have hθ : θ₁ < θ₂ := by
    by_contra hcon
    have hle : θ₂ ≤ θ₁ := not_lt.mp hcon
    have hR : R₂ ≤ R₁ := by
      have := mul_le_mul_of_nonneg_left hle hκ.le
      exact hD.le_iff_le.mp (show R₂ + lam / (r + lam) * jd_Phi μ R₂ ≤
        R₁ + lam / (r + lam) * jd_Phi μ R₁ by linarith)
    have h1 : (1 - R₁) / (r + lam) ≤ (1 - R₂) / (r + lam) :=
      div_le_div_of_nonneg_right (by linarith) hrl.le
    have h2 : (1 - β) * ((1 - R₁) / (r + lam) + h₁) < (1 - β) * ((1 - R₂) / (r + lam) + h₂) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    rw [hC₁, hC₂] at h2
    have := (hcost.lt_iff_lt hθ₁ hθ₂).mp h2
    linarith
  refine ⟨hθ, ?_⟩
  have := mul_lt_mul_of_pos_left hθ hκ
  exact hD.lt_iff_lt.mp (show R₁ + lam / (r + lam) * jd_Phi μ R₁ <
    R₂ + lam / (r + lam) * jd_Phi μ R₂ by linarith)

/-- The integrated Leibniz bound: for `R₂ ≤ R₁`, `Φ(R₂) − Φ(R₁) ≤ (R₁ − R₂)μ(R₂, ∞)`. -/
theorem statics_Phi_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {R₁ R₂ : ℝ} (h : R₂ ≤ R₁) :
    jd_Phi μ R₂ - jd_Phi μ R₁ ≤ (R₁ - R₂) * μ.real (Set.Ioi R₂) := by
  unfold jd_Phi
  rw [← integral_sub (jd_Phi_integrable hint R₂) (jd_Phi_integrable hint R₁)]
  have : ∫ s, (Set.Ioi R₂).indicator (fun _ => R₁ - R₂) s ∂μ =
      (R₁ - R₂) * μ.real (Set.Ioi R₂) := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  rw [← this]
  refine integral_mono ((jd_Phi_integrable hint R₂).sub (jd_Phi_integrable hint R₁))
    ((integrable_const (R₁ - R₂)).indicator measurableSet_Ioi) fun s => ?_
  simp only [Set.indicator, Set.mem_Ioi]
  split_ifs with hs
  · rcases le_total (s - R₁) 0 with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_right h1]; linarith
    · rw [max_eq_left (by linarith), max_eq_left h1]; linarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp

/-- Pissarides, (9.30), p. 216 (the slope of the job destruction curve, integrated): for
`R₂ ≤ R₁` and `0 ≤ α`, `(R₁ + αΦ(R₁)) − (R₂ + αΦ(R₂)) ≥ (R₁ − R₂)(1 − α(1 − G(R₂)))`. -/
theorem statics_D_gap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {α R₁ R₂ : ℝ} (hα : 0 ≤ α) (h : R₂ ≤ R₁) :
    (R₁ - R₂) * (1 - α * (1 - jd_G μ R₂)) ≤
      (R₁ + α * jd_Phi μ R₁) - (R₂ + α * jd_Phi μ R₂) := by
  have h1 := statics_Phi_sub_le hint h
  rw [← jd_one_sub_G] at h1
  have := mul_le_mul_of_nonneg_left h1 hα
  nlinarith

/-- Pissarides, p. 218: "Firing taxes shift the JC curve left and the JD curve down, so job
destruction decreases. The effect on job creation is ambiguous in the diagram, but
differentiation of (9.30) and (9.33) with respect to `F` easily establishes that job creation
falls as well." Let `(Rᵢ, θᵢ)`, `θᵢ > 0`, solve (9.30), (9.33) at firing taxes `F₁ < F₂`, all
else equal. Then `R₂ < R₁` and `θ₂ ≤ θ₁`, and `θ₂ < θ₁` when `λG(R₂) > 0`. -/
theorem statics_F {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β p c z t ρ τ a H F₁ F₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (ht : t < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hF : F₁ < F₂)
    (hD₁ : destruction_JD μ r lam β p c z t ρ τ a F₁ R₁ θ₁)
    (hD₂ : destruction_JD μ r lam β p c z t ρ τ a F₂ R₂ θ₂)
    (hC₁ : destruction_JC q r lam β c F₁ H R₁ θ₁) (hC₂ : destruction_JC q r lam β c F₂ H R₂ θ₂) :
    R₂ < R₁ ∧ θ₂ ≤ θ₁ ∧ (0 < lam * jd_G μ R₂ → θ₂ < θ₁) := by
  rw [statics_JD_form hp.ne' ht] at hD₁ hD₂
  unfold destruction_JC at hC₁ hC₂
  have hrl : 0 < r + lam := by linarith
  set α : ℝ := lam / (r + lam) with hα
  have hα0 : 0 ≤ α := div_nonneg hlam hrl.le
  have hα1 : (r + lam) * (1 - α) = r := by rw [hα]; field_simp; ring
  have hα2 : (r + lam) * α = lam := by rw [hα]; field_simp
  have hDm := distribution_D_strictMono hint hα0 ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hcost := statics_cost_strictMono hc hq hanti
  have hκ : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have hk : destruction_k r p z t ρ τ a F₂ / p - destruction_k r p z t ρ τ a F₁ / p =
      r * (F₂ - F₁) := by
    unfold destruction_k; field_simp; ring
  have hΔ : 0 < F₂ - F₁ := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hR : R₂ < R₁ := by
    by_contra hcon
    have hle : R₁ ≤ R₂ := not_lt.mp hcon
    have h1 : (1 - R₂) / (r + lam) ≤ (1 - R₁) / (r + lam) :=
      div_le_div_of_nonneg_right (by linarith) hrl.le
    have h2 : (1 - β) * ((1 - R₂) / (r + lam) - F₂ + H) <
        (1 - β) * ((1 - R₁) / (r + lam) - F₁ + H) := mul_lt_mul_of_pos_left (by linarith) h1β
    rw [hC₁, hC₂] at h2
    have hθ := (hcost.lt_iff_lt hθ₂ hθ₁).mp h2
    have := hDm.monotone hle
    have := mul_lt_mul_of_pos_left hθ hκ
    have := mul_pos hr hΔ
    linarith
  -- the gap of the JC: `θ₁ ≤ θ₂` forces `R₁ − R₂ ≥ (r + λ)(F₂ − F₁)`
  have hJC : θ₁ ≤ θ₂ → (r + lam) * (F₂ - F₁) ≤ R₁ - R₂ := by
    intro hle
    have := (hcost.le_iff_le hθ₁ hθ₂).mpr hle
    rw [← hC₁, ← hC₂] at this
    have h3 := le_of_mul_le_mul_left this h1β
    have h4 : (1 - R₁) / (r + lam) - (1 - R₂) / (r + lam) =
        -((R₁ - R₂) / (r + lam)) := by ring
    have h5 : (F₂ - F₁) ≤ (R₁ - R₂) / (r + lam) := by linarith
    rwa [le_div_iff₀ hrl, mul_comm] at h5
  have hgap := statics_D_gap hint hα0 hR.le (μ := μ)
  have hGm := jd_G_mem μ R₂
  have hθle : θ₂ ≤ θ₁ := by
    by_contra hcon
    have hlt : θ₁ < θ₂ := not_le.mp hcon
    have hRR := hJC hlt.le
    have := mul_lt_mul_of_pos_left hlt hκ
    -- `D(R₁) − D(R₂) < r(F₂ − F₁)`
    have hDlt : (R₁ + α * jd_Phi μ R₁) - (R₂ + α * jd_Phi μ R₂) < r * (F₂ - F₁) := by
      linarith
    have hfac : (r + lam) * (F₂ - F₁) * (1 - α) ≤ (R₁ - R₂) * (1 - α * (1 - jd_G μ R₂)) := by
      have : (1 - α) ≤ 1 - α * (1 - jd_G μ R₂) := by nlinarith
      have h0 : 0 ≤ 1 - α := by
        rw [hα, sub_nonneg, div_le_one hrl]; linarith
      calc (r + lam) * (F₂ - F₁) * (1 - α) ≤ (R₁ - R₂) * (1 - α) :=
            mul_le_mul_of_nonneg_right hRR h0
        _ ≤ (R₁ - R₂) * (1 - α * (1 - jd_G μ R₂)) :=
            mul_le_mul_of_nonneg_left this (by linarith)
    have : (r + lam) * (F₂ - F₁) * (1 - α) = r * (F₂ - F₁) := by
      linear_combination (F₂ - F₁) * hα1
    linarith
  refine ⟨hR, hθle, fun hG => ?_⟩
  rcases hθle.lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have hRR := hJC h'.ge
    have hRR' : R₁ - R₂ ≤ (r + lam) * (F₂ - F₁) := by
      have e := congrArg (fun θ => c / q θ) h'
      rw [← hC₁, ← hC₂] at e
      have e2 := mul_left_cancel₀ h1β.ne' e
      have h4 : R₁ - R₂ = (r + lam) * (F₂ - F₁) := by
        field_simp at e2; linarith
      linarith
    have hEq : R₁ - R₂ = (r + lam) * (F₂ - F₁) := le_antisymm hRR' hRR
    have hDeq : (R₁ + α * jd_Phi μ R₁) - (R₂ + α * jd_Phi μ R₂) = r * (F₂ - F₁) := by
      rw [h'] at hD₂; linarith
    rw [hEq] at hgap
    have : (r + lam) * (F₂ - F₁) * (1 - α * (1 - jd_G μ R₂)) =
        r * (F₂ - F₁) + lam * jd_G μ R₂ * (F₂ - F₁) := by
      have e1 : (r + lam) * (F₂ - F₁) * (1 - α * (1 - jd_G μ R₂)) =
          (r + lam) * (1 - α) * (F₂ - F₁) + (r + lam) * α * jd_G μ R₂ * (F₂ - F₁) := by ring
      rw [e1, hα1, hα2]
    have := mul_pos hG hΔ
    linarith

/-- Pissarides, p. 218 (correction to "job creation falls as well"): with all idiosyncratic
productivity at `x = 1` (`G` the point mass at `1`, so `λG(R) = 0` for `R < 1`), `r = λ = 1`,
`β = 1/2`, `c = p = 1`, `z = 5/8`, `q(θ) = 1/θ` and no other policy, `(R, θ) = (1/2, 1/8)` solves
(9.30), (9.33) at `F = 0` and `(R, θ) = (1/4, 1/8)` solves them at `F = 1/8`: the firing tax
lowers `R` but leaves `θ` unchanged. -/
theorem statics_F_dirac :
    destruction_JD (Measure.dirac (1 : ℝ)) 1 1 (1 / 2) 1 1 (5 / 8) 0 0 0 0 0 (1 / 2) (1 / 8) ∧
      destruction_JC (fun θ => 1 / θ) 1 1 (1 / 2) 1 0 0 (1 / 2) (1 / 8) ∧
      destruction_JD (Measure.dirac (1 : ℝ)) 1 1 (1 / 2) 1 1 (5 / 8) 0 0 0 0 (1 / 8) (1 / 4)
        (1 / 8) ∧
      destruction_JC (fun θ => 1 / θ) 1 1 (1 / 2) 1 (1 / 8) 0 (1 / 4) (1 / 8) ∧
      1 * jd_G (Measure.dirac (1 : ℝ)) (1 / 4) = 0 := by
  unfold destruction_JD destruction_JC
  rw [distribution_dirac_Phi, distribution_dirac_Phi, distribution_dirac_G (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Pissarides, p. 217 ("Equilibrium `R` and `θ` are at the intersection of the two curves"): two
solutions `(Rᵢ, θᵢ)`, `θᵢ > 0`, of the same policy system (9.30), (9.33) coincide. -/
theorem statics_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z t ρ τ a F H R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (ht : t < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hD₁ : destruction_JD μ r lam β p c z t ρ τ a F R₁ θ₁)
    (hD₂ : destruction_JD μ r lam β p c z t ρ τ a F R₂ θ₂)
    (hC₁ : destruction_JC q r lam β c F H R₁ θ₁) (hC₂ : destruction_JC q r lam β c F H R₂ θ₂) :
    R₁ = R₂ ∧ θ₁ = θ₂ := by
  rw [statics_JD_form hp.ne' ht] at hD₁ hD₂
  unfold destruction_JC at hC₁ hC₂
  have hrl : 0 < r + lam := by linarith
  have hDm := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hcost := statics_cost_strictMono hc hq hanti
  have hκ : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have h1β : 0 < 1 - β := by linarith
  have key : ∀ Ra Rb θa θb, 0 < θa → 0 < θb → Ra < Rb →
      (1 - β) * ((1 - Ra) / (r + lam) - F + H) = c / q θa →
      (1 - β) * ((1 - Rb) / (r + lam) - F + H) = c / q θb →
      Ra + lam / (r + lam) * jd_Phi μ Ra =
        β * c / (1 - β) * θa - destruction_k r p z t ρ τ a F / p →
      Rb + lam / (r + lam) * jd_Phi μ Rb =
        β * c / (1 - β) * θb - destruction_k r p z t ρ τ a F / p → False := by
    intro Ra Rb θa θb ha hb hlt hCa hCb hDa hDb
    have h1 : (1 - Rb) / (r + lam) < (1 - Ra) / (r + lam) :=
      div_lt_div_of_pos_right (by linarith) hrl
    have h2 : (1 - β) * ((1 - Rb) / (r + lam) - F + H) <
        (1 - β) * ((1 - Ra) / (r + lam) - F + H) := mul_lt_mul_of_pos_left (by linarith) h1β
    rw [hCa, hCb] at h2
    have hθ := (hcost.lt_iff_lt hb ha).mp h2
    have := hDm hlt
    have := mul_lt_mul_of_pos_left hθ hκ
    linarith
  have hR : R₁ = R₂ := by
    rcases lt_trichotomy R₁ R₂ with h | h | h
    · exact (key _ _ _ _ hθ₁ hθ₂ h hC₁ hC₂ hD₁ hD₂).elim
    · exact h
    · exact (key _ _ _ _ hθ₂ hθ₁ h hC₂ hC₁ hD₂ hD₁).elim
  refine ⟨hR, ?_⟩
  rw [hR] at hD₁
  have := hD₁.symm.trans hD₂
  have : β * c / (1 - β) * θ₁ = β * c / (1 - β) * θ₂ := by linarith
  exact mul_left_cancel₀ hκ.ne' this

/-- Pissarides, (9.34), p. 218: the Beveridge curve `u = λG(R)/(λG(R) + θq(θ))` is the steady state
of `u̇ = λG(R)(1 − u) − θq(θ)u` (Chapter 1's `eq_1_5`). -/
theorem eq_9_34 {μ : Measure ℝ} {lam R θ qθ u : ℝ} (hd : 0 < lam * jd_G μ R) (hf : 0 < θ * qθ) :
    (lam * jd_G μ R * (1 - u) = θ * qθ * u ↔
      u = lam * jd_G μ R / (lam * jd_G μ R + θ * qθ)) ∧
      0 < lam * jd_G μ R / (lam * jd_G μ R + θ * qθ) ∧
      lam * jd_G μ R / (lam * jd_G μ R + θ * qθ) < 1 :=
  Pissarides.LaborMarket.eq_1_5 hd hf

/-- Pissarides, pp. 218–219: "higher subsidies `a` or `τ` shift the Beveridge curve in and rotate
the job creation line counterclockwise, reducing unemployment" (also `F = H`; reversed for `t`
and `ρ`): with `θq(θ)` strictly increasing, if `R₂ ≤ R₁`, `θ₁ < θ₂` and `λG(R₁) > 0`, then
`u₂ < u₁` in (9.34). -/
theorem statics_u_falls {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ → ℝ}
    {lam R₁ R₂ θ₁ θ₂ : ℝ} (hlam : 0 ≤ lam) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hf₁ : 0 < θ₁ * q θ₁) (hR : R₂ ≤ R₁) (hθ : θ₁ < θ₂)
    (hd : 0 < lam * jd_G μ R₁) :
    lam * jd_G μ R₂ / (lam * jd_G μ R₂ + θ₂ * q θ₂) <
      lam * jd_G μ R₁ / (lam * jd_G μ R₁ + θ₁ * q θ₁) := by
  have hG := mul_le_mul_of_nonneg_left (jd_G_mono μ hR) hlam
  have hG₂ : 0 ≤ lam * jd_G μ R₂ := mul_nonneg hlam (jd_G_mem μ R₂).1
  have hf := hmono hθ₁ (hθ₁.trans hθ) hθ
  simp only at hf
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, pp. 218–219: "The hiring subsidy `H` shifts the Beveridge curve out and rotates
the job creation line counterclockwise, having ambiguous effects on unemployment" (likewise `F`
alone): when both the destruction flow `d = λG(R)` and the job-finding rate `f = θq(θ)` rise,
`u = d/(d + f)` can rise or fall. -/
theorem statics_u_ambiguous :
    (1 : ℝ) < 2 ∧ (1 : ℝ) < 3 ∧ (2 : ℝ) / (2 + 3) < 1 / (1 + 1) ∧
      (1 : ℝ) < 3 / 2 ∧ (1 : ℝ) / (1 + 1) < 2 / (2 + 3 / 2) := by
  norm_num

end Pissarides.Policy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.5: search intensity with policy

Pissarides, §9.5, pp. 219–222. Worker `i` searching with `sᵢ` efficiency units meets jobs at rate
(9.35) `qᵢʷ = (sᵢ/(su))m(su, v)` (Chapter 5's `matching_qwi`, no advertising) and pays the
search cost (9.36) `σ(sᵢ, z)`.

* `eq_9_35`: the arrival rate.
* `eq_9_37`: the worker's first-order condition `σ_s = (θq/s)(W − U)`, the sharing rule with
  taxes `W − U = β(1 − t)J/(1 − β)` and free entry `J = pc/q` give
  `sσ_s(s, z) = β(1 − t)pcθ/(1 − β)`, which is Chapter 5's (5.29) at tightness `(1 − t)θ`.
* `eq_9_38_39`: with `σ = zh(s)`, (9.37) becomes (9.39) `szh′(s) = β(1 − t)pcθ/(1 − β)`.
* `intensity_sh_strictMono`, `intensity_unique`: with `h′ > 0` and `h′` nondecreasing
  (`h″ ≥ 0`), (9.39) has at most one solution: "when we control for `θ`, neither the progressivity
  of taxation nor the replacement rate influence intensity" (p. 221).
* `intensity_t`: a higher marginal tax rate lowers intensity at given `θ`.
* `eq_9_40`, `intensity_beveridge_t`: the Beveridge curve (9.40); "A rise in the marginal tax
  rate shifts the Beveridge curve to the right": at given `θ` unemployment rises.

Departure: p. 220 says the cost function "satisfies the usual concavity properties listed in
(5.9)"; the properties used (here and in Chapter 5) are convexity, `h″ ≥ 0`
(`docs/corrections.md`).
-/

namespace Pissarides.Policy

open Miao.SearchAndMatching Pissarides.SearchIntensity

/-- Pissarides, (9.35), p. 220: without advertising, `qᵢʷ = (sᵢ/(su))m(su, v)` (Chapter 5's
(5.2) with `a = 1`). -/
theorem eq_9_35 (MF : DMMatchingFn) (si s u v : ℝ) :
    matching_qwi MF si s 1 u v = si / (s * u) * MF.M (s * u) v := by
  simp [matching_qwi]

/-- Pissarides, (9.37), p. 220: "The equilibrium equation with policy is similar to the one
without policy, (5.26)": from the first-order condition `W − U = σ_s(s)s/(θq)` (Chapter 5's
(5.25)), the sharing rule with taxes `W − U = β(1 − t)J/(1 − β)` and free entry `J = pc/q`,
`sσ_s(s) = β(1 − t)pcθ/(1 − β)`; this is Chapter 5's (5.29) at `(1 − t)θ`. -/
theorem eq_9_37 {β t p c s θ q W U J : ℝ} {σs : ℝ → ℝ} (hβ1 : β < 1) (hq : 0 < q)
    (hθ : 0 < θ) (hN : W - U = β * (1 - t) / (1 - β) * J) (hF : W - U = σs s * s / (θ * q))
    (hJ : J = p * c / q) :
    s * σs s = β * (1 - t) / (1 - β) * p * c * θ ∧ equilibrium_sc σs β p c s ((1 - t) * θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have key : s * σs s = β * (1 - t) / (1 - β) * p * c * θ := by
    rw [hF, hJ] at hN
    field_simp at hN
    field_simp
    linear_combination hN
  refine ⟨key, ?_⟩
  unfold equilibrium_sc
  rw [key]; ring

/-- Pissarides, (9.38)–(9.39), p. 220: with `σ(s, z) = zh(s)` the marginal cost is `zh′(s)`, and
(9.37) becomes `szh′(s) = β(1 − t)pcθ/(1 − β)` (Chapter 5's (5.32) at tightness `(1 − t)θ`). -/
theorem eq_9_38_39 {β t p c z s θ : ℝ} {h h' : ℝ → ℝ} (hd : HasDerivAt h (h' s) s) :
    HasDerivAt (fun x => z * h x) (z * h' s) s ∧
      (s * (z * h' s) = β * (1 - t) / (1 - β) * p * c * θ ↔
        z * s * h' s = β / (1 - β) * p * c * ((1 - t) * θ)) := by
  refine ⟨hd.const_mul z, ?_⟩
  rw [← eq_5_32, equilibrium_sc]
  constructor <;> intro hh <;> linear_combination hh

/-- Pissarides, p. 220: with `h′ > 0` and `h′` nondecreasing on `s > 0` (`h″ ≥ 0`),
`s ↦ sh′(s)` is strictly increasing on `s > 0`. -/
theorem intensity_sh_strictMono {h' : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < h' s)
    (hmono : MonotoneOn h' (Set.Ioi 0)) : StrictMonoOn (fun s => s * h' s) (Set.Ioi 0) := by
  intro s₁ h₁ s₂ h₂ hlt
  simp only [Set.mem_Ioi] at h₁ h₂
  have := hmono h₁ h₂ hlt.le
  have := hpos s₁ h₁
  simp only
  nlinarith

/-- Pissarides, p. 221: "under (9.38), intensity depends on the marginal tax rate ... when we
control for `θ`, neither the progressivity of taxation nor the replacement rate influence
intensity": (9.39) involves only `t`, `θ`, `z` and `p`, and has at most one positive solution
(`z > 0`, `h′ > 0` nondecreasing). -/
theorem intensity_unique {β t p c z θ s₁ s₂ : ℝ} {h' : ℝ → ℝ} (hz : 0 < z)
    (hpos : ∀ s, 0 < s → 0 < h' s) (hmono : MonotoneOn h' (Set.Ioi 0)) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (h₁ : s₁ * z * h' s₁ = β * (1 - t) / (1 - β) * p * c * θ)
    (h₂ : s₂ * z * h' s₂ = β * (1 - t) / (1 - β) * p * c * θ) : s₁ = s₂ := by
  have hsm := intensity_sh_strictMono hpos hmono
  have e : s₁ * h' s₁ = s₂ * h' s₂ := by
    have : z * (s₁ * h' s₁) = z * (s₂ * h' s₂) := by linear_combination h₁ - h₂
    exact mul_left_cancel₀ hz.ne' this
  exact hsm.injOn hs₁ hs₂ e

/-- Pissarides, p. 221: "Since the marginal tax rate reduces the worker's share, intensity
falls": for `0 < β < 1`, `p, c, θ, z > 0` and `t₁ < t₂ < 1`, the solutions `sᵢ > 0` of (9.39)
satisfy `s₂ < s₁`. -/
theorem intensity_t {β p c z θ t₁ t₂ s₁ s₂ : ℝ} {h' : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ) (hz : 0 < z) (ht : t₁ < t₂)
    (hpos : ∀ s, 0 < s → 0 < h' s) (hmono : MonotoneOn h' (Set.Ioi 0)) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (h₁ : s₁ * z * h' s₁ = β * (1 - t₁) / (1 - β) * p * c * θ)
    (h₂ : s₂ * z * h' s₂ = β * (1 - t₂) / (1 - β) * p * c * θ) : s₂ < s₁ := by
  have hsm := intensity_sh_strictMono hpos hmono
  have hk : 0 < β / (1 - β) * p * c * θ := by
    have : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
    positivity
  have hlt : z * (s₂ * h' s₂) < z * (s₁ * h' s₁) := by
    have e₁ : z * (s₁ * h' s₁) = (1 - t₁) * (β / (1 - β) * p * c * θ) := by
      linear_combination h₁
    have e₂ : z * (s₂ * h' s₂) = (1 - t₂) * (β / (1 - β) * p * c * θ) := by
      linear_combination h₂
    rw [e₁, e₂]
    exact mul_lt_mul_of_pos_right (by linarith) hk
  have := lt_of_mul_lt_mul_left hlt hz.le
  exact (hsm.lt_iff_lt hs₂ hs₁).mp this

/-- Pissarides, (9.40), p. 221: with variable intensity the Beveridge curve is
`u = λ/(λ + θq(s, θ))` (Chapter 5's (5.8) with `a = 1`). -/
theorem eq_9_40 (MF : DMMatchingFn) {lam s θ u : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hθ : 0 < θ) :
    (lam * (1 - u) = θ * matching_q MF s 1 θ * u ↔
        u = lam / (lam + θ * matching_q MF s 1 θ)) ∧
      0 < lam / (lam + θ * matching_q MF s 1 θ) ∧ lam / (lam + θ * matching_q MF s 1 θ) < 1 :=
  eq_5_8 MF hlam hs one_pos hθ

/-- Pissarides, p. 221: "A rise in the marginal tax rate shifts the Beveridge curve to the right,
implying more unemployment": at given `θ > 0`, if `sᵢ` solve (9.39) at `t₁ < t₂`, steady-state
unemployment `λ/(λ + qʷ(s, θ))` is strictly higher at `t₂`. -/
theorem intensity_beveridge_t (MF : DMMatchingFn) {lam β p c z θ t₁ t₂ s₁ s₂ : ℝ}
    {h' : ℝ → ℝ} (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c)
    (hθ : 0 < θ) (hz : 0 < z) (ht : t₁ < t₂) (hpos : ∀ s, 0 < s → 0 < h' s)
    (hmono : MonotoneOn h' (Set.Ioi 0)) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h₁ : s₁ * z * h' s₁ = β * (1 - t₁) / (1 - β) * p * c * θ)
    (h₂ : s₂ * z * h' s₂ = β * (1 - t₂) / (1 - β) * p * c * θ) :
    lam / (lam + matching_qw MF s₁ 1 θ) < lam / (lam + matching_qw MF s₂ 1 θ) := by
  have hs := intensity_t hβ0 hβ1 hp hc hθ hz ht hpos hmono hs₁ hs₂ h₁ h₂
  exact matching_beveridge_shift MF hlam hs₂ one_pos hθ hs.le le_rfl le_rfl (Or.inl hs)

end Pissarides.Policy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.6: stochastic job matchings with policy

Pissarides, §9.6, pp. 222–225. Match productivity `α` is drawn from `G` (a probability measure
`μ`), matches with `α < α_r` are rejected, and there are an employment subsidy `a`, the wage tax
(9.1) and benefits (no hiring subsidies or firing taxes). With the benefit (9.22) the model is
Chapter 6's with `z/p` replaced by the policy ratio
`x = z/(p(1 − t)) − (a + (1 − ρ)τ)/p + ρ` (`acceptance_x`).

* `eq_9_41_44`, `eq_9_42`: the reservation rules (9.41)–(9.44).
* `eq_9_45`: `α_r = x + βcθ/(1 − β)`, Chapter 6's `RP` line (6.33) at the policy ratio `x`.
* `acceptance_x_mono`: `x` falls with `τ` and `a`, rises with `ρ` (when `p + τ > 0`) and with
  `t` (when `z > 0`) (p. 223).
* `eq_9_46`, `acceptance_JC_printed`: the job creation condition (9.46) is (6.34) at `x`, and is
  derived from free entry.
* `acceptance_statics`: in equilibrium a higher `x` (`ρ`, `t`) lowers `θ` and raises `α_r`; a
  lower `x` (`τ`, `a`) raises `θ` and lowers `α_r` (Chapter 6's `statics_x`).
* `eq_9_47`, `acceptance_u`, `acceptance_beveridge_shift`: the Beveridge curve (9.47); when `x`
  falls unemployment falls strictly; at given `θ` the curve shifts out (weakly) when `x` rises.
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.StochasticMatchings

/-- Pissarides, (9.45), p. 223: the policy ratio `x = z/(p(1 − t)) − (a + (1 − ρ)τ)/p + ρ`, which
replaces Chapter 6's `z/p`. -/
noncomputable def acceptance_x (z p t ρ τ a : ℝ) : ℝ :=
  z / (p * (1 - t)) - (a + (1 - ρ) * τ) / p + ρ

/-- Pissarides, (9.42), p. 222: with expected worker surplus `S_W`, the sharing rule with taxes
`(1 − β)S_W = β(1 − t)S_J` and free entry `q(θ)S_J = pc`, (9.6) gives
`rU = z + b + β(1 − t)pcθ/(1 − β)`. -/
theorem eq_9_42 {r β p c z t b θ qθ U SW SJ : ℝ} (hβ1 : β < 1)
    (h6 : r * U = z + b + θ * qθ * SW) (hN : (1 - β) * SW = β * (1 - t) * SJ)
    (hfe : qθ * SJ = p * c) : r * U = z + b + β * (1 - t) / (1 - β) * p * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h6]
  field_simp
  linear_combination θ * qθ * hN + β * (1 - t) * θ * hfe

/-- Pissarides, (9.41)–(9.44), pp. 222–223: the marginal match covers its cost,
`pα_r + a − w(α_r) = 0` (9.41), and pays the reservation wage, `(1 − t)[w(α_r) + τ] = rU` with
`rU` from (9.42) (9.43); hence (9.44) `pα_r = (z + b)/(1 − t) − τ − a + βpcθ/(1 − β)`. -/
theorem eq_9_41_44 {β p c z t b τ a θ αr wr : ℝ} (ht : t < 1) (h41 : p * αr + a - wr = 0)
    (h43 : (1 - t) * (wr + τ) = z + b + β * (1 - t) / (1 - β) * p * c * θ) :
    p * αr = (z + b) / (1 - t) - τ - a + β / (1 - β) * p * c * θ := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have hw : wr = (z + b) / (1 - t) - τ + β / (1 - β) * p * c * θ := by
    field_simp
    linear_combination h43
  linarith

/-- Pissarides, (9.45), p. 223: "Suppose now that unemployment compensation is defined as in
(9.22) ... we obtain" `α_r = z/(p(1 − t)) − (a + (1 − ρ)τ)/p + ρ + βcθ/(1 − β)`, i.e.
`α_r = RP(θ)` at the policy ratio `x`. -/
theorem eq_9_45 {β p c z t ρ τ a θ αr b : ℝ} (hp : p ≠ 0) (ht : t < 1)
    (h44 : p * αr = (z + b) / (1 - t) - τ - a + β / (1 - β) * p * c * θ)
    (h22 : b = ρ * (1 - t) * (p + τ)) :
    αr = equilibrium_RP β c (acceptance_x z p t ρ τ a) θ := by
  have h1t : (1 - t) ≠ 0 := by linarith
  unfold equilibrium_RP acceptance_x
  rw [h22] at h44
  have e : αr = ((z + ρ * (1 - t) * (p + τ)) / (1 - t) - τ - a +
      β / (1 - β) * p * c * θ) / p := by
    rw [← h44]; field_simp
  rw [e]
  field_simp
  ring

/-- Pissarides, p. 223: "The reservation productivity falls with the tax subsidy `τ` and the
employment subsidy `a` ... The marginal tax rate and unemployment compensation raise the
reservation productivity": the policy ratio `x` strictly falls with `a` and with `τ` (`ρ < 1`),
and strictly rises with `ρ` (when `p + τ > 0`) and with `t` (when `z > 0`, `t' < 1`), for
`p > 0`. -/
theorem acceptance_x_mono {z p t ρ τ a a' τ' ρ' t' : ℝ} (hp : 0 < p) :
    (a < a' → acceptance_x z p t ρ τ a' < acceptance_x z p t ρ τ a) ∧
      (ρ < 1 → τ < τ' → acceptance_x z p t ρ τ' a < acceptance_x z p t ρ τ a) ∧
      (0 < p + τ → ρ < ρ' → acceptance_x z p t ρ τ a < acceptance_x z p t ρ' τ a) ∧
      (0 < z → t < t' → t' < 1 → acceptance_x z p t ρ τ a < acceptance_x z p t' ρ τ a) := by
  unfold acceptance_x
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
  · have : (a + (1 - ρ) * τ) / p < (a' + (1 - ρ) * τ) / p :=
      div_lt_div_of_pos_right (by linarith) hp
    linarith
  · have : (a + (1 - ρ) * τ) / p < (a + (1 - ρ) * τ') / p :=
      div_lt_div_of_pos_right (by nlinarith) hp
    linarith
  · have e : -((a + (1 - ρ') * τ) / p) + ρ' - (-((a + (1 - ρ) * τ) / p) + ρ) =
        (ρ' - ρ) * (p + τ) / p := by field_simp; ring
    have : 0 < (ρ' - ρ) * (p + τ) / p := div_pos (mul_pos (by linarith) h1) hp
    linarith
  · have : z / (p * (1 - t)) < z / (p * (1 - t')) :=
      div_lt_div_of_pos_left h1 (mul_pos hp (by linarith))
        (mul_lt_mul_of_pos_left (by linarith) hp)
    linarith

/-- Pissarides, (9.46), p. 224: the job creation condition generalising (6.34),
`(1 − β)(α^e + (a + (1 − ρ)τ)/p − ρ − z/(p(1 − t))) − βcθ − (r + λ)c/(q(θ)[1 − G(α_r)]) = 0`, is
Chapter 6's `equilibrium_JC` at the policy ratio `x`. -/
theorem acceptance_JC_printed {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β c z p t ρ τ a θ αr : ℝ} :
    equilibrium_JC μ q r lam β c (acceptance_x z p t ρ τ a) θ αr =
      (1 - β) * (distribution_condMean μ αr + (a + (1 - ρ) * τ) / p - ρ - z / (p * (1 - t))) -
        β * c * θ - (r + lam) * c / (q θ * (1 - jd_G μ αr)) := by
  unfold equilibrium_JC acceptance_x; ring

/-- Pissarides, (9.46), p. 224, from free entry: if the job value satisfies
`(r + λ)J(α) = pα + a − w(α)`, wages satisfy `w(α) − w(α_r) = βp(α − α_r)`, the marginal match
covers its cost (9.41), and a vacancy breaks even, `q(θ)∫_{α > α_r} J dG = pc`, then
`(1 − β)∫(α − α_r)⁺dG = (r + λ)c/q(θ)`; at `α_r = RP(θ)` with `G(α_r) < 1` this is (9.46). -/
theorem eq_9_46 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {J w : ℝ → ℝ} {r lam β p c z t ρ τ a θ : ℝ} (hp : 0 < p) (hβ1 : β < 1)
    (hrl : 0 < r + lam) (hq : 0 < q θ)
    (hJ : ∀ α, (r + lam) * J α = p * α + a - w α)
    (hw : ∀ α, w α - w (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ) =
      β * p * (α - equilibrium_RP β c (acceptance_x z p t ρ τ a) θ))
    (h41 : p * equilibrium_RP β c (acceptance_x z p t ρ τ a) θ + a -
      w (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ) = 0)
    (hfe : q θ * ∫ s in Set.Ioi (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ), J s ∂μ =
      p * c)
    (hpos : 0 < 1 - jd_G μ (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ)) :
    equilibrium_JC μ q r lam β c (acceptance_x z p t ρ τ a) θ
      (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ) = 0 := by
  set αr := equilibrium_RP β c (acceptance_x z p t ρ τ a) θ
  have hJα : ∀ α, J α = (1 - β) * p / (r + lam) * (α - αr) := by
    intro α
    have := hJ α
    field_simp
    linear_combination this - hw α + h41
  have hint' : IntegrableOn (fun s => s - αr) (Set.Ioi αr) μ :=
    (hint.sub (integrable_const αr)).integrableOn
  have hI : ∫ s in Set.Ioi αr, J s ∂μ = (1 - β) * p / (r + lam) * jd_Phi μ αr := by
    rw [show (fun s => J s) = fun s => (1 - β) * p / (r + lam) * (s - αr) from funext hJα,
      integral_const_mul, ← jd_Phi_eq_setIntegral]
  rw [hI] at hfe
  refine (equilibrium_integral_form hint (by linarith) hq.ne' hpos).mpr ?_
  have hp' := hp.ne'
  field_simp
  field_simp at hfe
  linear_combination hfe

/-- Pissarides, pp. 223–225: "the replacement rate raises the reservation productivity and the
tax subsidy reduces it ... Employment subsidies reduce the reservation productivity. The marginal
tax rate increases the reservation productivity", and the job creation effects of Figure 9.3. If
`θᵢ > 0` are the equilibria (9.45)–(9.46) (in integral form, `H = 0`) at policy ratios
`x₁ < x₂`, then `θ₂ < θ₁` and `α_r` rises (by less than `x`); `acceptance_x_mono` gives the
instruments that raise or lower `x`. -/
theorem acceptance_statics {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x₁ x₂ θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hx : x₁ < x₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c x₁ θ₁ = 0) (h₂ : equilibrium_H μ q r lam β c x₂ θ₂ = 0) :
    θ₂ < θ₁ ∧ equilibrium_RP β c x₁ θ₁ < equilibrium_RP β c x₂ θ₂ :=
  ⟨(statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₁ hθ₂ h₁ h₂).1,
    (statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₁ hθ₂ h₁ h₂).2.1⟩

/-- Pissarides, (9.47), p. 224: the Beveridge curve `u = λ/(λ + θq(θ)[1 − G(α_r)])` (Chapter 6's
(6.5)). -/
theorem eq_9_47 {q : ℝ → ℝ} {μ : Measure ℝ} {lam θ ar u : ℝ} (hlam : 0 < lam)
    (hf : 0 < θ * q θ * (1 - jd_G μ ar)) :
    (lam * (1 - u) = θ * q θ * (1 - jd_G μ ar) * u ↔
        u = lam / (lam + θ * q θ * (1 - jd_G μ ar))) ∧
      0 < lam / (lam + θ * q θ * (1 - jd_G μ ar)) ∧
      lam / (lam + θ * q θ * (1 - jd_G μ ar)) < 1 :=
  eq_6_5 hlam hf

/-- Pissarides, p. 224: "Hence the Beveridge curve shifts out when the replacement rate or tax
rate rise, and it shifts in when the tax subsidy or the employment subsidy rise": at given
`θ`, a higher policy ratio `x` raises `α_r = RP(θ)` and does not lower unemployment in (9.47)
(strictly higher when `G` has mass between the two reservation productivities). -/
theorem acceptance_beveridge_shift {q : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {lam β c θ x₁ x₂ : ℝ} (hlam : 0 < lam) (hθq : 0 ≤ θ * q θ) (hx : x₁ ≤ x₂) :
    equilibrium_RP β c x₁ θ ≤ equilibrium_RP β c x₂ θ ∧
      lam / (lam + θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₁ θ))) ≤
        lam / (lam + θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₂ θ))) := by
  have hRP : equilibrium_RP β c x₁ θ ≤ equilibrium_RP β c x₂ θ := by
    unfold equilibrium_RP; linarith
  refine ⟨hRP, ?_⟩
  have hG := jd_G_mono μ hRP
  have hG₂ := jd_G_mem μ (equilibrium_RP β c x₂ θ)
  have h0 : 0 ≤ θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₂ θ)) :=
    mul_nonneg hθq (by linarith)
  have hle : θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₂ θ)) ≤
      θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₁ θ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hθq
  exact div_le_div_of_nonneg_left hlam.le (by linarith) (by linarith)

/-- Pissarides, pp. 224–225: "Unemployment unambiguously falls" with the tax subsidy and with
employment subsidies: if `θᵢ > 0` are the equilibria at `x₂ < x₁` and `θq(θ)` is strictly
increasing, steady-state unemployment (9.47) is strictly lower at `x₂`. -/
theorem acceptance_u {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c x₁ x₂ θ₁ θ₂ : ℝ} (hlam : 0 < lam) (hrl : 0 < r + lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hx : x₂ < x₁) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β c x₁ θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c x₂ θ₂ = 0) :
    lam / (lam + θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂))) <
      lam / (lam + θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁))) := by
  obtain ⟨hθ, hα⟩ := acceptance_statics hint hrl hβ0 hβ1 hc hq hanti hx hθ₂ hθ₁ h₂ h₁
  have hΦ := equilibrium_Phi_pos hrl hβ1 hc (hq θ₁ hθ₁) h₁
  rw [jd_Phi_pos_iff_real hint, ← jd_one_sub_G] at hΦ
  have hG := jd_G_mono μ hα.le
  have hf := hmono hθ₁ hθ₂ hθ
  simp only at hf
  have hf₁ : 0 < θ₁ * q θ₁ := mul_pos hθ₁ (hq θ₁ hθ₁)
  have hlt : θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) <
      θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) := by
    calc θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁))
        < θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) :=
          mul_lt_mul_of_pos_right hf hΦ
      _ ≤ θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h0 : 0 < θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) := mul_pos hf₁ hΦ
  exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)

end Pissarides.Policy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.7: compensating policy changes

Pissarides, §9.7, pp. 225–228. A policy package is compensating when the job creation and job
destruction rules (9.30), (9.33) are those of the policy-free economy, (2.14)–(2.15).

* `eq_9_48_49`: at a policy-free equilibrium `(R, θ)`, the policy rules hold at `(R, θ)` iff
  `F = H` (9.48) and `k = −z` (9.49); `compensation_invariant`: then they coincide with the
  policy-free rules at every `(R, θ)`, so `R`, `θ` and `u` are unchanged.
* `eq_9_50`, `eq_9_51`, `eq_9_52`, `eq_9_53`, `eq_9_54`: the rewritten rule and its special
  cases; `compensation_progressive`, `compensation_t_neutral`, `compensation_a_instead`: the
  claims of pp. 226–227.
* `eq_9_55_56`: tax revenue under (9.54); `compensation_revenue`,
  `compensation_revenue_counterexample`: positive revenue for some `t < 1` iff
  `b < (wᵉ − z)(1 − u)`.
* `compensation_inside_outside`, `eq_9_57`, `eq_9_58`: with `F = H` the two wage schedules agree,
  and under the compensation rule the gross wage is the policy-free wage (9.20)
  (`(1 − β)z + βp(x + cθ)`); `eq_9_57_printed`, `eq_9_58_printed`: the printed forms omit the
  factor `p` and equal (9.20) only when `p = 1` (or `x + cθ = 0`).

Departures (`docs/corrections.md`): (9.57)–(9.58) are proved with the factor `p` on the
`β`-term; the claim on p. 228 that "an appropriate choice of `t` can always give positive tax
revenue for any value of unemployment compensation `b`" needs `b < (wᵉ − z)(1 − u)`, since
`t < 1`.
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.48)–(9.49), pp. 225–226: let `(R, θ)` with `q(θ) ≠ 0` satisfy the policy-free
conditions (2.14)–(2.15). Then the policy conditions (9.30), (9.33) hold at `(R, θ)` iff
`F = H` (9.48) and `a + (1 − ρ)τ − pρ + rpF − z/(1 − t) = −z` (9.49). -/
theorem eq_9_48_49 {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z t ρ τ a F H R θ : ℝ}
    (hp : 0 < p) (hβ1 : β < 1) (ht : t < 1) (hrl : r + lam ≠ 0)
    (hC : equilibrium_JC q r lam β c R θ) (hD : equilibrium_JD μ r lam β p c z R θ) :
    (destruction_JC q r lam β c F H R θ ∧ destruction_JD μ r lam β p c z t ρ τ a F R θ) ↔
      (F = H ∧ a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) = -z) := by
  rw [statics_JD_form hp.ne' ht]
  rw [equilibrium_JD_iff] at hD
  unfold destruction_JC
  unfold equilibrium_JC at hC
  have h1β : (1 - β) ≠ 0 := by linarith
  have hk : destruction_k r p z t ρ τ a F = a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) := by
    unfold destruction_k; ring
  rw [← hk]
  have eC : (1 - β) * ((1 - R) / (r + lam) - F + H) =
      (1 - β) * (1 - R) / (r + lam) + (1 - β) * (H - F) := by field_simp; ring
  rw [eC, hC]
  constructor
  · rintro ⟨h1, h2⟩
    have hHF : (1 - β) * (H - F) = 0 := by linarith
    have hF : F = H := by
      have := (mul_eq_zero.mp hHF).resolve_left h1β; linarith
    refine ⟨hF, ?_⟩
    have : destruction_k r p z t ρ τ a F / p = -z / p := by rw [neg_div]; linarith
    field_simp at this
    linarith
  · rintro ⟨hF, hk'⟩
    refine ⟨by rw [hF]; ring, ?_⟩
    rw [hk', neg_div]
    linarith

/-- Pissarides, p. 226: "When (9.48) and (9.49) are satisfied, the equilibrium `R`, `θ` pair, and
therefore job creation, job destruction, and unemployment are the same as they are in a
policy-free environment": under `F = H` and (9.49), (9.30) and (9.33) coincide with
(2.14)–(2.15) at every `(R, θ)`. -/
theorem compensation_invariant {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z t ρ τ a F H : ℝ}
    (hp : 0 < p) (ht : t < 1) (hrl : r + lam ≠ 0) (hFH : F = H)
    (h49 : a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) = -z) (R θ : ℝ) :
    (destruction_JC q r lam β c F H R θ ↔ equilibrium_JC q r lam β c R θ) ∧
      (destruction_JD μ r lam β p c z t ρ τ a F R θ ↔ equilibrium_JD μ r lam β p c z R θ) := by
  have hk : destruction_k r p z t ρ τ a F = -z := by
    unfold destruction_k; linarith
  constructor
  · rw [destruction_JC_iff hrl, hFH, sub_self, mul_zero, sub_zero]
  · rw [destruction_JD_iff hp.ne' ht, hk, neg_neg]

/-- Pissarides, (9.50), p. 226: (9.49) is `a + τ = −rpF + tz/(1 − t) + ρ(p + τ)` (for `t < 1`). -/
theorem eq_9_50 {r p z t ρ τ a F : ℝ} (ht : t < 1) :
    a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) = -z ↔
      a + τ = -(r * p * F) + t / (1 - t) * z + ρ * (p + τ) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have e : z / (1 - t) - z = t / (1 - t) * z := by field_simp; ring
  constructor <;> intro h <;> linarith

/-- Pissarides, (9.51), p. 227: with `F = z = a = 0` and benefits (9.22),
`b = ρ(1 − t)(p + τ)`, the compensation rule (9.50) is `τ = b/(1 − t)`. -/
theorem eq_9_51 {r p t ρ τ b : ℝ} (ht : t < 1) (h22 : b = ρ * (1 - t) * (p + τ)) :
    0 + τ = -(r * p * 0) + t / (1 - t) * 0 + ρ * (p + τ) ↔ τ = b / (1 - t) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  rw [h22, show ρ * (1 - t) * (p + τ) / (1 - t) = ρ * (p + τ) by field_simp]
  constructor <;> intro h <;> linarith

/-- Pissarides, (9.52), p. 227: "If ... the objective of policy is to provide a given replacement
rate `ρ`, the compensation rule should be `τ = ρ(p + τ)`, namely `τ = ρp/(1 − ρ)`" (`ρ < 1`). -/
theorem eq_9_52 {p ρ τ : ℝ} (hρ1 : ρ < 1) : τ = ρ * (p + τ) ↔ τ = ρ / (1 - ρ) * p := by
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- Pissarides, (9.53), p. 227: "With `z > 0`, (9.50) implies that the policy distortions ... are
avoided when `τ = tz/(1 − t) + ρ(p + τ)`" (with `F = a = 0`). -/
theorem eq_9_53 {r p z t ρ τ : ℝ} :
    0 + τ = -(r * p * 0) + t / (1 - t) * z + ρ * (p + τ) ↔
      τ = t / (1 - t) * z + ρ * (p + τ) := by
  constructor <;> intro h <;> linarith

/-- Pissarides, (9.54), p. 227: "If the net level of benefit is the policy objective, a
rearrangement of (9.53) gives `τ = (tz + b)/(1 − t)`" (with `b = ρ(1 − t)(p + τ)`). -/
theorem eq_9_54 {p z t ρ τ b : ℝ} (ht : t < 1) (h22 : b = ρ * (1 - t) * (p + τ)) :
    τ = t / (1 - t) * z + ρ * (p + τ) ↔ τ = (t * z + b) / (1 - t) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have e : (t * z + b) / (1 - t) = t / (1 - t) * z + ρ * (p + τ) := by
    rw [h22]; field_simp
  rw [e]

/-- Pissarides, p. 227: "With positive leisure during unemployment, the income tax needs to be
more progressive to compensate a given replacement rate. Progressivity needs to be bigger the
higher the tax." For `ρ < 1`, the solution of (9.53) is `τ = (tz/(1 − t) + ρp)/(1 − ρ)`, which
exceeds `ρp/(1 − ρ)` when `tz > 0`; and the compensating `τ = (tz + b)/(1 − t)` of (9.54) is
strictly increasing in `t < 1` when `z + b > 0`. -/
theorem compensation_progressive {p z t ρ τ b t₁ t₂ : ℝ} (hρ1 : ρ < 1) (ht : t < 1) :
    (τ = t / (1 - t) * z + ρ * (p + τ) ↔ τ = (t / (1 - t) * z + ρ * p) / (1 - ρ)) ∧
      (0 < t * z → ρ / (1 - ρ) * p < (t / (1 - t) * z + ρ * p) / (1 - ρ)) ∧
      (0 < z + b → t₁ < t₂ → t₂ < 1 → (t₁ * z + b) / (1 - t₁) < (t₂ * z + b) / (1 - t₂)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1t : 0 < 1 - t := by linarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun hzb h12 h2 => ?_⟩
  · rw [eq_div_iff h1ρ.ne']; linarith
  · rw [eq_div_iff h1ρ.ne'] at h; linarith
  · have : 0 < t / (1 - t) * z := by
      rw [div_mul_eq_mul_div]; exact div_pos h h1t
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by linarith) h1ρ
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Pissarides, p. 226: "Suppose ... `z = 0` ... and `a = 0`. Then, in the absence of untaxed
leisure, (9.50) implies that the marginal tax rate can be used to raise tax revenue without
causing distortions anywhere": with `z = a = τ = ρ = F = 0`, (9.49) holds for every `t < 1`. -/
theorem compensation_t_neutral {r p t : ℝ} :
    0 + (1 - 0) * 0 - p * 0 + r * p * 0 - 0 / (1 - t) = -(0 : ℝ) := by
  simp

/-- Pissarides, p. 227: "a similar objective could be achieved if the subsidy was given to firms
instead of workers, that is, if we set `τ = 0` but subsidized employment according to the
compensating rule in (9.50)": `a = −rpF + tz/(1 − t) + ρp` with `τ = 0` satisfies (9.50). -/
theorem compensation_a_instead {r p z t ρ F : ℝ} :
    (-(r * p * F) + t / (1 - t) * z + ρ * p) + 0 =
      -(r * p * F) + t / (1 - t) * z + ρ * (p + 0) := by
  ring

/-- Pissarides, (9.55)–(9.56), p. 228: with revenue `T = [twᵉ − (1 − t)τ](1 − u) − ub` and the
compensating subsidy (9.54), `τ = (tz + b)/(1 − t)`, `T = t(wᵉ − z)(1 − u) − b`. -/
theorem eq_9_55_56 {t τ we z u b T : ℝ} (ht : t < 1) (h54 : τ = (t * z + b) / (1 - t))
    (h55 : T = (t * we - (1 - t) * τ) * (1 - u) - u * b) :
    T = t * (we - z) * (1 - u) - b := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have : (1 - t) * τ = t * z + b := by rw [h54]; field_simp
  rw [h55, this]; ring

/-- Pissarides, p. 228 (correction): "given that `wᵉ > z`, an appropriate choice of `t` can always
give positive tax revenue for any value of unemployment compensation `b`". Under compensation,
`wᵉ`, `u` and `b` do not depend on `t`, and `t < 1`; with `wᵉ > z`, `u < 1` and `b ≥ 0`, some
`t ∈ [0, 1)` gives `t(wᵉ − z)(1 − u) − b > 0` iff `b < (wᵉ − z)(1 − u)`. -/
theorem compensation_revenue {we z u b : ℝ} (hwe : z < we) (hu : u < 1) (hb : 0 ≤ b) :
    (∃ t, 0 ≤ t ∧ t < 1 ∧ 0 < t * (we - z) * (1 - u) - b) ↔ b < (we - z) * (1 - u) := by
  have hX : 0 < (we - z) * (1 - u) := mul_pos (by linarith) (by linarith)
  constructor
  · rintro ⟨t, -, ht1, hT⟩
    have : t * (we - z) * (1 - u) < (we - z) * (1 - u) := by
      rw [mul_assoc]; nlinarith
    linarith
  · intro h
    refine ⟨(b / ((we - z) * (1 - u)) + 1) / 2, ?_, ?_, ?_⟩
    · have := div_nonneg hb hX.le; linarith
    · have : b / ((we - z) * (1 - u)) < 1 := (div_lt_one hX).mpr h
      linarith
    · rw [mul_assoc]
      generalize (we - z) * (1 - u) = X at hX h ⊢
      have e : (b / X + 1) / 2 * X = (b + X) / 2 := by field_simp
      rw [e]; linarith

/-- Pissarides, p. 228 (counterexample to "for any value of unemployment compensation `b`"): with
`wᵉ = 2`, `z = 1`, `u = 1/2` and `b = 1`, every `t < 1` gives negative revenue (9.56). -/
theorem compensation_revenue_counterexample :
    ∀ t : ℝ, t < 1 → t * (2 - 1) * (1 - 1 / 2) - 1 < 0 := by
  intro t ht; linarith

/-- Pissarides, p. 228: "we note from the wage equations (9.23) and (9.24) that the inside and
outside wage schedules are the same when `F = H`": (9.23) equals (9.24) at `x = 1`. -/
theorem compensation_inside_outside {r lam β p c z t ρ τ a F θ : ℝ} :
    (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
        β * (1 + c * θ - lam * F + (r + lam) * F) * p + β * a =
      (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (1 + c * θ + r * F) * p + β * a := by
  ring

/-- Pissarides, (9.57), p. 228 (corrected): with `b = ρ(1 − t)(p + τ)`, the inside wage (9.24) is
`w(x) = (1 − β)((z + b)/(1 − t) − τ) + β(x + cθ + rF)p + βa`. -/
theorem eq_9_57 {r β p c z t ρ τ a F θ b x : ℝ} (ht : t < 1)
    (h22 : b = ρ * (1 - t) * (p + τ)) :
    (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (x + c * θ + r * F) * p + β * a =
      (1 - β) * ((z + b) / (1 - t) - τ) + β * (x + c * θ + r * F) * p + β * a := by
  have h1t : (1 - t) ≠ 0 := by linarith
  rw [h22]; field_simp; ring

/-- Pissarides, (9.57), p. 228 (as printed): the printed `(1 − β)((z + b)/(1 − t) − τ) +
β(x + cθ + rF) + βa` differs from the corrected (9.57) by `β(x + cθ + rF)(1 − p)`, so it equals the
wage (9.24) only when `p = 1` or `x + cθ + rF = 0` (for `β ≠ 0`). -/
theorem eq_9_57_printed {r β p c z t τ a F θ b x : ℝ} (hβ : β ≠ 0) :
    ((1 - β) * ((z + b) / (1 - t) - τ) + β * (x + c * θ + r * F) + β * a =
        (1 - β) * ((z + b) / (1 - t) - τ) + β * (x + c * θ + r * F) * p + β * a) ↔
      (p = 1 ∨ x + c * θ + r * F = 0) := by
  constructor
  · intro h
    have : β * ((x + c * θ + r * F) * (1 - p)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hβ) with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

/-- Pissarides, (9.58), p. 228 (corrected): "Let again, for simplicity, `F = a = 0`, and
substitute `τ` from the compensation rule (9.54) into (9.57)": `w(x) = (1 − β)z + β(x + cθ)p`,
which is the policy-free wage (9.20) = (2.10); "pre-tax (gross) wages are the same as in the
policy-free equilibrium". -/
theorem eq_9_58 {r β p c z t θ b x : ℝ} (ht : t < 1) :
    (1 - β) * ((z + b) / (1 - t) - (t * z + b) / (1 - t)) + β * (x + c * θ + r * 0) * p +
        β * 0 = (1 - β) * z + β * p * (x + c * θ) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  field_simp; ring

/-- Pissarides, (9.58), p. 228 (as printed): the printed `w(x) = (1 − β)z + β(x + cθ)` equals the
policy-free wage (9.20), `(1 − β)z + βp(x + cθ)`, iff `p = 1` or `x + cθ = 0` (for `β ≠ 0`),
contradicting the sentence after it in general; e.g. `β = 1/2`, `p = 2`, `x = 1`, `c = θ = 1`,
`z = 0`. -/
theorem eq_9_58_printed {β p c z θ x : ℝ} (hβ : β ≠ 0) :
    ((1 - β) * z + β * (x + c * θ) = (1 - β) * z + β * p * (x + c * θ) ↔
      (p = 1 ∨ x + c * θ = 0)) ∧
      (1 - 1 / 2 : ℝ) * 0 + 1 / 2 * (1 + 1 * 1) ≠ (1 - 1 / 2) * 0 + 1 / 2 * 2 * (1 + 1 * 1) := by
  refine ⟨⟨fun h => ?_, ?_⟩, by norm_num⟩
  · have : β * ((x + c * θ) * (1 - p)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hβ) with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

end Pissarides.Policy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.8: search externalities and policy

Pissarides, §9.8, pp. 229–230. The efficient job creation and job destruction conditions are
Chapter 2's (2.14)–(2.15) at labour's share `η` (Chapter 8's (8.21)–(8.22)). A policy package
makes the private conditions (9.30), (9.33) at share `β` coincide with them.

* `eq_9_59_60`: if the policy conditions and the efficient conditions both hold at `(R, θ)`, then
  (9.59) and (9.60) hold; `externality_iff`: conversely, under (9.59)–(9.60) the policy conditions
  at `(R, θ)` are equivalent to the efficient ones.
* `eq_9_61`, `externality_H_sign`: the optimal hiring subsidy (9.61); `H − F > 0` iff `β > η`.
* `eq_9_62`, `externality_vs_9_50`: the other instruments (9.62); compared with (9.50) the required
  `a + τ` is higher by `(β/(1 − β) − η/(1 − η))cpθ`, positive iff `β > η`.
* `externality_planner`: at the planner's steady state (Chapter 8's Euler conditions,
  `eq_8_21_8_22`), the package (9.61)–(9.62) makes `(R, θ)` satisfy the private conditions
  (9.30), (9.33).
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.59), p. 229: `(a + (1 − ρ)τ)/p − ρ + rF − z/(p(1 − t)) − βcθ/(1 − β)
= −z/p − ηcθ/(1 − η)`. -/
def externality_59 (r β η p c z t ρ τ a F θ : ℝ) : Prop :=
  (a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) - β / (1 - β) * c * θ =
    -(z / p) - η / (1 - η) * c * θ

/-- Pissarides, (9.60), p. 229: `−F + H − c/((1 − β)q(θ)) = −c/((1 − η)q(θ))`. -/
def externality_60 (β η c F H qθ : ℝ) : Prop :=
  -F + H - c / ((1 - β) * qθ) = -(c / ((1 - η) * qθ))

/-- Pissarides, (9.59)–(9.60), p. 229: "for efficiency, (9.30) and (9.33), respectively, require
that" (9.59) and (9.60): if the policy conditions (9.30), (9.33) at share `β` and the efficient
conditions ((2.14)–(2.15) at share `η`) both hold at `(R, θ)`, then (9.59) and (9.60) hold. -/
theorem eq_9_59_60 {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β η p c z t ρ τ a F H R θ : ℝ}
    (hβ1 : β < 1) (hη1 : η < 1)
    (hD : destruction_JD μ r lam β p c z t ρ τ a F R θ)
    (hC : destruction_JC q r lam β c F H R θ)
    (hDe : equilibrium_JD μ r lam η p c z R θ) (hCe : equilibrium_JC q r lam η c R θ) :
    externality_59 r β η p c z t ρ τ a F θ ∧ externality_60 β η c F H (q θ) := by
  unfold destruction_JD at hD
  unfold equilibrium_JD at hDe
  unfold destruction_JC at hC
  unfold equilibrium_JC at hCe
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1η : (1 - η) ≠ 0 := by linarith
  constructor
  · unfold externality_59
    have e1 : β * c / (1 - β) * θ = β / (1 - β) * c * θ := by ring
    have e2 : η * c / (1 - η) * θ = η / (1 - η) * c * θ := by ring
    rw [e1] at hD; rw [e2] at hDe
    linarith
  · unfold externality_60
    have h1 : (1 - R) / (r + lam) - F + H = c / q θ / (1 - β) := by
      rw [← hC]; field_simp
    have h2 : (1 - R) / (r + lam) = c / q θ / (1 - η) := by
      rw [← hCe]; field_simp
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    linarith

/-- Pissarides, pp. 229–230: under (9.59) and (9.60) the policy conditions (9.30), (9.33) at
share `β` hold at `(R, θ)` iff the efficient conditions ((2.14)–(2.15) at share `η`) do. -/
theorem externality_iff {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β η p c z t ρ τ a F H R θ : ℝ}
    (hβ1 : β < 1) (hη1 : η < 1)
    (h59 : externality_59 r β η p c z t ρ τ a F θ) (h60 : externality_60 β η c F H (q θ)) :
    (destruction_JD μ r lam β p c z t ρ τ a F R θ ∧ destruction_JC q r lam β c F H R θ) ↔
      (equilibrium_JD μ r lam η p c z R θ ∧ equilibrium_JC q r lam η c R θ) := by
  unfold destruction_JD equilibrium_JD destruction_JC equilibrium_JC
  unfold externality_59 at h59
  unfold externality_60 at h60
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1η : (1 - η) ≠ 0 := by linarith
  have e1 : β * c / (1 - β) * θ = β / (1 - β) * c * θ := by ring
  have e2 : η * c / (1 - η) * θ = η / (1 - η) * c * θ := by ring
  rw [e1, e2]
  have hC : (1 - β) * ((1 - R) / (r + lam) - F + H) = c / q θ ↔
      (1 - R) / (r + lam) - F + H = c / ((1 - β) * q θ) := by
    rw [div_mul_eq_div_div_swap, eq_div_iff h1β]
    constructor <;> intro h <;> linarith
  have hCe : (1 - η) * (1 - R) / (r + lam) = c / q θ ↔
      (1 - R) / (r + lam) = c / ((1 - η) * q θ) := by
    rw [div_mul_eq_div_div_swap, eq_div_iff h1η, mul_div_assoc]
    constructor <;> intro h <;> linarith
  rw [hC, hCe]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Pissarides, (9.61), p. 230: "From (9.60) we find that the optimal hiring subsidy now is
`H = F + (1/(1 − β) − 1/(1 − η))c/q(θ)`". -/
theorem eq_9_61 {β η c F H qθ : ℝ} (hq : qθ ≠ 0) (hβ1 : β < 1) (hη1 : η < 1) :
    externality_60 β η c F H qθ ↔ H = F + (1 / (1 - β) - 1 / (1 - η)) * (c / qθ) := by
  unfold externality_60
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1η : (1 - η) ≠ 0 := by linarith
  have e : (1 / (1 - β) - 1 / (1 - η)) * (c / qθ) = c / ((1 - β) * qθ) - c / ((1 - η) * qθ) := by
    field_simp
  rw [e]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 230: "Thus the subsidy needs to be bigger when `β > η` and smaller otherwise":
for `β, η < 1`, `c, q > 0`, the net hiring subsidy `(1/(1 − β) − 1/(1 − η))c/q` is positive iff
`η < β` (and zero iff `β = η`). -/
theorem externality_H_sign {β η c qθ : ℝ} (hβ1 : β < 1) (hη1 : η < 1) (hc : 0 < c)
    (hq : 0 < qθ) :
    (0 < (1 / (1 - β) - 1 / (1 - η)) * (c / qθ) ↔ η < β) ∧
      ((1 / (1 - β) - 1 / (1 - η)) * (c / qθ) = 0 ↔ β = η) := by
  have hcq : 0 < c / qθ := div_pos hc hq
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - η := by linarith
  have key : 1 / (1 - β) - 1 / (1 - η) = (β - η) / ((1 - β) * (1 - η)) := by field_simp; ring
  rw [key]
  have hD : 0 < (1 - β) * (1 - η) := mul_pos h1 h2
  constructor
  · constructor
    · intro h
      have := (pos_and_pos_or_neg_and_neg_of_mul_pos h)
      rcases this with ⟨h3, -⟩ | ⟨h3, h4⟩
      · have := (div_pos_iff.mp h3)
        rcases this with ⟨h5, -⟩ | ⟨-, h6⟩
        · linarith
        · linarith
      · linarith
    · intro h
      exact mul_pos (div_pos (by linarith) hD) hcq
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h3 | h3
      · rw [div_eq_zero_iff] at h3
        rcases h3 with h3 | h3
        · linarith
        · linarith
      · linarith
    · intro h; rw [h]; simp

/-- Pissarides, (9.62), p. 230: with `H` from (9.61), "(9.59) implies that the other instruments
should satisfy `a + τ = ρ(p + τ) + tz/(1 − t) − rpF + (β/(1 − β) − η/(1 − η))cpθ`" (`p > 0`,
`t < 1`). -/
theorem eq_9_62 {r β η p c z t ρ τ a F θ : ℝ} (hp : 0 < p) (ht : t < 1) :
    externality_59 r β η p c z t ρ τ a F θ ↔
      a + τ = ρ * (p + τ) + t / (1 - t) * z - r * p * F +
        (β / (1 - β) - η / (1 - η)) * c * p * θ := by
  unfold externality_59
  have h1t : (1 - t) ≠ 0 := by linarith
  have hp' := hp.ne'
  have e : ∀ X Y : ℝ, X = Y ↔ X * p = Y * p := fun X Y =>
    ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hp' h⟩
  rw [e]
  have e1 : ((a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) - β / (1 - β) * c * θ) * p =
      a + (1 - ρ) * τ - ρ * p + r * p * F - z / (1 - t) - β / (1 - β) * c * p * θ := by
    field_simp
  have e2 : (-(z / p) - η / (1 - η) * c * θ) * p = -z - η / (1 - η) * c * p * θ := by
    field_simp
  have e3 : z / (1 - t) - z = t / (1 - t) * z := by field_simp; ring
  rw [e1, e2]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 230: "Comparing with (9.50), we find that if `β > η`, the required employment
subsidies, `a` or `τ`, are higher": the right-hand side of (9.62) exceeds that of (9.50) by
`(β/(1 − β) − η/(1 − η))cpθ`, which is positive iff `η < β` (for `c, p, θ > 0`, `β, η < 1`). -/
theorem externality_vs_9_50 {r β η p c z t ρ τ F θ : ℝ} (hβ1 : β < 1) (hη1 : η < 1)
    (hc : 0 < c) (hp : 0 < p) (hθ : 0 < θ) :
    (ρ * (p + τ) + t / (1 - t) * z - r * p * F + (β / (1 - β) - η / (1 - η)) * c * p * θ) -
        (-(r * p * F) + t / (1 - t) * z + ρ * (p + τ)) =
        (β / (1 - β) - η / (1 - η)) * c * p * θ ∧
      (0 < (β / (1 - β) - η / (1 - η)) * c * p * θ ↔ η < β) := by
  refine ⟨by ring, ?_⟩
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - η := by linarith
  have key : β / (1 - β) - η / (1 - η) = (β - η) / ((1 - β) * (1 - η)) := by field_simp; ring
  have hk : 0 < c * p * θ := by positivity
  rw [key, mul_assoc, mul_assoc, ← mul_assoc c]
  constructor
  · intro h
    have := pos_of_mul_pos_left h hk.le
    rw [div_pos_iff_of_pos_right (mul_pos h1 h2)] at this
    linarith
  · intro h
    exact mul_pos (div_pos (by linarith) (mul_pos h1 h2)) hk

/-- Pissarides, §9.8, pp. 229–230 with Chapter 8's (8.17)–(8.22): at a steady state of the
planner's Euler conditions (`eq_8_21_8_22`, share `η`), a package satisfying (9.59)–(9.60)
(equivalently (9.61)–(9.62)) makes the planner's `(R, θ)` satisfy the private job destruction and
job creation conditions (9.30), (9.33) at the bargaining share `β`. -/
theorem externality_planner {μ : Measure ℝ} {q : ℝ → ℝ}
    {r p z c lam t' u θ R g I μ₁ μ₂ μ₁' μ₂' η β t ρ τ a F H : ℝ}
    (hrl : 0 < r + lam) (hlam : 0 < lam) (hp : 0 < p) (hu0 : 0 < u) (hu1 : u < 1) (hg : 0 < g)
    (hq : 0 < q θ) (hη : η < 1) (hβ1 : β < 1)
    (hI : I = p * (jd_Phi μ R + R * (1 - jd_G μ R)))
    (h17 : Real.exp (-r * t') * (z - p * c * θ) - (lam * jd_G μ R + θ * q θ) * μ₁ + μ₁' +
      μ₂ * (p * θ * q θ - lam * I) = 0)
    (h18 : Real.exp (-r * t') - μ₂ * lam + μ₂' = 0)
    (h19 : -(Real.exp (-r * t') * p * c * u) - μ₁ * (1 - η) * q θ * u +
      μ₂ * p * (1 - η) * q θ * u = 0)
    (h20 : lam * g * (1 - u) * μ₁ - (1 - u) * lam * p * R * g * μ₂ = 0)
    (hss₁ : μ₁' = -r * μ₁) (hss₂ : μ₂' = -r * μ₂)
    (h59 : externality_59 r β η p c z t ρ τ a F θ) (h60 : externality_60 β η c F H (q θ)) :
    destruction_JD μ r lam β p c z t ρ τ a F R θ ∧ destruction_JC q r lam β c F H R θ := by
  obtain ⟨hC, hD⟩ := Pissarides.Efficiency.eq_8_21_8_22 hrl hlam hp hu0 hu1 hg hq hη hI h17
    h18 h19 h20 hss₁ hss₂
  exact (externality_iff hβ1 hη h59 h60).mpr ⟨hD, hC⟩

end Pissarides.Policy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §9.9: an alternative approach to the design of policy

Pissarides, §9.9, pp. 230–232.

* `design_scaled`, `eq_9_63`, `design_beveridge_mu`: a neutral improvement `m = μ̄m(su, v)` of
  the matching technology (9.63), `μ̄ > 0`, is again a matching function; it multiplies the
  job-finding rate by `μ̄` and shifts the Beveridge curve in.
* `eq_9_64`, `design_R_higher`: at given `θ`, the reservation productivity with policy exceeds the
  policy-free one iff `a + (1 − ρ)τ − pρ + rpF − z/(1 − t) < −z`, i.e. (9.64)
  `a + τ < (tz + b)/(1 − t) − rpF`; `design_9_64_directions`: with `F = 0`, more benefits, higher
  taxes (when `z + b > 0`) or lower subsidies move towards (9.64).
* `eq_9_65`, `design_9_65_general`, `design_9_65_printed`: at given `θ`, the job creation
  condition is unchanged iff `−ΔR/(r + λ) − ΔF + ΔH = 0`; the printed form with the levels `F`,
  `H` is the case of a policy-free (or `F = H`) starting point.
* `design_neutral`: a policy satisfying (9.64), with the hiring subsidy (9.65), gives the unique
  equilibrium `(R₁, θ₀)` with the policy-free tightness `θ₀` and `R₁ > R₀`.

Not formalised (`docs/source-map.md`): "any one of these policies improves welfare in the
presence of search externalities" (p. 232); the book gives no welfare computation.
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.63), p. 231: the neutrally improved matching function `m̄(X, Y) = μ̄m(X, Y)`,
`μ̄ > 0`, is again a matching function (positive, homogeneous of degree one, strictly increasing
in both arguments, jointly concave). -/
noncomputable def design_scaled (MF : DMMatchingFn) (m : ℝ) (hm : 0 < m) : DMMatchingFn where
  M := fun X Y => m * MF.M X Y
  pos := fun X Y hX hY => mul_pos hm (MF.pos X Y hX hY)
  homog := fun k X Y hk hX hY => by rw [MF.homog k X Y hk hX hY]; ring
  mono_u := fun X X' Y hX hXX hY => mul_lt_mul_of_pos_left (MF.mono_u X X' Y hX hXX hY) hm
  mono_v := fun X Y Y' hX hY hYY => mul_lt_mul_of_pos_left (MF.mono_v X Y Y' hX hY hYY) hm
  concave := by simpa only [smul_eq_mul] using MF.concave.smul hm.le

/-- Pissarides, (9.63), p. 231: "`μ̄` enters as a multiplicative parameter in the rate
`q(s, θ)`": `q̄(θ) = μ̄q(θ)`. -/
theorem eq_9_63 (MF : DMMatchingFn) {m : ℝ} (hm : 0 < m) (θ : ℝ) :
    dm_q (design_scaled MF m hm) θ = m * dm_q MF θ := rfl

/-- Pissarides, p. 231: a rise in `μ̄` "shifts the Beveridge curve inward, just as an exogenous
rise in intensity does": at given `θ > 0`, `λ/(λ + θq̄(θ))` strictly falls when `μ̄` rises. -/
theorem design_beveridge_mu (MF : DMMatchingFn) {lam θ m₁ m₂ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hm₁ : 0 < m₁) (hm : m₁ < m₂) :
    lam / (lam + θ * dm_q (design_scaled MF m₂ (hm₁.trans hm)) θ) <
      lam / (lam + θ * dm_q (design_scaled MF m₁ hm₁) θ) := by
  rw [eq_9_63, eq_9_63]
  have hq : 0 < dm_q MF θ := MF.pos _ _ (inv_pos.mpr hθ) one_pos
  have h1 : θ * (m₁ * dm_q MF θ) < θ * (m₂ * dm_q MF θ) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hm hq) hθ
  have h0 : 0 < θ * (m₁ * dm_q MF θ) := by positivity
  exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)

/-- Pissarides, (9.64), p. 232: with `b = ρ(1 − t)(p + τ)` the condition
`a + (1 − ρ)τ − pρ + rpF − z/(1 − t) < −z` is "more convenient to write ... as
`a + τ < (tz + b)/(1 − t) − rpF`". -/
theorem eq_9_64 {r p z t ρ τ a F b : ℝ} (ht : t < 1) (h22 : b = ρ * (1 - t) * (p + τ)) :
    a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) < -z ↔
      a + τ < (t * z + b) / (1 - t) - r * p * F := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have e : (t * z + b) / (1 - t) = z / (1 - t) - z + ρ * (p + τ) := by
    rw [h22]; field_simp; ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 232: "From (9.30) it follows that the reservation productivity `R` with policy
intervention is higher than in the policy-free environment if" (9.64): at given `θ`, if `R₀`
solves (2.15) and `R₁` solves (9.30), then `R₀ < R₁` iff
`a + (1 − ρ)τ − pρ + rpF − z/(1 − t) < −z` (for `r > 0`, `λ ≥ 0`, `p > 0`). -/
theorem design_R_higher {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z t ρ τ a F θ R₀ R₁ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hp : 0 < p) (ht : t < 1)
    (h₀ : equilibrium_JD μ r lam β p c z R₀ θ)
    (h₁ : destruction_JD μ r lam β p c z t ρ τ a F R₁ θ) :
    R₀ < R₁ ↔ a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) < -z := by
  rw [equilibrium_JD_iff] at h₀
  rw [statics_JD_form hp.ne' ht] at h₁
  have hrl : 0 < r + lam := by linarith
  have hD := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hk : destruction_k r p z t ρ τ a F = a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) := by
    unfold destruction_k; ring
  rw [← hk, ← hD.lt_iff_lt]
  rw [h₀, h₁]
  constructor
  · intro h
    have : destruction_k r p z t ρ τ a F / p < -z / p := by rw [neg_div]; linarith
    exact (div_lt_div_iff_of_pos_right hp).mp this
  · intro h
    have := div_lt_div_of_pos_right h hp
    rw [neg_div] at this
    linarith

/-- Pissarides, p. 232: "the policy needed to achieve the objective of raising job destruction
can be one of the following: more unemployment compensation, more taxes on employment, or less
subsidization of employment": with `F = 0`, the right-hand side `(tz + b)/(1 − t)` of (9.64) rises
with `b`, and with `t < 1` when `z + b > 0`, while the left-hand side rises with `a` and `τ`. -/
theorem design_9_64_directions {z b b' t t' : ℝ} (ht : t < 1) :
    (b < b' → (t * z + b) / (1 - t) < (t * z + b') / (1 - t)) ∧
      (0 < z + b → t < t' → t' < 1 → (t * z + b) / (1 - t) < (t' * z + b) / (1 - t')) := by
  refine ⟨fun h => div_lt_div_of_pos_right (by linarith) (by linarith), fun hzb h1 h2 => ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, (9.65), p. 232: starting from the policy-free job creation condition (2.14) at
`(R₀, θ)`, the policy job creation condition (9.33) holds at `(R₁, θ)` (the same tightness) iff
`−(R₁ − R₀)/(r + λ) − F + H = 0`. -/
theorem eq_9_65 {q : ℝ → ℝ} {r lam β c F H R₀ R₁ θ : ℝ} (hβ1 : β < 1) (hrl : r + lam ≠ 0)
    (h₀ : equilibrium_JC q r lam β c R₀ θ) :
    destruction_JC q r lam β c F H R₁ θ ↔ -((R₁ - R₀) / (r + lam)) - F + H = 0 := by
  unfold destruction_JC
  unfold equilibrium_JC at h₀
  rw [← h₀]
  have h1β : (1 - β) ≠ 0 := by linarith
  have e : (1 - β) * ((1 - R₁) / (r + lam) - F + H) - (1 - β) * (1 - R₀) / (r + lam) =
      (1 - β) * (-((R₁ - R₀) / (r + lam)) - F + H) := by field_simp; ring
  constructor
  · intro h
    have : (1 - β) * (-((R₁ - R₀) / (r + lam)) - F + H) = 0 := by rw [← e, h]; ring
    exact (mul_eq_zero.mp this).resolve_left h1β
  · intro h
    have : (1 - β) * ((1 - R₁) / (r + lam) - F + H) - (1 - β) * (1 - R₀) / (r + lam) = 0 := by
      rw [e, h, mul_zero]
    linarith

/-- Pissarides, (9.65), p. 232 (general form): from a starting point `(R₀, θ)` with firing tax `F₀`
and hiring subsidy `H₀`, the job creation condition (9.33) still holds at `(R₁, θ)` with `F₁`,
`H₁` iff `−ΔR/(r + λ) − ΔF + ΔH = 0`. -/
theorem design_9_65_general {q : ℝ → ℝ} {r lam β c F₀ H₀ F₁ H₁ R₀ R₁ θ : ℝ} (hβ1 : β < 1)
    (hrl : r + lam ≠ 0) (h₀ : destruction_JC q r lam β c F₀ H₀ R₀ θ) :
    destruction_JC q r lam β c F₁ H₁ R₁ θ ↔
      -((R₁ - R₀) / (r + lam)) - (F₁ - F₀) + (H₁ - H₀) = 0 := by
  unfold destruction_JC at h₀ ⊢
  rw [← h₀]
  have h1β : (1 - β) ≠ 0 := by linarith
  have e : (1 - β) * ((1 - R₁) / (r + lam) - F₁ + H₁) -
      (1 - β) * ((1 - R₀) / (r + lam) - F₀ + H₀) =
      (1 - β) * (-((R₁ - R₀) / (r + lam)) - (F₁ - F₀) + (H₁ - H₀)) := by field_simp; ring
  constructor
  · intro h
    have : (1 - β) * (-((R₁ - R₀) / (r + lam)) - (F₁ - F₀) + (H₁ - H₀)) = 0 := by
      rw [← e, h, sub_self]
    exact (mul_eq_zero.mp this).resolve_left h1β
  · intro h
    have := e
    rw [h, mul_zero] at this
    linarith

/-- Pissarides, (9.65), p. 232 (as printed): `−dR/(r + λ) − F + H = 0` mixes the change `dR`
with the levels `F`, `H`; it is the general condition only from a start with `F₀ = H₀` (e.g. the
policy-free economy). From `F₀ = 1`, `H₀ = 0` with no change (`dR = 0`, `F = 1`, `H = 0`) the job
creation condition is trivially unchanged, but the printed expression is `−1 ≠ 0`. -/
theorem design_9_65_printed {q : ℝ → ℝ} {r lam β c R θ F₀ H₀ F₁ H₁ dR : ℝ} :
    (F₀ = H₀ → (-(dR / (r + lam)) - F₁ + H₁ = -(dR / (r + lam)) - (F₁ - F₀) + (H₁ - H₀))) ∧
      (destruction_JC q r lam β c 1 0 R θ → destruction_JC q r lam β c 1 0 R θ) ∧
      -((R - R) / (r + lam)) - (1 : ℝ) + 0 ≠ 0 := by
  refine ⟨fun h => by rw [h]; ring, id, by simp⟩

/-- Pissarides, p. 232: "a policy that induces firms to destroy more jobs should be compensated
by hiring subsidies ... if the objective of policy is to increase job destruction but not
influence job creation". Let `(R₀, θ₀)`, `θ₀ > 0`, be the policy-free equilibrium, let a policy
satisfy (9.64) in the form `k < −z`, let `R₁` solve its job destruction condition (9.30) at `θ₀`,
and let the hiring subsidy satisfy (9.65), `H = F + (R₁ − R₀)/(r + λ)`. Then `R₀ < R₁`, `H > F`,
and `(R₁, θ₀)` is the unique solution of the policy system (9.30), (9.33). -/
theorem design_neutral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z t ρ τ a F R₀ R₁ θ₀ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (ht : t < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₀ : 0 < θ₀)
    (hC₀ : equilibrium_JC q r lam β c R₀ θ₀) (hD₀ : equilibrium_JD μ r lam β p c z R₀ θ₀)
    (h64 : a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) < -z)
    (hD₁ : destruction_JD μ r lam β p c z t ρ τ a F R₁ θ₀) :
    R₀ < R₁ ∧ F < F + (R₁ - R₀) / (r + lam) ∧
      destruction_JC q r lam β c F (F + (R₁ - R₀) / (r + lam)) R₁ θ₀ ∧
      ∀ R θ, 0 < θ → destruction_JD μ r lam β p c z t ρ τ a F R θ →
        destruction_JC q r lam β c F (F + (R₁ - R₀) / (r + lam)) R θ → R = R₁ ∧ θ = θ₀ := by
  have hrl : 0 < r + lam := by linarith
  have hR := (design_R_higher hint hr hlam hp ht hD₀ hD₁).mpr h64
  have hH : F < F + (R₁ - R₀) / (r + lam) := by
    have := div_pos (sub_pos.mpr hR) hrl; linarith
  have hC₁ : destruction_JC q r lam β c F (F + (R₁ - R₀) / (r + lam)) R₁ θ₀ :=
    (eq_9_65 hβ1 hrl.ne' hC₀).mpr (by ring)
  refine ⟨hR, hH, hC₁, fun R θ hθ hD hC => ?_⟩
  exact statics_unique hint hr hlam hβ0 hβ1 hc hp ht hq hanti hθ hθ₀ hD hD₁ hC hC₁

end Pissarides.Policy

set_option linter.style.longLine false
#print axioms Pissarides.Policy.instruments_T
#print axioms Pissarides.Policy.eq_9_1
#print axioms Pissarides.Policy.instruments_avgRate
#print axioms Pissarides.Policy.instruments_progressive
#print axioms Pissarides.Policy.instruments_regressive
#print axioms Pissarides.Policy.instruments_proportional
#print axioms Pissarides.Policy.eq_9_2
#print axioms Pissarides.Policy.eq_9_3
#print axioms Pissarides.Policy.eq_9_21
#print axioms Pissarides.Policy.eq_9_22
#print axioms Pissarides.Policy.wages_W_value
#print axioms Pissarides.Policy.wages_J_value
#print axioms Pissarides.Policy.wages_T_hasDerivAt
#print axioms Pissarides.Policy.wages_partials
#print axioms Pissarides.Policy.wages_nash
#print axioms Pissarides.Policy.eq_9_12_13
#print axioms Pissarides.Policy.wages_foc_iff
#print axioms Pissarides.Policy.wages_share
#print axioms Pissarides.Policy.wages_share_lt
#print axioms Pissarides.Policy.wages_rU
#print axioms Pissarides.Policy.wages_w0
#print axioms Pissarides.Policy.wages_w
#print axioms Pissarides.Policy.wages_denom_pos
#print axioms Pissarides.Policy.eq_9_14
#print axioms Pissarides.Policy.eq_9_15
#print axioms Pissarides.Policy.wages_two_tier
#print axioms Pissarides.Policy.wages_common_benefit
#print axioms Pissarides.Policy.wages_HF
#print axioms Pissarides.Policy.wages_a
#print axioms Pissarides.Policy.wages_tau
#print axioms Pissarides.Policy.wages_t
#print axioms Pissarides.Policy.wages_rho
#print axioms Pissarides.Policy.wages_proportional_leisure
#print axioms Pissarides.Policy.jobcreation_lhs
#print axioms Pissarides.Policy.jobcreation_rhs
#print axioms Pissarides.Policy.eq_9_16
#print axioms Pissarides.Policy.eq_9_16_free
#print axioms Pissarides.Policy.eq_9_17
#print axioms Pissarides.Policy.jobcreation_free
#print axioms Pissarides.Policy.jobcreation_rhs_strictMono
#print axioms Pissarides.Policy.jobcreation_theta_lt
#print axioms Pissarides.Policy.jobcreation_lhs_mono
#print axioms Pissarides.Policy.jobcreation_t
#print axioms Pissarides.Policy.jobcreation_net_wage
#print axioms Pissarides.Policy.jobcreation_rho
#print axioms Pissarides.Policy.eq_9_18
#print axioms Pissarides.Policy.jobcreation_u
#print axioms Pissarides.Policy.jobcreation_proportional_leisure
#print axioms Pissarides.Policy.destruction_k
#print axioms Pissarides.Policy.destruction_JD
#print axioms Pissarides.Policy.destruction_JC
#print axioms Pissarides.Policy.destruction_int_W
#print axioms Pissarides.Policy.eq_9_24
#print axioms Pissarides.Policy.eq_9_23
#print axioms Pissarides.Policy.eq_9_27_28
#print axioms Pissarides.Policy.destruction_wage_diff
#print axioms Pissarides.Policy.eq_9_29
#print axioms Pissarides.Policy.eq_9_30
#print axioms Pissarides.Policy.eq_9_31
#print axioms Pissarides.Policy.eq_9_32
#print axioms Pissarides.Policy.eq_9_33
#print axioms Pissarides.Policy.destruction_JD_iff
#print axioms Pissarides.Policy.destruction_JC_iff
#print axioms Pissarides.Policy.destruction_free
#print axioms Pissarides.Policy.statics_JD_form
#print axioms Pissarides.Policy.statics_k_mono
#print axioms Pissarides.Policy.statics_cost_strictMono
#print axioms Pissarides.Policy.statics_JD_shift
#print axioms Pissarides.Policy.statics_JC_shift
#print axioms Pissarides.Policy.statics_Phi_sub_le
#print axioms Pissarides.Policy.statics_D_gap
#print axioms Pissarides.Policy.statics_F
#print axioms Pissarides.Policy.statics_F_dirac
#print axioms Pissarides.Policy.statics_unique
#print axioms Pissarides.Policy.eq_9_34
#print axioms Pissarides.Policy.statics_u_falls
#print axioms Pissarides.Policy.statics_u_ambiguous
#print axioms Pissarides.Policy.eq_9_35
#print axioms Pissarides.Policy.eq_9_37
#print axioms Pissarides.Policy.eq_9_38_39
#print axioms Pissarides.Policy.intensity_sh_strictMono
#print axioms Pissarides.Policy.intensity_unique
#print axioms Pissarides.Policy.intensity_t
#print axioms Pissarides.Policy.eq_9_40
#print axioms Pissarides.Policy.intensity_beveridge_t
#print axioms Pissarides.Policy.acceptance_x
#print axioms Pissarides.Policy.eq_9_42
#print axioms Pissarides.Policy.eq_9_41_44
#print axioms Pissarides.Policy.eq_9_45
#print axioms Pissarides.Policy.acceptance_x_mono
#print axioms Pissarides.Policy.acceptance_JC_printed
#print axioms Pissarides.Policy.eq_9_46
#print axioms Pissarides.Policy.acceptance_statics
#print axioms Pissarides.Policy.eq_9_47
#print axioms Pissarides.Policy.acceptance_beveridge_shift
#print axioms Pissarides.Policy.acceptance_u
#print axioms Pissarides.Policy.eq_9_48_49
#print axioms Pissarides.Policy.compensation_invariant
#print axioms Pissarides.Policy.eq_9_50
#print axioms Pissarides.Policy.eq_9_51
#print axioms Pissarides.Policy.eq_9_52
#print axioms Pissarides.Policy.eq_9_53
#print axioms Pissarides.Policy.eq_9_54
#print axioms Pissarides.Policy.compensation_progressive
#print axioms Pissarides.Policy.compensation_t_neutral
#print axioms Pissarides.Policy.compensation_a_instead
#print axioms Pissarides.Policy.eq_9_55_56
#print axioms Pissarides.Policy.compensation_revenue
#print axioms Pissarides.Policy.compensation_revenue_counterexample
#print axioms Pissarides.Policy.compensation_inside_outside
#print axioms Pissarides.Policy.eq_9_57
#print axioms Pissarides.Policy.eq_9_57_printed
#print axioms Pissarides.Policy.eq_9_58
#print axioms Pissarides.Policy.eq_9_58_printed
#print axioms Pissarides.Policy.externality_59
#print axioms Pissarides.Policy.externality_60
#print axioms Pissarides.Policy.eq_9_59_60
#print axioms Pissarides.Policy.externality_iff
#print axioms Pissarides.Policy.eq_9_61
#print axioms Pissarides.Policy.externality_H_sign
#print axioms Pissarides.Policy.eq_9_62
#print axioms Pissarides.Policy.externality_vs_9_50
#print axioms Pissarides.Policy.externality_planner
#print axioms Pissarides.Policy.design_scaled
#print axioms Pissarides.Policy.eq_9_63
#print axioms Pissarides.Policy.design_beveridge_mu
#print axioms Pissarides.Policy.eq_9_64
#print axioms Pissarides.Policy.design_R_higher
#print axioms Pissarides.Policy.design_9_64_directions
#print axioms Pissarides.Policy.eq_9_65
#print axioms Pissarides.Policy.design_9_65_general
#print axioms Pissarides.Policy.design_9_65_printed
#print axioms Pissarides.Policy.design_neutral
