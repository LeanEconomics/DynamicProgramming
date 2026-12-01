/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISStochasticMatchings.Distribution
import PISLaborMarket.Wages

/-!
# §6.4: wage determination

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.4, pp. 154–156, (6.26)–(6.30), and the
average wage (6.31), p. 156. A firm and worker who meet and find match productivity `α_j` split
the surplus by Nash bargaining with worker share `β`.

* `eq_6_26_27`: a wage maximises the Nash product `(W_j − U)^β(J_j − V)^{1−β}` (6.26) iff
  `W_j − U = β/(1 − β)(J_j − V)` (6.27) (Chapter 1's `eq_1_16_17`, imported, with output `pα_j`).
* `wages_agree`: by (6.27) the worker accepts (`W_j ≥ U`) iff the firm accepts (`J_j ≥ V`): "the
  firm and the worker will agree on which job matches to form".
* `wages_rU`, `eq_6_28`: with (6.12), (6.22), `q^w = θq_f` and `V = 0`,
  `rU = z + β/(1 − β)pcθ` and `w_j = (1 − β)z + βp(α_j + cθ)`.
* `wages_J_strictMono`: with the wage (6.28), `∂J_j/∂α_j = (1 − β)p/(r + λ) > 0`.
* `eq_6_29`, `eq_6_30`, `wages_reservation_consistent`: `pα_r = w(α_r)` iff
  `α_r = z/p + β/(1 − β)cθ`, and then `rU = pα_r = z + βpcθ/(1 − β) = w(α_r)`; the worker's
  reservation wage (6.14) and the firm's hiring standard (6.24) pick the same `α_r`.
* `wages_option_value`, `wages_beta_half`: the option value `rU − z = βpcθ/(1 − β)`, without
  which `pα_r = z`; with `β = 1/2`, `α_r = z/p + cθ`.
* `wages_partial_statics`: at given `θ`, `α_r` increases in `z`, `c`, `β` and `θ` and decreases
  in `p` (p. 156).
* `eq_6_31`: the conditional expectation of (6.28), `w^e = (1 − β)z + βp(α^e + cθ)`.
* `wages_decomp`: by (6.29), `w_j = (1 − β)pα_r + βpα_j` (used for the wage statics of §6.6).
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (6.26)–(6.27), p. 154: with `W_j − U = (w − rU)/(r + λ)` (6.13) and
`J_j − V = (pα_j − w)/(r + λ) − V` (6.19), a wage `w` giving both sides nonnegative surpluses
maximises `(W_j − U)^β(J_j − V)^{1−β}` over all such wages iff `W_j − U = β/(1 − β)(J_j − V)`. -/
theorem eq_6_26_27 {r lam β p a rU V w : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hW : 0 ≤ (w - rU) / (r + lam)) (hF : 0 ≤ (p * a - w) / (r + lam) - V) :
    (∀ w', 0 ≤ (w' - rU) / (r + lam) → 0 ≤ (p * a - w') / (r + lam) - V →
      ((w' - rU) / (r + lam)) ^ β * ((p * a - w') / (r + lam) - V) ^ (1 - β) ≤
        ((w - rU) / (r + lam)) ^ β * ((p * a - w) / (r + lam) - V) ^ (1 - β)) ↔
      (w - rU) / (r + lam) = β / (1 - β) * ((p * a - w) / (r + lam) - V) := by
  rw [Pissarides.LaborMarket.eq_1_16_17 hrl hβ0 hβ1 hW hF]
  have h1 : (1 - β) ≠ 0 := by linarith
  set X := (w - rU) / (r + lam)
  set Y := (p * a - w) / (r + lam) - V
  rw [div_mul_eq_mul_div, eq_div_iff h1]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 154: "Condition (6.27) immediately implies that the firm and the worker will
agree on which job matches to form": with `0 < β < 1` and (6.27), `W_j ≥ U` iff `J_j ≥ V`. -/
theorem wages_agree {β W U J V : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (h27 : W - U = β / (1 - β) * (J - V)) : U ≤ W ↔ V ≤ J := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  constructor
  · intro h
    by_contra hc
    have := mul_neg_of_pos_of_neg hb (sub_neg.mpr (not_le.mp hc))
    linarith
  · intro h
    have := mul_nonneg hb.le (sub_nonneg.mpr h)
    linarith

/-- Pissarides, (6.12), (6.22) and (6.27), pp. 150–155: if `rU = z + q^w(W^e − U)`, the
conditional mean of (6.27) gives `W^e − U = β/(1 − β)J^e`, `J^e = pc/q_f` (6.22) and
`q^w = θq_f`, then `rU = z + β/(1 − β)pcθ`. -/
theorem wages_rU {r z β p c θ qf qw We U Je : ℝ} (hq : qf ≠ 0)
    (h12 : r * U = z + qw * (We - U)) (h27e : We - U = β / (1 - β) * Je) (h22 : Je = p * c / qf)
    (hqw : qw = θ * qf) : r * U = z + β / (1 - β) * p * c * θ := by
  rw [h12, h27e, h22, hqw]
  field_simp

/-- Pissarides, (6.28), p. 155: substituting (6.13), (6.19) and `V = 0` into (6.27), with
`rU = z + β/(1 − β)pcθ` (`wages_rU`), "the result is, perhaps surprisingly,"
`w_j = (1 − β)z + βp(α_j + cθ)`. -/
theorem eq_6_28 {r lam β p c z θ a w U W J : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (h13 : r * W = w + lam * (U - W)) (h19 : r * J = p * a - w - lam * J)
    (h27 : W - U = β / (1 - β) * (J - 0)) (hU : r * U = z + β / (1 - β) * p * c * θ) :
    w = (1 - β) * z + β * p * (a + c * θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have eW : (r + lam) * (W - U) = w - r * U := by linarith
  have eJ : (r + lam) * J = p * a - w := by linarith
  have key : (1 - β) * (w - r * U) = β * (p * a - w) := by
    rw [← eW, ← eJ, h27, sub_zero]
    field_simp
  have hU' : (1 - β) * (r * U) = (1 - β) * z + β * p * c * θ := by
    rw [hU]; field_simp
  linarith

/-- Pissarides, p. 155: "Since `β < 1`, we find from (6.19) and (6.28) that `∂J_j/∂α_j > 0`":
`α ↦ (pα − (1 − β)z − βp(α + cθ))/(r + λ)` is strictly increasing for `p > 0`. -/
theorem wages_J_strictMono {r lam β p c z θ : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1) (hp : 0 < p) :
    StrictMono fun a => (p * a - ((1 - β) * z + β * p * (a + c * θ))) / (r + lam) := by
  intro a b hab
  apply div_lt_div_of_pos_right _ hrl
  have : (1 - β) * p * a < (1 - β) * p * b := mul_lt_mul_of_pos_left hab (by nlinarith)
  nlinarith

/-- Pissarides, (6.29), p. 155: substituting the wage (6.28) into (6.24), `pα_r − w(α_r) = 0` iff
`α_r = z/p + β/(1 − β)cθ`. -/
theorem eq_6_29 {β p c z θ ar : ℝ} (hp : 0 < p) (hβ1 : β < 1) :
    p * ar - ((1 - β) * z + β * p * (ar + c * θ)) = 0 ↔ ar = z / p + β / (1 - β) * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Pissarides, (6.30), p. 155: "From (6.24) and (6.14) we derive `rU = pα_r = z + β/(1 − β)pcθ`":
if `α_r = z/p + β/(1 − β)cθ` and `rU = z + β/(1 − β)pcθ` then `rU = pα_r`. -/
theorem eq_6_30 {r β p c z θ ar U : ℝ} (hp : 0 < p) (h29 : ar = z / p + β / (1 - β) * c * θ)
    (hU : r * U = z + β / (1 - β) * p * c * θ) :
    r * U = p * ar ∧ p * ar = z + β / (1 - β) * p * c * θ := by
  have e : p * ar = z + β / (1 - β) * p * c * θ := by
    rw [h29]; field_simp
  exact ⟨hU.trans e.symm, e⟩

/-- Pissarides, p. 155 ("the common `α_r` satisfies both the reservation wage formula (6.16) ...
and the hiring standard formula (6.24)"): at `α_r = z/p + β/(1 − β)cθ` the wage (6.28) equals the
worker's reservation wage `rU = z + β/(1 − β)pcθ` (6.14), and it equals `pα_r` (6.24). -/
theorem wages_reservation_consistent {β p c z θ ar : ℝ} (hp : 0 < p) (hβ1 : β < 1)
    (h29 : ar = z / p + β / (1 - β) * c * θ) :
    (1 - β) * z + β * p * (ar + c * θ) = z + β / (1 - β) * p * c * θ ∧
      (1 - β) * z + β * p * (ar + c * θ) = p * ar := by
  have h := (eq_6_29 hp hβ1).mpr h29
  have h1 : (1 - β) ≠ 0 := by linarith
  refine ⟨?_, by linarith⟩
  rw [h29]
  field_simp
  ring

/-- Pissarides, p. 155: "If unemployment had no option value, the unemployed worker's net worth
would be simply `z/r` ... the reservation productivity `pα_r` would be `z`"; in equilibrium the
option value is `rU − z = βpcθ/(1 − β)`. Here: if `rU = pα_r` (6.30) and `rU = z` then
`pα_r = z`, and in general `rU − z = βpcθ/(1 − β)`. -/
theorem wages_option_value {r β p c z θ ar U : ℝ} (h30 : r * U = p * ar)
    (hU : r * U = z + β / (1 - β) * p * c * θ) :
    r * U - z = β * p * c * θ / (1 - β) ∧ (r * U = z → p * ar = z) := by
  refine ⟨?_, fun h => by rw [← h30, h]⟩
  rw [hU]; ring

/-- Pissarides, p. 156: "If firms and workers share the surplus from a job equally (`β = 1/2`),
then the reservation productivity just covers the loss of income of the worker and the firm's
average hiring cost for each unemployed worker": `α_r = z/p + cθ` (`cθ = cv/u`). -/
theorem wages_beta_half {p c z θ : ℝ} :
    z / p + (1 / 2 : ℝ) / (1 - 1 / 2) * c * θ = z / p + c * θ := by
  norm_num

/-- Pissarides, p. 156: "For given market tightness, the common reservation productivity
increases in unemployment income, the firm's recruitment costs, the share of labor in the wage
bargain, and in tightness itself. It decreases in average productivity `p`": for
`RP(z, p, c, β, θ) = z/p + β/(1 − β)cθ` with `p, c, θ > 0`, `0 < β < 1` (and `z > 0` for `p`). -/
theorem wages_partial_statics {p c z θ β : ℝ} (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ z', z < z' → z / p + β / (1 - β) * c * θ < z' / p + β / (1 - β) * c * θ) ∧
      (∀ c', c < c' → z / p + β / (1 - β) * c * θ < z / p + β / (1 - β) * c' * θ) ∧
      (∀ β', β < β' → β' < 1 → z / p + β / (1 - β) * c * θ < z / p + β' / (1 - β') * c * θ) ∧
      (∀ θ', θ < θ' → z / p + β / (1 - β) * c * θ < z / p + β / (1 - β) * c * θ') ∧
      (0 < z → ∀ p', p < p' → z / p' + β / (1 - β) * c * θ < z / p + β / (1 - β) * c * θ) := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  refine ⟨fun z' hz => ?_, fun c' hc' => ?_, fun β' hβ hβ' => ?_, fun θ' hθ' => ?_,
    fun hz p' hp' => ?_⟩
  · have := div_lt_div_of_pos_right hz hp; linarith
  · have := mul_lt_mul_of_pos_left hc' hb
    nlinarith
  · have h : β / (1 - β) < β' / (1 - β') := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have := mul_lt_mul_of_pos_right h (mul_pos hc hθ)
    nlinarith
  · have := mul_lt_mul_of_pos_left hθ' (mul_pos hb hc)
    nlinarith
  · have := div_lt_div_of_pos_left hz hp hp'; linarith

/-- Pissarides, (6.31), p. 156: "simply found by taking the conditional expectation of (6.28)":
`w^e = E((1 − β)z + βp(α + cθ) | α ≥ α_r) = (1 − β)z + βp(α^e + cθ)`. -/
theorem eq_6_31 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {β p c z θ ar : ℝ} (hpos : 0 < μ.real (Set.Ioi ar)) :
    distribution_condAvg μ ar (fun a => (1 - β) * z + β * p * (a + c * θ)) =
      (1 - β) * z + β * p * (distribution_condMean μ ar + c * θ) := by
  have e : (fun a => (1 - β) * z + β * p * (a + c * θ)) =
      fun a => ((1 - β) * z + β * p * c * θ) + β * p * a := by
    funext a; ring
  rw [e, distribution_condAvg_affine hint.integrableOn hpos, distribution_condMean]
  ring

/-- Pissarides, (6.28)–(6.29), pp. 155–163: at the equilibrium reservation productivity
`α_r = z/p + β/(1 − β)cθ` every wage is `w_j = (1 − β)pα_r + βpα_j`. -/
theorem wages_decomp {β p c z θ ar a : ℝ} (hp : 0 < p) (hβ1 : β < 1)
    (h29 : ar = z / p + β / (1 - β) * c * θ) :
    (1 - β) * z + β * p * (a + c * θ) = (1 - β) * p * ar + β * p * a := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h29]
  field_simp
  ring

end Pissarides.StochasticMatchings
