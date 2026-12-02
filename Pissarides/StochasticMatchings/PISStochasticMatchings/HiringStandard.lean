/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISStochasticMatchings.Distribution

/-!
# §6.3: the choice of hiring standards

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.3, pp. 152–154, (6.17)–(6.25), for
the case in which the number of jobs is variable and set by free entry. A firm that applies the
hiring standard `α_f` fills its vacancy at rate `q_f = q(θ)[1 − G(α_f)]` (6.21).

* `eq_6_19`: `rJ_j = pα_j − w(α_j) − λJ_j` iff `J_j = (pα_j − w(α_j))/(r + λ)`.
* `eq_6_17_18`: taking conditional expectations of (6.19) over `α > α_f` gives (6.18),
  `rJ^e_f = pα^e_f − w^e_f − λJ^e_f`.
* `eq_6_20_22`: with free entry (`V = 0`), (6.20) gives `J^e_f = pc/q_f` (6.22).
* `eq_6_23`, `eq_6_24`: if `J` is strictly increasing and `J(α_f) = 0` then exactly the matches
  `α ≥ α_f` yield nonnegative profit and are accepted; `J(α_f) = 0` iff `pα_f = w(α_f)`.
* `eq_6_25`: (6.18) and (6.22) give the job creation condition
  `pα^e_f − w^e_f − (r + λ)pc/q_f = 0`.

Not formalised: the case of a fixed number of jobs, which the book describes only verbally and
says "need not be derived" (p. 152).
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (6.19), p. 153: with `r + λ > 0`, `rJ_j = pα_j − w(α_j) − λJ_j` iff
`J_j = (pα_j − w(α_j))/(r + λ)`. -/
theorem eq_6_19 {r lam p a w J : ℝ} (hrl : 0 < r + lam) :
    r * J = p * a - w - lam * J ↔ J = (p * a - w) / (r + lam) := by
  rw [eq_div_iff hrl.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (6.17)–(6.18), p. 152: if every match satisfies (6.19),
`J(α) = (pα − w(α))/(r + λ)`, then the conditional means over acceptable matches
`α^e_f = E(α | α ≥ α_f)`, `w^e_f = E(w(α) | α ≥ α_f)` and `J^e_f = E(J(α) | α ≥ α_f)` satisfy
`rJ^e_f = pα^e_f − w^e_f − λJ^e_f` (6.18). -/
theorem eq_6_17_18 {μ : Measure ℝ} (hint : Integrable (fun s => s) μ) {wage : ℝ → ℝ}
    {af r lam p : ℝ} (hw : IntegrableOn wage (Set.Ioi af) μ) (hrl : 0 < r + lam) :
    r * distribution_condAvg μ af (fun a => (p * a - wage a) / (r + lam)) =
      p * distribution_condMean μ af - distribution_condAvg μ af wage -
        lam * distribution_condAvg μ af (fun a => (p * a - wage a) / (r + lam)) := by
  have e : (fun a => (p * a - wage a) / (r + lam)) =
      fun a => p / (r + lam) * a + (-1 / (r + lam)) * wage a := by
    funext a; ring
  rw [e, distribution_condAvg_linear hint.integrableOn hw, distribution_condMean]
  field_simp
  ring

/-- Pissarides, (6.20)–(6.22), p. 153: if `rV = −pc + q_f(J^e_f − V)` (6.20) with `q_f > 0` and
"in profit-maximizing equilibrium `V = 0`", then `J^e_f = pc/q_f` (6.22). -/
theorem eq_6_20_22 {r p c qf Je V : ℝ} (hq : 0 < qf) (h20 : r * V = -(p * c) + qf * (Je - V))
    (hV : V = 0) : Je = p * c / qf := by
  subst hV
  rw [eq_div_iff hq.ne']
  linarith

/-- Pissarides, (6.21), p. 153 (with (6.2)): the rate at which vacancies are filled,
`q_f = q(θ)[1 − G(α_f)] = q(θ)μ(α_f, ∞)`, is positive when acceptable matches have positive
probability. -/
theorem eq_6_21 {q : ℝ → ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {θ af : ℝ} (hq : 0 < q θ)
    (hpos : 0 < μ.real (Set.Ioi af)) :
    q θ * (1 - jd_G μ af) = q θ * μ.real (Set.Ioi af) ∧ 0 < q θ * (1 - jd_G μ af) := by
  rw [jd_one_sub_G]
  exact ⟨rfl, mul_pos hq hpos⟩

/-- Pissarides, (6.23), p. 153: "If `J(α)` is a monotonically increasing function of `α` ... there
is a reservation productivity `α_f` such that all `α_j ≥ α_f` are accepted": if `J` is strictly
increasing and `J(α_f) = 0` (= `V`), a match yields nonnegative profit iff `α ≥ α_f`. -/
theorem eq_6_23 {J : ℝ → ℝ} (hJ : StrictMono J) {af : ℝ} (h23 : J af = 0) (a : ℝ) :
    0 ≤ J a ↔ af ≤ a := by
  rw [← h23]
  exact hJ.le_iff_le

/-- Pissarides, (6.24), p. 153: from (6.19), `J(α_f) = 0` iff `pα_f − w(α_f) = 0` ("condition
(6.24) equates marginal product to the wage rate"). -/
theorem eq_6_24 {r lam p af w : ℝ} (hrl : 0 < r + lam) :
    (p * af - w) / (r + lam) = 0 ↔ p * af - w = 0 := by
  rw [div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right hrl.ne', Or.inl⟩

/-- Pissarides, (6.25), p. 154: combining (6.18) and (6.22), the job creation condition for given
wages is `pα^e_f − w^e_f − (r + λ)pc/q_f = 0`. -/
theorem eq_6_25 {r lam p c qf ae we Je : ℝ} (h18 : r * Je = p * ae - we - lam * Je)
    (h22 : Je = p * c / qf) : p * ae - we - (r + lam) * (p * c / qf) = 0 := by
  rw [← h22]
  linarith

end Pissarides.StochasticMatchings
