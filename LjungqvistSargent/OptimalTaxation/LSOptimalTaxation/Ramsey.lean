/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import LSOptimalTaxation.Household

/-!
# The Ramsey problem and the zero limiting capital tax (LS §16.3–§16.4, pp. 668–670)

Ljungqvist and Sargent (LS), §16.3 and §16.4.

* §16.3: the economy's primitives (`RamseyEconomy`: `β`, `δ`, the technology `F(k, n)` with its
  partial derivatives, and the marginal utilities `u_c(c, ℓ)`, `u_ℓ(c, ℓ)`), feasible allocations
  (`rmFeasible`, (16.2.3)), competitive equilibria (`rmIsCE`) and the Ramsey problem
  (`rmIsRamsey`). The household's problem enters the competitive equilibrium through its
  first-order conditions (16.2.10)–(16.2.12), its budget constraints (16.2.6) and the
  transversality conditions (16.2.15)–(16.2.16) (the characterisation the chapter works with,
  §16.2.2 and §16.5); the price system is not required to be bounded.
* §16.4: Chamley's revenue identity `τ^k r k + τⁿ w n = F − r̃k − w̃n` (`rm_chamley_revenue`); the
  household's budget is implied by the government's budget and feasibility (`rm_household_budget`,
  "redundant", p. 669); the first-order condition (16.4.2) for `k_{t+1}` from the Lagrangian
  (16.4.1) (`eq_16_4_2`); the steady-state conditions (16.4.3)–(16.4.5) and **Proposition 1**:
  in a steady state the capital tax is zero (`eq_16_4_3`, `eq_16_4_4`, `eq_16_4_5`,
  `proposition_1`, `proposition_1_seq`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, §16.2–§16.3, pp. 664–668: the primitives of the nonstochastic economy: the discount
factor `β`, the depreciation rate `δ`, the technology `F(k, n)` with partial derivatives
`F_k`, `F_n`, and the marginal utilities `u_c(c, ℓ)`, `u_ℓ(c, ℓ)`. -/
structure RamseyEconomy where
  /-- The discount factor. -/
  β : ℝ
  /-- The depreciation rate. -/
  δ : ℝ
  /-- The technology `F(k, n)`. -/
  F : ℝ → ℝ → ℝ
  /-- The marginal product of capital `F_k(k, n)`. -/
  Fk : ℝ → ℝ → ℝ
  /-- The marginal product of labour `F_n(k, n)`. -/
  Fn : ℝ → ℝ → ℝ
  /-- The marginal utility of consumption `u_c(c, ℓ)`. -/
  uc : ℝ → ℝ → ℝ
  /-- The marginal utility of leisure `u_ℓ(c, ℓ)`. -/
  ul : ℝ → ℝ → ℝ

/-- LS, Definition (p. 668): a feasible allocation satisfies the technology (16.2.3),
`c_t + g_t + k_{t+1} = F(k_t, n_t) + (1 − δ)k_t`. -/
def rmFeasible (E : RamseyEconomy) (c n k g : ℕ → ℝ) : Prop :=
  ∀ t, c t + g t + k (t + 1) = E.F (k t) (n t) + (1 - E.δ) * k t

/-- LS, Definition (p. 668): a competitive equilibrium: a feasible allocation `(c, n, k)` given
`g`, a price system `(w, r, R)` and a government policy `(g, τ^k, τⁿ, b)` such that the firm
pays marginal products (16.2.18), the household's first-order conditions (16.2.10), (16.2.11a),
no-arbitrage (16.2.12), its budget constraints (16.2.6) and the transversality conditions
(16.2.15)–(16.2.16) hold (leisure is `ℓ_t = 1 − n_t`), and the government budget (16.2.5) holds
every period. -/
def rmIsCE (E : RamseyEconomy) (c n k g τk τn b r w R : ℕ → ℝ) : Prop :=
  rmFeasible E c n k g ∧
  (∀ t, r t = E.Fk (k t) (n t) ∧ w t = E.Fn (k t) (n t)) ∧
  (∀ t, 0 < R t) ∧
  (∀ t, E.uc (c t) (1 - n t) = E.β * E.uc (c (t + 1)) (1 - n (t + 1)) * R t) ∧
  (∀ t, E.ul (c t) (1 - n t) = E.uc (c t) (1 - n t) * (1 - τn t) * w t) ∧
  (∀ t, R t = (1 - τk (t + 1)) * r (t + 1) + 1 - E.δ) ∧
  (∀ t, c t + k (t + 1) + b (t + 1) / R t =
    (1 - τn t) * w t * n t + ((1 - τk t) * r t + 1 - E.δ) * k t + b t) ∧
  Tendsto (fun T => hhQ R T * k (T + 1)) atTop (𝓝 0) ∧
  Tendsto (fun T => hhQ R T * (b (T + 1) / R T)) atTop (𝓝 0) ∧
  (∀ t, g t = τk t * r t * k t + τn t * w t * n t + b (t + 1) / R t - b t)

/-- LS, Definition (p. 668): given `k₀`, `b₀` and the restricted initial capital tax `τ₀^k`,
the Ramsey problem is to choose a competitive equilibrium maximizing (16.2.1): the welfare
`∑ βᵗ u(c_t, 1 − n_t)` of the chosen equilibrium is at least that of every competitive
equilibrium with the same `g`, `k₀`, `b₀` and `τ₀^k` whose welfare converges. -/
def rmIsRamsey (E : RamseyEconomy) (u : ℝ → ℝ → ℝ) (c n k g τk τn b r w R : ℕ → ℝ) : Prop :=
  rmIsCE E c n k g τk τn b r w R ∧
  ∃ W, HasSum (fun t => E.β ^ t * u (c t) (1 - n t)) W ∧
    ∀ c' n' k' τk' τn' b' r' w' R' : ℕ → ℝ, ∀ W' : ℝ,
      rmIsCE E c' n' k' g τk' τn' b' r' w' R' → k' 0 = k 0 → b' 0 = b 0 → τk' 0 = τk 0 →
      HasSum (fun t => E.β ^ t * u (c' t) (1 - n' t)) W' → W' ≤ W

/-- LS, §16.4, p. 669: Chamley's revenue identity. With `r = F_k`, `w = F_n`, constant returns
(16.2.4), `r̃ = (1 − τ^k)r` and `w̃ = (1 − τⁿ)w`,
`τ^k r k + τⁿ w n = (r − r̃)k + (w − w̃)n = F(k, n) − r̃k − w̃n`. -/
theorem rm_chamley_revenue {F Fk Fn r w τk τn k n : ℝ} (hr : r = Fk) (hw : w = Fn)
    (heul : F = Fk * k + Fn * n) :
    τk * r * k + τn * w * n = (r - (1 - τk) * r) * k + (w - (1 - τn) * w) * n ∧
      τk * r * k + τn * w * n = F - (1 - τk) * r * k - (1 - τn) * w * n := by
  subst hr hw heul
  constructor <;> ring

/-- LS, §16.4, p. 669: the household's budget constraint (16.2.6) is redundant: it follows from
the government budget (16.2.5), the resource constraint (16.2.3) and the firm's conditions with
constant returns, `F(k, n) = rk + wn`. -/
theorem rm_household_budget {δ c g k k1 n b b1 R r w τk τn F : ℝ}
    (hgov : g = τk * r * k + τn * w * n + b1 / R - b)
    (hres : c + g + k1 = F + (1 - δ) * k) (heul : F = r * k + w * n) :
    c + k1 + b1 / R = (1 - τn) * w * n + ((1 - τk) * r + 1 - δ) * k + b := by
  subst heul
  linarith

/-- The terms of Chamley's Lagrangian (16.4.1) that involve `k_{t+1}` (all others are constant
in `k_{t+1}`): `−βᵗθ_t k_{t+1}` from the date-`t` resource constraint, and
`β^{t+1}{Ψ_{t+1}[F(k_{t+1}, n_{t+1}) − r̃_{t+1}k_{t+1}] + θ_{t+1}[F(k_{t+1}, n_{t+1}) +
(1 − δ)k_{t+1}]}` from date `t + 1`. -/
noncomputable def rmChamleyK (β δ θ θ1 Ψ1 rt1 : ℝ) (G : ℝ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  β ^ t * θ * (-x) + β ^ (t + 1) * (Ψ1 * (G x - rt1 * x) + θ1 * (G x + (1 - δ) * x))

/-- **(16.4.2)** (LS, p. 669): the derivative of the Lagrangian (16.4.1) with respect to
`k_{t+1}` is `βᵗ{−θ_t + β[Ψ_{t+1}(F_k(t+1) − r̃_{t+1}) + θ_{t+1}(F_k(t+1) + 1 − δ)]}`, so the
first-order condition is `θ_t = β{Ψ_{t+1}[F_k(t+1) − r̃_{t+1}] + θ_{t+1}[F_k(t+1) + 1 − δ]}`. -/
theorem eq_16_4_2 {β δ θ θ1 Ψ1 rt1 Fk1 k1 : ℝ} {G : ℝ → ℝ} (hβ : 0 < β) (t : ℕ)
    (hG : HasDerivAt G Fk1 k1) :
    HasDerivAt (rmChamleyK β δ θ θ1 Ψ1 rt1 G t)
        (β ^ t * (-θ + β * (Ψ1 * (Fk1 - rt1) + θ1 * (Fk1 + 1 - δ)))) k1 ∧
      (β ^ t * (-θ + β * (Ψ1 * (Fk1 - rt1) + θ1 * (Fk1 + 1 - δ))) = 0 ↔
        θ = β * (Ψ1 * (Fk1 - rt1) + θ1 * (Fk1 + 1 - δ))) := by
  constructor
  · have h1 : HasDerivAt (fun x => β ^ t * θ * (-x)) (β ^ t * θ * (-1)) k1 :=
      ((hasDerivAt_id k1).neg).const_mul _
    have h2 : HasDerivAt (fun x => G x - rt1 * x) (Fk1 - rt1 * 1) k1 :=
      hG.sub ((hasDerivAt_id k1).const_mul rt1)
    have h3 : HasDerivAt (fun x => G x + (1 - δ) * x) (Fk1 + (1 - δ) * 1) k1 :=
      hG.add ((hasDerivAt_id k1).const_mul (1 - δ))
    have h4 := h1.add (((h2.const_mul Ψ1).add (h3.const_mul θ1)).const_mul (β ^ (t + 1)))
    convert h4 using 1
    · funext x
      simp only [rmChamleyK, Pi.add_apply]
    · ring
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    constructor
    · intro h
      have := (mul_eq_zero.1 h).resolve_left hb
      linarith
    · intro h
      rw [h]
      ring

/-- **(16.4.3)** (LS, p. 670): in a steady state with `r = F_k`, (16.4.2) reads
`θ = β[Ψ(r − r̃) + θ(r + 1 − δ)]`. -/
theorem eq_16_4_3 {β δ θ Ψ r rt Fk : ℝ} (hr : r = Fk)
    (h : θ = β * (Ψ * (Fk - rt) + θ * (Fk + 1 - δ))) :
    θ = β * (Ψ * (r - rt) + θ * (r + 1 - δ)) := by
  subst hr
  exact h

/-- **(16.4.4)** (LS, p. 670): with constant consumption the household's Euler equation
(16.2.11b), `u_c = βu_c(r̃ + 1 − δ)` with `u_c ≠ 0`, gives `1 = β(r̃ + 1 − δ)`. -/
theorem eq_16_4_4 {β δ uc rt : ℝ} (huc : uc ≠ 0) (h : uc = β * uc * (rt + 1 - δ)) :
    1 = β * (rt + 1 - δ) := by
  have : uc * 1 = uc * (β * (rt + 1 - δ)) := by rw [mul_one]; nth_rewrite 1 [h]; ring
  exact mul_left_cancel₀ huc this

/-- **(16.4.5)** (LS, p. 670): substituting (16.4.4) into (16.4.3) gives `(θ + Ψ)(r − r̃) = 0`. -/
theorem eq_16_4_5 {β δ θ Ψ r rt : ℝ} (h3 : θ = β * (Ψ * (r - rt) + θ * (r + 1 - δ)))
    (h4 : 1 = β * (rt + 1 - δ)) : (θ + Ψ) * (r - rt) = 0 := by
  have hβ : β * ((θ + Ψ) * (r - rt)) = 0 := by linear_combination -h3 + θ * h4
  rcases mul_eq_zero.1 hβ with h | h
  · rw [h] at h4
    linarith
  · exact h

/-- **Proposition 1** (LS, p. 670), steady-state form: if `θ > 0`, `Ψ ≥ 0`, `r > 0` and the
steady-state conditions (16.4.3)–(16.4.4) hold with `r̃ = (1 − τ^k)r`, then `τ^k = 0`. -/
theorem proposition_1 {β δ θ Ψ r τk : ℝ} (hθ : 0 < θ) (hΨ : 0 ≤ Ψ) (hr : 0 < r)
    (h3 : θ = β * (Ψ * (r - (1 - τk) * r) + θ * (r + 1 - δ)))
    (h4 : 1 = β * ((1 - τk) * r + 1 - δ)) : τk = 0 := by
  have h5 := eq_16_4_5 h3 h4
  have hpos : θ + Ψ ≠ 0 := by linarith
  have := (mul_eq_zero.1 h5).resolve_left hpos
  have : τk * r = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right hr.ne'

/-- **Proposition 1** (LS, p. 670): if government expenditures and the Ramsey allocation are
constant from date `T` on (a steady state: `θ_t`, `Ψ_t`, `r_t = F_k(t)`, `u_c(t)` and `τ_t^k`
constant), the first-order condition (16.4.2) and the household's Euler equation (16.2.11b) hold
with `θ > 0`, `Ψ ≥ 0`, `r > 0`, `u_c ≠ 0`, then the limiting capital tax is zero: `τ_t^k = 0`
for all `t > T`. -/
theorem proposition_1_seq {β δ : ℝ} {θ Ψ r τk uc : ℕ → ℝ} {T : ℕ}
    (hθc : ∀ t, T ≤ t → θ t = θ T) (hΨc : ∀ t, T ≤ t → Ψ t = Ψ T)
    (hrc : ∀ t, T ≤ t → r t = r T) (hτc : ∀ t, T ≤ t → τk t = τk T)
    (hucc : ∀ t, T ≤ t → uc t = uc T)
    (hθ : 0 < θ T) (hΨ : 0 ≤ Ψ T) (hr : 0 < r T) (huc : uc T ≠ 0)
    (h42 : ∀ t, θ t = β * (Ψ (t + 1) * (r (t + 1) - (1 - τk (t + 1)) * r (t + 1)) +
      θ (t + 1) * (r (t + 1) + 1 - δ)))
    (heuler : ∀ t, uc t = β * uc (t + 1) * ((1 - τk (t + 1)) * r (t + 1) + 1 - δ)) :
    ∀ t, T < t → τk t = 0 := by
  have hτ : τk T = 0 := by
    have h3 := h42 T
    have h4 := heuler T
    rw [hθc (T + 1) (by omega), hΨc (T + 1) (by omega), hrc (T + 1) (by omega),
      hτc (T + 1) (by omega)] at h3
    rw [hucc (T + 1) (by omega), hrc (T + 1) (by omega), hτc (T + 1) (by omega)] at h4
    have h4' : 1 = β * ((1 - τk T) * r T + 1 - δ) :=
      eq_16_4_4 (rt := (1 - τk T) * r T) huc h4
    exact proposition_1 hθ hΨ hr h3 h4'
  intro t ht
  rw [hτc t ht.le, hτ]

end LS.OptimalTaxation
