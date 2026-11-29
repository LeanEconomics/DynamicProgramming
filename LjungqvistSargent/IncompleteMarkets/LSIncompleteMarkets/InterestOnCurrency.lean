/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncompleteMarkets.EaCurve

/-!
# §18.13: interest on currency, Propositions 3 and 4, implicit interest through deflation

Ljungqvist and Sargent (LS), §18.13, pp. 815–819. Households cannot borrow (`b = 0`); the
government pays nominal interest `r̃` on currency, financed by the lump-sum tax `τ`. The
stationary equilibrium is Miao's `BWBewleyEqm` (endowment `ws(s)` written `e(s)`).

* Explicit interest (`ic_tau`, `ic_budget`, `ic_mapping`, `ic_clearing`): `τ = r̃M/p`; with
  `r = r̃`, `φ = M/p`, `â = m/p` the household budget is Aiyagari's (18.3.1); `E m′/p = M/p` iff
  `Eâ(r) = φ` iff `Ea(r) = 0`.
* **Proposition 3** (`proposition_3`): an interest-on-currency equilibrium has the same
  allocation and interest rate as Huggett's economy with `φ = M/p`.
* Back-solving (`ic_backsolving`): steps 1–3 of p. 817.
* §18.13.2 (`ic_tax_le`, `ic_real_balances_le`): `τ = rM/p ≤ ws(s)` in every state, so
  `M/p ≤ ws₁/r`; the supportable rates are the Huggett rates for `0 < φ` at most the natural
  limit (`ic_rates`).
* **Proposition 4** (`proposition_4`): conditional on the deferred monotonicity of `Ea(r; φ)` in
  `φ` (as `proposition_2_highest`), every rate supported by interest on currency is at most a
  natural-limit Huggett rate, which is itself supported; the Friedman rule `r = ρ` cannot be
  implemented (`ic_friedman`).
* Implicit interest (`ic_implicit_money`, `ic_implicit_rate`, `ic_implicit_tax`, `eq_18_13_1`,
  `ic_implicit_deflation`): `M_{t+1} = M_t(1 + g)`, `(1 + r) = (1 + g)^{−1}`,
  `τ = (M_t/p_{t−1})r`, the budget (18.13.1) with `φ = M_t/p_{t−1}`.
-/

namespace LS.IncompleteMarkets

open MeasureTheory Filter Topology
open Miao.IncompleteMarkets

variable {E : Type*} [MeasurableSpace E]

/-- LS, p. 816: with `M_{t+1} = M_t = M` and a constant price level, the government budget
`M_{t+1} = M_t + r̃M_t − τp_t` gives `τ = r̃M/p`. -/
theorem ic_tau {τ p M rt : ℝ} (hp : 0 < p) : eq_17_9 τ p M M rt ↔ τ = rt * M / p :=
  eq_17_10 hp

/-- LS, p. 816: substituting `τ = r̃M/p` into the household budget
`m′/p + c ≤ (1 + r̃)m/p + ws − τ`. -/
theorem ic_budget {m m' p c w s rt M τ : ℝ} (hτ : τ = rt * M / p) :
    (m' / p + c ≤ (1 + rt) * m / p + w * s - τ) ↔
      (m' / p + c ≤ (1 + rt) * m / p + w * s - rt * M / p) :=
  bw_bewley_budget hτ

/-- LS, p. 816: with `r = r̃`, `φ = M/p` and `â = m/p ≥ 0`, the budget
`c + â′ = (1 + r̃)â + ws − r̃φ` is (18.3.1b) in `a = â − φ`, and `â′ ≥ 0` is (18.3.1c). -/
theorem ic_mapping (q q' c w s rt φ : ℝ) :
    (c + q' = (1 + rt) * q + w * s - rt * φ ↔
      c + (q' - φ) = (1 + rt) * (q - φ) + w * s) ∧ (0 ≤ q' ↔ -φ ≤ q' - φ) :=
  bw_bewley_mapping q q' c w s rt φ

/-- LS, p. 816: for a stationary `λ` of real balances, supply equals demand, `E m′/p = M/p`
(`Eâ(r) = φ`), iff `Ea(r) = 0` for the distribution of `a = â − φ`. -/
theorem ic_clearing {lam : Measure (ℝ × E)} [IsProbabilityMeasure lam] {h : ℝ → E → ℝ}
    (hI : Integrable (fun q => h q.1 q.2) lam) (φ : ℝ) :
    ∫ q, h q.1 q.2 ∂lam = φ ↔
      ∫ p, (h (p.1 - -φ) p.2 + -φ) ∂(lam.map (bw_shift (-φ))) = 0 :=
  eq_17_11 hI φ

/-- **Proposition 3** (LS, p. 816). A stationary equilibrium with interest on currency financed by
lump-sum taxation has the same allocation and interest rate as an equilibrium of Huggett's free
banking model with debt limit `φ = M/p`, the equilibrium real balances: the rate is `r̃`, the asset
policy is `g(q − φ) = h(q) − φ`, consumption agrees state by state, and the distribution is that
of real balances shifted by `−φ`. -/
theorem proposition_3 {H : BWEconomy E} (B : BWBewleyEqm H) :
    B.toHuggett.r = B.rt ∧
    (∀ q s, B.toHuggett.g (q - B.M / B.p) s = B.h q s - B.M / B.p) ∧
    (∀ q s, (1 + B.toHuggett.r) * (q - B.M / B.p) + H.e s - B.toHuggett.g (q - B.M / B.p) s =
      (1 + B.rt) * q + (H.e s - B.τ) - B.h q s) ∧
    B.toHuggett.lam = B.lam.map (bw_shift (-(B.M / B.p))) :=
  proposition_17_2_2 B

/-- LS, p. 817 (**back-solving**, steps 1–3): from a Huggett equilibrium with debt limit `φ > 0`
and rate `r` (step 2, `Ea(r) = 0`) and any money stock `M > 0`, the price level `p = M/φ`
(step 1) and the tax `τ = rM/p = rφ` (step 3) give an interest-on-currency equilibrium with real
balances `M/p = φ`. -/
theorem ic_backsolving {H : BWEconomy E} {φ : ℝ} (Q : BWHuggettEqm H φ) (hφ : 0 < φ) (M : ℝ)
    (hM : 0 < M) :
    (bw_backSolve Q hφ M hM).p = M / φ ∧ (bw_backSolve Q hφ M hM).rt = Q.r ∧
      (bw_backSolve Q hφ M hM).τ = Q.r * φ ∧
      (bw_backSolve Q hφ M hM).M / (bw_backSolve Q hφ M hM).p = φ :=
  bw_backsolving Q hφ M hM

/-- **LS, §18.13.2, p. 817**: the government budget and the budget of a household with zero real
balances imply `τ = rM/p ≤ ws(s)` for every realisation of `s`. -/
theorem ic_tax_le {H : BWEconomy E} (B : BWBewleyEqm H) (s : E) :
    B.rt * (B.M / B.p) ≤ H.e s :=
  bw_bewley_real_balances_le B s

/-- LS, p. 817: hence for `r > 0`, `M/p ≤ ws₁/r` (with `ws₁ = e(s₁)` the lowest income): the
largest level of real balances is the natural debt limit. -/
theorem ic_real_balances_le {H : BWEconomy E} (B : BWBewleyEqm H) (hr : 0 < B.rt) (s : E) :
    B.M / B.p ≤ H.e s / B.rt := by
  rw [le_div_iff₀ hr, mul_comm]
  exact ic_tax_le B s

/-- LS, p. 817: a rate is supported by paying interest on currency iff it is a Huggett
equilibrium rate for some debt limit `φ > 0` (Miao's `proposition_17_2_3_rates`). -/
theorem ic_rates (H : BWEconomy E) (r : ℝ) :
    (∃ B : BWBewleyEqm H, B.rt = r) ↔ ∃ φ, 0 < φ ∧ ∃ Q : BWHuggettEqm H φ, Q.r = r :=
  proposition_17_2_3_rates H r

/-- **Proposition 4** (LS, p. 818), conditional on the shape of the `Ea(r; φ)` curves (the
deferred monotonicity in `φ`, as in `proposition_2_highest`). In terms of a mean-asset function
`Ea(r; φ)`: every rate `r < ρ` supported by interest on currency (`Ea(r; φ) = 0` for some
`φ ≤ φ_nat`) is at most an equilibrium rate of the pure credit model with the natural debt
limit, and that rate is itself supported (with `φ = φ_nat`). -/
theorem proposition_4 {Ea : ℝ → ℝ → ℝ} {ρ r φ φnat : ℝ} (hmono : ∀ r, Antitone (Ea r))
    (hφ : φ ≤ φnat) (hr : r < ρ) (hcont : ContinuousOn (fun r => Ea r φnat) (Set.Ico r ρ))
    (hdiv : Tendsto (fun r => Ea r φnat) (𝓝[<] ρ) atTop) (heq : Ea r φ = 0) :
    ∃ rnat, r ≤ rnat ∧ rnat < ρ ∧ Ea rnat φnat = 0 :=
  proposition_2_highest hmono hφ hr hcont hdiv heq

/-- LS, p. 818: **Friedman's rule cannot be implemented**. In the i.i.d. cash-on-hand model with
non-degenerate income, a stationary distribution forces `r < ρ`; so no stationary equilibrium
pays real interest on currency at the rate `ρ`. -/
theorem ic_friedman {M : SIModel} (S : M.Solution) {lam : Measure ℝ}
    [IsProbabilityMeasure lam] (hsupp : lam (Set.Iio M.xmin) = 0) (hst : bw_cohStationary S lam)
    (hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c) {ρ : ℝ} (hρ : 0 < 1 + ρ) (hβ : M.β = 1 / (1 + ρ)) :
    M.R ≠ 1 + ρ := by
  intro hR
  have := proposition_2_rho S hsupp hst hnd hρ hβ hR
  exact lt_irrefl _ this

/-- LS, p. 819: `M_{t+1} = M_t(1 + g)` is `M_{t+1}/p_t = (M_t/p_{t−1})(p_{t−1}/p_t)(1 + g)`. -/
theorem ic_implicit_money {M M' p p₀ g : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) :
    M' = M * (1 + g) ↔ M' / p = M / p₀ * (p₀ / p) * (1 + g) :=
  bw_implicit_money hp hp₀

/-- LS, p. 819: a steady state with constant real balances and `p_{t−1}/p_t = 1 + r` gives
`1 + r = (1 + g)^{−1}`. -/
theorem ic_implicit_rate {M M' p p₀ g r : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) (hM : 0 < M)
    (hg : M' = M * (1 + g)) (hreal : M' / p = M / p₀) (hinfl : p / p₀ = 1 / (1 + r)) :
    1 + r = 1 / (1 + g) :=
  bw_implicit_rate hp hp₀ hM hg hreal hinfl

/-- LS, p. 819: with `r̃ = 0` and `τp_t = −gM_t`, the tax is `τ = −(M_t/p_{t−1})(1 + r)g`, which
with `1 + r = (1 + g)^{−1}` equals `τ = (M_t/p_{t−1})r`. -/
theorem ic_implicit_tax {τ M M' p p₀ g r : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) (hr : 0 < 1 + r)
    (hgov : eq_17_9 τ p M M' 0) (hg : M' = M * (1 + g)) (hg' : 1 + g = 1 / (1 + r))
    (hinfl : p₀ / p = 1 + r) : τ = -(g * M / p) ∧ τ = M / p₀ * r :=
  bw_implicit_tax hp hp₀ hr hgov hg hg' hinfl

/-- **LS, (18.13.1), p. 819**: with these taxes the budget is
`c + m_{t+1}/p_t ≤ (m_t/p_{t−1})(1 + r) + ws − (M_t/p_{t−1})r`, Aiyagari's budget with
`φ = M_t/p_{t−1}`. -/
theorem eq_18_13_1 {m m' p p₀ c w s M r : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀)
    (hinfl : p₀ / p = 1 + r) :
    (m' / p + c ≤ m / p + w * s - M / p₀ * r) ↔
      (c + m' / p ≤ (1 + r) * (m / p₀) + w * s - r * (M / p₀)) :=
  bw_implicit_budget hp hp₀ hinfl

/-- LS, p. 819: for `r > 0` the government retires currency, `M_{t+1} − M_t = −(r/(1 + r))M_t`,
and prices fall, `p_t/p_{t−1} = (1 + r)^{−1} < 1`: interest is paid through deflation. -/
theorem ic_implicit_deflation {M M' g r : ℝ} (hr : 0 < r) (hg : M' = M * (1 + g))
    (hg' : 1 + g = 1 / (1 + r)) : M' - M = -(r / (1 + r)) * M ∧ 1 / (1 + r) < 1 :=
  bw_implicit_deflation hr hg hg'

end LS.IncompleteMarkets
