/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Growth theory and the Chamley–Judd limit

Ljungqvist and Sargent (LS), §1.3.6–§1.3.7, pp. 11–13. The household's Euler equation with
leisure is (1.3.8), `U_c(t) = β U_c(t+1)[F_k(t+1) + (1 − δ)]`, and with a flat capital-income tax
(1.3.10), `U_c(t) = β U_c(t+1)[F_k(t+1)(1 − τ_{k,t+1}) + (1 − δ)]`; the Ramsey planner's Euler
equation is (1.3.12), `W_c(t) = β W_c(t+1)[F_k(t+1) + (1 − δ)]`, with `W` from (1.3.13)
(`overview_ramseyW`). Throughout `β⁻¹ = 1 + ρ` and `f'` is the derivative of the intensive
production function.

* `overview_crs_marginal_product`: with constant returns, `F(K, N) = N f(K/N)` has
  `F_K(K, N) = f'(K/N)`.
* `eq_1_3_9`, `eq_1_3_11`: at a steady state in which `c`, `ℓ` and `k` (and `τ_k`) are constant,
  `ρ + δ = f'(k)` and `ρ + δ = (1 − τ_k) f'(k)`.
* `eq_1_3_9_counterexample`: with `c` and `k` constant but leisure varying, as the book's
  wording "a steady state in which `k` and `c` are constant" allows, (1.3.8) can hold for all `t`
  while `ρ + δ ≠ f'(k)` (utility `√(cℓ)`, `overview_sqrt_utility_deriv`).
* `overview_tax_lowers_capital`: with `f'` strictly decreasing, a tax `0 < τ_k < 1` lowers the
  steady-state capital–labour ratio (p. 12).
* `overview_euler_limit`, `overview_chamley_judd`: if `c_t, ℓ_t, k_t, τ_{k,t}` converge and
  (1.3.10) and (1.3.12) hold at every date, the limits satisfy (1.3.9) and (1.3.11), and hence
  `τ_k = 0` (p. 13).

**Departures.** (1.3.9) needs leisure constant too (or `U_c` constant), which the book states for
the limit argument of §1.3.7 but not at (1.3.9). The Chamley–Judd step needs nonzero limiting
marginal utilities `U_c, W_c` and `f'(k) ≠ 0` (the book: `f' > 0`); these are hypotheses.
-/

open Filter Topology

namespace LS.Overview

/-- LS, (1.3.13), p. 12: the Ramsey planner's pseudo-utility
`W(c, ℓ) = U(c, ℓ) + Φ[U_c c − U_ℓ (1 − ℓ)]`. -/
def overview_ramseyW (U Uc Ul : ℝ → ℝ → ℝ) (Φ c l : ℝ) : ℝ :=
  U c l + Φ * (Uc c l * c - Ul c l * (1 - l))

/-- LS, (1.3.13), p. 12: with `Φ = 0` (no distorting taxes needed) the planner's pseudo-utility
is the household's utility. -/
theorem overview_ramseyW_zero (U Uc Ul : ℝ → ℝ → ℝ) (c l : ℝ) :
    overview_ramseyW U Uc Ul 0 c l = U c l := by
  simp [overview_ramseyW]

/-- LS, p. 11: with constant returns, `F(K, N) = N f(K/N)`, the marginal product of capital is
`F_K(K, N) = f'(K/N)` for `N > 0`. -/
theorem overview_crs_marginal_product (f f' : ℝ → ℝ) (K N : ℝ) (hN : 0 < N)
    (hf : HasDerivAt f (f' (K / N)) (K / N)) :
    HasDerivAt (fun K' => N * f (K' / N)) (f' (K / N)) K := by
  have hin : HasDerivAt (fun K' : ℝ => K' / N) (1 / N) K := by
    simpa using HasDerivAt.div_const (hasDerivAt_id K) N
  have h := HasDerivAt.const_mul N (HasDerivAt.comp K hf hin)
  convert h using 1
  · rfl
  · field_simp

/-- LS, (1.3.9), p. 11: at a steady state of (1.3.8) with `c`, `ℓ`, `k` constant and
`U_c(c, ℓ) ≠ 0`, `ρ + δ = f'(k)`, where `β⁻¹ = 1 + ρ`. -/
theorem eq_1_3_9 (Uc : ℝ → ℝ → ℝ) (fk : ℝ → ℝ) (β ρ δ c l k : ℝ) (hβ : β * (1 + ρ) = 1)
    (hU : Uc c l ≠ 0) (heul : Uc c l = β * Uc c l * (fk k + (1 - δ))) : ρ + δ = fk k := by
  have h1 : β * (fk k + (1 - δ)) = 1 := by
    have : Uc c l * (β * (fk k + (1 - δ)) - 1) = 0 := by linear_combination -heul
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hU
    · linarith
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp at hβ
  have : fk k + (1 - δ) = 1 + ρ := by
    apply mul_left_cancel₀ hβ0
    rw [h1, hβ]
  linarith

/-- LS, (1.3.11), p. 12: at a steady state of (1.3.10) with `c`, `ℓ`, `k` and `τ_k` constant
and `U_c(c, ℓ) ≠ 0`, `ρ + δ = (1 − τ_k) f'(k)`. -/
theorem eq_1_3_11 (Uc : ℝ → ℝ → ℝ) (fk : ℝ → ℝ) (β ρ δ τ c l k : ℝ) (hβ : β * (1 + ρ) = 1)
    (hU : Uc c l ≠ 0) (heul : Uc c l = β * Uc c l * (fk k * (1 - τ) + (1 - δ))) :
    ρ + δ = (1 - τ) * fk k := by
  have h := eq_1_3_9 Uc (fun x => fk x * (1 - τ)) β ρ δ c l k hβ hU heul
  linarith

/-- LS, §1.3.6, p. 11: `U(c, ℓ) = √(cℓ)` has marginal utility of consumption
`U_c(c, ℓ) = √(ℓ/c)/2` for `c, ℓ > 0`. -/
theorem overview_sqrt_utility_deriv (c l : ℝ) (hc : 0 < c) (hl : 0 < l) :
    HasDerivAt (fun x => Real.sqrt (x * l)) (Real.sqrt (l / c) / 2) c := by
  have hin : HasDerivAt (fun x : ℝ => x * l) l c := by
    simpa using HasDerivAt.mul_const (hasDerivAt_id c) l
  have h := hin.sqrt (by positivity)
  convert h using 1
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsl : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  rw [Real.sqrt_div' l hc.le, Real.sqrt_mul hc.le l]
  field_simp
  exact Real.sq_sqrt hl.le

/-- LS, (1.3.9), p. 11, corrected: constant `c` and `k` alone do not give (1.3.9). With
`U(c, ℓ) = √(cℓ)` (so `U_c = √(ℓ/c)/2`, `overview_sqrt_utility_deriv`), `c_t = 1`, leisure
`ℓ_t = (λ^t)²` with `0 < λ < 1`, and `f'(k) = 1/(βλ) − (1 − δ)`, the Euler equation (1.3.8)
holds at every date but `ρ + δ ≠ f'(k)`. -/
theorem eq_1_3_9_counterexample (β ρ δ lam : ℝ) (hβ0 : 0 < β) (hβ : β * (1 + ρ) = 1)
    (hl0 : 0 < lam) (hl1 : lam < 1) :
    let Uc : ℝ → ℝ → ℝ := fun c l => Real.sqrt (l / c) / 2
    let fkk : ℝ := 1 / (β * lam) - (1 - δ)
    let l : ℕ → ℝ := fun t => (lam ^ t) ^ 2
    (∀ t, Uc 1 (l t) = β * Uc 1 (l (t + 1)) * (fkk + (1 - δ))) ∧ ρ + δ ≠ fkk := by
  intro Uc fkk l
  refine ⟨fun t => ?_, fun h => ?_⟩
  · simp only [Uc, l, fkk, div_one]
    rw [Real.sqrt_sq (pow_nonneg hl0.le t), Real.sqrt_sq (pow_nonneg hl0.le (t + 1)), pow_succ]
    field_simp
    ring
  · simp only [fkk] at h
    have hρ : ρ = 1 / β - 1 := by field_simp; linarith
    rw [hρ] at h
    have : 1 / β = 1 / (β * lam) := by linarith
    field_simp at this
    linarith

/-- LS, p. 12: "taxing capital diminishes the steady-state capital labor ratio". If `f'` is
strictly decreasing on `(0, ∞)`, `ρ + δ > 0`, `0 < τ < 1`, `k₀` solves (1.3.9) and `k_τ` solves
(1.3.11), then `k_τ < k₀`. -/
theorem overview_tax_lowers_capital (fk : ℝ → ℝ) (hanti : StrictAntiOn fk (Set.Ioi 0))
    (ρ δ τ k₀ kτ : ℝ) (hρδ : 0 < ρ + δ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hk₀ : 0 < k₀)
    (hkτ : 0 < kτ) (h₀ : ρ + δ = fk k₀) (hτ : ρ + δ = (1 - τ) * fk kτ) : kτ < k₀ := by
  by_contra hge
  push Not at hge
  have h1 : fk kτ ≤ fk k₀ := hanti.antitoneOn hk₀ hkτ hge
  have h2 : 0 < fk kτ := by
    by_contra hneg
    push Not at hneg
    nlinarith
  nlinarith

/-- LS, §1.3.7, p. 13: passing to the limit in an Euler equation. If `a_t → a`, `b_t → b` and
`a_t = β a_{t+1} b_{t+1}` for all `t`, then `a = β a b`. -/
theorem overview_euler_limit (β a b : ℝ) (as bs : ℕ → ℝ) (ha : Tendsto as atTop (𝓝 a))
    (hb : Tendsto bs atTop (𝓝 b)) (heul : ∀ t, as t = β * as (t + 1) * bs (t + 1)) :
    a = β * a * b := by
  have ha1 : Tendsto (fun t => as (t + 1)) atTop (𝓝 a) := ha.comp (tendsto_add_atTop_nat 1)
  have hb1 : Tendsto (fun t => bs (t + 1)) atTop (𝓝 b) := hb.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun t => β * as (t + 1) * bs (t + 1)) atTop (𝓝 (β * a * b)) :=
    (ha1.const_mul β).mul hb1
  exact tendsto_nhds_unique ha (hr.congr fun t => (heul t).symm)

/-- LS, §1.3.7, p. 13 (Chamley–Judd): if `c_t → c`, `ℓ_t → ℓ`, `k_t → k`, `τ_{k,t} → τ`, the
marginal utilities `U_c`, `W_c` are continuous at `(c, ℓ)` and nonzero there, `f'` is continuous
at `k` with `f'(k) ≠ 0`, and the household's (1.3.10) and the planner's (1.3.12) Euler equations
hold at every date, then the limits satisfy (1.3.9) and (1.3.11), and `τ = 0`. -/
theorem overview_chamley_judd (Uc Wc : ℝ → ℝ → ℝ) (fk : ℝ → ℝ) (β ρ δ c l k τ : ℝ)
    (hβ : β * (1 + ρ) = 1) (cs ls ks τs : ℕ → ℝ) (hc : Tendsto cs atTop (𝓝 c))
    (hl : Tendsto ls atTop (𝓝 l)) (hk : Tendsto ks atTop (𝓝 k))
    (hτ : Tendsto τs atTop (𝓝 τ))
    (hUc : ContinuousAt (Function.uncurry Uc) (c, l))
    (hWc : ContinuousAt (Function.uncurry Wc) (c, l)) (hfk : ContinuousAt fk k)
    (hU0 : Uc c l ≠ 0) (hW0 : Wc c l ≠ 0) (hf0 : fk k ≠ 0)
    (hhh : ∀ t, Uc (cs t) (ls t) =
      β * Uc (cs (t + 1)) (ls (t + 1)) * (fk (ks (t + 1)) * (1 - τs (t + 1)) + (1 - δ)))
    (hram : ∀ t, Wc (cs t) (ls t) =
      β * Wc (cs (t + 1)) (ls (t + 1)) * (fk (ks (t + 1)) + (1 - δ))) :
    ρ + δ = fk k ∧ ρ + δ = (1 - τ) * fk k ∧ τ = 0 := by
  have hcl : Tendsto (fun t => (cs t, ls t)) atTop (𝓝 (c, l)) := hc.prodMk_nhds hl
  have hU : Tendsto (fun t => Uc (cs t) (ls t)) atTop (𝓝 (Uc c l)) := hUc.tendsto.comp hcl
  have hW : Tendsto (fun t => Wc (cs t) (ls t)) atTop (𝓝 (Wc c l)) := hWc.tendsto.comp hcl
  have hF : Tendsto (fun t => fk (ks t)) atTop (𝓝 (fk k)) := hfk.tendsto.comp hk
  have hb1 : Tendsto (fun t => fk (ks t) * (1 - τs t) + (1 - δ)) atTop
      (𝓝 (fk k * (1 - τ) + (1 - δ))) :=
    (hF.mul (tendsto_const_nhds.sub hτ)).add tendsto_const_nhds
  have hb2 : Tendsto (fun t => fk (ks t) + (1 - δ)) atTop (𝓝 (fk k + (1 - δ))) :=
    hF.add tendsto_const_nhds
  have e1 := overview_euler_limit β _ _ _ _ hU hb1 hhh
  have e2 := overview_euler_limit β _ _ _ _ hW hb2 hram
  have h9 := eq_1_3_9 Wc fk β ρ δ c l k hβ hW0 e2
  have h11 := eq_1_3_11 Uc fk β ρ δ τ c l k hβ hU0 e1
  refine ⟨h9, h11, ?_⟩
  have : τ * fk k = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h hf0

end LS.Overview
