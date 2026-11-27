/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncompleteMarkets.Deterministic
import IncompleteMarkets.BWMoney
import IncompleteMarkets.BWRate
import IncompleteMarkets.BWSeigniorage
import IncompleteMarkets.AYExistence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Basic

/-!
# §18.6–§18.11: the `Ea(r)` curve, Propositions 1 and 2, capital, credit, fiat money, seigniorage

Ljungqvist and Sargent (LS), §18.6, pp. 800–803, and §18.8–§18.11, pp. 806–813. The household
problem with rate `r`, debt limit `φ` and labour income `y(s) = ws(s)` is Miao's (17.4)
(`Miao.IncompleteMarkets.BWEconomy.Bellman`); `Ea(r; φ)` is the set of mean asset holdings over
all solutions and stationary distributions (`BWEconomy.EaSet`; the book writes a function).

* **Proposition 1** (`proposition_1`, `proposition_1_policy`, `proposition_1_mem`): at `r = 0`
  the rule for `â = a + φ` does not depend on `φ`, and `Ea(0; φ) = Ea(0; 0) − φ`.
* **Proposition 2**: the equilibrium rate is below `ρ` (`proposition_2_lt`, `proposition_2_rho`,
  Miao's stationary-martingale argument, for i.i.d. non-degenerate income); "the natural debt
  limit gives the highest rate" (`proposition_2_highest`) is proved conditionally on `Ea(r; φ)`
  being decreasing in `φ`, continuity, and `Ea(r) → ∞` as `r ↑ ρ` (the monotonicity is beyond
  the text and deferred).
* (18.8.1), (18.9.1) (`eq_18_8_1`, `eq_18_9_1`): the complete-markets capital stock `K₀` solves
  `F_K − δ = ρ`; at an Aiyagari equilibrium `r₁ < ρ`, so `K₁ = K(r₁) > K₀`: overaccumulation.
* (18.10.1) (`eq_18_10_1`): `r` is a Huggett equilibrium rate iff `0 ∈ Ea(r; φ)`.
* Fiat money (18.10.2) (`eq_18_10_2`, `ea_fiat_family`, `ea_fiat_none`): the quantity theory
  `p = M/Ea(0)`; the stationary equilibria indexed by `φ ∈ (0, m̄)` with identical `â` and
  higher prices; no monetary equilibrium for `φ > m̄`.
* Seigniorage (18.11.1)–(18.11.2) (`eq_18_11_1`, `eq_18_11_2`, `ea_seign_initial_price`,
  `ea_seign_hyperbola_mono`, `ea_seign_selection`): `ā = G/(−r)`, `r < 0`, `p₀` from
  `ā = M₀/p₀ + G`, the hyperbola is increasing in `r`, and the highest-return selection.
-/

namespace LS.IncompleteMarkets

open MeasureTheory Filter Topology
open Miao.IncompleteMarkets

variable {E : Type*} [MeasurableSpace E]

/-- **Proposition 1** (LS, p. 802). When `r = 0`, `Ea(0; φ) = Ea(0; 0) − φ`: the set of mean
asset holdings with debt limit `φ` is that with limit `0` shifted left by `φ`. -/
theorem proposition_1 (H : BWEconomy E) (φ : ℝ) (y : E → ℝ) :
    H.EaSet 0 φ y = (fun m => m - φ) '' H.EaSet 0 0 y :=
  proposition_17_2_1 H φ y

/-- **Proposition 1**, policy form (LS, p. 802), with the decision rule written `g(a, s)` (the
book writes `g(a_t, z_t)`, but its second argument is the employment state `s_t`): at `r = 0`,
`(V, g)` solves the problem with limit `φ` iff `V̂(â, s) = V(â − φ, s)`,
`ĝ(â, s) = g(â − φ, s) + φ` solve it with limit `0`; so `a_{t+1} + φ = ĝ(a_t + φ, s_t)`. -/
theorem proposition_1_policy (H : BWEconomy E) (φ : ℝ) (y : E → ℝ) (V g : ℝ → E → ℝ) :
    H.Bellman 0 φ y V g ↔
      H.Bellman 0 0 y (fun x s => V (x - φ) s) (fun x s => g (x - φ) s + φ) :=
  proposition_17_2_1_policy H φ y V g

/-- LS, p. 803: at `r = 0` an increase in `φ` displaces the `Ea` curve to the left by `φ`:
`m ∈ Ea(0; 0) ↔ m − φ ∈ Ea(0; φ)` (Figure 18.6.2, Figure 18.6.3: `b = 6` vs `b = 3`). -/
theorem proposition_1_mem (H : BWEconomy E) (φ m : ℝ) (y : E → ℝ) :
    m ∈ H.EaSet 0 0 y ↔ m - φ ∈ H.EaSet 0 φ y := by
  rw [proposition_1 H φ y]
  constructor
  · intro h; exact ⟨m, h, rfl⟩
  · rintro ⟨m', hm', he⟩
    have : m' = m := by linarith
    rwa [← this]

/-- LS, p. 800: `Eâ(r) = Ea(r) + φ`: mean assets plus borrowing capacity. -/
theorem ea_hat_mean (lam : Measure (ℝ × E)) [IsProbabilityMeasure lam] {g : ℝ → E → ℝ}
    (hI : Integrable (fun p => g p.1 p.2) lam) (φ : ℝ) :
    ∫ p, (g p.1 p.2 + φ) ∂lam = ∫ p, g p.1 p.2 ∂lam + φ := by
  rw [integral_add hI (integrable_const φ)]
  simp

/-- **Proposition 2**, `r < ρ` (LS, p. 808), in the cash-on-hand formulation with i.i.d.
non-degenerate income (Miao's `proposition_17_2_3_lt`): if cash on hand has a stationary
distribution, then `β(1 + r) < 1`. -/
theorem proposition_2_lt {M : SIModel} (S : M.Solution) {lam : Measure ℝ}
    [IsProbabilityMeasure lam] (hsupp : lam (Set.Iio M.xmin) = 0) (hst : bw_cohStationary S lam)
    (hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c) : M.β * M.R < 1 :=
  proposition_17_2_3_lt S hsupp hst hnd

/-- **Proposition 2** (LS, p. 808), with `β = 1/(1 + ρ)` and `1 + r = R`: the interest rate of
any stationary equilibrium falls short of `ρ`, the complete-markets rate. -/
theorem proposition_2_rho {M : SIModel} (S : M.Solution) {lam : Measure ℝ}
    [IsProbabilityMeasure lam] (hsupp : lam (Set.Iio M.xmin) = 0) (hst : bw_cohStationary S lam)
    (hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c) {ρ r : ℝ} (hρ : 0 < 1 + ρ) (hβ : M.β = 1 / (1 + ρ))
    (hR : M.R = 1 + r) : r < ρ := by
  have h := proposition_2_lt S hsupp hst hnd
  rw [hβ, hR] at h
  exact (ds_rate_iff hρ).1.1 h

/-- **Proposition 2**, "the natural debt limit gives the highest rate" (LS, p. 808), conditional
on the shape of the `Ea(r; φ)` curves (Figures 18.6.1–18.6.3). Suppose `Ea(r; φ)` is decreasing
in `φ` (the deferred monotonicity), `Ea(·; φ_nat)` is continuous on `[r_φ, ρ)` and diverges to
`+∞` as `r ↑ ρ`. If `r_φ < ρ` is an equilibrium rate for a limit `φ ≤ φ_nat`, then the natural
limit has an equilibrium rate `r_nat ∈ [r_φ, ρ)`. -/
theorem proposition_2_highest {Ea : ℝ → ℝ → ℝ} {ρ rφ φ φnat : ℝ}
    (hmono : ∀ r, Antitone (Ea r)) (hφ : φ ≤ φnat) (hrφ : rφ < ρ)
    (hcont : ContinuousOn (fun r => Ea r φnat) (Set.Ico rφ ρ))
    (hdiv : Tendsto (fun r => Ea r φnat) (𝓝[<] ρ) atTop) (heq : Ea rφ φ = 0) :
    ∃ rnat, rφ ≤ rnat ∧ rnat < ρ ∧ Ea rnat φnat = 0 := by
  have hle : Ea rφ φnat ≤ 0 := heq ▸ hmono rφ hφ
  obtain ⟨b, hb, hbge⟩ : ∃ b, b ∈ Set.Ioo rφ ρ ∧ 0 ≤ Ea b φnat := by
    have h1 : ∀ᶠ r in 𝓝[<] ρ, 0 ≤ Ea r φnat := hdiv.eventually (eventually_ge_atTop 0)
    have h2 : ∀ᶠ r in 𝓝[<] ρ, r ∈ Set.Ioo rφ ρ := Ioo_mem_nhdsLT hrφ
    obtain ⟨b, hb1, hb2⟩ := (h1.and h2).exists
    exact ⟨b, hb2, hb1⟩
  have hsub : Set.Icc rφ b ⊆ Set.Ico rφ ρ := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hb.2⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hb.1.le (hcont.mono hsub) ⟨hle, hbge⟩
  exact ⟨c, hc.1, lt_of_le_of_lt hc.2 hb.2, hc0⟩

/-- The hypotheses of `proposition_2_highest` are satisfiable: `Ea(r; φ) = r/(ρ − r) − φ` is
decreasing in `φ`, continuous on `[r, ρ)` and diverges as `r ↑ ρ`. -/
theorem ea_highest_example (ρ : ℝ) :
    (∀ r, Antitone (fun φ : ℝ => r / (ρ - r) - φ)) ∧
      ContinuousOn (fun r : ℝ => r / (ρ - r) - 0) (Set.Ico 0 ρ) ∧
      (0 < ρ → Tendsto (fun r : ℝ => r / (ρ - r) - 0) (𝓝[<] ρ) atTop) := by
  refine ⟨fun r φ φ' h => by simp only; linarith, ?_, fun hρ => ?_⟩
  · refine ContinuousOn.sub (ContinuousOn.div continuousOn_id (continuousOn_const.sub
      continuousOn_id) fun x hx => ?_) continuousOn_const
    exact sub_ne_zero.2 (ne_of_gt hx.2)
  · simp only [sub_zero]
    have h1 : Tendsto (fun r : ℝ => ρ - r) (𝓝[<] ρ) (𝓝[>] 0) := by
      have hc : Tendsto (fun r : ℝ => ρ - r) (𝓝 ρ) (𝓝 0) := by
        have := (continuous_sub_left ρ).tendsto ρ
        simpa using this
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hc.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.2 (Set.mem_Iio.1 hr)
    have h2 : Tendsto (fun r : ℝ => (ρ - r)⁻¹) (𝓝[<] ρ) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    have h3 : Tendsto (fun r : ℝ => r) (𝓝[<] ρ) (𝓝 ρ) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    exact (h3.pos_mul_atTop hρ h2).congr fun r => by ring

/-- **LS, (18.8.1), p. 806**: the stationary optimal capital stock `K₀ = K(ρ)` solves
`F_K(K, N) − δ = ρ` (Cobb–Douglas, `K(r) = N(αA/(r + δ))^{1/(1−α)}`, Miao's `ay_Kd`). -/
theorem eq_18_8_1 {A α δ N ρ : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 < N)
    (hρ : -δ < ρ) : ay_cdFK A α (ay_Kd A α δ N ρ) N - δ = ρ := by
  rw [ay_Kd_foc hA hα0 hα1 hN hρ]
  ring

/-- **LS, (18.9.1), p. 807**: the inverted marginal condition `K = K(r)` is downward sloping, so
an equilibrium `Ea(r₁) = K(r₁)` with `r₁ < ρ` has `K₁ = K(r₁) > K₀ = K(ρ)`: capital is
overaccumulated in the stochastic model (Miao's `ay_overaccumulation`). -/
theorem eq_18_9_1 {A α δ N ρ r₁ K₁ : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 < N)
    (hδ : 0 < δ) (hr : -δ < r₁) (hrρ : r₁ < ρ) (heq : K₁ = ay_Kd A α δ N r₁) :
    ay_Kd A α δ N ρ < K₁ :=
  heq ▸ (ay_overaccumulation hA hα0 hα1 hN hδ hr hrρ).1

/-- **LS, (18.10.1), p. 808**: `r` is a stationary equilibrium rate of Huggett's economy with debt
limit `φ` iff `0 ∈ Ea(r; φ)`, the intersection of the `Ea(r)` curve with the `r`-axis. -/
theorem eq_18_10_1 (H : BWEconomy E) (φ r : ℝ) :
    (∃ eqm : BWHuggettEqm H φ, eqm.r = r) ↔ 0 ∈ H.EaSet r φ H.e :=
  definition_17_2_1 H φ r

/-- LS, footnote 12, p. 809: if the minimum endowment `s̄₁` is zero, the natural borrowing limit
`s̄₁w/r` is zero. -/
theorem ea_natural_zero (w r : ℝ) : (0 : ℝ) * w / r = 0 := by simp

/-- **LS, (18.10.2), p. 810** (the quantity theory): with `M > 0` and `Ea(0) > 0`, the stationary
condition `Ea(0) = M/p` determines `p = M/Ea(0)`. -/
theorem eq_18_10_2 {M m p : ℝ} (hM : 0 < M) (hm : 0 < m) : (0 < p ∧ m = M / p) ↔ p = M / m :=
  bw_fiat_quantity_theory hM hm

/-- LS, p. 811: with `m̄ ∈ Ea(0; 0)`, every `φ ∈ (0, m̄)` gives a stationary monetary equilibrium
with the same `â` (Proposition 1), real balances `m̄ − φ ∈ Ea(0; φ)` and a higher price level
`M/(m̄ − φ) > M/m̄`: expanding inside money lowers the value of outside money. -/
theorem ea_fiat_family (H : BWEconomy E) {M mbar φ : ℝ} (hm : mbar ∈ H.EaSet 0 0 H.e)
    (hM : 0 < M) (hφ : 0 < φ) (hφm : φ < mbar) :
    mbar - φ ∈ H.EaSet 0 φ H.e ∧ M / mbar < M / (mbar - φ) :=
  bw_fiat_borrowing_raises_price H hm hM hφ (by linarith)

/-- LS, p. 811: if `φ > m̄` there is no stationary monetary equilibrium with a finite positive
price level for the asset level `m̄ − φ < 0`. -/
theorem ea_fiat_none (H : BWEconomy E) {M mbar φ : ℝ} (hm : mbar ∈ H.EaSet 0 0 H.e)
    (hM : 0 < M) (hφ : mbar < φ) :
    mbar - φ ∈ H.EaSet 0 φ H.e ∧ mbar - φ < 0 ∧ ∀ p, 0 < p → M / p ≠ mbar - φ :=
  bw_fiat_driven_out H hm hM hφ

/-- **LS, (18.11.1), p. 811**: the government budget `M_{t+1} = M_t + p_tG` is, for `t ≥ 1`,
`M_{t+1}/p_t = (M_t/p_{t−1})(p_{t−1}/p_t) + G`. -/
theorem eq_18_11_1 {M M' p p₀ G : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) :
    M' = M + p * G ↔ M' / p = M / p₀ * (p₀ / p) + G := by
  rw [← bw_seign_budget hp hp₀]
  constructor
  · intro h; rw [h]; field_simp
  · intro h; field_simp at h; linarith

/-- **LS, (18.11.2), p. 812**: with `p_{t−1}/p_t = 1 + r` and `M_{t+1}/p_t = ā`, the budget gives
`ā = G/(−r)`; for `G > 0` and `ā > 0`, `r < 0`: `−r` is an inflation tax. -/
theorem eq_18_11_2 {abar r G : ℝ} (hG : 0 < G) (hst : abar = abar * (1 + r) + G)
    (ha : 0 < abar) : r < 0 ∧ abar = G / (-r) := by
  obtain ⟨hr, h⟩ := bw_seign_neg_rate hG hst ha
  refine ⟨hr, ?_⟩
  rw [h, div_neg, neg_div]

/-- LS, p. 812: the initial price level is determined by `ā = M₀/p₀ + G`, `p₀ = M₀/(ā − G)`,
proportional to `M₀`. -/
theorem ea_seign_initial_price {abar M₀ p₀ G : ℝ} (hp₀ : 0 < p₀) (hm : G < abar) :
    abar = M₀ / p₀ + G ↔ p₀ = M₀ / (abar - G) :=
  bw_seign_initial_price hp₀ hm

/-- LS, p. 812: for `G > 0` the curve `ā = G/(−r)` is a rectangular hyperbola in the south-east
quadrant with positive slope: strictly increasing in `r` on `r < 0`. -/
theorem ea_seign_hyperbola_mono {G : ℝ} (hG : 0 < G) :
    StrictMonoOn (fun r : ℝ => G / (-r)) (Set.Iio 0) ∧ ∀ r < 0, 0 < G / (-r) := by
  refine ⟨fun r hr r' hr' hrr => ?_, fun r hr => div_pos hG (by linarith)⟩
  have h1 : 0 < -r' := by linarith [Set.mem_Iio.1 hr']
  exact div_lt_div_of_pos_left hG h1 (by linarith)

/-- LS, p. 813 (the highest-return selection, Miao's `bw_seign_comparative_statics`): if `Ea` is
continuous on `[r₂, 0]` and `r₂ < 0` is an equilibrium for the deficit `G₂`, then for every
smaller deficit `0 < G₁ < G₂` there is an equilibrium `r₁ ∈ (r₂, 0)`: increasing `G` lowers the
highest equilibrium return. -/
theorem ea_seign_selection {Ea : ℝ → ℝ} {r₂ G₁ G₂ : ℝ} (hr₂ : r₂ < 0)
    (hEa : ContinuousOn Ea (Set.Icc r₂ 0)) (heq : Ea r₂ = -G₂ / r₂) (hG₁ : 0 < G₁)
    (hG : G₁ < G₂) : ∃ r₁, r₂ < r₁ ∧ r₁ < 0 ∧ Ea r₁ = -G₁ / r₁ :=
  bw_seign_comparative_statics hr₂ hEa heq hG₁ hG

end LS.IncompleteMarkets
