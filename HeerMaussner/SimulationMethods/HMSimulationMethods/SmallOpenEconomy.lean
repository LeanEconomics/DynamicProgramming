/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMSimulationMethods.ExtendedPath
import HMWeightedResiduals.AdjustmentCosts
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The small open economy of Correia, Neves and Rebelo

HM, §6.2.4, pp. 323–335. A household-producer with GHH preferences (6.17), Cobb–Douglas
technology (6.16), Jermann adjustment costs (6.18) and access to a world bond at the exogenous
rate `r_t`.

* Solvency. With `D_s = ∏_{i≤s}(1 + r_{t+i})` and the flow budget (6.13),
  `B_{t+s+1}/D_s ≤ B_t + Σ_{i≤s} TB_{t+i}/D_i` (`soe_discounted_budget`, equality when (6.13)
  binds). Hence the no-Ponzi condition (p. 325) implies the intertemporal solvency condition
  (6.14) (`eq_6_14`), and when (6.13) binds the two are equivalent (`eq_6_14_iff`); the same
  holds for expected values with a known interest path (`eq_6_14_iff_expectation`).
* First-order conditions. The GHH partial derivatives (`soe_ghh_partials`); the scaled
  conditions (6.19a) (`eq_6_19a`), (6.19b) (`eq_6_19b`), (6.19c) (`eq_6_19c`, needs `κ > 0`),
  the scaling of the stochastic discount factor and of the return in (6.15d)–(6.15e)
  (`eq_6_19de_integrand`), and the scaled laws of motion (6.19f)–(6.19g) (`eq_6_19f`,
  `eq_6_19g`).
* No income effect: hours solve `θL^{ν+α} = (1 − α)Zk^α`, so they depend on `(Z, k)` only,
  not on `λ` (`soe_hours_unique`).
* (6.18) with `φ₁ = (a + δ − 1)^κ`, `φ₂ = (a + δ − 1)κ/(κ − 1)` makes `i = (a + δ − 1)k`, `q = 1`
  a balanced-growth point with no adjustment cost (`soe_phi_calibration`, from Ch 5's
  `eq_5_63`).
* Balanced growth path: (6.20a) (`eq_6_20a`), (6.20b) (`eq_6_20b`), (6.20c) (`eq_6_20c`); the
  path is a one-parameter family in `b` (`soe_bgp_indeterminate`), and under perfect foresight
  with `r_t ≡ a^η/β − 1` marginal utility has a unit root, `λ_{t+1} = λ_t` (`soe_unit_root`).
* An unanticipated rate shock with `b_t = 0` does not enter (6.19g) (`soe_rate_shock_b_zero`).
* The debt-elastic rate `r_t = r + ψ(e^{b − b_t} − 1)` (p. 334) (`soe_debt_elastic`).
* The count on p. 331: `3T` unknowns, but `2T + (T + 1) = 3T + 1` equations as printed
  (`soe_count`).
-/

namespace HM.SimulationMethods

open Finset Filter Topology MeasureTheory

/-! ### Solvency: no-Ponzi condition and the intertemporal budget (6.14) -/

/-- The discount factor `D_s = (1 + r_t)(1 + r_{t+1})⋯(1 + r_{t+s})` of (6.14). -/
noncomputable def soeDisc (r : ℕ → ℝ) (s : ℕ) : ℝ := ∏ i ∈ range (s + 1), (1 + r i)

/-- `D_s > 0` when every gross rate is positive. -/
theorem soeDisc_pos {r : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i) (s : ℕ) : 0 < soeDisc r s :=
  prod_pos fun i _ => hr i

/-- HM, (6.13), p. 325: iterating the flow budget `B_{s+1} − B_s ≤ TB_s + r_sB_s` gives
`B_{s+1}/D_s ≤ B_0 + Σ_{i=0}^{s} TB_i/D_i`, with equality when (6.13) holds with equality. -/
theorem soe_discounted_budget {r B TB : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s, B (s + 1) - B s ≤ TB s + r s * B s) (s : ℕ) :
    B (s + 1) / soeDisc r s ≤ B 0 + ∑ i ∈ range (s + 1), TB i / soeDisc r i := by
  induction s with
  | zero =>
    simp only [soeDisc, zero_add, range_one, prod_singleton, sum_singleton]
    rw [div_le_iff₀ (hr 0)]
    have := hbud 0
    have e : (B 0 + TB 0 / (1 + r 0)) * (1 + r 0) = B 0 * (1 + r 0) + TB 0 := by
      field_simp [(hr 0).ne']
    rw [e]; linarith
  | succ s ih =>
    have hD : soeDisc r (s + 1) = soeDisc r s * (1 + r (s + 1)) := by
      unfold soeDisc; rw [prod_range_succ]
    have hDp := soeDisc_pos hr s
    rw [sum_range_succ, hD]
    have hq : 0 < soeDisc r s * (1 + r (s + 1)) := mul_pos hDp (hr _)
    have h1 : B (s + 1 + 1) / (soeDisc r s * (1 + r (s + 1))) ≤
        ((1 + r (s + 1)) * B (s + 1) + TB (s + 1)) / (soeDisc r s * (1 + r (s + 1))) :=
      (div_le_div_iff_of_pos_right hq).mpr (by linarith [hbud (s + 1)])
    have h2 : ((1 + r (s + 1)) * B (s + 1) + TB (s + 1)) / (soeDisc r s * (1 + r (s + 1))) =
        B (s + 1) / soeDisc r s + TB (s + 1) / (soeDisc r s * (1 + r (s + 1))) := by
      field_simp [(hr (s + 1)).ne', hDp.ne']
    linarith

/-- The equality version of `soe_discounted_budget`: if (6.13) binds,
`B_{s+1}/D_s = B_0 + Σ_{i≤s} TB_i/D_i`. -/
theorem soe_discounted_budget_eq {r B TB : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s, B (s + 1) - B s = TB s + r s * B s) (s : ℕ) :
    B (s + 1) / soeDisc r s = B 0 + ∑ i ∈ range (s + 1), TB i / soeDisc r i := by
  have h1 := soe_discounted_budget hr (fun s => (hbud s).le) s
  have h2 := soe_discounted_budget (r := r) (B := fun s => -B s) (TB := fun s => -TB s) hr
    (fun s => by have := hbud s; linarith) s
  simp only [neg_div, sum_neg_distrib] at h2
  linarith

/-- **HM, (6.14)**, p. 326: the no-Ponzi condition `lim_{s→∞} B_{t+s+1}/D_s ≥ 0` (here: the
limit exists and is nonnegative) together with the flow budget (6.13) implies the intertemporal
solvency condition `−B_t ≤ Σ_{s≥0} TB_{t+s}/D_s` (the discounted trade balances summable). -/
theorem eq_6_14 {r B TB : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s, B (s + 1) - B s ≤ TB s + r s * B s) {ℓ : ℝ}
    (hlim : Tendsto (fun s => B (s + 1) / soeDisc r s) atTop (𝓝 ℓ)) (hnpg : 0 ≤ ℓ)
    (hsum : Summable fun i => TB i / soeDisc r i) :
    -B 0 ≤ ∑' i, TB i / soeDisc r i := by
  have h2 : Tendsto (fun s => B 0 + ∑ i ∈ range (s + 1), TB i / soeDisc r i) atTop
      (𝓝 (B 0 + ∑' i, TB i / soeDisc r i)) :=
    tendsto_const_nhds.add (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have := le_of_tendsto_of_tendsto hlim h2
    (Eventually.of_forall fun s => soe_discounted_budget hr hbud s)
  linarith

/-- **HM, (6.14) ⇔ no-Ponzi**, p. 325–326: when the budget (6.13) binds and the discounted
trade balances are summable, `B_{t+s+1}/D_s` converges to `B_t + Σ TB/D`, so the no-Ponzi
condition (limit `≥ 0`) holds iff the intertemporal condition (6.14) holds. -/
theorem eq_6_14_iff {r B TB : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s, B (s + 1) - B s = TB s + r s * B s)
    (hsum : Summable fun i => TB i / soeDisc r i) :
    Tendsto (fun s => B (s + 1) / soeDisc r s) atTop (𝓝 (B 0 + ∑' i, TB i / soeDisc r i)) ∧
      (0 ≤ B 0 + ∑' i, TB i / soeDisc r i ↔ -B 0 ≤ ∑' i, TB i / soeDisc r i) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h2 : Tendsto (fun s => B 0 + ∑ i ∈ range (s + 1), TB i / soeDisc r i) atTop
      (𝓝 (B 0 + ∑' i, TB i / soeDisc r i)) :=
    tendsto_const_nhds.add (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  exact h2.congr fun s => (soe_discounted_budget_eq hr hbud s).symm

/-- **HM, (6.14) with expectations**, pp. 325–326. With a known interest path (`r_t` "out of the
control of the domestic economy, but the household knows its time path") and random, integrable
`B_t`, `TB_t` satisfying (6.13) with equality in every state, the expected discounted debt
satisfies `E[B_{s+1}]/D_s = E[B_0] + Σ_{i≤s} E[TB_i]/D_i`; so, when `Σ E[TB_i]/D_i` converges,
`lim_s E[B_{s+1}/D_s] ≥ 0` iff `−E[B_0] ≤ Σ_s E[TB_s]/D_s`. -/
theorem eq_6_14_iff_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℕ → ℝ} {B TB : ℕ → Ω → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s ω, B (s + 1) ω - B s ω = TB s ω + r s * B s ω)
    (hB0 : Integrable (B 0) μ) (hTB : ∀ i, Integrable (TB i) μ)
    (hsum : Summable fun i => (∫ ω, TB i ω ∂μ) / soeDisc r i) :
    Tendsto (fun s => ∫ ω, B (s + 1) ω / soeDisc r s ∂μ) atTop
      (𝓝 ((∫ ω, B 0 ω ∂μ) + ∑' i, (∫ ω, TB i ω ∂μ) / soeDisc r i)) ∧
      (0 ≤ (∫ ω, B 0 ω ∂μ) + ∑' i, (∫ ω, TB i ω ∂μ) / soeDisc r i ↔
        -(∫ ω, B 0 ω ∂μ) ≤ ∑' i, (∫ ω, TB i ω ∂μ) / soeDisc r i) := by
  have hpath : ∀ s ω, B (s + 1) ω / soeDisc r s =
      B 0 ω + ∑ i ∈ range (s + 1), TB i ω / soeDisc r i :=
    fun s ω => soe_discounted_budget_eq (B := fun s => B s ω) (TB := fun s => TB s ω) hr
      (fun s => hbud s ω) s
  have hE : ∀ s, ∫ ω, B (s + 1) ω / soeDisc r s ∂μ =
      (∫ ω, B 0 ω ∂μ) + ∑ i ∈ range (s + 1), (∫ ω, TB i ω ∂μ) / soeDisc r i := by
    intro s
    simp_rw [hpath s]
    rw [integral_add hB0 (integrable_finsetSum _ fun i _ => (hTB i).div_const _),
      integral_finsetSum _ fun i _ => (hTB i).div_const _]
    simp_rw [integral_div]
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h2 := tendsto_const_nhds (x := ∫ ω, B 0 ω ∂μ) (f := (atTop : Filter ℕ)) |>.add
    (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  exact h2.congr fun s => (hE s).symm

/-! ### First-order conditions and the scaled system (6.19) -/

/-- HM, (6.17), p. 327: GHH utility `u(C, L) = (C − θ/(1+ν) A L^{1+ν})^{1−η}/(1 − η)`. -/
noncomputable def ghhU (η θ ν A C L : ℝ) : ℝ :=
  (C - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (1 - η) / (1 - η)

/-- **The GHH partial derivatives** (HM, (6.15a)–(6.15b) with (6.17), p. 326–327): with
`X = C − θ/(1+ν)AL^{1+ν} > 0`, `u_C = X^{−η}` and `u_L = −X^{−η}θAL^ν` (`η ≠ 1`, `L > 0`,
`ν > −1`). -/
theorem soe_ghh_partials {η θ ν A C L : ℝ} (hη : η ≠ 1) (hν : 0 < 1 + ν) (hL : 0 < L)
    (hX : 0 < C - θ / (1 + ν) * A * L ^ (1 + ν)) :
    HasDerivAt (fun c => ghhU η θ ν A c L) ((C - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (-η)) C ∧
    HasDerivAt (fun l => ghhU η θ ν A C l)
      (-((C - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (-η) * θ * A * L ^ ν)) L := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  constructor
  · have hin : HasDerivAt (fun c => c - θ / (1 + ν) * A * L ^ (1 + ν)) 1 C :=
      (hasDerivAt_id C).sub_const _
    have h := (hin.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η)
    convert h using 1
    · funext c; rfl
    · rw [show 1 - η - 1 = -η by ring]; field_simp
  · have hp : HasDerivAt (fun l => l ^ (1 + ν)) ((1 + ν) * L ^ ν) L := by
      have := Real.hasDerivAt_rpow_const (p := 1 + ν) (x := L) (Or.inl hL.ne')
      rwa [show 1 + ν - 1 = ν by ring] at this
    have hin : HasDerivAt (fun l => C - θ / (1 + ν) * A * l ^ (1 + ν))
        (-(θ / (1 + ν) * A * ((1 + ν) * L ^ ν))) L := by
      simpa using (hp.const_mul (θ / (1 + ν) * A)).const_sub C
    have h := (hin.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η)
    convert h using 1
    · funext l; rfl
    · rw [show 1 - η - 1 = -η by ring]; field_simp

/-- **HM, (6.19a)**, p. 328: (6.15a) `Λ = u_C = (C − θ/(1+ν)AL^{1+ν})^{−η}` with `C = Ac` and
`λ = A^ηΛ` is `λ = (c − θ/(1+ν)L^{1+ν})^{−η}` (`A > 0`, `x = c − θ/(1+ν)L^{1+ν} > 0`). -/
theorem eq_6_19a {η θ ν A c L Λ : ℝ} (hA : 0 < A) (hx : 0 < c - θ / (1 + ν) * L ^ (1 + ν))
    (h15a : Λ = (A * c - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (-η)) :
    A ^ η * Λ = (c - θ / (1 + ν) * L ^ (1 + ν)) ^ (-η) := by
  rw [h15a, show A * c - θ / (1 + ν) * A * L ^ (1 + ν) = A * (c - θ / (1 + ν) * L ^ (1 + ν)) by
    ring, Real.mul_rpow hA.le hx.le, Real.rpow_neg hA.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hA η).ne', one_mul]

/-- **HM, (6.19b)**, p. 328, "no income effect": (6.15b),
`0 = u_L + ΛZF_{AL}(K, AL)A`, with `u_L = −Λθ AL^ν` (from (6.15a) and `soe_ghh_partials`) and
`F_{AL} = (1 − α)(K/(AL))^α`, holds iff `θL^ν = (1 − α)Zk^αL^{−α}` with `k = K/A`: the
multiplier `Λ > 0` cancels. -/
theorem eq_6_19b {α θ ν A K L Λ Z : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hΛ : 0 < Λ) :
    0 = -(Λ * θ * A * L ^ ν) + Λ * Z * ((1 - α) * (K / (A * L)) ^ α) * A ↔
      θ * L ^ ν = (1 - α) * Z * (K / A) ^ α * L ^ (-α) := by
  have hKAL : (K / (A * L)) ^ α = (K / A) ^ α * L ^ (-α) := by
    rw [show K / (A * L) = K / A * L⁻¹ by field_simp, Real.mul_rpow (div_pos hK hA).le
      (inv_pos.mpr hL).le, Real.inv_rpow hL.le, Real.rpow_neg hL.le]
  rw [hKAL]
  constructor <;> intro h
  · have : Λ * A * (θ * L ^ ν - (1 - α) * Z * (K / A) ^ α * L ^ (-α)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_pos hΛ hA).ne'
    · linarith
  · have e : Λ * θ * A * L ^ ν = Λ * A * (θ * L ^ ν) := by ring
    rw [e, h]; ring

/-- **No income effect on labour supply** (HM, p. 328): for `Z, k > 0`, `θ > 0`, `α < 1`,
`ν + α > 0`, (6.19b) `θL^ν = (1 − α)Zk^αL^{−α}` has exactly one positive solution,
`L = ((1 − α)Zk^α/θ)^{1/(ν+α)}`; it depends on `(Z, k)` alone, not on `λ`. -/
theorem soe_hours_unique {α θ ν Z k : ℝ} (hα1 : α < 1) (hθ : 0 < θ) (hνα : 0 < ν + α)
    (hZ : 0 < Z) (hk : 0 < k) (L : ℝ) (hL : 0 < L) :
    θ * L ^ ν = (1 - α) * Z * k ^ α * L ^ (-α) ↔
      L = ((1 - α) * Z * k ^ α / θ) ^ (1 / (ν + α)) := by
  have hc : 0 < (1 - α) * Z * k ^ α / θ :=
    div_pos (mul_pos (mul_pos (by linarith) hZ) (Real.rpow_pos_of_pos hk α)) hθ
  have hLa : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  have hsplit : L ^ (ν + α) = L ^ ν * L ^ α := Real.rpow_add hL ν α
  have hne : ν + α ≠ 0 := hνα.ne'
  have step : θ * L ^ ν = (1 - α) * Z * k ^ α * L ^ (-α) ↔
      L ^ (ν + α) = (1 - α) * Z * k ^ α / θ := by
    rw [Real.rpow_neg hL.le, hsplit, eq_div_iff hθ.ne']
    constructor <;> intro h
    · field_simp at h ⊢; linarith
    · field_simp; linarith
  rw [step]
  constructor <;> intro h
  · rw [← h, ← Real.rpow_mul hL.le, mul_one_div_cancel hne, Real.rpow_one]
  · rw [h, ← Real.rpow_mul hc.le, one_div_mul_cancel hne, Real.rpow_one]

/-- **HM, (6.19c)**, p. 328: with `Φ'(x) = φ₁x^{−κ}` ((6.18), Ch 5's `adj_deriv`), (6.15c)
`q = 1/Φ'(i/k)` holds iff `i = (φ₁q)^{1/κ}k` (`φ₁ > 0`, `i, k > 0`, and `κ > 0`: for `κ = 0`,
allowed by the book's `κ ∈ ℝ_{≥0} \ {1}`, (6.15c) does not determine `i`). -/
theorem eq_6_19c {φ₁ κ q i k : ℝ} (hφ : 0 < φ₁) (hκ : 0 < κ) (hq : 0 < q) (hi : 0 < i)
    (hk : 0 < k) :
    q = 1 / (φ₁ * (i / k) ^ (-κ)) ↔ i = (φ₁ * q) ^ (1 / κ) * k := by
  have hx : 0 < i / k := div_pos hi hk
  have hxk : 0 < (i / k) ^ κ := Real.rpow_pos_of_pos hx κ
  have e : 1 / (φ₁ * (i / k) ^ (-κ)) = (i / k) ^ κ / φ₁ := by
    rw [Real.rpow_neg hx.le]; field_simp
  rw [e]
  constructor <;> intro h
  · rw [h, mul_div_cancel₀ _ hφ.ne', ← Real.rpow_mul hx.le, mul_one_div_cancel hκ.ne',
      Real.rpow_one, div_mul_cancel₀ _ hk.ne']
  · have hpos : 0 < φ₁ * q := mul_pos hφ hq
    have h2 : i / k = (φ₁ * q) ^ (1 / κ) := by rw [h, mul_div_cancel_right₀ _ hk.ne']
    have h3 : φ₁ * q = (i / k) ^ κ := by
      rw [h2, ← Real.rpow_mul hpos.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
    field_simp; linarith

/-- Scaling of the stochastic discount factor (HM, (6.15d)–(6.15e) → (6.19d)–(6.19e), p. 328):
with `Λ_t = A_t^{−η}λ_t` and `A_{t+1} = aA_t`, `Λ_{t+1}/Λ_t = a^{−η}λ_{t+1}/λ_t`. -/
theorem soe_sdf_scaling {η a A lam lam' : ℝ} (ha : 0 < a) (hA : 0 < A) :
    (a * A) ^ (-η) * lam' / (A ^ (-η) * lam) = a ^ (-η) * (lam' / lam) := by
  rw [Real.mul_rpow ha.le hA.le]
  have : 0 < A ^ (-η) := Real.rpow_pos_of_pos hA _
  rcases eq_or_ne lam 0 with h | h
  · subst h; simp
  · field_simp

/-- **HM, (6.15d) → (6.19d)** and **(6.15e) → (6.19e)**, p. 328: the integrands agree state by
state. With `Λ = A^{−η}λ`, `A' = aA`, `K' = A'k'`, Cobb–Douglas `F_K(K', A'L') =
α(K'/(A'L'))^{α−1}` (6.16) and Jermann's `Φ` (6.18) with `Φ'(x) = φ₁x^{−κ}`,
`(Λ'/Λ)[Z'F_K + q'(1 − δ + Φ(x') − Φ'(x')x')] =
a^{−η}(λ'/λ)[αZ'k'^{α−1}L'^{1−α} + q'(1 − δ + Φ(x') − φ₁x'^{1−κ})]`; hence (6.15d) ⇔ (6.19d),
and likewise `(Λ'/Λ)(1 + r') = a^{−η}(λ'/λ)(1 + r')` gives (6.15e) ⇔ (6.19e). -/
theorem eq_6_19de_integrand {η α κ φ₁ φ₂ δ a A lam lam' k' L' Z' q' x' : ℝ} (ha : 0 < a)
    (hA : 0 < A) (hk' : 0 < k') (hL' : 0 < L') (hx' : 0 < x') :
    (a * A) ^ (-η) * lam' / (A ^ (-η) * lam) * (Z' * (α * (a * A * k' / (a * A * L')) ^ (α - 1)) +
        q' * (1 - δ + HM.WeightedResiduals.adjPhi φ₁ φ₂ κ x' - φ₁ * x' ^ (-κ) * x')) =
      a ^ (-η) * (lam' / lam) * (α * Z' * k' ^ (α - 1) * L' ^ (1 - α) +
        q' * (1 - δ + HM.WeightedResiduals.adjPhi φ₁ φ₂ κ x' - φ₁ * x' ^ (1 - κ))) := by
  rw [soe_sdf_scaling ha hA]
  have h1 : (a * A * k' / (a * A * L')) ^ (α - 1) = k' ^ (α - 1) * L' ^ (1 - α) := by
    rw [mul_div_mul_left _ _ (mul_pos ha hA).ne', Real.div_rpow hk'.le hL'.le,
      show 1 - α = -(α - 1) by ring, Real.rpow_neg hL'.le, div_eq_mul_inv]
  have h2 : x' ^ (-κ) * x' = x' ^ (1 - κ) := by
    rw [show 1 - κ = -κ + 1 by ring, Real.rpow_add_one hx'.ne']
  rw [h1, mul_assoc φ₁, h2]
  ring

/-- **HM, (6.19f)**, p. 328: the capital law (6.12) `K' = Φ(I/K)K + (1 − δ)K` with `K = Ak`,
`I = Ai`, `K' = aAk'` is `ak' = Φ(i/k)k + (1 − δ)k`. -/
theorem eq_6_19f {Φ : ℝ → ℝ} {δ a A k i k' : ℝ} (hA : 0 < A) :
    a * A * k' = Φ (A * i / (A * k)) * (A * k) + (1 - δ) * (A * k) ↔
      0 = a * k' - Φ (i / k) * k - (1 - δ) * k := by
  rw [mul_div_mul_left _ _ hA.ne']
  constructor <;> intro h
  · have : A * (a * k' - Φ (i / k) * k - (1 - δ) * k) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hA.ne'
    · linarith
  · have : a * k' = Φ (i / k) * k + (1 - δ) * k := by linarith
    calc a * A * k' = A * (a * k') := by ring
      _ = _ := by rw [this]; ring

/-- **HM, (6.19g)**, p. 328: the binding budget (6.13) `B' − B = Y − C − I + rB` with
`Y = ZK^α(AL)^{1−α}` (6.16), `B = Ab`, `B' = aAb'`, `K = Ak`, `C = Ac`, `I = Ai` is
`0 = ab' − Zk^αL^{1−α} − (1 + r)b + c + i`. -/
theorem eq_6_19g {α a A Z k L b b' c i r : ℝ} (hA : 0 < A) (hk : 0 < k) (hL : 0 < L) :
    a * A * b' - A * b = Z * (A * k) ^ α * (A * L) ^ (1 - α) - A * c - A * i + r * (A * b) ↔
      0 = a * b' - Z * k ^ α * L ^ (1 - α) - (1 + r) * b + c + i := by
  have hY : Z * (A * k) ^ α * (A * L) ^ (1 - α) = A * (Z * k ^ α * L ^ (1 - α)) := by
    rw [Real.mul_rpow hA.le hk.le, Real.mul_rpow hA.le hL.le]
    have : A ^ α * A ^ (1 - α) = A := by
      rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
    calc Z * (A ^ α * k ^ α) * (A ^ (1 - α) * L ^ (1 - α))
        = (A ^ α * A ^ (1 - α)) * (Z * k ^ α * L ^ (1 - α)) := by ring
      _ = _ := by rw [this]
  rw [hY]
  constructor <;> intro h
  · have : A * (a * b' - Z * k ^ α * L ^ (1 - α) - (1 + r) * b + c + i) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hA.ne'
    · linarith
  · have : a * b' = Z * k ^ α * L ^ (1 - α) + (1 + r) * b - c - i := by linarith
    calc a * A * b' - A * b = A * (a * b') - A * b := by ring
      _ = _ := by rw [this]; ring

/-! ### Calibration of (6.18) and the balanced growth path (6.20) -/

/-- HM, p. 329: with `x̄ = a + δ − 1 > 0`, `φ₁ = x̄^κ`, `φ₂ = x̄κ/(κ − 1)` (`κ ≠ 1`), adjustment
costs play no role on the balanced growth path: `Φ(x̄) = x̄`, so `i = x̄k` satisfies the scaled
capital law `ak = Φ(i/k)k + (1 − δ)k`; `q = 1/Φ'(x̄) = 1`; and the extra term in (6.19d)
vanishes, `Φ(x̄) − φ₁x̄^{1−κ} = 0` (Ch 5's `eq_5_63`, identical function (5.62)). -/
theorem soe_phi_calibration {κ a δ k : ℝ} (hκ : κ ≠ 1) (hx : 0 < a + δ - 1) (hk : k ≠ 0) :
    HM.WeightedResiduals.adjPhi ((a + δ - 1) ^ κ) (κ / (κ - 1) * (a + δ - 1)) κ (a + δ - 1) =
        a + δ - 1 ∧
      a * k = HM.WeightedResiduals.adjPhi ((a + δ - 1) ^ κ) (κ / (κ - 1) * (a + δ - 1)) κ
        ((a + δ - 1) * k / k) * k + (1 - δ) * k ∧
      1 / ((a + δ - 1) ^ κ * (a + δ - 1) ^ (-κ)) = 1 ∧
      HM.WeightedResiduals.adjPhi ((a + δ - 1) ^ κ) (κ / (κ - 1) * (a + δ - 1)) κ (a + δ - 1) -
        (a + δ - 1) ^ κ * (a + δ - 1) ^ (1 - κ) = 0 := by
  have h := (HM.WeightedResiduals.eq_5_63 (φ₁ := (a + δ - 1) ^ κ)
    (φ₂ := κ / (κ - 1) * (a + δ - 1)) hκ hx).mpr ⟨rfl, rfl⟩
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ hk, h.1]; ring
  · rw [h.2, div_one]
  · rw [h.1, ← Real.rpow_add hx, add_sub_cancel, Real.rpow_one, sub_self]

/-- **HM, (6.20a)**, p. 329: on the balanced growth path (`λ_{t+1} = λ_t = λ > 0`, `r_t = r`),
(6.19e) `λ = βa^{−η}λ(1 + r)` holds iff `r = a^η/β − 1`. -/
theorem eq_6_20a {β η a r lam : ℝ} (hβ : 0 < β) (ha : 0 < a) (hlam : 0 < lam) :
    lam = β * a ^ (-η) * (lam * (1 + r)) ↔ r = a ^ η / β - 1 := by
  have haη : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  rw [Real.rpow_neg ha.le]
  constructor <;> intro h
  · field_simp at h
    rw [eq_sub_iff_add_eq, eq_div_iff hβ.ne']
    nlinarith [h]
  · rw [h]; field_simp; ring

/-- **HM, (6.20b)**, p. 329: on the balanced growth path (`q = 1`, no adjustment cost term by
`soe_phi_calibration`), (6.19d) `1 = βa^{−η}(α(y/k) + 1 − δ)` holds iff
`y/k = (a^η − β(1 − δ))/(αβ)`. -/
theorem eq_6_20b {α β δ η a yk : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) :
    1 = β * a ^ (-η) * (α * yk + 1 * (1 - δ + 0)) ↔
      yk = (a ^ η - β * (1 - δ)) / (α * β) := by
  have haη : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  rw [Real.rpow_neg ha.le, eq_div_iff (mul_pos hα hβ).ne']
  constructor <;> intro h
  · field_simp at h; linarith
  · field_simp; linarith

/-- **HM, (6.20c)**, p. 329: on the balanced growth path (6.19g) is
`(a − (1 + r))b = y − c − i`. -/
theorem eq_6_20c {a b y r c i : ℝ} :
    0 = a * b - y - (1 + r) * b + c + i ↔ (a - (1 + r)) * b = y - c - i := by
  constructor <;> intro h <;> linarith

/-- **Indeterminacy of `b` and `c`** (HM, p. 329): given `y`, `i`, `r`, every foreign-asset level
`b` is part of a balanced growth path, with a unique consumption level
`c = y − i − (a − 1 − r)b`; for `b = 0` (the book's choice) `c = y − i`. -/
theorem soe_bgp_indeterminate (a r y i : ℝ) :
    (∀ b : ℝ, ∃! c : ℝ, (a - (1 + r)) * b = y - c - i) ∧
      ∀ c, (a - (1 + r)) * 0 = y - c - i → c = y - i := by
  refine ⟨fun b => ⟨y - i - (a - (1 + r)) * b, by ring, fun c hc => by linarith⟩,
    fun c hc => by linarith⟩

/-- **The unit root** (HM, p. 330): under perfect foresight with the constant rate
`r = a^η/β − 1` of (6.20a), (6.19e) `λ_t = βa^{−η}λ_{t+1}(1 + r)` gives `λ_{t+1}/λ_t = 1`: the
multiplier never returns to any earlier value after a shock, `λ_t = λ_0` for all `t`. -/
theorem soe_unit_root {β η a : ℝ} (hβ : 0 < β) (ha : 0 < a) {lam : ℕ → ℝ}
    (h : ∀ t, lam t = β * a ^ (-η) * (lam (t + 1) * (1 + (a ^ η / β - 1)))) :
    ∀ t, lam (t + 1) = lam t ∧ lam t = lam 0 := by
  have hk : β * a ^ (-η) * (1 + (a ^ η / β - 1)) = 1 := by
    rw [Real.rpow_neg ha.le]
    have := Real.rpow_pos_of_pos ha η
    field_simp; ring
  have hstep : ∀ t, lam (t + 1) = lam t := fun t => by
    have := h t
    calc lam (t + 1) = β * a ^ (-η) * (1 + (a ^ η / β - 1)) * lam (t + 1) := by rw [hk, one_mul]
      _ = lam t := by rw [this]; ring
  intro t
  refine ⟨hstep t, ?_⟩
  induction t with
  | zero => rfl
  | succ n ih => rw [hstep n, ih]

/-- HM, pp. 331–332: an unanticipated world-rate shock in period 1 has no impact effect through
the budget (6.19g) if the country starts with `b_1 = 0`: the equation does not involve `r_1`.
(Hours `L_1` are unchanged too, since they depend only on `(Z_1, k_1)`, `soe_hours_unique`.) -/
theorem soe_rate_shock_b_zero (a b' y c i r r' : ℝ) :
    (0 = a * b' - y - (1 + r) * 0 + c + i) ↔ (0 = a * b' - y - (1 + r') * 0 + c + i) := by
  simp

/-- **The debt-elastic interest rate** (HM, p. 334): `r_t = r + ψ(e^{b − b_t} − 1)` with
`ψ > 0` exceeds `r` iff `b_t < b` (more debt than in the long run), equals `r` iff `b_t = b`, and
is strictly decreasing in `b_t`. -/
theorem soe_debt_elastic {r ψ b : ℝ} (hψ : 0 < ψ) :
    (∀ bt, r < r + ψ * (Real.exp (b - bt) - 1) ↔ bt < b) ∧
      (∀ bt, r + ψ * (Real.exp (b - bt) - 1) = r ↔ bt = b) ∧
      StrictAnti fun bt => r + ψ * (Real.exp (b - bt) - 1) := by
  refine ⟨fun bt => ?_, fun bt => ?_, fun x y hxy => ?_⟩
  · rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hψ, sub_pos, Real.one_lt_exp_iff,
      sub_pos]
  · rw [add_eq_left, mul_eq_zero, sub_eq_zero, Real.exp_eq_one_iff, sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hψ.ne'
      · exact h.symm
    · intro h; exact Or.inr h.symm
  · have : Real.exp (b - y) < Real.exp (b - x) := Real.exp_lt_exp.mpr (by linarith)
    simp only
    nlinarith

/-- **The equation count on p. 331**: the unknowns `λ_t`, `{k_{t+s}}_{s=1}^{T−1}`,
`{b_{t+s}}_{s=1}^{T−1}`, `{q_{t+s}}_{s=0}^{T}` number `3T`, but (6.19f)–(6.19g) for `t, …, t+T−1`
and (6.19d) for `t, …, t+T` are `3T + 1` equations as printed; with (6.19d) for
`t, …, t + T − 1` the count is `3T`. -/
theorem soe_count {T : ℕ} (hT : 1 ≤ T) :
    1 + (T - 1) + (T - 1) + (T + 1) = 3 * T ∧ 2 * T + (T + 1) = 3 * T + 1 ∧
      2 * T + T = 3 * T := by
  omega

end HM.SimulationMethods
