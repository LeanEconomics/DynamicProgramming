/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dividing by `ε`: little-o remainders, the Jensen-gap estimate (4.32), the equilibrium HJB (4.33)

Bensoussan, Frehse and Yam (2013), Sections 4.2 and 4.4, pp. 20, 26–28.

The spike arguments of the chapter (p. 20 and pp. 26–28) end with "divide by `ε` and let
`ε → 0`". That step needs the remainder to be `o(ε)`. In (4.32) and the two displays after it
(pp. 27–28) the book writes `+O(ε)`; with an `O(ε)` remainder the step proves nothing.

* **The limit step** (level (a)): if `0 ≤ εa + r(ε)` for small `ε > 0` and `r(ε)/ε → 0` then
  `a ≥ 0` (`jg_nonneg_of_littleO`); the average `ε⁻¹∫_t^{t+ε} φ` tends to `φ(t)` at a point of
  right continuity (`jg_avg_littleO`); hence `0 ≤ ∫_t^{t+ε} φ + r(ε)` with `r = o(ε)` gives
  `φ(t) ≥ 0` (`jg_spike_limit`), the step on p. 20.
* **The printed `O(ε)` does not suffice** (`jg_bigO_insufficient`): `a = −1`, `r(ε) = ε` has
  `|r(ε)| ≤ ε` and `0 ≤ εa + r(ε)`, yet `a < 0`.
* **A cubic Taylor bound** (`jg_taylor3`): `F ∈ C²` with `F''` `K`-Lipschitz gives
  `|F(z + δ) − F(z) − F'(z)δ − F''(z)δ²/2| ≤ K|δ|³`.
* **The Jensen-gap estimate (4.32)** (`eq_4_32`, level (a), scalar): if `Y_ε = y + Δ_ε` with
  `EΔ_ε = O(ε)`, `Var Δ_ε = 2εc + o(ε)` and `E|Δ_ε|³ = o(ε)`, then
  `E F(Y_ε) − F(E Y_ε) = εcF''(y) + o(ε)`. With `Δ_ε = Ψ(x(t + ε), t + ε; s) − Ψ(x, t; s)` and
  `c = aΨₓ²` this is (4.32) with the corrected remainder `o(ε)`.
* **Collecting the expansions and the equilibrium HJB (4.33)** (level (b), from the book's
  expansions taken as hypotheses with `o(ε)` remainders): `jg_collect` combines
  `J_{x,t}(v̄) = E V(x(t+ε), t+ε) + ε(f + F) − gap + o(ε)`, the Itô expansion of `E V` and
  `gap = εC + o(ε)`; `eq_4_33_of_spike` then gives `0 ≤ V_t + gV_x + aV_xx + f + F − C` for every
  `v`, equality at `v̂`, so `−V_t − aV_xx = H(x, V_x) + F(x) − C` with
  `C = a(∫_t^T F''(Ψ)Ψₓ² ds + Φ''(Ψ)Ψₓ²)`: the signs of (4.33).

Departures: the state is scalar (`n = 1`), so the double sums `∑ a_{ij} ∑ F_{kl} Ψ^k_i Ψ^l_j`
are `aF''Ψₓ²`; the moment conditions are hypotheses (connecting them to the SDE is the Itô
computation of p. 27).
-/

namespace BFY.MeanFieldTypeControl

open Filter Topology MeasureTheory Set

/-- BFY, p. 20 and p. 28 [level (a)]: **dividing by `ε` with an `o(ε)` remainder**: if
`0 ≤ εa + r(ε)` for all small `ε > 0` and `r(ε)/ε → 0`, then `a ≥ 0`. -/
theorem jg_nonneg_of_littleO {a : ℝ} {r : ℝ → ℝ} (h : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ ε * a + r ε)
    (hr : Tendsto (fun ε => r ε / ε) (𝓝[>] 0) (𝓝 0)) : 0 ≤ a := by
  have h1 : Tendsto (fun ε => a + r ε / ε) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add hr
  have h2 : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ a + r ε / ε := by
    filter_upwards [h, self_mem_nhdsWithin] with ε hε hpos
    have hpos' : (0 : ℝ) < ε := hpos
    have e : a + r ε / ε = (ε * a + r ε) / ε := by field_simp
    rw [e]
    exact div_nonneg hε hpos'.le
  exact ge_of_tendsto h1 h2

/-- BFY, (4.32), p. 27 [level (a)]: **the printed `O(ε)` remainder does not suffice**: there
are `a < 0` and `r` with `|r(ε)| ≤ ε` such that `0 ≤ εa + r(ε)` for every `ε > 0`. So
"dividing by `ε` and letting `ε → 0`" (p. 28) needs the remainders of (4.32) and of the two
displays after it to be `o(ε)`, as in `jg_nonneg_of_littleO`. -/
theorem jg_bigO_insufficient :
    ∃ (a : ℝ) (r : ℝ → ℝ), a < 0 ∧ (∀ ε, |r ε| ≤ 1 * |ε|) ∧ ∀ ε > 0, 0 ≤ ε * a + r ε :=
  ⟨-1, id, by norm_num, fun ε => by simp, fun ε _ => by simp⟩

/-- BFY, p. 20 [level (a)]: **the average over a shrinking interval**: if `φ` is right
continuous at `t` and integrable on `[t, t + ε]` for small `ε`, then
`∫_t^{t+ε} φ = εφ(t) + o(ε)`. -/
theorem jg_avg_littleO {φ : ℝ → ℝ} {t : ℝ} (hφ : ContinuousWithinAt φ (Ici t) t)
    (hint : ∀ᶠ ε in 𝓝[>] 0, IntervalIntegrable φ volume t (t + ε)) :
    Tendsto (fun ε => ((∫ s in t..t + ε, φ s) - ε * φ t) / ε) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, hc⟩ := Metric.continuousWithinAt_iff.1 hφ (δ / 2) (half_pos hδ)
  filter_upwards [hint, Ioo_mem_nhdsGT hη] with ε hε hεη
  have hε0 : 0 < ε := hεη.1
  have hb : ∀ s ∈ uIoc t (t + ε), ‖φ s - φ t‖ ≤ δ / 2 := by
    intro s hs
    rw [uIoc_of_le (by linarith)] at hs
    have hs1 : s ∈ Ici t := le_of_lt hs.1
    have hd : dist s t < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, hεη.2]
    exact (le_of_lt (hc hs1 hd))
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub hε intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, add_sub_cancel_left, abs_of_pos hε0] at hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hε0, div_lt_iff₀ hε0]
  rw [Real.norm_eq_abs] at hn
  have : δ / 2 * ε < δ * ε := by nlinarith
  linarith

/-- BFY, p. 20 [level (a)]: **the spike limit**: if `0 ≤ ∫_t^{t+ε} φ + r(ε)` for small `ε > 0`
with `r(ε) = o(ε)`, and `φ` is right continuous at `t` (and locally integrable), then
`φ(t) ≥ 0`: "dividing by `ε` and letting `ε` go to `0`". -/
theorem jg_spike_limit {φ r : ℝ → ℝ} {t : ℝ} (hφ : ContinuousWithinAt φ (Ici t) t)
    (hint : ∀ᶠ ε in 𝓝[>] 0, IntervalIntegrable φ volume t (t + ε))
    (h : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ (∫ s in t..t + ε, φ s) + r ε)
    (hr : Tendsto (fun ε => r ε / ε) (𝓝[>] 0) (𝓝 0)) : 0 ≤ φ t := by
  refine jg_nonneg_of_littleO (r := fun ε => (∫ s in t..t + ε, φ s) - ε * φ t + r ε) ?_ ?_
  · filter_upwards [h] with ε hε
    linarith
  · have h2 := (jg_avg_littleO hφ hint).add hr
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := ne_of_gt hε
    field_simp

/-- **A cubic Taylor bound**: if `F' = DF`, `F'' = DF'` and `F''` is `K`-Lipschitz, then
`|F(z + δ) − F(z) − F'(z)δ − F''(z)δ²/2| ≤ K|δ|³`. -/
theorem jg_taylor3 {F F' F'' : ℝ → ℝ} {K : ℝ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (F'' z) z) (hK : ∀ a b, |F'' a - F'' b| ≤ K * |a - b|)
    (z δ : ℝ) : |F (z + δ) - F z - F' z * δ - F'' z * δ ^ 2 / 2| ≤ K * |δ| ^ 3 := by
  have hK0 : 0 ≤ K := by
    have h := hK 1 0
    norm_num at h
    exact (abs_nonneg _).trans h
  set S := uIcc (0 : ℝ) δ with hS
  have hSc : Convex ℝ S := convex_uIcc 0 δ
  have h0S : (0 : ℝ) ∈ S := left_mem_uIcc
  have hδS : δ ∈ S := right_mem_uIcc
  have habs : ∀ s ∈ S, |s| ≤ |δ| := by
    intro s hs
    rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
      exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
  -- first derivative remainder `g₁(s) = F'(z + s) − F'(z) − F''(z)s`
  set g₁ : ℝ → ℝ := fun s => F' (z + s) - F' z - F'' z * s with hg₁
  have hg₁d : ∀ s, HasDerivAt g₁ (F'' (z + s) - F'' z) s := by
    intro s
    have h1 := HasDerivAt.comp_const_add z s (hF' (z + s))
    exact ((h1.sub_const (F' z)).sub ((hasDerivAt_id s).const_mul (F'' z))).congr_deriv
      (by ring)
  have hg₁b : ∀ s ∈ S, |g₁ s| ≤ K * |δ| * |δ| := by
    intro s hs
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g₁)
      (fun x _ => (hg₁d x).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs]
        have := hK (z + x) z
        rw [add_sub_cancel_left] at this
        exact this.trans (mul_le_mul_of_nonneg_left (habs x hx) hK0)) hSc h0S hs
    have hg0 : g₁ 0 = 0 := by simp [hg₁]
    rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (habs s hs) (by positivity))
  -- the remainder `g(s) = F(z + s) − F(z) − F'(z)s − F''(z)s²/2`
  set g : ℝ → ℝ := fun s => F (z + s) - F z - F' z * s - F'' z * s ^ 2 / 2 with hg
  have hgd : ∀ s, HasDerivAt g (g₁ s) s := by
    intro s
    have h1 := HasDerivAt.comp_const_add z s (hF (z + s))
    exact (((h1.sub_const (F z)).sub ((hasDerivAt_id s).const_mul (F' z))).sub
      (((hasDerivAt_pow 2 s).const_mul (F'' z)).div_const 2)).congr_deriv (by
        simp only [hg₁]
        push_cast
        ring)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (fun x _ => (hgd x).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_eq_abs]; exact hg₁b x hx) hSc h0S hδS
  have hg0 : g 0 = 0 := by simp [hg]
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h
  calc _ ≤ K * |δ| * |δ| * |δ| := h
    _ = K * |δ| ^ 3 := by ring

/-- BFY, (4.32), p. 27 [level (a)]: **the Jensen-gap estimate**, with the remainder `o(ε)`
(corrected from `O(ε)`). Let `P` be a probability measure, `F ∈ C²` with `F''` Lipschitz, and
`Y_ε = y + Δ_ε` with `E Δ_ε = O(ε)`, `E Δ_ε² − (E Δ_ε)² = 2εc + o(ε)` and `E|Δ_ε|³ = o(ε)`.
Then `E F(Y_ε) − F(E Y_ε) = εcF''(y) + o(ε)`. For `Δ_ε = Ψ(x(t+ε), t+ε; s) − Ψ(x, t; s)` the
variance is `2εaΨₓ² + o(ε)` and this is (4.32): `εaF''(Ψ)Ψₓ² + o(ε)`. -/
theorem eq_4_32 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F F' F'' : ℝ → ℝ} {K : ℝ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (F'' z) z) (hK : ∀ a b, |F'' a - F'' b| ≤ K * |a - b|)
    {Y : ℝ → Ω → ℝ} {y c C : ℝ}
    (hY : ∀ᶠ ε in 𝓝[>] 0, Integrable (Y ε) P ∧ Integrable (fun ω => (Y ε ω - y) ^ 2) P ∧
      Integrable (fun ω => |Y ε ω - y| ^ 3) P ∧ Integrable (fun ω => F (Y ε ω)) P)
    (hmean : ∀ᶠ ε in 𝓝[>] 0, |(∫ ω, Y ε ω ∂P) - y| ≤ C * ε)
    (hvar : Tendsto (fun ε => ((∫ ω, (Y ε ω - y) ^ 2 ∂P) - ((∫ ω, Y ε ω ∂P) - y) ^ 2
      - 2 * ε * c) / ε) (𝓝[>] 0) (𝓝 0))
    (h3 : Tendsto (fun ε => (∫ ω, |Y ε ω - y| ^ 3 ∂P) / ε) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => ((∫ ω, F (Y ε ω) ∂P) - F (∫ ω, Y ε ω ∂P) - ε * c * F'' y) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hK0 : 0 ≤ K := by
    have h := hK 1 0
    norm_num at h
    exact (abs_nonneg _).trans h
  -- the three remainders
  set R1 : ℝ → ℝ := fun ε => (∫ ω, F (Y ε ω) ∂P) - F y - F' y * ((∫ ω, Y ε ω ∂P) - y)
    - F'' y * (∫ ω, (Y ε ω - y) ^ 2 ∂P) / 2 with hR1
  set R2 : ℝ → ℝ := fun ε => F (∫ ω, Y ε ω ∂P) - F y - F' y * ((∫ ω, Y ε ω ∂P) - y)
    - F'' y * ((∫ ω, Y ε ω ∂P) - y) ^ 2 / 2 with hR2
  have hsplit : ∀ ε, ((∫ ω, F (Y ε ω) ∂P) - F (∫ ω, Y ε ω ∂P) - ε * c * F'' y) / ε =
      F'' y / 2 * (((∫ ω, (Y ε ω - y) ^ 2 ∂P) - ((∫ ω, Y ε ω ∂P) - y) ^ 2 - 2 * ε * c) / ε)
      + R1 ε / ε - R2 ε / ε := by
    intro ε
    simp only [hR1, hR2]
    ring
  -- `R1 = E[F(Y) − F(y) − F'(y)Δ − F''(y)Δ²/2]`, bounded by `K E|Δ|³`
  have hR1b : ∀ᶠ ε in 𝓝[>] 0, ‖R1 ε / ε‖ ≤ K * ((∫ ω, |Y ε ω - y| ^ 3 ∂P) / ε) := by
    filter_upwards [hY, self_mem_nhdsWithin] with ε ⟨hY1, hY2, hY3, hYF⟩ hε
    have hε0 : (0 : ℝ) < ε := hε
    have hΔ : Integrable (fun ω => Y ε ω - y) P := hY1.sub (integrable_const y)
    have heq : R1 ε = ∫ ω, (F (Y ε ω) - F y - F' y * (Y ε ω - y)
        - F'' y * (Y ε ω - y) ^ 2 / 2) ∂P := by
      have i1 : Integrable (fun ω => F (Y ε ω) - F y) P := hYF.sub (integrable_const _)
      have i2 : Integrable (fun ω => F (Y ε ω) - F y - F' y * (Y ε ω - y)) P :=
        i1.sub (hΔ.const_mul _)
      have i3 : Integrable (fun ω => F'' y * (Y ε ω - y) ^ 2 / 2) P :=
        (hY2.const_mul _).div_const _
      rw [integral_sub i2 i3, integral_sub i1 (hΔ.const_mul _),
        integral_sub hYF (integrable_const _), integral_const_mul, integral_div,
        integral_const_mul, integral_sub hY1 (integrable_const _), integral_const,
        integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul, hR1]
    have hb : ‖R1 ε‖ ≤ K * ∫ ω, |Y ε ω - y| ^ 3 ∂P := by
      rw [heq, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hY3.const_mul K) (ae_of_all _ fun ω => ?_)
      have h := jg_taylor3 hF hF' hK y (Y ε ω - y)
      rw [add_sub_cancel] at h
      rw [Real.norm_eq_abs]
      exact h
    rw [norm_div, Real.norm_eq_abs (ε), abs_of_pos hε0, mul_div_assoc']
    exact div_le_div_of_nonneg_right hb hε0.le
  -- `|R2| ≤ K |EΔ|³ ≤ K C³ ε³`
  have hR2b : ∀ᶠ ε in 𝓝[>] 0, ‖R2 ε / ε‖ ≤ K * |C| ^ 3 * ε ^ 2 := by
    filter_upwards [hmean, self_mem_nhdsWithin] with ε hm hε
    have hε0 : (0 : ℝ) < ε := hε
    have h := jg_taylor3 hF hF' hK y ((∫ ω, Y ε ω ∂P) - y)
    rw [add_sub_cancel] at h
    have hm' : |(∫ ω, Y ε ω ∂P) - y| ≤ |C| * ε :=
      hm.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hε0.le)
    have hp : |(∫ ω, Y ε ω ∂P) - y| ^ 3 ≤ (|C| * ε) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hm' 3
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε0, div_le_iff₀ hε0]
    calc |R2 ε| ≤ K * |(∫ ω, Y ε ω ∂P) - y| ^ 3 := h
      _ ≤ K * (|C| * ε) ^ 3 := mul_le_mul_of_nonneg_left hp hK0
      _ = K * |C| ^ 3 * ε ^ 2 * ε := by ring
  have hlim1 : Tendsto (fun ε => R1 ε / ε) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' hR1b ?_
    simpa using h3.const_mul K
  have hlim2 : Tendsto (fun ε => R2 ε / ε) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' hR2b ?_
    have hc : Continuous fun ε : ℝ => K * |C| ^ 3 * ε ^ 2 := by fun_prop
    have := hc.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have h := ((hvar.const_mul (F'' y / 2)).add hlim1).sub hlim2
  simp only [mul_zero, add_zero, sub_zero] at h
  exact h.congr fun ε => (hsplit ε).symm

/-- BFY, pp. 27–28 [level (b)]: **collecting the expansions** (with `o(ε)` remainders). If
`J_{x,t}(v̄_ε) = E V(x(t+ε), t+ε) + ε(f(x, v) + F(x)) − gap(ε) + o(ε)`, the Itô expansion
`E V(x(t+ε), t+ε) = V + ε(V_t + g(x, v)V_x + aV_xx) + o(ε)` holds, and (by `eq_4_32`)
`gap(ε) = εC + o(ε)`, then
`J_{x,t}(v̄_ε) − V = ε(V_t + gV_x + aV_xx + f + F − C) + o(ε)`. -/
theorem jg_collect {J EV gap : ℝ → ℝ} {V Vt Vx Vxx a g f Fx C : ℝ}
    (hJ : Tendsto (fun ε => (J ε - (EV ε + ε * (f + Fx) - gap ε)) / ε) (𝓝[>] 0) (𝓝 0))
    (hEV : Tendsto (fun ε => (EV ε - V - ε * (Vt + g * Vx + a * Vxx)) / ε) (𝓝[>] 0) (𝓝 0))
    (hgap : Tendsto (fun ε => (gap ε - ε * C) / ε) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => (J ε - V - ε * (Vt + g * Vx + a * Vxx + f + Fx - C)) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (hJ.add hEV).sub hgap
  simp only [add_zero, sub_zero] at h
  refine h.congr fun ε => ?_
  ring

/-- BFY, (4.33), p. 28 [level (b)]: **the equilibrium HJB equation from spike optimality**. Let
`D_v(ε) = J_{x,t}(v̄_ε) − V(x, t)` for the spike `v̄_ε` (equal to `v` on `(t, t + ε)`). If
`D_v(ε) ≥ 0` for small `ε` (spike optimality of `v̂`), `D_v(ε) = εℓ(v) + o(ε)` with
`ℓ(v) = V_t + g(v)V_x + aV_xx + f(v) + F(x) − C` (`jg_collect`), and `D_{v̂} = 0`, then `v̂`
minimises `f + V_x g` and `−V_t − aV_xx = H(x, V_x) + F(x) − C`, `H = inf_v (f + V_x g)`, where
`C = a(∫_t^T F''(Ψ)Ψₓ² ds + Φ''(Ψ)Ψₓ²)`: the signs of (4.33). -/
theorem eq_4_33_of_spike {W : Type*} {f g : W → ℝ} {vh : W} {Vt Vx Vxx a Fx C : ℝ}
    {D : W → ℝ → ℝ} (hD : ∀ v, ∀ᶠ ε in 𝓝[>] 0, 0 ≤ D v ε)
    (hexp : ∀ v, Tendsto (fun ε => (D v ε - ε * (Vt + g v * Vx + a * Vxx + f v + Fx - C)) / ε)
      (𝓝[>] 0) (𝓝 0))
    (hvh : ∀ᶠ ε in 𝓝[>] 0, D vh ε = 0) :
    (∀ v, f vh + Vx * g vh ≤ f v + Vx * g v) ∧
      -Vt - a * Vxx = (⨅ v, f v + Vx * g v) + Fx - C := by
  -- `ℓ(v) ≥ 0` for every `v`
  have hge : ∀ v, 0 ≤ Vt + g v * Vx + a * Vxx + f v + Fx - C := by
    intro v
    refine jg_nonneg_of_littleO (r := fun ε => D v ε - ε * (Vt + g v * Vx + a * Vxx + f v
      + Fx - C)) ?_ (hexp v)
    filter_upwards [hD v] with ε hε
    linarith
  -- `ℓ(v̂) ≤ 0`
  have hle : Vt + g vh * Vx + a * Vxx + f vh + Fx - C ≤ 0 := by
    have h := jg_nonneg_of_littleO (a := -(Vt + g vh * Vx + a * Vxx + f vh + Fx - C))
      (r := fun ε => -(D vh ε - ε * (Vt + g vh * Vx + a * Vxx + f vh + Fx - C))) (by
        filter_upwards [hvh] with ε hε
        rw [hε]
        linarith) (by
          have h := (hexp vh).neg
          rw [neg_zero] at h
          refine h.congr fun ε => ?_
          ring)
    linarith
  have hmin : ∀ v, f vh + Vx * g vh ≤ f v + Vx * g v := by
    intro v
    have := hge v
    linarith
  refine ⟨hmin, ?_⟩
  have hinf : ⨅ v, f v + Vx * g v = f vh + Vx * g vh :=
    IsLeast.csInf_eq ⟨⟨vh, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩
  rw [hinf]
  have := hge vh
  linarith

end BFY.MeanFieldTypeControl
