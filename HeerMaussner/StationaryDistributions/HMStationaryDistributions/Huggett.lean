/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import HMNonlinearEquations.Secant
import HMStationaryDistributions.PrecautionaryRate

/-!
# The risk-free rate in Huggett's exchange economy

Heer and Maußner (HM), §8.5, pp. 456–463. Agents receive endowments `e ∈ {e_h, e_l}` following
a Markov chain with positive transition probabilities, trade one-period credit at price `q`
(`r = 1/q − 1`) subject to the limit `a′ ≥ ā`, and have CRRA utility. Proved here:

* the budget (8.49) `c + qa′ = a + e` as `a′ = R(a + e − c)`, `R = 1/q = 1 + r`
  (`eq_8_49_budget`);
* Walras' law for the exchange economy: asset-market clearing (8.51b), stationarity (8.52)
  and the budgets give goods-market clearing (8.51a) (`eq_8_51a_of_8_51b`);
* the risk-free rate is strictly below the time-preference rate in every stationary
  equilibrium with finitely supported distribution, `r < (1 − β)/β` (p. 463,
  `huggett_rate_lt_time_preference`, from `stationary_beta_R_lt_one`);
* the credit-limit comparative statics of Table 8.2 and Problem 8.4: if aggregate asset demand
  `A(r, ā)` is strictly increasing in `r` and nondecreasing in `ā`, the market-clearing rate is
  lower under a stricter limit (`huggett_rate_mono_limit`; the monotonicity of `A` is not
  proved in the book);
* the secant update (8.53) is the secant step (15.11) on `r ↦ A(r)` (`eq_8_53`), with local
  superlinear convergence from `HM.NonlinearEquations.eq_15_11_converges`
  (`eq_8_53_converges`);
* calibration arithmetic: the unemployment rate `0.075/0.575 ∈ (13.04%, 13.05%)`, annual
  endowment `∈ (5.29, 5.30)`, `β⁶ ∈ (0.95999, 0.96001)`, `(1 − β)/β ∈ (0.6826%, 0.6827%)`, the
  annual rate `1.006826⁶ − 1 ∈ (4.16%, 4.17%)` (`huggett_calibration`), and the prices
  `p = (1 + r)^{−1/6}` of Table 8.2 (`table_8_2_prices`).

**Corrections (numerical).** In Table 8.2 the price for `r = 1.18%` is `(1.0118)^{−1/6} ∈
(0.9980, 0.9981)`, not the printed `0.9983`, which corresponds to `r ∈ (1.02%, 1.03%)`; for
`r = 3.08%` the price `(1.0308)^{−1/6} ∈ (0.99495, 0.99500)` rounds to `0.9950`, not `0.9949`.
-/

namespace HM.StationaryDistributions

open Finset Filter Topology

/-- HM, (8.49), p. 458: the budget `c + qa′ = a + e` is `a′ = R(a + e − c)` with
`R = 1/q = 1 + r`, `r = 1/q − 1`. -/
theorem eq_8_49_budget {q a e c a' : ℝ} (hq : q ≠ 0) (h : c + a' * q = a + e) :
    a' = (1 + (1 / q - 1)) * (a + e - c) := by
  field_simp
  linarith

/-- HM, (8.51), p. 458 (Walras' law): with a finitely supported stationary distribution (8.52),
the budgets `c = a + e − qa′`, and asset-market clearing `Σ f a′ = 0` (8.51b), the goods market
clears: `Σ f c = Σ f e` (8.51a). -/
theorem eq_8_51a_of_8_51b {E : Type*} [Fintype E] {p : E → E → ℝ} {a' c : E × ℝ → ℝ}
    {e : E → ℝ} {D : Finset (E × ℝ)} {f : E × ℝ → ℝ} {q : ℝ} (hp1 : ∀ e, ∑ e', p e e' = 1)
    (hst : IsStationaryFin p a' D f) (hbud : ∀ x ∈ D, c x = x.2 + e x.1 - q * a' x)
    (hclear : ∑ x ∈ D, f x * a' x = 0) :
    ∑ x ∈ D, f x * c x = ∑ x ∈ D, f x * e x.1 := by
  have hK : ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * a' x := by
    rw [hst Prod.snd]
    refine sum_congr rfl fun x _ => ?_
    simp only [← sum_mul, hp1, one_mul]
  have e1 : ∀ x ∈ D, f x * c x = f x * x.2 + f x * e x.1 - q * (f x * a' x) := fun x hx => by
    rw [hbud x hx]; ring
  rw [sum_congr rfl e1, sum_sub_distrib, sum_add_distrib, ← mul_sum, hK, hclear]
  ring

/-- HM, p. 463: **in Huggett's economy the risk-free rate is strictly below the
time-preference rate**, `r = 1/q − 1 < (1 − β)/β`, in every stationary equilibrium with
finitely supported distribution: positive transition probabilities, `e_h ≠ e_l`, budgets
`a′ = (a + e − c)/q`, and the Euler inequality `u′(c) ≥ (β/q) E u′(c′)`. -/
theorem huggett_rate_lt_time_preference {E : Type*} [Fintype E] {p : E → E → ℝ}
    {a' c : E × ℝ → ℝ} {e : E → ℝ} {D : Finset (E × ℝ)} {f : E × ℝ → ℝ} {μ : ℝ → ℝ} {β q : ℝ}
    (hp : ∀ e e', 0 < p e e') (hp1 : ∀ e, ∑ e', p e e' = 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) (hf : ∀ x ∈ D, 0 < f x) (hD : D.Nonempty) (hst : IsStationaryFin p a' D f)
    (hbud : ∀ x ∈ D, c x + q * a' x = x.2 + e x.1)
    (hc : ∀ x ∈ D, 0 < c x) (hμ : ∀ x, 0 < x → 0 < μ x) (hinj : Set.InjOn μ (Set.Ioi 0))
    (heul : ∀ x ∈ D, β * (1 / q) * ∑ e', p x.1 e' * μ (c (e', a' x)) ≤ μ (c x))
    (he : ∃ e₁ e₂, e e₁ ≠ e e₂) :
    1 / q - 1 < (1 - β) / β := by
  have h := stationary_beta_R_lt_one (y := fun ε => e ε / q) (κ := 1 / q) hp hp1 hβ0 hβ1 hf hD
    hst (fun x hx => by
      have := hbud x hx
      field_simp
      linarith) hc hμ hinj heul (by
      obtain ⟨e₁, e₂, hne⟩ := he
      exact ⟨e₁, e₂, fun h => hne (by field_simp at h; exact h)⟩)
  have h' : β / q < 1 := by rw [show β / q = β * (1 / q) by ring]; exact h
  rw [lt_div_iff₀ hβ0, show (1 / q - 1) * β = β / q - β by ring]
  linarith

/-- HM, Table 8.2, p. 463 and Problem 8.4: if aggregate asset demand `A(r, ā)` is strictly
increasing in `r` and nondecreasing in the credit limit `ā` (a tighter limit, i.e. a higher `ā`,
reduces borrowing), the market-clearing rate `A(r*(ā), ā) = 0` is lower under the tighter
limit: `ā₁ ≤ ā₂ → r*(ā₂) ≤ r*(ā₁)`. -/
theorem huggett_rate_mono_limit {A : ℝ → ℝ → ℝ} (hr : ∀ ab, StrictMono fun r => A r ab)
    (hab : ∀ r, Monotone fun ab => A r ab) {ab₁ ab₂ r₁ r₂ : ℝ} (h12 : ab₁ ≤ ab₂)
    (h1 : A r₁ ab₁ = 0) (h2 : A r₂ ab₂ = 0) : r₂ ≤ r₁ := by
  by_contra h
  have := hr ab₂ (lt_of_not_ge h)
  have := hab r₁ h12
  simp only at *
  linarith

/-- HM, (8.53), p. 462: the update `r_{s+2} = r_{s+1} − (r_{s+1} − r_s)/(a_{s+1} − a_s)·a_{s+1}`
with `a_s = A(r_s)` is the secant step (15.11) on `A`. -/
theorem eq_8_53 (A : ℝ → ℝ) {r0 r1 : ℝ} (h : A r1 ≠ A r0) :
    r1 - (r1 - r0) / (A r1 - A r0) * A r1 = HM.NonlinearEquations.secantStep A r0 r1 :=
  (HM.NonlinearEquations.eq_15_11 A h).symm

/-- HM, (8.53), p. 462: near a market-clearing rate `r*` at which `A′` is Lipschitz and bounded
away from zero, the secant iterations converge (`HM.NonlinearEquations.eq_15_11_converges`). -/
theorem eq_8_53_converges {A A' : ℝ → ℝ} {rs ρ L m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hL0 : 0 ≤ L)
    (hd : ∀ x ∈ Metric.ball rs ρ, HasDerivAt A (A' x) x)
    (hL : ∀ u ∈ Metric.ball rs ρ, ∀ v ∈ Metric.ball rs ρ, |A' u - A' v| ≤ L * |u - v|)
    (hmin : ∀ u ∈ Metric.ball rs ρ, m ≤ |A' u|) (hroot : A rs = 0) :
    ∃ δ > 0, ∀ r : ℕ → ℝ, r 0 ∈ Metric.ball rs δ → r 1 ∈ Metric.ball rs δ → r 0 ≠ r 1 →
      (∀ s, r (s + 2) = HM.NonlinearEquations.secantStep A (r s) (r (s + 1))) →
      Tendsto r atTop (𝓝 rs) := by
  obtain ⟨δ, hδ, H⟩ := HM.NonlinearEquations.eq_15_11_converges hρ hm hL0 hd hL hmin hroot
  exact ⟨δ, hδ, fun r h0 h1 h01 hs => (H r h0 h1 h01 hs).2.2⟩

/-- If `x > 0`, `x⁶ = c` and `lo⁶ < c < hi⁶` with `hi ≥ 0`, then `lo < x < hi`. -/
theorem sixth_root_bounds {x c lo hi : ℝ} (hx : 0 < x) (hhi : 0 ≤ hi)
    (h6 : x ^ 6 = c) (h1 : lo ^ 6 < c) (h2 : c < hi ^ 6) : lo < x ∧ x < hi := by
  constructor
  · by_contra h
    have := pow_le_pow_left₀ hx.le (not_lt.1 h) 6
    linarith
  · by_contra h
    have := pow_le_pow_left₀ hhi (not_lt.1 h) 6
    linarith

/-- `((1 + r)^{−1/6})⁶ = 1/(1 + r)`. -/
theorem price_pow_six {r : ℝ} (hr : 0 < 1 + r) :
    ((1 + r) ^ (-(1 / 6) : ℝ)) ^ 6 = 1 / (1 + r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num
  rw [Real.rpow_neg_one]

/-- HM, Table 8.2, p. 463: the per-period prices `p = (1 + r)^{−1/6}` for the printed annual
rates: `−7.38% ↦ (1.0128, 1.0129)`, `1.18% ↦ (0.9980, 0.9981)` (printed `0.9983`),
`3.08% ↦ (0.99495, 0.99500)` (printed `0.9949`), `3.82% ↦ (0.9937, 0.9938)`; and the printed
`0.9983` corresponds to an annual rate `0.9983^{−6} − 1 ∈ (1.02%, 1.03%)`. -/
theorem table_8_2_prices :
    ((1.0128 : ℝ) < (1 - 0.0738) ^ (-(1 / 6) : ℝ) ∧ (1 - 0.0738 : ℝ) ^ (-(1 / 6) : ℝ) < 1.0129) ∧
    ((0.9980 : ℝ) < (1 + 0.0118) ^ (-(1 / 6) : ℝ) ∧ (1 + 0.0118 : ℝ) ^ (-(1 / 6) : ℝ) < 0.9981) ∧
    ((0.99495 : ℝ) < (1 + 0.0308) ^ (-(1 / 6) : ℝ) ∧ (1 + 0.0308 : ℝ) ^ (-(1 / 6) : ℝ) < 0.995) ∧
    ((0.9937 : ℝ) < (1 + 0.0382) ^ (-(1 / 6) : ℝ) ∧ (1 + 0.0382 : ℝ) ^ (-(1 / 6) : ℝ) < 0.9938) ∧
    (0.0102 : ℝ) < 1 / 0.9983 ^ 6 - 1 ∧ (1 : ℝ) / 0.9983 ^ 6 - 1 < 0.0103 := by
  have go : ∀ r lo hi : ℝ, 0 < 1 + r → 0 ≤ lo → 0 ≤ hi → lo ^ 6 < 1 / (1 + r) →
      1 / (1 + r) < hi ^ 6 → lo < (1 + r) ^ (-(1 / 6) : ℝ) ∧ (1 + r) ^ (-(1 / 6) : ℝ) < hi :=
    fun r lo hi hr _ hhi h1 h2 =>
      sixth_root_bounds (Real.rpow_pos_of_pos hr _) hhi (price_pow_six hr) h1 h2
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · have := go (-0.0738) 1.0128 1.0129 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rwa [← sub_eq_add_neg] at this
  · exact go 0.0118 0.9980 0.9981 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact go 0.0308 0.99495 0.995 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact go 0.0382 0.9937 0.9938 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-- HM, pp. 459 and 463, calibration arithmetic: with `π = [0.925 0.075; 0.5 0.5]` the
stationary unemployment rate is `0.075/0.575 ∈ (13.04%, 13.05%)`; average annual endowment
`6(0.5·1 + 0.075·0.1)/0.575 ∈ (5.29, 5.30)` ("`5.3`"); `β⁶ = 0.99322⁶ ∈ (0.95999, 0.96001)`;
`(1 − β)/β ∈ (0.6826%, 0.6827%)` and `1.006826⁶ − 1 ∈ (4.16%, 4.17%)`. -/
theorem huggett_calibration :
    (0.1304 : ℝ) < 0.075 / 0.575 ∧ (0.075 : ℝ) / 0.575 < 0.1305 ∧
    (5.29 : ℝ) < 6 * ((0.5 * 1 + 0.075 * 0.1) / 0.575) ∧
      (6 : ℝ) * ((0.5 * 1 + 0.075 * 0.1) / 0.575) < 5.30 ∧
    (0.95999 : ℝ) < 0.99322 ^ 6 ∧ (0.99322 : ℝ) ^ 6 < 0.96001 ∧
    (0.006826 : ℝ) < (1 - 0.99322) / 0.99322 ∧ (1 - 0.99322 : ℝ) / 0.99322 < 0.006827 ∧
    (0.0416 : ℝ) < 1.006826 ^ 6 - 1 ∧ (1.006826 : ℝ) ^ 6 - 1 < 0.0417 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end HM.StationaryDistributions
