/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

/-!
# The elementary 60-period OLG model

Heer and Maußner (HM), §10.2.1–10.2.2, pp. 545–551, and Example 10.4.1, pp. 580–581.

* Factor prices (10.9a)–(10.9b) are the marginal products of `Y = K^α L^{1−α}`
  (`eq_10_9a`, `eq_10_9b`), and Euler's theorem `Y = wL + (r + δ)K` holds (`elem_euler_theorem`);
  footnote 52: `r` and `w` are strictly monotone in `k = K/L` (`fn52_rate_strictAnti`,
  `fn52_wage_strictMono`).
* Government (10.10) with the replacement rate `repl = pen/((1 − τ)w l̄)` and `L = (T^W/T) l̄`
  gives the closed form `τ = T^R·repl/(T^W + T^R·repl)`, independent of prices
  (`eq_10_10_tax_closed_form`); hence `τ = 3/23 ≈ 13.04%` for `repl = 0.3` in both the
  60-period and the 6-period model and `τ = 1/11 ≈ 9.09%` for `repl = 0.2`, as printed on
  pp. 555 and 582 (`elem_tax_benchmark`, `elem_tax_six_period_new`).
* Walras' law: the household budgets (10.3)–(10.4), aggregation (10.12), the balanced budget
  (10.10) and the factor prices (10.9) imply goods-market clearing (10.13)
  (`eq_10_13_walras`), in every period, hence also along a transition.
* p. 551: with two employment states per year there are `2⁴⁰ ≈ 1.1·10¹²` employment histories at
  age 40 (`elem_history_count`).
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.8), p. 547: Cobb–Douglas output `Y = K^α L^{1−α}`. -/
noncomputable def cdOutput (α K L : ℝ) : ℝ := K ^ α * L ^ (1 - α)

/-- HM, (10.9a), p. 548: the wage `w = (1 − α)K^α L^{−α}`. -/
noncomputable def cdWage (α K L : ℝ) : ℝ := (1 - α) * K ^ α * L ^ (-α)

/-- HM, (10.9b), p. 548: the interest rate `r = αK^{α−1}L^{1−α} − δ`. -/
noncomputable def cdRate (α δ K L : ℝ) : ℝ := α * K ^ (α - 1) * L ^ (1 - α) - δ

/-- HM, (10.9a), p. 548: the wage is the marginal product of labour. -/
theorem eq_10_9a {α K L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun L' => cdOutput α K L') (cdWage α K L) L := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul (K ^ α)
  refine h.congr_deriv ?_
  unfold cdWage
  rw [show 1 - α - 1 = -α by ring]
  ring

/-- HM, (10.9b), p. 548: the rental rate `r + δ` is the marginal product of capital. -/
theorem eq_10_9b {α δ K L : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K' => cdOutput α K' L) (cdRate α δ K L + δ) K := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).mul_const (L ^ (1 - α))
  refine h.congr_deriv ?_
  unfold cdRate
  ring

/-- HM, p. 618 (Euler's theorem, used in Appendix A.10) for (10.8)–(10.9):
`Y = wL + (r + δ)K`. -/
theorem elem_euler_theorem {α δ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    cdOutput α K L = cdWage α K L * L + (cdRate α δ K L + δ) * K := by
  unfold cdOutput cdWage cdRate
  have h1 : L ^ (-α) * L = L ^ (1 - α) := by
    rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one hL.ne']
  have h2 : K ^ (α - 1) * K = K ^ α := by
    rw [← Real.rpow_add_one hK.ne']
    ring_nf
  linear_combination -(1 - α) * K ^ α * h1 - α * L ^ (1 - α) * h2

/-- HM, footnote 52, p. 612: with `k = K/L`, `r = αk^{α−1} − δ` (prices depend on the ratio). -/
theorem fn52_rate_ratio {α δ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    cdRate α δ K L = α * (K / L) ^ (α - 1) - δ := by
  unfold cdRate
  rw [Real.div_rpow hK.le hL.le, show 1 - α = -(α - 1) by ring, Real.rpow_neg hL.le]
  field_simp

/-- HM, footnote 52, p. 612: `w = (1 − α)k^α` with `k = K/L`. -/
theorem fn52_wage_ratio {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    cdWage α K L = (1 - α) * (K / L) ^ α := by
  unfold cdWage
  rw [Real.div_rpow hK.le hL.le, Real.rpow_neg hL.le]
  field_simp

/-- HM, footnote 52, p. 612: for `0 < α < 1`, `r = αk^{α−1} − δ` is strictly decreasing in
`k > 0`. -/
theorem fn52_rate_strictAnti {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun k : ℝ => α * k ^ (α - 1) - δ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only
  have := Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.1 hx) hxy (by linarith : α - 1 < 0)
  nlinarith

/-- HM, footnote 52, p. 612: for `0 < α < 1`, `w = (1 − α)k^α` is strictly increasing in `k ≥ 0`. -/
theorem fn52_wage_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (fun k : ℝ => (1 - α) * k ^ α) (Set.Ici 0) := by
  intro x hx y _ hxy
  simp only
  have := Real.rpow_lt_rpow (Set.mem_Ici.1 hx) hxy hα0
  nlinarith

/-- HM, (10.10), p. 548, with the replacement rate of p. 549: if `τwL = (T^R/T)pen`,
`pen = repl·(1 − τ)w l̄` and `L = (T^W/T) l̄` (workers supply `l̄` on average), then
`τ = T^R·repl/(T^W + T^R·repl)`, whatever the wage. -/
theorem eq_10_10_tax_closed_form {T TW TR repl τ w lbar L pen : ℝ} (hT : 0 < T) (hw : 0 < w)
    (hl : 0 < lbar) (hTW : 0 < TW) (hTR : 0 ≤ TR) (hrepl : 0 ≤ repl)
    (hgov : τ * w * L = TR / T * pen) (hpen : pen = repl * (1 - τ) * w * lbar)
    (hL : L = TW / T * lbar) : τ = TR * repl / (TW + TR * repl) := by
  have hd : 0 < TW + TR * repl := by positivity
  rw [eq_div_iff hd.ne']
  rw [hpen, hL] at hgov
  have key : (τ * (TW + TR * repl) - TR * repl) * (w * lbar)
      = T * (τ * w * (TW / T * lbar) - TR / T * (repl * (1 - τ) * w * lbar)) := by
    field_simp
    ring
  rw [hgov, sub_self, mul_zero] at key
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · exfalso
    have : 0 < w * lbar := by positivity
    linarith

/-- HM, pp. 555 and 582: the closed form gives `τ = 3/23 ∈ (13.04%, 13.05%)` for `repl = 0.3`
with `T^W = 40, T^R = 20` (60 periods) and with `T^W = 4, T^R = 2` (Example 10.4.1). -/
theorem elem_tax_benchmark :
    (20 : ℝ) * 0.3 / (40 + 20 * 0.3) = 3 / 23 ∧ (2 : ℝ) * 0.3 / (4 + 2 * 0.3) = 3 / 23 ∧
      (0.1304 : ℝ) < 3 / 23 ∧ (3 : ℝ) / 23 < 0.1305 := by
  norm_num

/-- HM, p. 582: in Example 10.4.1 the new replacement rate `0.2` gives `τ = 1/11 ≈ 9.09%`. -/
theorem elem_tax_six_period_new :
    (2 : ℝ) * 0.2 / (4 + 2 * 0.2) = 1 / 11 ∧ (0.0909 : ℝ) < 1 / 11 ∧ (1 : ℝ) / 11 < 0.0910 := by
  norm_num

/-- The household budget (10.3)–(10.4), p. 546: income `y^s` of (10.5) is the net wage
`(1 − τ)wl^s` for workers `s ≤ T^W` and the pension for retirees; `k^{s+1} = (1 + r)k^s + y − c`. -/
noncomputable def elemIncome (TW : ℕ) (τ w pen : ℝ) (l : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s ≤ TW then (1 - τ) * w * l s else pen

/-- Sum of the non-capital incomes of (10.5): `Σ_{s=1}^T y^s = (1 − τ)wΣ_{s ≤ T^W} l^s +
(T − T^W)pen`. -/
theorem elem_income_sum {T TW : ℕ} (h : TW ≤ T) (τ w pen : ℝ) (l : ℕ → ℝ) :
    ∑ s ∈ range T, elemIncome TW τ w pen l (s + 1)
      = (1 - τ) * w * ∑ s ∈ range TW, l (s + 1) + ((T : ℝ) - TW) * pen := by
  rw [← Finset.sum_range_add_sum_Ico _ h, Finset.mul_sum]
  have h1 : ∑ s ∈ range TW, elemIncome TW τ w pen l (s + 1)
      = ∑ s ∈ range TW, (1 - τ) * w * l (s + 1) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have : s + 1 ≤ TW := Finset.mem_range.1 hs
    simp [elemIncome, this]
  have h2 : ∑ s ∈ Ico TW T, elemIncome TW τ w pen l (s + 1) = ∑ _s ∈ Ico TW T, pen := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have : ¬ s + 1 ≤ TW := by
      have := (Finset.mem_Ico.1 hs).1
      omega
    simp [elemIncome, this]
  rw [h1, h2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h]

/-- HM, (10.13), p. 549 (Walras' law): if every cohort `s = 1, …, T` of mass `1/T` satisfies its
budget (10.3)–(10.4), `k^{s+1}_{t+1} = (1 + r)k^s + y^s − c^s` (`kn s = k^{s+1}_{t+1}`, with
`kn T = k^{T+1} = 0` and `k^1_{t+1} = 0` folded into the aggregate `K'`), aggregates are (10.12),
the pension budget (10.10) balances and prices are (10.9), then the goods market clears:
`K^α L^{1−α} = Σ c^s/T + K_{t+1} − (1 − δ)K_t`. Nothing here uses a steady state, so the same holds
in every period of a transition. -/
theorem eq_10_13_walras {T TW : ℕ} (hTW : TW ≤ T) (hT : 0 < T) {α δ τ pen K L K' : ℝ}
    {k kn l c : ℕ → ℝ} (hK0 : 0 < K) (hL0 : 0 < L)
    (hbud : ∀ s ∈ range T, kn (s + 1) =
      (1 + cdRate α δ K L) * k (s + 1) + elemIncome TW τ (cdWage α K L) pen l (s + 1) - c (s + 1))
    (hL : L = ∑ s ∈ range TW, l (s + 1) / T) (hK : K = ∑ s ∈ range T, k (s + 1) / T)
    (hK' : K' = ∑ s ∈ range T, kn (s + 1) / T)
    (hgov : τ * cdWage α K L * L = ((T : ℝ) - TW) / T * pen) :
    cdOutput α K L = ∑ s ∈ range T, c (s + 1) / T + K' - (1 - δ) * K := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : ∑ s ∈ range T, kn (s + 1) = (1 + cdRate α δ K L) * ∑ s ∈ range T, k (s + 1)
      + ∑ s ∈ range T, elemIncome TW τ (cdWage α K L) pen l (s + 1)
      - ∑ s ∈ range T, c (s + 1) := by
    rw [Finset.sum_congr rfl hbud, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [elem_income_sum hTW] at hsum
  rw [← Finset.sum_div] at hL hK hK'
  rw [← Finset.sum_div, elem_euler_theorem (δ := δ) hK0 hL0]
  have hLs : ∑ s ∈ range TW, l (s + 1) = L * T := by rw [hL]; field_simp
  have hKs : ∑ s ∈ range T, k (s + 1) = K * T := by rw [hK]; field_simp
  rw [hLs, hKs] at hsum
  rw [hK', hsum]
  have hpen : ((T : ℝ) - TW) * pen = τ * cdWage α K L * L * T := by
    rw [hgov]; field_simp
  rw [hpen]
  field_simp
  ring

/-- HM, p. 551: with employment or unemployment in each of the first 40 years there are `2⁴⁰`
employment histories, `2⁴⁰ = 1 099 511 627 776 ≈ 1.1·10¹²`. -/
theorem elem_history_count :
    Fintype.card (Fin 40 → Bool) = 2 ^ 40 ∧ (2 : ℕ) ^ 40 = 1099511627776 := by
  refine ⟨?_, by norm_num⟩
  simp

end HM.OLGPerfectForesight
