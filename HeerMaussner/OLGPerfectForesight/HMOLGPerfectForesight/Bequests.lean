/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Accidental bequests (Appendix A.10)

Heer and Maußner (HM), Appendix A.10, pp. 618–619, and (10.29), p. 567.

Stationary variables at `t` (ages `s = 1, …, T`, shares `μ^s`): each household's stationary budget
(10.36),
`(1 + τ^c)c̃^s = x̃^s + (1 + (1 − τ^k)(r − δ))k̃^s + R^b b̃^s + t̃r − (1 + g_A)(k̃′^s + b̃′^s)`
with `k̃′^s = k̃^{s+1}_{t+1}`, the pension budget (10.39), Euler's theorem `Ỹ = wL̃ + rK̃`,
goods-market
clearing (10.40) and the government budget (10.38) imply
`(1 + g_A)(1 + n)(K̃_{t+1} + B̃_{t+1}) + B̃eq = (1 + g_A)Σ_s μ^s(k̃′^s + b̃′^s)`
(`appendix_10_aggregate_identity`). With `μ^{s+1}_{t+1} = φ^sμ^s_t/(1 + n)` and newborns holding no
assets, `(1 + n)(K̃_{t+1} + B̃_{t+1}) = Σ_s φ^sμ^s(k̃′^s + b̃′^s)` (`appendix_10_next_assets`), so

  `B̃eq = (1 + g_A) Σ_{s<T} μ^s(1 − φ^s)(k̃^{s+1}_{t+1} + b̃^{s+1}_{t+1})` (`appendix_10_bequests`),

the stationary form of (10.29) (`eq_10_29_stationary`). The book's derivation is correct.
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.21) and (10.31b), p. 563: weighted non-capital income. With
`x̃^s = (1 − τ^l − τ^p)wȳ^s l^s` for `s ≤ T^W` and `p̃en` after,
`Σ_s μ^s x̃^s = (1 − τ^l − τ^p)wL̃ +
Σ_{s>T^W} μ^s p̃en` where `L̃ = Σ_{s≤T^W} μ^s ȳ^s l^s`. -/
theorem appendix_10_income_sum {T TW : ℕ} (h : TW ≤ T) (τ w pen : ℝ) (μ yl : ℕ → ℝ) :
    ∑ s ∈ range T, μ (s + 1) * (if s + 1 ≤ TW then τ * w * yl (s + 1) else pen)
      = τ * w * ∑ s ∈ range TW, μ (s + 1) * yl (s + 1) + ∑ s ∈ Ico TW T, μ (s + 1) * pen := by
  rw [← Finset.sum_range_add_sum_Ico _ h, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have : s + 1 ≤ TW := Finset.mem_range.1 hs
    simp only [this, ite_true]
    ring
  · refine Finset.sum_congr rfl fun s hs => ?_
    have : ¬ s + 1 ≤ TW := by
      have := (Finset.mem_Ico.1 hs).1
      omega
    simp only [this, ite_false]

/-- HM, Appendix A.10, pp. 618–619: summing the stationary budgets (10.36) weighted by `μ^s`, and
using the pension budget (10.39), Euler's theorem, goods-market clearing (10.40) and the
government budget (10.38) with taxes (10.30),
`(1 + g_A)(1 + n)(K̃′ + B̃′) + B̃eq = (1 + g_A)Σ_s μ^s(k̃′^s + b̃′^s)`. -/
theorem appendix_10_aggregate_identity {T TW : ℕ} (hTW : TW ≤ T)
    {τc τl τp τk w r δ Rb tr g n pen Ct Lt Kt Bt Kt' Bt' Yt Gt Tt Beq : ℝ}
    {μ c k b kn bn yl : ℕ → ℝ} (hμ : ∑ s ∈ range T, μ (s + 1) = 1)
    (hbud : ∀ s ∈ range T, (1 + τc) * c (s + 1) =
      (if s + 1 ≤ TW then (1 - τl - τp) * w * yl (s + 1) else pen)
      + (1 + (1 - τk) * (r - δ)) * k (s + 1) + Rb * b (s + 1) + tr
      - (1 + g) * (kn (s + 1) + bn (s + 1)))
    (hC : Ct = ∑ s ∈ range T, μ (s + 1) * c (s + 1))
    (hL : Lt = ∑ s ∈ range TW, μ (s + 1) * yl (s + 1))
    (hK : Kt = ∑ s ∈ range T, μ (s + 1) * k (s + 1))
    (hB : Bt = ∑ s ∈ range T, μ (s + 1) * b (s + 1))
    (hss : τp * w * Lt = ∑ s ∈ Ico TW T, μ (s + 1) * pen)
    (heuler : Yt = w * Lt + r * Kt)
    (hgoods : Yt = Ct + Gt + (1 + g) * (1 + n) * Kt' - (1 - δ) * Kt)
    (htax : Tt = τc * Ct + τl * w * Lt + τk * (r - δ) * Kt)
    (hgov : Gt + tr + Rb * Bt = (1 + g) * (1 + n) * Bt' + Tt + Beq) :
    (1 + g) * (1 + n) * (Kt' + Bt') + Beq
      = (1 + g) * ∑ s ∈ range T, μ (s + 1) * (kn (s + 1) + bn (s + 1)) := by
  have hsum : (1 + τc) * Ct = (1 - τl - τp) * w * Lt + ∑ s ∈ Ico TW T, μ (s + 1) * pen
      + (1 + (1 - τk) * (r - δ)) * Kt + Rb * Bt + tr
      - (1 + g) * ∑ s ∈ range T, μ (s + 1) * (kn (s + 1) + bn (s + 1)) := by
    have e : ∀ s ∈ range T, μ (s + 1) * ((1 + τc) * c (s + 1)) =
        μ (s + 1) * (if s + 1 ≤ TW then (1 - τl - τp) * w * yl (s + 1) else pen)
        + (1 + (1 - τk) * (r - δ)) * (μ (s + 1) * k (s + 1)) + Rb * (μ (s + 1) * b (s + 1))
        + tr * μ (s + 1) - (1 + g) * (μ (s + 1) * (kn (s + 1) + bn (s + 1))) := by
      intro s hs
      rw [hbud s hs]
      ring
    have := Finset.sum_congr rfl e
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    rw [appendix_10_income_sum hTW, hμ, ← hL, ← hK, ← hB] at this
    rw [mul_one] at this
    rw [hC, Finset.mul_sum, ← this]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [← hss] at hsum
  linear_combination (-1 : ℝ) * hsum + heuler - hgoods - htax - hgov

/-- HM, Appendix A.10, p. 619: if `μ^{s+1}_{t+1} = φ^sμ^s_t/(1 + n)`, newborns hold nothing
(`k̃^1_{t+1} = b̃^1_{t+1} = 0`), the age-`(s + 1)` holdings at `t + 1` are those chosen at age `s`
(`k̃^{s+1}_{t+1} = k̃′^s`), and the oldest leave nothing (`k̃′^T = b̃′^T = 0`), then
`(1 + n)(K̃_{t+1} + B̃_{t+1}) = Σ_{s≤T} φ^sμ^s(k̃′^s + b̃′^s)`. -/
theorem appendix_10_next_assets {T : ℕ} (hT : 1 ≤ T) {n : ℝ} (hn : 1 + n ≠ 0)
    {μ μ' φ k' b' kn bn : ℕ → ℝ}
    (hshare : ∀ s, μ' (s + 1 + 1) = φ (s + 1) * μ (s + 1) / (1 + n))
    (hk1 : k' 1 = 0) (hb1 : b' 1 = 0) (hk : ∀ s, k' (s + 1 + 1) = kn (s + 1))
    (hb : ∀ s, b' (s + 1 + 1) = bn (s + 1)) (hkT : kn T = 0) (hbT : bn T = 0) :
    (1 + n) * (∑ s ∈ range T, μ' (s + 1) * k' (s + 1) + ∑ s ∈ range T, μ' (s + 1) * b' (s + 1))
      = ∑ s ∈ range T, φ (s + 1) * μ (s + 1) * (kn (s + 1) + bn (s + 1)) := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [zero_add, hk1, hb1, mul_zero, add_zero, hk, hb, hshare]
  rw [hkT, hbT, add_zero, mul_zero, add_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp

/-- **HM, Appendix A.10**, pp. 618–619: accidental bequests in stationary variables,
`B̃eq = (1 + g_A)Σ_{s=1}^{T} μ^s(1 − φ^s)(k̃^{s+1}_{t+1} + b̃^{s+1}_{t+1})`. -/
theorem appendix_10_bequests {T TW : ℕ} (hTW : TW ≤ T) (hT : 1 ≤ T)
    {τc τl τp τk w r δ Rb tr g n pen Ct Lt Kt Bt Yt Gt Tt Beq : ℝ}
    {μ μ' φ c k b k' b' kn bn yl : ℕ → ℝ} (hn : 1 + n ≠ 0)
    (hμ : ∑ s ∈ range T, μ (s + 1) = 1)
    (hbud : ∀ s ∈ range T, (1 + τc) * c (s + 1) =
      (if s + 1 ≤ TW then (1 - τl - τp) * w * yl (s + 1) else pen)
      + (1 + (1 - τk) * (r - δ)) * k (s + 1) + Rb * b (s + 1) + tr
      - (1 + g) * (kn (s + 1) + bn (s + 1)))
    (hC : Ct = ∑ s ∈ range T, μ (s + 1) * c (s + 1))
    (hL : Lt = ∑ s ∈ range TW, μ (s + 1) * yl (s + 1))
    (hK : Kt = ∑ s ∈ range T, μ (s + 1) * k (s + 1))
    (hB : Bt = ∑ s ∈ range T, μ (s + 1) * b (s + 1))
    (hss : τp * w * Lt = ∑ s ∈ Ico TW T, μ (s + 1) * pen)
    (heuler : Yt = w * Lt + r * Kt)
    (hgoods : Yt = Ct + Gt + (1 + g) * (1 + n) * (∑ s ∈ range T, μ' (s + 1) * k' (s + 1))
      - (1 - δ) * Kt)
    (htax : Tt = τc * Ct + τl * w * Lt + τk * (r - δ) * Kt)
    (hgov : Gt + tr + Rb * Bt
      = (1 + g) * (1 + n) * (∑ s ∈ range T, μ' (s + 1) * b' (s + 1)) + Tt + Beq)
    (hshare : ∀ s, μ' (s + 1 + 1) = φ (s + 1) * μ (s + 1) / (1 + n))
    (hk1 : k' 1 = 0) (hb1 : b' 1 = 0) (hk : ∀ s, k' (s + 1 + 1) = kn (s + 1))
    (hb : ∀ s, b' (s + 1 + 1) = bn (s + 1)) (hkT : kn T = 0) (hbT : bn T = 0) :
    Beq = (1 + g) * ∑ s ∈ range T, μ (s + 1) * (1 - φ (s + 1)) * (kn (s + 1) + bn (s + 1)) := by
  have h1 := appendix_10_aggregate_identity hTW hμ hbud hC hL hK hB hss heuler hgoods htax hgov
  have h2 := appendix_10_next_assets hT hn hshare hk1 hb1 hk hb hkT hbT
  have h3 : ∑ s ∈ range T, μ (s + 1) * (1 - φ (s + 1)) * (kn (s + 1) + bn (s + 1))
      = ∑ s ∈ range T, μ (s + 1) * (kn (s + 1) + bn (s + 1))
        - ∑ s ∈ range T, φ (s + 1) * μ (s + 1) * (kn (s + 1) + bn (s + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h3]
  linear_combination h1 - (1 + g) * h2

/-- HM, (10.29), p. 567, and the last line of A.10: dividing `Beq_t = Σ_s (1 − φ^s)N^s_t
(k^{s+1}_{t+1} + b^{s+1}_{t+1})` by `A_tN_t`, with `k^{s+1}_{t+1} = A_{t+1}k̃^{s+1}_{t+1}` and
`A_{t+1} = (1 + g_A)A_t`, gives `(1 + g_A)Σ_s μ^s(1 − φ^s)(k̃^{s+1}_{t+1} + b̃^{s+1}_{t+1})`. -/
theorem eq_10_29_stationary {T : ℕ} {A N g : ℝ} (hA : A ≠ 0) (hN : N ≠ 0) {Ns φ kt bt : ℕ → ℝ} :
    (∑ s ∈ range T, (1 - φ (s + 1)) * Ns (s + 1)
        * ((1 + g) * A * kt (s + 1) + (1 + g) * A * bt (s + 1))) / (A * N)
      = (1 + g) * ∑ s ∈ range T, Ns (s + 1) / N * (1 - φ (s + 1)) * (kt (s + 1) + bt (s + 1)) := by
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp

end HM.OLGPerfectForesight
