/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import HMOLGPerfectForesight.Elementary

/-!
# The Laffer-curve OLG model

Heer and Maußner (HM), §10.3, pp. 561–578.

* No arbitrage, p. 565: (10.23c) and (10.23d) give `R^b_{t+1} = 1 + (1 − τ^k)(r_{t+1} − δ)`
  (`eq_10_23_no_arbitrage`), so next period's resources depend on the portfolio only through
  `k + b` (`eq_10_23_portfolio_indeterminate`).
* Stationarisation, pp. 567–569: dividing individual variables by `A_t` and aggregates by `A_tN_t`
  with `A_{t+1} = (1 + g_A)A_t`, `N_{t+1} = (1 + n)N_t` maps the factor prices (10.27) to (10.34)
  (`eq_10_34a`, `eq_10_34b`), the budget (10.22) to (10.36) (`eq_10_36`), the first-order
  conditions (10.23) to (10.37) with `λ̃ = λA^η` (`eq_10_37a`, `eq_10_37b`, `eq_10_37cd`), the
  government budget (10.28) to (10.38) (`eq_10_38`), the pension budget (10.32) to (10.39)
  (`eq_10_39`) and the resource constraint (10.33) to (10.40) (`eq_10_40`).
* The steady-state system (10.41), p. 571: (10.41c) from capital-market clearing (`eq_10_41c`),
  (10.41e) from (10.39) (`eq_10_41e`), and (10.41d) CORRECTED from (10.38):
  `T̃r = T̃ + B̃eq − (R^b − (1 + g_A)(1 + n))B̃ − G̃` (`eq_10_41d`); the printed `(R^b − 1)B̃`
  agrees
  only when `B̃ = 0` or `(1 + g_A)(1 + n) = 1` (`eq_10_41d_printed_iff`), and fails at the
  calibration `g_A = 2%`, `n = 0.95%`, `B/Y = 63%` (`eq_10_41d_printed_counterexample`).
* The s-Laffer curve, p. 576: with `B̃`, `G̃` fixed, transfers absorb revenue one for one
  (`laffer_s_transfers`).
* p. 575 (CORRECTED): for a retiree (`l = 0`), (10.37a) and (10.37d) give falling consumption iff
  `βφ^sR^b < (1 + g_A)^η` (`laffer_retiree_consumption_falls_iff`); the printed criterion
  "`βφ^s` drops below `R^b`" holds at every age, since `βφ^s ≤ 1.0372 < 1.04 = R^b`
  (`laffer_printed_criterion_vacuous`).
* p. 572 (CORRECTED): `K̃ = 0.0499` does not solve `αK̃^{α−1}L̃^{1−α} − δ = 0.04` with `L̃ = 0.3`,
  `α = 0.35`, `δ = 0.083`: there the net return exceeds `0.267` (`laffer_initial_K_counterexample`).
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.23c)–(10.23d), p. 565: if `λ^s = βφ^sλ^{s+1}(1 + (1 − τ^k)(r − δ))` and
`λ^s = βφ^sλ^{s+1}R^b` with `βφ^sλ^{s+1} ≠ 0`, the after-tax returns are equal,
`R^b = 1 + (1 − τ^k)(r − δ)`. -/
theorem eq_10_23_no_arbitrage {lam lam' β φ τk r δ Rb : ℝ} (h : β * φ * lam' ≠ 0)
    (hc : 0 = lam - β * φ * lam' * (1 + (1 - τk) * (r - δ)))
    (hd : 0 = lam - β * φ * lam' * Rb) : Rb = 1 + (1 - τk) * (r - δ) := by
  have : β * φ * lam' * (Rb - (1 + (1 - τk) * (r - δ))) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 h
  · linarith

/-- HM, p. 565 (portfolio indeterminacy): with equal returns, next period's resources
`(1 + (1 − τ^k)(r − δ))k + R^b b` from (10.22) depend only on total assets `k + b`. -/
theorem eq_10_23_portfolio_indeterminate {τk r δ Rb k b k' b' : ℝ}
    (hR : Rb = 1 + (1 - τk) * (r - δ)) (hsum : k + b = k' + b') :
    (1 + (1 - τk) * (r - δ)) * k + Rb * b = (1 + (1 - τk) * (r - δ)) * k' + Rb * b' := by
  rw [hR]
  linear_combination (1 + (1 - τk) * (r - δ)) * hsum

/-- HM, (10.34a), p. 568: `αK^{α−1}(AL)^{1−α} = αK̃^{α−1}L̃^{1−α}` with `K = K̃AN`, `L = L̃N`. -/
theorem eq_10_34a {α Kt Lt A N : ℝ} (hK : 0 < Kt) (hL : 0 < Lt) (hA : 0 < A) (hN : 0 < N) :
    α * (Kt * A * N) ^ (α - 1) * (A * (Lt * N)) ^ (1 - α) = α * Kt ^ (α - 1) * Lt ^ (1 - α) := by
  have hAN : 0 < A * N := mul_pos hA hN
  rw [show Kt * A * N = Kt * (A * N) by ring, show A * (Lt * N) = Lt * (A * N) by ring,
    Real.mul_rpow hK.le hAN.le, Real.mul_rpow hL.le hAN.le]
  have : (A * N) ^ (α - 1) * (A * N) ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hAN, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  linear_combination α * Kt ^ (α - 1) * Lt ^ (1 - α) * this

/-- HM, (10.34b), p. 568: `(1 − α)K^α(AL)^{−α} = (1 − α)K̃^αL̃^{−α}`. -/
theorem eq_10_34b {α Kt Lt A N : ℝ} (hK : 0 < Kt) (hL : 0 < Lt) (hA : 0 < A) (hN : 0 < N) :
    (1 - α) * (Kt * A * N) ^ α * (A * (Lt * N)) ^ (-α) = (1 - α) * Kt ^ α * Lt ^ (-α) := by
  have hAN : 0 < A * N := mul_pos hA hN
  rw [show Kt * A * N = Kt * (A * N) by ring, show A * (Lt * N) = Lt * (A * N) by ring,
    Real.mul_rpow hK.le hAN.le, Real.mul_rpow hL.le hAN.le]
  have : (A * N) ^ α * (A * N) ^ (-α) = 1 := by
    rw [← Real.rpow_add hAN, add_neg_cancel, Real.rpow_zero]
  linear_combination (1 - α) * Kt ^ α * Lt ^ (-α) * this

/-- HM, (10.22) ⇒ (10.36), p. 568: dividing the budget at `t` by `A_t`, with `A_{t+1} =
(1 + g_A)A_t` and stationary variables `ṽ_t = v_t/A_t`, `ṽ_{t+1} = v_{t+1}/A_{t+1}`. -/
theorem eq_10_36 {τc x RK Rb tr c k b k' b' A g : ℝ} (hA : A ≠ 0) (hg : 1 + g ≠ 0)
    (h : (1 + τc) * c = x + RK * k + Rb * b + tr - k' - b') :
    (1 + τc) * (c / A) = x / A + RK * (k / A) + Rb * (b / A) + tr / A
      - (1 + g) * (k' / ((1 + g) * A) + b' / ((1 + g) * A)) := by
  field_simp
  linarith [h]

/-- HM, (10.23a) ⇒ (10.37a), p. 568: with `λ̃ = λA^η` and `c̃ = c/A`,
`λ(1 + τ^c) = c^{−η}X^η` becomes `λ̃(1 + τ^c) = c̃^{−η}X^η` (`X = 1 − κ(1 − η)l^{1+1/φ}`). -/
theorem eq_10_37a {lam τc c X η A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (h : lam * (1 + τc) = c ^ (-η) * X ^ η) :
    lam * A ^ η * (1 + τc) = (c / A) ^ (-η) * X ^ η := by
  rw [Real.div_rpow hc.le hA.le, Real.rpow_neg hA.le, div_inv_eq_mul]
  linear_combination A ^ η * h

/-- HM, (10.23b) ⇒ (10.37b), p. 568: with `λ̃ = λA^η`, `c̃ = c/A`,
`λ(1 − τ)Aȳw = M c^{1−η}` becomes `λ̃(1 − τ)ȳw = M c̃^{1−η}` (`M = κη(1 + 1/φ)X^{η−1}l^{1/φ}`). -/
theorem eq_10_37b {lam τ y w M c η A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (h : lam * (1 - τ) * A * y * w = M * c ^ (1 - η)) :
    lam * A ^ η * (1 - τ) * y * w = M * (c / A) ^ (1 - η) := by
  rw [Real.div_rpow hc.le hA.le, Real.rpow_sub hA, Real.rpow_one, div_div_eq_mul_div]
  have hAη : 0 < A ^ η := Real.rpow_pos_of_pos hA _
  have e : M * (c ^ (1 - η) * A ^ η / A) = M * c ^ (1 - η) * A ^ η / A := by ring
  rw [e, ← h]
  field_simp

/-- HM, (10.23c)–(10.23d) ⇒ (10.37c)–(10.37d), p. 568: with `λ̃_t = λ_tA_t^η` and
`A_{t+1} = (1 + g_A)A_t`, `λ_t = βφλ_{t+1}R` becomes `(1 + g_A)^ηλ̃_t = βφλ̃_{t+1}R` (for `R` the
after-tax return on capital or `R^b`). -/
theorem eq_10_37cd {lam lam' β φ R η A g : ℝ} (hA : 0 < A) (hg : 0 < 1 + g)
    (h : lam = β * φ * lam' * R) :
    (1 + g) ^ η * (lam * A ^ η) = β * φ * (lam' * ((1 + g) * A) ^ η) * R := by
  rw [Real.mul_rpow hg.le hA.le, h]
  ring

/-- HM, (10.28) ⇒ (10.38), p. 568: dividing the government budget
`G + Tr + R^bB = B′ + T + Beq` by `A_tN_t`, with `A_{t+1}N_{t+1} = (1 + g_A)(1 + n)A_tN_t`. -/
theorem eq_10_38 {G Tr Rb B B' Tx Beq A N g n : ℝ} (hA : A ≠ 0) (hN : N ≠ 0) (hg : 1 + g ≠ 0)
    (hn : 1 + n ≠ 0) (h : G + Tr + Rb * B = B' + Tx + Beq) :
    G / (A * N) + Tr / (A * N) + Rb * (B / (A * N))
      = (1 + g) * (1 + n) * (B' / ((1 + g) * A * ((1 + n) * N))) + Tx / (A * N)
        + Beq / (A * N) := by
  field_simp
  linarith [h]

/-- HM, (10.33) ⇒ (10.40), p. 569: dividing goods-market clearing `Y = C + G + K′ − (1 − δ)K` by
`A_tN_t`. -/
theorem eq_10_40 {Y C G K K' δ A N g n : ℝ} (hA : A ≠ 0) (hN : N ≠ 0) (hg : 1 + g ≠ 0)
    (hn : 1 + n ≠ 0) (h : Y = C + G + K' - (1 - δ) * K) :
    Y / (A * N) = C / (A * N) + G / (A * N)
      + (1 + g) * (1 + n) * (K' / ((1 + g) * A * ((1 + n) * N))) - (1 - δ) * (K / (A * N)) := by
  field_simp
  linarith [h]

/-- HM, (10.32) ⇒ (10.39), p. 569: dividing `τ^p wAL = Σ_{s>T^W} N^s pen` by `AN` gives
`τ^p wL̃ = Σ_{s>T^W} μ^s p̃en` with `L̃ = L/N`, `μ^s = N^s/N`, `p̃en = pen/A`. -/
theorem eq_10_39 {T TW : ℕ} {τp w A L N pen : ℝ} {Ns : ℕ → ℝ} (hA : A ≠ 0) (hN : N ≠ 0)
    (h : τp * w * A * L = ∑ s ∈ Ico TW T, Ns (s + 1) * pen) :
    τp * w * (L / N) = ∑ s ∈ Ico TW T, Ns (s + 1) / N * (pen / A) := by
  have : ∑ s ∈ Ico TW T, Ns (s + 1) / N * (pen / A)
      = (∑ s ∈ Ico TW T, Ns (s + 1) * pen) / (A * N) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by field_simp
  rw [this, ← h]
  field_simp

/-- HM, (10.41a) and (10.41c), p. 571: with `ã^s = k̃^s + b̃^s` and aggregation
`K̃ = Σμ^s k̃^s`, `B̃ = Σμ^s b̃^s`, aggregate assets are `Ω̃ = Σμ^s ã^s = K̃ + B̃`, so
`K̃ = Ω̃ − B̃`. -/
theorem eq_10_41c {T : ℕ} {μ kt bt : ℕ → ℝ} :
    ∑ s ∈ range T, μ (s + 1) * kt (s + 1)
      = ∑ s ∈ range T, μ (s + 1) * (kt (s + 1) + bt (s + 1))
        - ∑ s ∈ range T, μ (s + 1) * bt (s + 1) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- HM, (10.41e), p. 571: from (10.39), `τ^p = Σ_{s>T^W} μ^s p̃en/(wL̃)`. -/
theorem eq_10_41e {τp w Lt P : ℝ} (hwL : w * Lt ≠ 0) (h : τp * w * Lt = P) : τp = P / (w * Lt) := by
  rw [eq_div_iff hwL, ← h]
  ring

/-- HM, (10.41d), p. 571 (CORRECTED): in a steady state, the stationary government budget (10.38)
gives `T̃r = T̃ + B̃eq − (R^b − (1 + g_A)(1 + n))B̃ − G̃`. -/
theorem eq_10_41d {G Tr Rb B Tx Beq g n : ℝ}
    (h : G + Tr + Rb * B = (1 + g) * (1 + n) * B + Tx + Beq) :
    Tr = Tx + Beq - (Rb - (1 + g) * (1 + n)) * B - G := by
  linarith

/-- HM, (10.41d), p. 571: the printed `T̃r = T̃ + B̃eq − (R^b − 1)B̃ − G̃` agrees with the corrected
form iff `B̃ = 0` or `(1 + g_A)(1 + n) = 1`. -/
theorem eq_10_41d_printed_iff {Tx Beq Rb B G g n : ℝ} :
    Tx + Beq - (Rb - 1) * B - G = Tx + Beq - (Rb - (1 + g) * (1 + n)) * B - G ↔
      B = 0 ∨ (1 + g) * (1 + n) = 1 := by
  constructor
  · intro h
    have : B * ((1 + g) * (1 + n) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]

/-- HM, (10.41d), p. 571: at the calibration `g_A = 0.02`, `n = 0.0095` with debt `B̃ ≠ 0`
(`B/Y = 63%`), the printed (10.41d) violates the government budget. -/
theorem eq_10_41d_printed_counterexample {B : ℝ} (hB : B ≠ 0) (Tx Beq Rb G : ℝ) :
    Tx + Beq - (Rb - 1) * B - G ≠ Tx + Beq - (Rb - (1 + 0.02) * (1 + 0.0095)) * B - G := by
  intro h
  rcases eq_10_41d_printed_iff.1 h with h1 | h1
  · exact hB h1
  · norm_num at h1

/-- HM, p. 576 (the s-Laffer curve): with debt `B̃` and government consumption `G̃` held fixed, two
steady states with tax revenues `T̃₁`, `T̃₂` differ in transfers by exactly the change in revenue
plus bequests. -/
theorem laffer_s_transfers {G Rb B Tx₁ Tx₂ Beq₁ Beq₂ Tr₁ Tr₂ g n : ℝ}
    (h₁ : G + Tr₁ + Rb * B = (1 + g) * (1 + n) * B + Tx₁ + Beq₁)
    (h₂ : G + Tr₂ + Rb * B = (1 + g) * (1 + n) * B + Tx₂ + Beq₂) :
    Tr₁ - Tr₂ = (Tx₁ + Beq₁) - (Tx₂ + Beq₂) := by
  linarith

/-- HM, p. 575 (CORRECTED): for a retiree (`l = 0`, so `X = 1`), (10.37a) gives
`λ̃^s(1 + τ^c) = (c̃^s)^{−η}` and (10.37d) `(1 + g_A)^ηλ̃^s = βφ^sλ̃^{s+1}R^b`; consumption falls,
`c̃^{s+1} < c̃^s`, iff `βφ^sR^b < (1 + g_A)^η` (for `η > 0`). -/
theorem laffer_retiree_consumption_falls_iff {c c' η τc G x : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hη : 0 < η) (hτ : 0 < 1 + τc) (hx : 0 < x)
    (h : G * (c ^ (-η) / (1 + τc)) = x * (c' ^ (-η) / (1 + τc))) :
    c' < c ↔ x < G := by
  have h' : G * c ^ (-η) = x * c' ^ (-η) := by
    field_simp at h
    linarith
  have hp : 0 < c ^ (-η) := Real.rpow_pos_of_pos hc _
  have hp' : 0 < c' ^ (-η) := Real.rpow_pos_of_pos hc' _
  constructor
  · intro hlt
    have : c ^ (-η) < c' ^ (-η) := Real.rpow_lt_rpow_of_neg hc' hlt (by linarith)
    nlinarith
  · intro hlt
    by_contra hge
    replace hge := not_lt.1 hge
    have : c' ^ (-η) ≤ c ^ (-η) := Real.rpow_le_rpow_of_nonpos hc hge (by linarith)
    nlinarith

/-- HM, p. 575 (CORRECTED): with `β = 1.0372` (p. 570) and `R^b = 1.04`, `βφ^s < R^b` for every
survival probability `φ^s ∈ [0, 1]`; so "`βφ^s` drops below `R^b` at age 78" cannot mark the turn
in consumption, which is governed by `βφ^sR^b` against `(1 + g_A)^η`. -/
theorem laffer_printed_criterion_vacuous {φ : ℝ} (h1 : φ ≤ 1) :
    (1.0372 : ℝ) * φ < 1.04 := by
  nlinarith

/-- HM, p. 572 (CORRECTED): with `α = 0.35`, `δ = 0.083`, `L̃ = 0.3`, the printed initial value
`K̃ = 0.0499` gives a net return `αK̃^{α−1}L̃^{1−α} − δ > 0.267`, far from the targeted `0.04`. -/
theorem laffer_initial_K_counterexample :
    (0.267 : ℝ) < cdRate 0.35 0.083 0.0499 0.3 := by
  rw [fn52_rate_ratio (by norm_num) (by norm_num)]
  have : (1 : ℝ) < (0.0499 / 0.3 : ℝ) ^ ((0.35 : ℝ) - 1) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) (by norm_num)
  linarith

end HM.OLGPerfectForesight
