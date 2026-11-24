/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-!
# The benchmark business cycle model with disaster risk

HM, §5.7.1–§5.7.2, pp. 275–285.

Proved:
* Table 5.5 (p. 276): the equity premium over bills is `6.88 − 1.03 = 5.85`, not the printed
  `5.75` (the bonds premium `6.88 − 2.53 = 4.35` is consistent); with `5.85` the Sharpe ratio
  rounds to `0.27`, not `0.26` (`dis_table_5_5`);
* p. 278–279: the binary disaster indicator has mean `p` and variance `p(1 − p)`, and
  `d̃ = p + √(p(1 − p)) s` (5.38) has the same two moments for any `s` with mean `0` and
  variance `1` (`dis_bernoulli_moments`, `eq_5_38`);
* the scaling `λ_t = Λ_t A_{t−1}^η` turns `Λ_{t+1}/Λ_t` into `a_t^{−η}λ_{t+1}/λ_t`, which gives
  (5.37i) (`dis_lambda_scaling`);
* the deterministic stationary solution (5.39a)–(5.39f) (`eq_5_39b`, `eq_5_39c`, `eq_5_39de`,
  `eq_5_39f`); (5.39e) follows from (5.37h), not from (5.37f) as stated;
* p. 282: the printed residual of (5.37i) has `+pβa^{−η}∑…` without `e^{−ω}`; it exceeds the
  residual of (5.37i) by `pβa^{−η}(1 + e^{−ω})∑ⱼ(νⱼ/√π)(λⱼ₁/λ)(1 − δ + rⱼ₁) > 0`
  (`dis_residual_printed`);
* (5.44)–(5.45): (5.37i) says `E_t[m_{t+1}R_{t+1}] = 1`, and `R^f = 1/E_t m_{t+1}` is the price
  of a riskless bond (`eq_5_45`);
* p. 284: the deterministic riskless rate is `a^η/β` with `a = āe^{−ωp}`, strictly below
  `ā^η/β` when `ωp > 0` (`dis_riskless_deterministic`). The quoted `3.91%` is the annualised
  `ā^η/β`; at `ω = 0.067` the deterministic rate is below `3.69%`, and at `ω = 0.5108` it lies
  in `(2.0%, 2.2%)`, below the `2.55%` of the stochastic simulations — so the drop of the
  riskless rate is not something that "appears only in stochastic simulations"
  (`dis_riskless_391`, `dis_riskless_numbers`).
-/

namespace HM.WeightedResiduals

open Real

/-- Correction to HM, Table 5.5, p. 276: with the table's mean returns the equity premium over
bills is `6.88 − 1.03 = 5.85` (printed `5.75`, also in the text on p. 275), the premium over
bonds is `6.88 − 2.53 = 4.35`; the Sharpe ratios are `5.85/21.79 ∈ (0.265, 0.27)` (printed
`0.26`, which corresponds to `5.75/21.79 < 0.265`) and `4.35/21.79 ∈ (0.195, 0.205)`. -/
theorem dis_table_5_5 :
    (6.88 : ℝ) - 1.03 = 5.85 ∧ (6.88 : ℝ) - 2.53 = 4.35 ∧
      (0.265 : ℝ) < 5.85 / 21.79 ∧ (5.85 : ℝ) / 21.79 < 0.27 ∧ (5.75 : ℝ) / 21.79 < 0.265 ∧
      (0.195 : ℝ) < 4.35 / 21.79 ∧ (4.35 : ℝ) / 21.79 < 0.205 := by
  norm_num

/-- HM, pp. 278–279: the binary disaster indicator with `Prob(d = 1) = p` has mean
`µ = p·1 + (1 − p)·0 = p` and variance `σ² = p(1 − p)² + (1 − p)(0 − p)² = p(1 − p)`. -/
theorem dis_bernoulli_moments (p : ℝ) :
    p * 1 + (1 - p) * 0 = p ∧ p * (1 - p) ^ 2 + (1 - p) * (0 - p) ^ 2 = p * (1 - p) := by
  constructor <;> ring

/-- **HM, (5.38)**, p. 279: if `s` takes values `sⱼ` with probabilities `qⱼ` (`∑ qⱼ = 1`), mean
`0` and variance `1`, then `d̃ = p + √(p(1 − p)) s` has mean `p` and variance `p(1 − p)`, the
moments of the binary disaster indicator. -/
theorem eq_5_38 {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q s : Fin n → ℝ)
    (hq : ∑ j, q j = 1) (hs1 : ∑ j, q j * s j = 0) (hs2 : ∑ j, q j * s j ^ 2 = 1) :
    ∑ j, q j * (p + √(p * (1 - p)) * s j) = p ∧
      ∑ j, q j * (p + √(p * (1 - p)) * s j - p) ^ 2 = p * (1 - p) := by
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  constructor
  · have e : ∀ j, q j * (p + √(p * (1 - p)) * s j) = p * q j + √(p * (1 - p)) * (q j * s j) := by
      intro j; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hq, hs1]
    ring
  · have e : ∀ j, q j * (p + √(p * (1 - p)) * s j - p) ^ 2 =
        √(p * (1 - p)) ^ 2 * (q j * s j ^ 2) := by
      intro j; ring
    simp only [e, ← Finset.mul_sum, hs2, Real.sq_sqrt hpp, mul_one]

/-- HM, p. 277: with `λ_t := Λ_t A_{t−1}^η` (i.e. `Λ_t = λ_t A_{t−1}^{−η}`) and `A_t = a_tA_{t−1}`,
the marginal-utility ratio is `Λ_{t+1}/Λ_t = a_t^{−η} λ_{t+1}/λ_t`; this turns the Euler equation
`Λ_t = βE_tΛ_{t+1}e^{−ωd_{t+1}}(1 − δ + r_{t+1})` into (5.37i). -/
theorem dis_lambda_scaling {η a A lam lam' : ℝ} (ha : 0 < a) (hA : 0 < A) (hlam : lam ≠ 0) :
    lam' * (a * A) ^ (-η) / (lam * A ^ (-η)) = a ^ (-η) * (lam' / lam) := by
  rw [Real.mul_rpow ha.le hA.le]
  have : 0 < A ^ (-η) := Real.rpow_pos_of_pos hA _
  field_simp

/-- **HM, (5.39b)**, p. 279: in the deterministic stationary solution (`d̃ = p`, `z = 0`), the
Euler equation (5.37i) `1 = βa^{−η}e^{−ωp}(1 − δ + r)` and (5.37f) `r = αy/k` give
`y/k = (a^ηe^{ωp} − β(1 − δ))/(αβ)`. -/
theorem eq_5_39b {α β δ η ω p a yk : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (heul : 1 = β * a ^ (-η) * Real.exp (-(ω * p)) * (1 - δ + α * yk)) :
    yk = (a ^ η * Real.exp (ω * p) - β * (1 - δ)) / (α * β) := by
  have hae : a ^ (-η) * Real.exp (-(ω * p)) * (a ^ η * Real.exp (ω * p)) = 1 := by
    rw [Real.rpow_neg ha.le, Real.exp_neg]
    have h1 : 0 < a ^ η := Real.rpow_pos_of_pos ha _
    have h2 : 0 < Real.exp (ω * p) := Real.exp_pos _
    field_simp
  rw [eq_div_iff (by positivity)]
  have := congrArg (fun x => x * (a ^ η * Real.exp (ω * p))) heul
  linear_combination -this - (β * (1 - δ + α * yk)) * hae

/-- **HM, (5.39c)**, p. 279: from (5.37d) `y = k^α(aL)^{1−α}` the capital-labour ratio is
`k/L = a(y/k)^{1/(α−1)}`. -/
theorem eq_5_39c {α a k L : ℝ} (hα : α < 1) (ha : 0 < a) (hk : 0 < k) (hL : 0 < L) :
    k / L = a * ((k ^ α * (a * L) ^ (1 - α)) / k) ^ (1 / (α - 1)) := by
  have haL : 0 < a * L := mul_pos ha hL
  have hα1 : α - 1 ≠ 0 := by linarith
  have hyk : (k ^ α * (a * L) ^ (1 - α)) / k = (k / (a * L)) ^ (α - 1) := by
    rw [Real.div_rpow hk.le haL.le, Real.rpow_sub hk, Real.rpow_one,
      show (1 : ℝ) - α = -(α - 1) by ring, Real.rpow_neg haL.le, Real.rpow_sub haL,
      Real.rpow_one]
    have h1 : 0 < k ^ α := Real.rpow_pos_of_pos hk _
    have h2 : 0 < (a * L) ^ α := Real.rpow_pos_of_pos haL _
    field_simp
  rw [hyk, ← Real.rpow_mul (div_pos hk haL).le, mul_one_div_cancel hα1, Real.rpow_one]
  field_simp

/-- **HM, (5.39d)–(5.39e)**, pp. 279–280: in the stationary solution `k = e^{−ωp}k̃` (5.37c) gives
`k̃ = e^{ωp}k`, and the scaled capital law (5.37h) `ak̃ = (1 − δ)k + i` with `a = āe^{−ωp}` (5.39a)
gives `i = (ā − 1 + δ)k`. (The book attributes (5.39e) to (5.37f).) -/
theorem eq_5_39de {ω p a ā δ k kt i : ℝ} (hc : k = Real.exp (-(ω * p)) * kt)
    (ha : a = ā * Real.exp (-(ω * p))) (hh : a * kt = (1 - δ) * k + i) :
    kt = Real.exp (ω * p) * k ∧ i = (ā - 1 + δ) * k := by
  have hkt : kt = Real.exp (ω * p) * k := by
    rw [hc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨hkt, ?_⟩
  have hak : a * kt = ā * k := by
    rw [ha, hkt, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  linarith

/-- **HM, (5.39f)**, p. 280: (5.37b) `θc = w(1 − L)` gives `θ = (1 − L)w/c`. -/
theorem eq_5_39f {θ c w L : ℝ} (hc : c ≠ 0) (h : 0 = θ * c - w * (1 - L)) :
    θ = (1 - L) * w / c := by
  rw [eq_div_iff hc]
  linarith

/-- Correction to HM, p. 282: the residual of (5.37i) with Gauss–Hermite nodes is
`1 − βa^{−η}[(1 − p)∑ⱼ ν̃ⱼ(λⱼ₀/λ)(1 − δ + rⱼ₀) + p∑ⱼ ν̃ⱼ(λⱼ₁/λ)e^{−ω}(1 − δ + rⱼ₁)]`
(`ν̃ⱼ = νⱼ/√π`); the printed formula has `+pβa^{−η}∑ⱼ ν̃ⱼ(λⱼ₁/λ)(1 − δ + rⱼ₁)`. The printed residual
exceeds the correct one by `pβa^{−η}(1 + e^{−ω})∑ⱼ ν̃ⱼ(λⱼ₁/λ)(1 − δ + rⱼ₁)`, which is positive
for positive weights, multipliers and gross returns, so the two never vanish together. -/
theorem dis_residual_printed {n : ℕ} {p β a η ω lam δ : ℝ} (ν lam0 lam1 r0 r1 : Fin n → ℝ)
    (hp : 0 < p) (hβ : 0 < β) (ha : 0 < a) (hlam : 0 < lam) (hn : 0 < n)
    (hν : ∀ j, 0 < ν j) (hl1 : ∀ j, 0 < lam1 j) (hr1 : ∀ j, 0 < 1 - δ + r1 j) :
    let S0 := ∑ j, ν j / √π * (lam0 j / lam) * (1 - δ + r0 j)
    let S1 := ∑ j, ν j / √π * (lam1 j / lam) * (1 - δ + r1 j)
    let correct := 1 - β * a ^ (-η) * ((1 - p) * S0 + p * Real.exp (-ω) * S1)
    let printed := 1 - (1 - p) * β * a ^ (-η) * S0 + p * β * a ^ (-η) * S1
    printed - correct = p * β * a ^ (-η) * (1 + Real.exp (-ω)) * S1 ∧ correct < printed := by
  intro S0 S1 correct printed
  have hdiff : printed - correct = p * β * a ^ (-η) * (1 + Real.exp (-ω)) * S1 := by
    simp only [printed, correct]
    ring
  refine ⟨hdiff, ?_⟩
  have hS1 : 0 < S1 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    refine Finset.sum_pos (fun j _ => ?_) hne
    have := hν j
    have := hl1 j
    have := hr1 j
    have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hpos : 0 < p * β * a ^ (-η) * (1 + Real.exp (-ω)) * S1 := by
    have : 0 < a ^ (-η) := Real.rpow_pos_of_pos ha _
    have : 0 < Real.exp (-ω) := Real.exp_pos _
    positivity
  linarith

/-- **HM, (5.44)–(5.45)**, p. 282: with `m = βa^{−η}λ'/λ` and the return on capital
`R = e^{−ωd'}(1 − δ + r')` (5.44), the Euler equation (5.37i), in a finite-state form
`1 = ∑ₛ qₛ mₛRₛ`, says `E[mR] = 1`; a bond paying one unit in every state has the price
`E[m]`, so its gross return is `R^f = 1/E[m]` (5.45), and `E[m R^f] = 1`. -/
theorem eq_5_45 {n : ℕ} (q m R : Fin n → ℝ) (hm : ∑ s, q s * m s ≠ 0)
    (heul : 1 = ∑ s, q s * (m s * R s)) :
    ∑ s, q s * (m s * R s) = 1 ∧ ∑ s, q s * (m s * (1 / ∑ s', q s' * m s')) = 1 := by
  refine ⟨heul.symm, ?_⟩
  have e : ∑ s, q s * (m s * (1 / ∑ s', q s' * m s')) = (∑ s, q s * m s) / ∑ s', q s' * m s' := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [e, div_self hm]

/-- HM, p. 284: in the deterministic version of the model (`d̃ = p`, `λ' = λ`) `E m = βa^{−η}`, so
the gross riskless rate is `a^η/β`; with `a = āe^{−ωp}` (5.39a) it equals `ā^ηe^{−ηωp}/β`, strictly
below `ā^η/β` when `η, ω, p > 0`. -/
theorem dis_riskless_deterministic {β η ω p ā : ℝ} (hβ : 0 < β) (hη : 0 < η) (hω : 0 < ω)
    (hp : 0 < p) (hā : 0 < ā) :
    1 / (β * (ā * Real.exp (-(ω * p))) ^ (-η)) = ā ^ η * Real.exp (-(η * ω * p)) / β ∧
      ā ^ η * Real.exp (-(η * ω * p)) / β < ā ^ η / β := by
  have he : (ā * Real.exp (-(ω * p))) ^ (-η) = ā ^ (-η) * Real.exp (η * ω * p) := by
    rw [Real.mul_rpow hā.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have h1 : 0 < ā ^ η := Real.rpow_pos_of_pos hā _
  refine ⟨?_, ?_⟩
  · rw [he, Real.rpow_neg hā.le, Real.exp_neg]
    have : 0 < Real.exp (η * ω * p) := Real.exp_pos _
    field_simp
  · apply div_lt_div_of_pos_right _ hβ
    have : Real.exp (-(η * ω * p)) < 1 := by
      rw [← Real.exp_zero]
      have : 0 < η * ω * p := by positivity
      exact Real.exp_lt_exp.mpr (by linarith)
    nlinarith

/-- HM, p. 284: at `ā = 1.0028`, `η = 2`, `β = 0.996` the annualised `(ā^η/β)⁴ − 1` lies in
`(3.91%, 3.92%)`: the quoted `3.91%` is the rate without disasters. -/
theorem dis_riskless_391 :
    (0.0391 : ℝ) < ((1.0028 : ℝ) ^ 2 / 0.996) ^ 4 - 1 ∧
      ((1.0028 : ℝ) ^ 2 / 0.996) ^ 4 - 1 < 0.0392 := by
  norm_num

/-- Correction to HM, p. 284: with `a = āe^{−ωp}` (5.39a), `p = 0.0043`, the deterministic
riskless rate `(a^η/β)⁴ − 1` (with `η = 2`) is below `3.69%` at `ω = 0.067` and lies in
`(2.0%, 2.2%)` at `ω = 0.5108`, already below the simulated `2.55%` of Table 5.7. -/
theorem dis_riskless_numbers :
    ((1.0028 : ℝ) ^ 2 * Real.exp (-(2 * 0.067 * 0.0043)) / 0.996) ^ 4 - 1 < 0.0369 ∧
      (0.020 : ℝ) < ((1.0028 : ℝ) ^ 2 * Real.exp (-(2 * 0.5108 * 0.0043)) / 0.996) ^ 4 - 1 ∧
      ((1.0028 : ℝ) ^ 2 * Real.exp (-(2 * 0.5108 * 0.0043)) / 0.996) ^ 4 - 1 < 0.022 := by
  have hup : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 / (1 + x) := by
    intro x hx
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
  have hlo : ∀ x : ℝ, 1 - x ≤ Real.exp (-x) := by
    intro x
    linarith [Real.add_one_le_exp (-x)]
  have hpos : ∀ x : ℝ, 0 < Real.exp (-x) := fun x => Real.exp_pos _
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ((1.0028 : ℝ) ^ 2 * u / 0.996) ^ 4 ≤
      ((1.0028 : ℝ) ^ 2 * v / 0.996) ^ 4 := by
    intro u v hu huv
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left huv (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := hmono _ _ (hpos _).le (hup (2 * 0.067 * 0.0043) (by norm_num))
    have : ((1.0028 : ℝ) ^ 2 * (1 / (1 + 2 * 0.067 * 0.0043)) / 0.996) ^ 4 - 1 < 0.0369 := by
      norm_num
    linarith
  · have h := hmono _ _ (by norm_num) (hlo (2 * 0.5108 * 0.0043))
    have : (0.020 : ℝ) < ((1.0028 : ℝ) ^ 2 * (1 - 2 * 0.5108 * 0.0043) / 0.996) ^ 4 - 1 := by
      norm_num
    linarith
  · have h := hmono _ _ (hpos _).le (hup (2 * 0.5108 * 0.0043) (by norm_num))
    have : ((1.0028 : ℝ) ^ 2 * (1 / (1 + 2 * 0.5108 * 0.0043)) / 0.996) ^ 4 - 1 < 0.022 := by
      norm_num
    linarith

end HM.WeightedResiduals
