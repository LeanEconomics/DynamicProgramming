/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Statics

/-!
# §9.7: compensating policy changes

Pissarides, §9.7, pp. 225–228. A policy package is compensating when the job creation and job
destruction rules (9.30), (9.33) are those of the policy-free economy, (2.14)–(2.15).

* `eq_9_48_49`: at a policy-free equilibrium `(R, θ)`, the policy rules hold at `(R, θ)` iff
  `F = H` (9.48) and `k = −z` (9.49); `compensation_invariant`: then they coincide with the
  policy-free rules at every `(R, θ)`, so `R`, `θ` and `u` are unchanged.
* `eq_9_50`, `eq_9_51`, `eq_9_52`, `eq_9_53`, `eq_9_54`: the rewritten rule and its special
  cases; `compensation_progressive`, `compensation_t_neutral`, `compensation_a_instead`: the
  claims of pp. 226–227.
* `eq_9_55_56`: tax revenue under (9.54); `compensation_revenue`,
  `compensation_revenue_counterexample`: positive revenue for some `t < 1` iff
  `b < (wᵉ − z)(1 − u)`.
* `compensation_inside_outside`, `eq_9_57`, `eq_9_58`: with `F = H` the two wage schedules agree,
  and under the compensation rule the gross wage is the policy-free wage (9.20)
  (`(1 − β)z + βp(x + cθ)`); `eq_9_57_printed`, `eq_9_58_printed`: the printed forms omit the
  factor `p` and equal (9.20) only when `p = 1` (or `x + cθ = 0`).

Departures (`docs/corrections.md`): (9.57)–(9.58) are proved with the factor `p` on the
`β`-term; the claim on p. 228 that "an appropriate choice of `t` can always give positive tax
revenue for any value of unemployment compensation `b`" needs `b < (wᵉ − z)(1 − u)`, since
`t < 1`.
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.48)–(9.49), pp. 225–226: let `(R, θ)` with `q(θ) ≠ 0` satisfy the policy-free
conditions (2.14)–(2.15). Then the policy conditions (9.30), (9.33) hold at `(R, θ)` iff
`F = H` (9.48) and `a + (1 − ρ)τ − pρ + rpF − z/(1 − t) = −z` (9.49). -/
theorem eq_9_48_49 {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z t ρ τ a F H R θ : ℝ}
    (hp : 0 < p) (hβ1 : β < 1) (ht : t < 1) (hrl : r + lam ≠ 0)
    (hC : equilibrium_JC q r lam β c R θ) (hD : equilibrium_JD μ r lam β p c z R θ) :
    (destruction_JC q r lam β c F H R θ ∧ destruction_JD μ r lam β p c z t ρ τ a F R θ) ↔
      (F = H ∧ a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) = -z) := by
  rw [statics_JD_form hp.ne' ht]
  rw [equilibrium_JD_iff] at hD
  unfold destruction_JC
  unfold equilibrium_JC at hC
  have h1β : (1 - β) ≠ 0 := by linarith
  have hk : destruction_k r p z t ρ τ a F = a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) := by
    unfold destruction_k; ring
  rw [← hk]
  have eC : (1 - β) * ((1 - R) / (r + lam) - F + H) =
      (1 - β) * (1 - R) / (r + lam) + (1 - β) * (H - F) := by field_simp; ring
  rw [eC, hC]
  constructor
  · rintro ⟨h1, h2⟩
    have hHF : (1 - β) * (H - F) = 0 := by linarith
    have hF : F = H := by
      have := (mul_eq_zero.mp hHF).resolve_left h1β; linarith
    refine ⟨hF, ?_⟩
    have : destruction_k r p z t ρ τ a F / p = -z / p := by rw [neg_div]; linarith
    field_simp at this
    linarith
  · rintro ⟨hF, hk'⟩
    refine ⟨by rw [hF]; ring, ?_⟩
    rw [hk', neg_div]
    linarith

/-- Pissarides, p. 226: "When (9.48) and (9.49) are satisfied, the equilibrium `R`, `θ` pair, and
therefore job creation, job destruction, and unemployment are the same as they are in a
policy-free environment": under `F = H` and (9.49), (9.30) and (9.33) coincide with
(2.14)–(2.15) at every `(R, θ)`. -/
theorem compensation_invariant {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z t ρ τ a F H : ℝ}
    (hp : 0 < p) (ht : t < 1) (hrl : r + lam ≠ 0) (hFH : F = H)
    (h49 : a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) = -z) (R θ : ℝ) :
    (destruction_JC q r lam β c F H R θ ↔ equilibrium_JC q r lam β c R θ) ∧
      (destruction_JD μ r lam β p c z t ρ τ a F R θ ↔ equilibrium_JD μ r lam β p c z R θ) := by
  have hk : destruction_k r p z t ρ τ a F = -z := by
    unfold destruction_k; linarith
  constructor
  · rw [destruction_JC_iff hrl, hFH, sub_self, mul_zero, sub_zero]
  · rw [destruction_JD_iff hp.ne' ht, hk, neg_neg]

/-- Pissarides, (9.50), p. 226: (9.49) is `a + τ = −rpF + tz/(1 − t) + ρ(p + τ)` (for `t < 1`). -/
theorem eq_9_50 {r p z t ρ τ a F : ℝ} (ht : t < 1) :
    a + (1 - ρ) * τ - p * ρ + r * p * F - z / (1 - t) = -z ↔
      a + τ = -(r * p * F) + t / (1 - t) * z + ρ * (p + τ) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have e : z / (1 - t) - z = t / (1 - t) * z := by field_simp; ring
  constructor <;> intro h <;> linarith

/-- Pissarides, (9.51), p. 227: with `F = z = a = 0` and benefits (9.22),
`b = ρ(1 − t)(p + τ)`, the compensation rule (9.50) is `τ = b/(1 − t)`. -/
theorem eq_9_51 {r p t ρ τ b : ℝ} (ht : t < 1) (h22 : b = ρ * (1 - t) * (p + τ)) :
    0 + τ = -(r * p * 0) + t / (1 - t) * 0 + ρ * (p + τ) ↔ τ = b / (1 - t) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  rw [h22, show ρ * (1 - t) * (p + τ) / (1 - t) = ρ * (p + τ) by field_simp]
  constructor <;> intro h <;> linarith

/-- Pissarides, (9.52), p. 227: "If ... the objective of policy is to provide a given replacement
rate `ρ`, the compensation rule should be `τ = ρ(p + τ)`, namely `τ = ρp/(1 − ρ)`" (`ρ < 1`). -/
theorem eq_9_52 {p ρ τ : ℝ} (hρ1 : ρ < 1) : τ = ρ * (p + τ) ↔ τ = ρ / (1 - ρ) * p := by
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- Pissarides, (9.53), p. 227: "With `z > 0`, (9.50) implies that the policy distortions ... are
avoided when `τ = tz/(1 − t) + ρ(p + τ)`" (with `F = a = 0`). -/
theorem eq_9_53 {r p z t ρ τ : ℝ} :
    0 + τ = -(r * p * 0) + t / (1 - t) * z + ρ * (p + τ) ↔
      τ = t / (1 - t) * z + ρ * (p + τ) := by
  constructor <;> intro h <;> linarith

/-- Pissarides, (9.54), p. 227: "If the net level of benefit is the policy objective, a
rearrangement of (9.53) gives `τ = (tz + b)/(1 − t)`" (with `b = ρ(1 − t)(p + τ)`). -/
theorem eq_9_54 {p z t ρ τ b : ℝ} (ht : t < 1) (h22 : b = ρ * (1 - t) * (p + τ)) :
    τ = t / (1 - t) * z + ρ * (p + τ) ↔ τ = (t * z + b) / (1 - t) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have e : (t * z + b) / (1 - t) = t / (1 - t) * z + ρ * (p + τ) := by
    rw [h22]; field_simp
  rw [e]

/-- Pissarides, p. 227: "With positive leisure during unemployment, the income tax needs to be
more progressive to compensate a given replacement rate. Progressivity needs to be bigger the
higher the tax." For `ρ < 1`, the solution of (9.53) is `τ = (tz/(1 − t) + ρp)/(1 − ρ)`, which
exceeds `ρp/(1 − ρ)` when `tz > 0`; and the compensating `τ = (tz + b)/(1 − t)` of (9.54) is
strictly increasing in `t < 1` when `z + b > 0`. -/
theorem compensation_progressive {p z t ρ τ b t₁ t₂ : ℝ} (hρ1 : ρ < 1) (ht : t < 1) :
    (τ = t / (1 - t) * z + ρ * (p + τ) ↔ τ = (t / (1 - t) * z + ρ * p) / (1 - ρ)) ∧
      (0 < t * z → ρ / (1 - ρ) * p < (t / (1 - t) * z + ρ * p) / (1 - ρ)) ∧
      (0 < z + b → t₁ < t₂ → t₂ < 1 → (t₁ * z + b) / (1 - t₁) < (t₂ * z + b) / (1 - t₂)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1t : 0 < 1 - t := by linarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun hzb h12 h2 => ?_⟩
  · rw [eq_div_iff h1ρ.ne']; linarith
  · rw [eq_div_iff h1ρ.ne'] at h; linarith
  · have : 0 < t / (1 - t) * z := by
      rw [div_mul_eq_mul_div]; exact div_pos h h1t
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by linarith) h1ρ
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Pissarides, p. 226: "Suppose ... `z = 0` ... and `a = 0`. Then, in the absence of untaxed
leisure, (9.50) implies that the marginal tax rate can be used to raise tax revenue without
causing distortions anywhere": with `z = a = τ = ρ = F = 0`, (9.49) holds for every `t < 1`. -/
theorem compensation_t_neutral {r p t : ℝ} :
    0 + (1 - 0) * 0 - p * 0 + r * p * 0 - 0 / (1 - t) = -(0 : ℝ) := by
  simp

/-- Pissarides, p. 227: "a similar objective could be achieved if the subsidy was given to firms
instead of workers, that is, if we set `τ = 0` but subsidized employment according to the
compensating rule in (9.50)": `a = −rpF + tz/(1 − t) + ρp` with `τ = 0` satisfies (9.50). -/
theorem compensation_a_instead {r p z t ρ F : ℝ} :
    (-(r * p * F) + t / (1 - t) * z + ρ * p) + 0 =
      -(r * p * F) + t / (1 - t) * z + ρ * (p + 0) := by
  ring

/-- Pissarides, (9.55)–(9.56), p. 228: with revenue `T = [twᵉ − (1 − t)τ](1 − u) − ub` and the
compensating subsidy (9.54), `τ = (tz + b)/(1 − t)`, `T = t(wᵉ − z)(1 − u) − b`. -/
theorem eq_9_55_56 {t τ we z u b T : ℝ} (ht : t < 1) (h54 : τ = (t * z + b) / (1 - t))
    (h55 : T = (t * we - (1 - t) * τ) * (1 - u) - u * b) :
    T = t * (we - z) * (1 - u) - b := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have : (1 - t) * τ = t * z + b := by rw [h54]; field_simp
  rw [h55, this]; ring

/-- Pissarides, p. 228 (correction): "given that `wᵉ > z`, an appropriate choice of `t` can always
give positive tax revenue for any value of unemployment compensation `b`". Under compensation,
`wᵉ`, `u` and `b` do not depend on `t`, and `t < 1`; with `wᵉ > z`, `u < 1` and `b ≥ 0`, some
`t ∈ [0, 1)` gives `t(wᵉ − z)(1 − u) − b > 0` iff `b < (wᵉ − z)(1 − u)`. -/
theorem compensation_revenue {we z u b : ℝ} (hwe : z < we) (hu : u < 1) (hb : 0 ≤ b) :
    (∃ t, 0 ≤ t ∧ t < 1 ∧ 0 < t * (we - z) * (1 - u) - b) ↔ b < (we - z) * (1 - u) := by
  have hX : 0 < (we - z) * (1 - u) := mul_pos (by linarith) (by linarith)
  constructor
  · rintro ⟨t, -, ht1, hT⟩
    have : t * (we - z) * (1 - u) < (we - z) * (1 - u) := by
      rw [mul_assoc]; nlinarith
    linarith
  · intro h
    refine ⟨(b / ((we - z) * (1 - u)) + 1) / 2, ?_, ?_, ?_⟩
    · have := div_nonneg hb hX.le; linarith
    · have : b / ((we - z) * (1 - u)) < 1 := (div_lt_one hX).mpr h
      linarith
    · rw [mul_assoc]
      generalize (we - z) * (1 - u) = X at hX h ⊢
      have e : (b / X + 1) / 2 * X = (b + X) / 2 := by field_simp
      rw [e]; linarith

/-- Pissarides, p. 228 (counterexample to "for any value of unemployment compensation `b`"): with
`wᵉ = 2`, `z = 1`, `u = 1/2` and `b = 1`, every `t < 1` gives negative revenue (9.56). -/
theorem compensation_revenue_counterexample :
    ∀ t : ℝ, t < 1 → t * (2 - 1) * (1 - 1 / 2) - 1 < 0 := by
  intro t ht; linarith

/-- Pissarides, p. 228: "we note from the wage equations (9.23) and (9.24) that the inside and
outside wage schedules are the same when `F = H`": (9.23) equals (9.24) at `x = 1`. -/
theorem compensation_inside_outside {r lam β p c z t ρ τ a F θ : ℝ} :
    (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
        β * (1 + c * θ - lam * F + (r + lam) * F) * p + β * a =
      (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (1 + c * θ + r * F) * p + β * a := by
  ring

/-- Pissarides, (9.57), p. 228 (corrected): with `b = ρ(1 − t)(p + τ)`, the inside wage (9.24) is
`w(x) = (1 − β)((z + b)/(1 − t) − τ) + β(x + cθ + rF)p + βa`. -/
theorem eq_9_57 {r β p c z t ρ τ a F θ b x : ℝ} (ht : t < 1)
    (h22 : b = ρ * (1 - t) * (p + τ)) :
    (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (x + c * θ + r * F) * p + β * a =
      (1 - β) * ((z + b) / (1 - t) - τ) + β * (x + c * θ + r * F) * p + β * a := by
  have h1t : (1 - t) ≠ 0 := by linarith
  rw [h22]; field_simp; ring

/-- Pissarides, (9.57), p. 228 (as printed): the printed `(1 − β)((z + b)/(1 − t) − τ) +
β(x + cθ + rF) + βa` differs from the corrected (9.57) by `β(x + cθ + rF)(1 − p)`, so it equals the
wage (9.24) only when `p = 1` or `x + cθ + rF = 0` (for `β ≠ 0`). -/
theorem eq_9_57_printed {r β p c z t τ a F θ b x : ℝ} (hβ : β ≠ 0) :
    ((1 - β) * ((z + b) / (1 - t) - τ) + β * (x + c * θ + r * F) + β * a =
        (1 - β) * ((z + b) / (1 - t) - τ) + β * (x + c * θ + r * F) * p + β * a) ↔
      (p = 1 ∨ x + c * θ + r * F = 0) := by
  constructor
  · intro h
    have : β * ((x + c * θ + r * F) * (1 - p)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hβ) with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

/-- Pissarides, (9.58), p. 228 (corrected): "Let again, for simplicity, `F = a = 0`, and
substitute `τ` from the compensation rule (9.54) into (9.57)": `w(x) = (1 − β)z + β(x + cθ)p`,
which is the policy-free wage (9.20) = (2.10); "pre-tax (gross) wages are the same as in the
policy-free equilibrium". -/
theorem eq_9_58 {r β p c z t θ b x : ℝ} (ht : t < 1) :
    (1 - β) * ((z + b) / (1 - t) - (t * z + b) / (1 - t)) + β * (x + c * θ + r * 0) * p +
        β * 0 = (1 - β) * z + β * p * (x + c * θ) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  field_simp; ring

/-- Pissarides, (9.58), p. 228 (as printed): the printed `w(x) = (1 − β)z + β(x + cθ)` equals the
policy-free wage (9.20), `(1 − β)z + βp(x + cθ)`, iff `p = 1` or `x + cθ = 0` (for `β ≠ 0`),
contradicting the sentence after it in general; e.g. `β = 1/2`, `p = 2`, `x = 1`, `c = θ = 1`,
`z = 0`. -/
theorem eq_9_58_printed {β p c z θ x : ℝ} (hβ : β ≠ 0) :
    ((1 - β) * z + β * (x + c * θ) = (1 - β) * z + β * p * (x + c * θ) ↔
      (p = 1 ∨ x + c * θ = 0)) ∧
      (1 - 1 / 2 : ℝ) * 0 + 1 / 2 * (1 + 1 * 1) ≠ (1 - 1 / 2) * 0 + 1 / 2 * 2 * (1 + 1 * 1) := by
  refine ⟨⟨fun h => ?_, ?_⟩, by norm_num⟩
  · have : β * ((x + c * θ) * (1 - p)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hβ) with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

end Pissarides.Policy
