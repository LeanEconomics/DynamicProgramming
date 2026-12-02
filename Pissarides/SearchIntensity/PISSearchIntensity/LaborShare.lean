/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISSearchIntensity.Unemployment
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# §5.5: the labor share `β`, and an example on vacancies (Cobb–Douglas matching)

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §5.5, pp. 138–140, with the
Cobb–Douglas matching function `m(X, Y) = μX^{1/2}Y^{1/2}` (elasticity `η = 1/2`) and the
quadratic hours function `h(s) = s²/2`, so `σ(s, z) = zs²/2` (5.31).

* `share_cd`, `share_cd_M`: the matching function, `m(X, Y) = μ√X√Y`.
* `share_reduced`: (5.28) and (5.32) reduce to `θ = (1 − β)zs²/(βpc)` and
  `(p − z − zs²/2)√(β(1 − β)) μ√a√(pc) = (r + λ)pc√(zs)`: the share `β` enters only through
  `β(1 − β)`.
* `share_beta`: equilibrium intensity is a strictly increasing function of `β(1 − β)`; hence
  `share_beta_max`: it is maximal at `β = 1/2 = η` and lower at every other `β`.
* `share_exists`: for `0 < z < p` an equilibrium exists (intermediate value theorem), with
  `zs²/2 < p − z`, so hours `h(s) < 1` when `p ≤ 2z`.
* `share_beta_counter`: the book's claim (p. 138) that equilibrium intensity "rises in ... `β`"
  is false: raising `β` from `1/2` to `3/4` strictly lowers `s` in every equilibrium, and
  equilibria with feasible hours exist at both.
* `share_v_counter`: with `h(s) > 1` allowed, a rise in `p` can lower vacancies (the exact
  example behind `unemp_v_rises`).

Departure: the general-equilibrium effect of `β` is proved for this specification (Cobb–Douglas
`η = 1/2`, quadratic hours); it suffices to refute the book's unconditional claim.
-/

namespace Pissarides.SearchIntensity

open Miao.SearchAndMatching

/-- Pissarides, p. 126 (Cobb–Douglas restrictions): the matching function
`m(X, Y) = μX^{1/2}Y^{1/2}` (Miao's `dm_cdMatching` with exponent `1/2`). -/
noncomputable def share_cd (μ : ℝ) (hμ : 0 < μ) : DMMatchingFn :=
  dm_cdMatching μ (1 / 2) hμ (by norm_num) (by norm_num)

/-- Pissarides, p. 126: `m(X, Y) = μ√X√Y` for `X, Y ≥ 0`. -/
theorem share_cd_M {μ x y : ℝ} (hμ : 0 < μ) :
    (share_cd μ hμ).M x y = μ * √x * √y := by
  change μ * x ^ (1 / 2 : ℝ) * y ^ (1 - 1 / 2 : ℝ) = μ * √x * √y
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

/-- Pissarides, (5.28) and (5.32), pp. 132 and 138, with `m = μ√X√Y` and `σ = zs²/2`: a point
with `s > 0` is an equilibrium iff `θ = (1 − β)zs²/(βpc)` and
`(p − z − zs²/2)√(β(1 − β)) μ√a√(pc) = (r + λ)pc√(zs)`. -/
theorem share_reduced {μ β p z c r lam a s θ : ℝ} (hμ : 0 < μ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp : 0 < p) (hz : 0 < z) (hc : 0 < c) (ha : 0 < a) (hs : 0 < s) :
    (equilibrium_sc (fun x ↦ z * x) β p c s θ ∧
        equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β p z c r lam
          (matching_q (share_cd μ hμ) s a θ) s θ) ↔
      (θ = (1 - β) * z * s ^ 2 / (β * p * c) ∧
        (p - z - z * s ^ 2 / 2) * (√(β * (1 - β)) * (μ * √a * √(p * c))) =
          (r + lam) * (p * c) * √(z * s)) := by
  have h1b : 0 < 1 - β := by linarith
  have hsc_iff : equilibrium_sc (fun x ↦ z * x) β p c s θ ↔
      θ = (1 - β) * z * s ^ 2 / (β * p * c) := by
    rw [equilibrium_sc]
    constructor
    · intro h
      rw [eq_div_iff (by positivity)]
      field_simp at h
      linarith
    · intro h
      rw [h]
      field_simp
  rw [hsc_iff]
  -- common facts once `θ` is known
  have common : θ = (1 - β) * z * s ^ 2 / (β * p * c) →
      (0 < θ ∧ β * p * c * θ = (1 - β) * z * s ^ 2 ∧
        matching_q (share_cd μ hμ) s a θ = μ * √(s / θ) * √a ∧
        (1 - β) * √(s / θ) * √(z * s) = √(β * (1 - β)) * √(p * c)) := by
    intro hθ
    have hθ0 : 0 < θ := by rw [hθ]; positivity
    refine ⟨hθ0, by rw [hθ]; field_simp, share_cd_M hμ, ?_⟩
    have hsθ : s / θ = β * p * c / ((1 - β) * z * s) := by rw [hθ]; field_simp
    have hX : 0 ≤ (1 - β) * √(s / θ) * √(z * s) := by positivity
    have hY : 0 ≤ √(β * (1 - β)) * √(p * c) := by positivity
    have hsq : ((1 - β) * √(s / θ) * √(z * s)) ^ 2 = (√(β * (1 - β)) * √(p * c)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsθ]
      field_simp
    exact (pow_left_inj₀ hX hY two_ne_zero).mp hsq
  constructor
  · rintro ⟨hθ, hj⟩
    obtain ⟨hθ0, e1, hq, key⟩ := common hθ
    refine ⟨hθ, ?_⟩
    have hq0 : 0 < matching_q (share_cd μ hμ) s a θ := (share_cd μ hμ).pos _ _ (div_pos hs hθ0) ha
    rw [equilibrium_jc] at hj
    have hL : (1 - β) * (p - z - z * s ^ 2 / 2) =
        (r + lam) / matching_q (share_cd μ hμ) s a θ * (p * c) := by linarith
    calc (p - z - z * s ^ 2 / 2) * (√(β * (1 - β)) * (μ * √a * √(p * c)))
        = (p - z - z * s ^ 2 / 2) * μ * √a * ((1 - β) * √(s / θ) * √(z * s)) := by
          rw [key]; ring
      _ = (1 - β) * (p - z - z * s ^ 2 / 2) * (μ * √(s / θ) * √a) * √(z * s) := by ring
      _ = (r + lam) / matching_q (share_cd μ hμ) s a θ * (p * c) *
            matching_q (share_cd μ hμ) s a θ * √(z * s) := by rw [hL, hq]
      _ = (r + lam) * (p * c) * √(z * s) := by field_simp
  · rintro ⟨hθ, hr⟩
    obtain ⟨hθ0, e1, hq, key⟩ := common hθ
    refine ⟨hθ, ?_⟩
    have hq0 : 0 < matching_q (share_cd μ hμ) s a θ := (share_cd μ hμ).pos _ _ (div_pos hs hθ0) ha
    have hzs : 0 < √(z * s) := Real.sqrt_pos.mpr (by positivity)
    have hL : (1 - β) * (p - z - z * s ^ 2 / 2) * (matching_q (share_cd μ hμ) s a θ * √(z * s)) =
        (r + lam) / matching_q (share_cd μ hμ) s a θ * (p * c) *
          (matching_q (share_cd μ hμ) s a θ * √(z * s)) := by
      calc (1 - β) * (p - z - z * s ^ 2 / 2) * (matching_q (share_cd μ hμ) s a θ * √(z * s))
          = (p - z - z * s ^ 2 / 2) * μ * √a * ((1 - β) * √(s / θ) * √(z * s)) := by
            rw [hq]; ring
        _ = (p - z - z * s ^ 2 / 2) * (√(β * (1 - β)) * (μ * √a * √(p * c))) := by
            rw [key]; ring
        _ = _ := by rw [hr]; field_simp
    have hL' := mul_right_cancel₀ (mul_pos hq0 hzs).ne' hL
    rw [equilibrium_jc]
    linarith

/-- Pissarides, p. 138 (corrected): with `m = μ√X√Y` and `σ = zs²/2`, equilibrium intensity is a
strictly increasing function of `β(1 − β)`: if `(s₁, θ₁)` and `(s₂, θ₂)` are equilibria at `β₁`
and `β₂` (all else equal) and `β₁(1 − β₁) < β₂(1 − β₂)`, then `s₁ < s₂`. -/
theorem share_beta {μ β₁ β₂ p z c r lam a s₁ s₂ θ₁ θ₂ : ℝ} (hμ : 0 < μ) (hβ₁0 : 0 < β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hp : 0 < p) (hz : 0 < z) (hc : 0 < c)
    (ha : 0 < a) (hrl : 0 < r + lam) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hg : β₁ * (1 - β₁) < β₂ * (1 - β₂))
    (hsc₁ : equilibrium_sc (fun x ↦ z * x) β₁ p c s₁ θ₁)
    (hjc₁ : equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β₁ p z c r lam
      (matching_q (share_cd μ hμ) s₁ a θ₁) s₁ θ₁)
    (hsc₂ : equilibrium_sc (fun x ↦ z * x) β₂ p c s₂ θ₂)
    (hjc₂ : equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β₂ p z c r lam
      (matching_q (share_cd μ hμ) s₂ a θ₂) s₂ θ₂) : s₁ < s₂ := by
  obtain ⟨-, r1⟩ := (share_reduced hμ hβ₁0 hβ₁1 hp hz hc ha hs₁).mp ⟨hsc₁, hjc₁⟩
  obtain ⟨-, r2⟩ := (share_reduced hμ hβ₂0 hβ₂1 hp hz hc ha hs₂).mp ⟨hsc₂, hjc₂⟩
  set C := μ * √a * √(p * c) with hC
  have hC0 : 0 < C := by positivity
  have hg₁ : 0 < √(β₁ * (1 - β₁)) := Real.sqrt_pos.mpr (mul_pos hβ₁0 (by linarith))
  have hgg : √(β₁ * (1 - β₁)) < √(β₂ * (1 - β₂)) :=
    Real.sqrt_lt_sqrt (mul_pos hβ₁0 (by linarith)).le hg
  have hR1 : 0 < (r + lam) * (p * c) * √(z * s₁) :=
    mul_pos (mul_pos hrl (mul_pos hp hc)) (Real.sqrt_pos.mpr (mul_pos hz hs₁))
  have hL1 : 0 < p - z - z * s₁ ^ 2 / 2 := by
    by_contra hcon
    have : (p - z - z * s₁ ^ 2 / 2) * (√(β₁ * (1 - β₁)) * C) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (by positivity)
    linarith
  by_contra hcon
  have hle : s₂ ≤ s₁ := not_lt.mp hcon
  have hL : p - z - z * s₁ ^ 2 / 2 ≤ p - z - z * s₂ ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₂.le hle 2) hz.le
    linarith
  have hsq : √(z * s₂) ≤ √(z * s₁) := Real.sqrt_le_sqrt (by nlinarith)
  have : (p - z - z * s₁ ^ 2 / 2) * (√(β₁ * (1 - β₁)) * C) <
      (p - z - z * s₂ ^ 2 / 2) * (√(β₂ * (1 - β₂)) * C) := by
    calc (p - z - z * s₁ ^ 2 / 2) * (√(β₁ * (1 - β₁)) * C)
        < (p - z - z * s₁ ^ 2 / 2) * (√(β₂ * (1 - β₂)) * C) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hgg hC0) hL1
      _ ≤ (p - z - z * s₂ ^ 2 / 2) * (√(β₂ * (1 - β₂)) * C) :=
          mul_le_mul_of_nonneg_right hL (by positivity)
  have : (r + lam) * (p * c) * √(z * s₂) ≤ (r + lam) * (p * c) * √(z * s₁) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- Pissarides, p. 138 (corrected): with `m = μ√X√Y` (`η = 1/2`) and `σ = zs²/2`, equilibrium
intensity is maximal at `β = η = 1/2`: at any other `β ∈ (0, 1)` it is strictly lower. -/
theorem share_beta_max {μ β p z c r lam a s s₀ θ θ₀ : ℝ} (hμ : 0 < μ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hβ : β ≠ 1 / 2) (hp : 0 < p) (hz : 0 < z) (hc : 0 < c) (ha : 0 < a)
    (hrl : 0 < r + lam) (hs : 0 < s) (hs₀ : 0 < s₀)
    (hsc : equilibrium_sc (fun x ↦ z * x) β p c s θ)
    (hjc : equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β p z c r lam
      (matching_q (share_cd μ hμ) s a θ) s θ)
    (hsc₀ : equilibrium_sc (fun x ↦ z * x) (1 / 2) p c s₀ θ₀)
    (hjc₀ : equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) (1 / 2) p z c r lam
      (matching_q (share_cd μ hμ) s₀ a θ₀) s₀ θ₀) : s < s₀ := by
  have hg : β * (1 - β) < 1 / 2 * (1 - 1 / 2) := by
    have : 0 < (β - 1 / 2) ^ 2 := by
      have : β - 1 / 2 ≠ 0 := sub_ne_zero.mpr hβ
      positivity
    nlinarith
  exact share_beta hμ hβ0 hβ1 (by norm_num) (by norm_num) hp hz hc ha hrl hs hs₀ hg hsc hjc
    hsc₀ hjc₀

/-- Pissarides, §5.5, p. 138: existence. With `m = μ√X√Y`, `σ = zs²/2`, `β ∈ (0, 1)` and
`0 < z < p`, the block (5.28), (5.32) has a solution, and it satisfies `zs²/2 < p − z` (so hours
`h(s) = s²/2 < 1` when `p ≤ 2z`). -/
theorem share_exists {μ β p z c r lam a : ℝ} (hμ : 0 < μ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hz : 0 < z) (hzp : z < p) (hc : 0 < c) (ha : 0 < a) (hrl : 0 < r + lam) :
    ∃ s θ : ℝ, 0 < s ∧ 0 < θ ∧ equilibrium_sc (fun x ↦ z * x) β p c s θ ∧
      equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β p z c r lam
        (matching_q (share_cd μ hμ) s a θ) s θ ∧ z * s ^ 2 / 2 < p - z := by
  have hp : 0 < p := by linarith
  set G := √(β * (1 - β)) * (μ * √a * √(p * c)) with hG
  have hG0 : 0 < G := by
    have : 0 < β * (1 - β) := mul_pos hβ0 (by linarith)
    positivity
  set φ : ℝ → ℝ := fun s ↦ (p - z - z * s ^ 2 / 2) * G - (r + lam) * (p * c) * √(z * s)
    with hφ
  have hcont : Continuous φ := by
    rw [hφ]; fun_prop
  set S : ℝ := 2 * p / z + 1 with hS
  have hS1 : 1 ≤ S := by
    have : 0 < 2 * p / z := by positivity
    rw [hS]; linarith
  have hφ0 : 0 < φ 0 := by
    simp only [hφ, mul_zero, Real.sqrt_zero, sub_zero]
    norm_num
    exact mul_pos (by linarith) hG0
  have hφS : φ S < 0 := by
    simp only [hφ]
    have hzS : z * S = 2 * p + z := by rw [hS]; field_simp
    have hS2 : S ≤ S ^ 2 := by nlinarith
    have : p - z - z * S ^ 2 / 2 < 0 := by nlinarith
    have : 0 ≤ (r + lam) * (p * c) * √(z * S) := by positivity
    nlinarith
  obtain ⟨s, hsI, hs0⟩ : ∃ s ∈ Set.Icc (0 : ℝ) S, φ s = 0 :=
    intermediate_value_Icc' (by linarith) hcont.continuousOn ⟨hφS.le, hφ0.le⟩
  have hs : 0 < s := by
    rcases hsI.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hs0; linarith
  have hr : (p - z - z * s ^ 2 / 2) * G = (r + lam) * (p * c) * √(z * s) := by
    simp only [hφ] at hs0; linarith
  refine ⟨s, (1 - β) * z * s ^ 2 / (β * p * c), hs, by positivity, ?_⟩
  obtain ⟨h1, h2⟩ := (share_reduced hμ hβ0 hβ1 hp hz hc ha hs).mpr ⟨rfl, hr⟩
  refine ⟨h1, h2, ?_⟩
  have : 0 < (r + lam) * (p * c) * √(z * s) :=
    mul_pos (mul_pos hrl (mul_pos hp hc)) (Real.sqrt_pos.mpr (mul_pos hz hs))
  have : 0 < (p - z - z * s ^ 2 / 2) * G := by linarith
  have := (pos_iff_pos_of_mul_pos this).mpr hG0
  linarith

/-- Pissarides, p. 138: "by differentiation we establish that equilibrium search intensity rises
in ... the share of wages in the wage bargain, `β`" is false in general equilibrium.
Counterexample with `m = √X√Y`, `σ = zs²/2`, `p = 3/2`, `z = 1`, `c = 1`, `a = 1`, `r = 1/20`,
`λ = 1/10`: equilibria exist at `β = 1/2` and at `β = 3/4`, with hours `s²/2 < 1` in both, and in
every such pair intensity is strictly lower at the higher `β`. -/
theorem share_beta_counter :
    (∃ s₁ θ₁ s₂ θ₂ : ℝ, 0 < s₁ ∧ 0 < θ₁ ∧ 0 < s₂ ∧ 0 < θ₂ ∧
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (3 / 2) 1 s₁ θ₁ ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₁ 1 θ₁) s₁ θ₁ ∧
      equilibrium_sc (fun x ↦ 1 * x) (3 / 4) (3 / 2) 1 s₂ θ₂ ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (3 / 4) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₂ 1 θ₂) s₂ θ₂ ∧
      s₂ < s₁ ∧ s₁ ^ 2 / 2 < 1 ∧ s₂ ^ 2 / 2 < 1) ∧
    ∀ s₁ θ₁ s₂ θ₂ : ℝ, 0 < s₁ → 0 < s₂ →
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (3 / 2) 1 s₁ θ₁ →
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₁ 1 θ₁) s₁ θ₁ →
      equilibrium_sc (fun x ↦ 1 * x) (3 / 4) (3 / 2) 1 s₂ θ₂ →
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (3 / 4) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₂ 1 θ₂) s₂ θ₂ → s₂ < s₁ := by
  have hall : ∀ s₁ θ₁ s₂ θ₂ : ℝ, 0 < s₁ → 0 < s₂ →
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (3 / 2) 1 s₁ θ₁ →
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₁ 1 θ₁) s₁ θ₁ →
      equilibrium_sc (fun x ↦ 1 * x) (3 / 4) (3 / 2) 1 s₂ θ₂ →
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (3 / 4) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₂ 1 θ₂) s₂ θ₂ → s₂ < s₁ := by
    intro s₁ θ₁ s₂ θ₂ hs₁ hs₂ a1 b1 a2 b2
    exact share_beta one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_pos one_pos one_pos (by norm_num) hs₂ hs₁ (by norm_num) a2 b2 a1 b1
  refine ⟨?_, hall⟩
  obtain ⟨s₁, θ₁, hs₁, hθ₁, a1, b1, c1⟩ := share_exists (μ := 1) (β := 1 / 2) (p := 3 / 2)
    (z := 1) (c := 1) (r := 1 / 20) (lam := 1 / 10) (a := 1) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  obtain ⟨s₂, θ₂, hs₂, hθ₂, a2, b2, c2⟩ := share_exists (μ := 1) (β := 3 / 4) (p := 3 / 2)
    (z := 1) (c := 1) (r := 1 / 20) (lam := 1 / 10) (a := 1) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  exact ⟨s₁, θ₁, s₂, θ₂, hs₁, hθ₁, hs₂, hθ₂, a1, b1, a2, b2,
    hall s₁ θ₁ s₂ θ₂ hs₁ hs₂ a1 b1 a2 b2, by linarith, by linarith⟩

/-- Pissarides, pp. 139–140 (Figures 5.2–5.3): an instance of `unemp_statics_p` and
`unemp_v_rises`. With `m = √X√Y`, `h(s) = s²/2`, `β = 1/2`, `z = 1`, `c = 1`, `a = 1`,
`r = 1/20`, `λ = 1/10`, equilibria exist at `p = 5/4` and `p = 3/2` with hours `h(s) < 1`, and
from the first to the second `s` and `θ` rise and vacancies `v = λθ/(λ + θq)` rise. -/
theorem share_v_rises_instance :
    ∃ s₁ θ₁ s₂ θ₂ : ℝ, 0 < s₁ ∧ 0 < θ₁ ∧ 0 < s₂ ∧ 0 < θ₂ ∧
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (5 / 4) 1 s₁ θ₁ ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (5 / 4) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₁ 1 θ₁) s₁ θ₁ ∧
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (3 / 2) 1 s₂ θ₂ ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₂ 1 θ₂) s₂ θ₂ ∧
      s₁ ^ 2 / 2 < 1 ∧ s₂ ^ 2 / 2 < 1 ∧ s₁ < s₂ ∧ θ₁ < θ₂ ∧
      1 / 10 * θ₁ / (1 / 10 + θ₁ * matching_q (share_cd 1 one_pos) s₁ 1 θ₁) <
        1 / 10 * θ₂ / (1 / 10 + θ₂ * matching_q (share_cd 1 one_pos) s₂ 1 θ₂) := by
  obtain ⟨-, -, hconv, hder, -⟩ := equilibrium_irs
  obtain ⟨s₁, θ₁, hs₁, hθ₁, a1, b1, c1⟩ := share_exists (μ := 1) (β := 1 / 2) (p := 5 / 4)
    (z := 1) (c := 1) (r := 1 / 20) (lam := 1 / 10) (a := 1) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  obtain ⟨s₂, θ₂, hs₂, hθ₂, a2, b2, c2⟩ := share_exists (μ := 1) (β := 1 / 2) (p := 3 / 2)
    (z := 1) (c := 1) (r := 1 / 20) (lam := 1 / 10) (a := 1) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  have h2 : s₂ ^ 2 / 2 < 1 := by linarith
  obtain ⟨hs, hθ⟩ := unemp_statics (share_cd 1 one_pos) (h := fun x ↦ x ^ 2 / 2) (h' := fun x ↦ x)
    (by norm_num) (by norm_num) one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) hconv.convexOn (fun x _ ↦ hder x) (fun x hx ↦ hx) h2.le hs₁ hs₂ hθ₁
    hθ₂ a1 b1 a2 b2
  obtain ⟨-, hv⟩ := unemp_v_rises (share_cd 1 one_pos) (h := fun x ↦ x ^ 2 / 2)
    (h' := fun x ↦ x) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) one_pos (by norm_num) hconv (fun x _ ↦ hder x) (fun x hx ↦ hx)
    h2 hs₁ hs₂ hθ₁ hθ₂ a1 b1 a2 b2
  exact ⟨s₁, θ₁, s₂, θ₂, hs₁, hθ₁, hs₂, hθ₂, a1, b1, a2, b2, by linarith, h2, hs, hθ, hv⟩

/-- Pissarides, p. 140 ("the effect on job vacancies is generally ambiguous"): the effect can be
negative only if hours `h(s) > 1` are allowed. Example with `m = √X√Y`, `h(s) = s²/2`
(`h(2) = 2 > 1`), `β = 1/2`, `z = 1`, `c = 57/7`, `a = 1`, `r = 3/76`, `λ = 1/38`: at `p = 57/14`
the equilibrium is `(s, θ) = (2, 392/3249)`, at `p = 114` it is `(14, 686/3249)`, and vacancies
`v = λθ/(λ + θq)` fall although `p` rises. -/
theorem share_v_counter :
    equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (57 / 14) (57 / 7) 2 (392 / 3249) ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (57 / 14) 1 (57 / 7) (3 / 76) (1 / 38)
        (matching_q (share_cd 1 one_pos) 2 1 (392 / 3249)) 2 (392 / 3249) ∧
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) 114 (57 / 7) 14 (686 / 3249) ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) 114 1 (57 / 7) (3 / 76) (1 / 38)
        (matching_q (share_cd 1 one_pos) 14 1 (686 / 3249)) 14 (686 / 3249) ∧
      1 / 38 * (686 / 3249) /
          (1 / 38 + 686 / 3249 * matching_q (share_cd 1 one_pos) 14 1 (686 / 3249)) <
        1 / 38 * (392 / 3249) /
          (1 / 38 + 392 / 3249 * matching_q (share_cd 1 one_pos) 2 1 (392 / 3249)) ∧
      1 < (2 : ℝ) ^ 2 / 2 := by
  have q1 : matching_q (share_cd 1 one_pos) 2 1 (392 / 3249) = 57 / 14 := by
    rw [matching_q, share_cd_M, show (2 : ℝ) / (392 / 3249) = (57 / 14) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  have q2 : matching_q (share_cd 1 one_pos) 14 1 (686 / 3249) = 57 / 7 := by
    rw [matching_q, share_cd_M, show (14 : ℝ) / (686 / 3249) = (57 / 7) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  rw [q1, q2]
  norm_num [equilibrium_sc, equilibrium_jc]

end Pissarides.SearchIntensity
