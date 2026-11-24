/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Jermann's adjustment costs of capital

HM, §5.7.4, pp. 291–294. The capital law (5.61) `K̃_{t+1} = (1 − δ)K_t + Φ(I_t/K_t)K_t` with
`Φ(x) = φ₁x^{1−κ}/(1 − κ) + φ₂` (5.62), `κ ≥ 0`, `κ ≠ 1`.

Proved:
* `Φ'(x) = φ₁x^{−κ}` (`adj_deriv`); (5.63): `Φ(x̄) = x̄` and `Φ'(x̄) = 1` iff
  `φ₁ = x̄^κ` and `φ₂ = κx̄/(κ − 1)` (`eq_5_63`);
* for `φ₁ > 0`, `Φ` is strictly increasing on `(0, ∞)` (`adj_strictMono`); its inverse is
  `Φ⁻¹(y) = ((y − φ₂)(1 − κ)/φ₁)^{1/(1−κ)}` (`adj_inv_left`, `adj_inv_right`) and is
  differentiable with derivative `1/Φ'(Φ⁻¹(y))` (`adj_inv_deriv`);
* (5.64): `I = Φ⁻¹(K̃'/K − 1 + δ)K` has `∂I/∂K̃' = 1/Φ'(I/K) =: q` (`eq_5_64`);
* (5.66): the scaled capital law (`eq_5_66`);
* (5.67): the return on investment
  `e^{−ωd'}[r' − i'/k' + q'(1 − δ + Φ(i'/k'))]/q` equals `e^{−ωd'}(αy' − i' + q'a'k̃'')/(qk')`
  (`eq_5_67`);
* p. 291 and p. 293: with (5.63) and `x̄ = ā − 1 + δ`, the deterministic stationary solution is
  unchanged: `i/k = x̄`, `q = 1`, and (5.65) reduces to the steady-state Euler equation of
  §5.7.2 (`adj_steady_state`).

The book's "`y := (K̃_{t+1} − 1 + δ)/K_t`" (p. 292) should read `K̃_{t+1}/K_t − 1 + δ`, as in the
next display.
-/

namespace HM.WeightedResiduals

open Real

/-- Jermann's function (5.62), `Φ(x) = φ₁x^{1−κ}/(1 − κ) + φ₂`. -/
noncomputable def adjPhi (φ₁ φ₂ κ x : ℝ) : ℝ := φ₁ / (1 - κ) * x ^ (1 - κ) + φ₂

/-- The inverse `Φ⁻¹(y) = ((y − φ₂)(1 − κ)/φ₁)^{1/(1−κ)}`. -/
noncomputable def adjPhiInv (φ₁ φ₂ κ y : ℝ) : ℝ := ((y - φ₂) * (1 - κ) / φ₁) ^ (1 / (1 - κ))

/-- HM, (5.62), p. 291: for `x > 0`, `Φ'(x) = φ₁x^{−κ}`. -/
theorem adj_deriv {φ₁ φ₂ κ x : ℝ} (hκ : κ ≠ 1) (hx : 0 < x) :
    HasDerivAt (adjPhi φ₁ φ₂ κ) (φ₁ * x ^ (-κ)) x := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - κ) (Or.inl hx.ne')).const_mul
    (φ₁ / (1 - κ))).add_const φ₂
  have hf : adjPhi φ₁ φ₂ κ = fun y => φ₁ / (1 - κ) * y ^ (1 - κ) + φ₂ := rfl
  rw [hf]
  convert h using 1
  rw [show 1 - κ - 1 = -κ by ring]
  field_simp

/-- **HM, (5.63)**, p. 291: for `x̄ > 0` and `κ ≠ 1`, `Φ(x̄) = x̄` and `Φ'(x̄) = 1` iff
`φ₁ = x̄^κ` and `φ₂ = κx̄/(κ − 1)`. -/
theorem eq_5_63 {φ₁ φ₂ κ x : ℝ} (hκ : κ ≠ 1) (hx : 0 < x) :
    (adjPhi φ₁ φ₂ κ x = x ∧ φ₁ * x ^ (-κ) = 1) ↔ (φ₁ = x ^ κ ∧ φ₂ = κ / (κ - 1) * x) := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  have h2 : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ
  have hxk : 0 < x ^ κ := Real.rpow_pos_of_pos hx _
  have hsplit : x ^ (1 - κ) = x / x ^ κ := by rw [Real.rpow_sub hx, Real.rpow_one]
  have hneg : x ^ (-κ) = 1 / x ^ κ := by rw [Real.rpow_neg hx.le, one_div]
  rw [adjPhi, hsplit, hneg]
  constructor
  · rintro ⟨hΦ, hd⟩
    have hφ : φ₁ = x ^ κ := by field_simp at hd; linarith
    refine ⟨hφ, ?_⟩
    rw [hφ] at hΦ
    field_simp at hΦ ⊢
    linarith
  · rintro ⟨hφ, hφ₂⟩
    rw [hφ, hφ₂]
    refine ⟨?_, by field_simp⟩
    field_simp
    ring

/-- HM, p. 291: for `φ₁ > 0` and `κ ≠ 1`, `Φ` is strictly increasing on `(0, ∞)`. -/
theorem adj_strictMono {φ₁ φ₂ κ : ℝ} (hκ : κ ≠ 1) (hφ : 0 < φ₁) :
    StrictMonoOn (adjPhi φ₁ φ₂ κ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (adj_deriv (φ₂ := φ₂) hκ hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(adj_deriv (φ₂ := φ₂) hκ hx).deriv]
    exact mul_pos hφ (Real.rpow_pos_of_pos hx _)

/-- HM, p. 292: `Φ⁻¹(Φ(x)) = x` for `x > 0` (`φ₁ ≠ 0`, `κ ≠ 1`). -/
theorem adj_inv_left {φ₁ φ₂ κ x : ℝ} (hκ : κ ≠ 1) (hφ : φ₁ ≠ 0) (hx : 0 < x) :
    adjPhiInv φ₁ φ₂ κ (adjPhi φ₁ φ₂ κ x) = x := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  have hb : (adjPhi φ₁ φ₂ κ x - φ₂) * (1 - κ) / φ₁ = x ^ (1 - κ) := by
    rw [adjPhi]
    field_simp
    ring
  rw [adjPhiInv, hb, ← Real.rpow_mul hx.le, mul_one_div_cancel h1, Real.rpow_one]

/-- HM, p. 292: `Φ(Φ⁻¹(y)) = y` whenever `(y − φ₂)(1 − κ)/φ₁ > 0` (`y` in the range of `Φ`). -/
theorem adj_inv_right {φ₁ φ₂ κ y : ℝ} (hκ : κ ≠ 1) (hφ : φ₁ ≠ 0)
    (hy : 0 < (y - φ₂) * (1 - κ) / φ₁) : adjPhi φ₁ φ₂ κ (adjPhiInv φ₁ φ₂ κ y) = y := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  rw [adjPhi, adjPhiInv, ← Real.rpow_mul hy.le, one_div_mul_cancel h1, Real.rpow_one]
  field_simp
  ring

/-- HM, p. 292 (Lang's inverse function theorem): `Φ⁻¹` is differentiable at every `y` with
`(y − φ₂)(1 − κ)/φ₁ > 0`, with derivative `1/Φ'(Φ⁻¹(y))`. -/
theorem adj_inv_deriv {φ₁ φ₂ κ y : ℝ} (hκ : κ ≠ 1) (hφ : 0 < φ₁)
    (hy : 0 < (y - φ₂) * (1 - κ) / φ₁) :
    HasDerivAt (adjPhiInv φ₁ φ₂ κ) (1 / (φ₁ * adjPhiInv φ₁ φ₂ κ y ^ (-κ))) y := by
  have hbase : Continuous fun z => (z - φ₂) * (1 - κ) / φ₁ := by fun_prop
  have hcont : ContinuousAt (adjPhiInv φ₁ φ₂ κ) y :=
    (hbase.continuousAt).rpow_const (Or.inl hy.ne')
  have hg : 0 < adjPhiInv φ₁ φ₂ κ y := Real.rpow_pos_of_pos hy _
  have hd := adj_deriv (φ₁ := φ₁) (φ₂ := φ₂) hκ hg
  have hne : φ₁ * adjPhiInv φ₁ φ₂ κ y ^ (-κ) ≠ 0 :=
    (mul_pos hφ (Real.rpow_pos_of_pos hg _)).ne'
  have hev : ∀ᶠ z in nhds y, adjPhi φ₁ φ₂ κ (adjPhiInv φ₁ φ₂ κ z) = z := by
    have hopen : ∀ᶠ z in nhds y, 0 < (z - φ₂) * (1 - κ) / φ₁ :=
      hbase.continuousAt.eventually (lt_mem_nhds hy)
    filter_upwards [hopen] with z hz
    exact adj_inv_right hκ hφ.ne' hz
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse hcont hd hne hev

/-- **HM, (5.64)**, p. 292: investment `I(K̃') = Φ⁻¹(K̃'/K − 1 + δ)K` has derivative
`∂I/∂K̃' = 1/Φ'(I/K) =: q`. -/
theorem eq_5_64 {φ₁ φ₂ κ δ K Kt : ℝ} (hκ : κ ≠ 1) (hφ : 0 < φ₁) (hK : 0 < K)
    (hy : 0 < (Kt / K - 1 + δ - φ₂) * (1 - κ) / φ₁) :
    HasDerivAt (fun Kt' => adjPhiInv φ₁ φ₂ κ (Kt' / K - 1 + δ) * K)
      (1 / (φ₁ * (adjPhiInv φ₁ φ₂ κ (Kt / K - 1 + δ) * K / K) ^ (-κ))) Kt := by
  have hin : HasDerivAt (fun Kt' => Kt' / K - 1 + δ) (1 / K) Kt := by
    have h := (((hasDerivAt_id Kt).div_const K).sub_const 1).add_const δ
    simpa [one_div] using h
  have h := ((adj_inv_deriv hκ hφ hy).comp Kt hin).mul_const K
  rw [mul_div_cancel_right₀ _ hK.ne']
  convert h using 1
  · rfl
  · field_simp

/-- **HM, (5.66)**, p. 292: dividing (5.61) by `A_{t−1}`, with `K = kA_{t−1}`, `I = iA_{t−1}`,
`K̃' = k̃'A_t` and `A_t = a_tA_{t−1}`, gives `a_tk̃' = (1 − δ)k + Φ(i/k)k`. -/
theorem eq_5_66 {φ₁ φ₂ κ δ k i kt' A at_ : ℝ} (hA : 0 < A) :
    kt' * (at_ * A) = (1 - δ) * (k * A) + adjPhi φ₁ φ₂ κ (i * A / (k * A)) * (k * A) ↔
      at_ * kt' = (1 - δ) * k + adjPhi φ₁ φ₂ κ (i / k) * k := by
  rw [mul_div_mul_right _ _ hA.ne']
  constructor
  · intro h
    have : (at_ * kt') * A = ((1 - δ) * k + adjPhi φ₁ φ₂ κ (i / k) * k) * A := by linarith
    exact mul_right_cancel₀ hA.ne' this
  · intro h
    linear_combination A * h

/-- **HM, (5.67)**, p. 293: with `r' = αy'/k'` (5.37f) and the scaled capital law (5.66)
`a'k̃'' = (1 − δ)k' + Φ(i'/k')k'`, the return on one unit of investment
`e^{−ωd'}[r' − i'/k' + q'(1 − δ + Φ(i'/k'))]/q` equals `e^{−ωd'}(αy' − i' + q'a'k̃'')/(qk')`. -/
theorem eq_5_67 {ω d α δ y' i' k' q q' a' kt'' Φ' : ℝ} (hk : k' ≠ 0) (hq : q ≠ 0)
    (hcap : a' * kt'' = (1 - δ) * k' + Φ' * k') :
    Real.exp (-(ω * d)) * (α * y' / k' - i' / k' + q' * (1 - δ + Φ')) / q =
      Real.exp (-(ω * d)) * (α * y' - i' + q' * a' * kt'') / (q * k') := by
  rw [mul_assoc q' a', hcap]
  field_simp

/-- HM, pp. 291 and 293: with the parameters (5.63) at `x̄ = ā − 1 + δ > 0` (`φ₁ = x̄^κ`), the
stationary capital law `ak̃ = (1 − δ)k + Φ(i/k)k` with `k̃ = e^{ωp}k`, `a = āe^{−ωp}` and
`k, i > 0` forces `i/k = x̄` and `q = 1/Φ'(i/k) = 1`; the steady-state version of (5.65),
`1 = βa^{−η}e^{−ωp}(r − i/k + q(1 − δ + Φ(i/k)))`, is then
`1 = βa^{−η}e^{−ωp}(1 − δ + r)`, the Euler equation of §5.7.2. -/
theorem adj_steady_state {φ₂ κ δ ā ω p k i β η a r : ℝ} (hκ : κ ≠ 1) (hx : 0 < ā - 1 + δ)
    (hφ₂ : φ₂ = κ / (κ - 1) * (ā - 1 + δ)) (hk : 0 < k) (hi : 0 < i)
    (ha : a = ā * Real.exp (-(ω * p)))
    (hcap : a * (Real.exp (ω * p) * k) =
      (1 - δ) * k + adjPhi ((ā - 1 + δ) ^ κ) φ₂ κ (i / k) * k) :
    i / k = ā - 1 + δ ∧ 1 / ((ā - 1 + δ) ^ κ * (i / k) ^ (-κ)) = 1 ∧
      β * a ^ (-η) * Real.exp (-(ω * p)) * (r - i / k + 1 * (1 - δ +
        adjPhi ((ā - 1 + δ) ^ κ) φ₂ κ (i / k))) =
        β * a ^ (-η) * Real.exp (-(ω * p)) * (1 - δ + r) := by
  set x := ā - 1 + δ
  have h63 := (eq_5_63 (φ₁ := x ^ κ) (φ₂ := φ₂) hκ hx).mpr ⟨rfl, hφ₂⟩
  have hΦ : adjPhi (x ^ κ) φ₂ κ (i / k) = x := by
    have hak : a * (Real.exp (ω * p) * k) = ā * k := by
      rw [ha, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
    have : adjPhi (x ^ κ) φ₂ κ (i / k) * k = x * k := by simp only [x]; linarith
    exact mul_right_cancel₀ hk.ne' this
  have hik : i / k = x :=
    (adj_strictMono (φ₂ := φ₂) hκ (Real.rpow_pos_of_pos hx κ)).injOn (div_pos hi hk) hx
      (hΦ.trans h63.1.symm)
  refine ⟨hik, ?_, ?_⟩
  · rw [hik, h63.2, div_one]
  · rw [hΦ, hik]
    ring

end HM.WeightedResiduals
