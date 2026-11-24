/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.Preferences
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The decentralised economy

HM, §1.5.4, pp. 44–47. Firms rent capital at `r` and effective labour at `w` and produce with a
constant-returns technology; households own capital and supply labour.

* **Firms**: the first-order condition (1.53) `r = F₁(K, AL) = F₁(K/(AL), 1)` (`eq_1_53`),
  uniqueness of the scaled capital–labour ratio (`dc_ratio_unique`, footnote 25), Euler's theorem
  for homogeneous functions `F(K, N) = F₁K + F₂N` (`fn_26`), and the profit identity
  `D = AL(F₂(k̃, 1) − w)` (`dc_profit`).
* **(1.54) corrected**: the factor-market conditions are `w = F₂(K, AL)`, `r = F₁(K, AL)`; the book
  prints `w = F₁`, `r = F₂`. With `F = K^{1/2}N^{1/2}` at `(K, N) = (1, 4)`, `F₁ = 1 ≠ 1/4 = F₂`,
  so the printed `r = F₂` contradicts (1.53) (`eq_1_54_printed_false`).
* **Households**: aggregation over the unit mass (`dc_representative`); the derivative of the
  Lagrangian in `L_t` is `−u₂ + Λ_tw_tA_t`, so (1.57b) must read `u₂ = Λ_tw_tA_t`
  (`eq_1_57b`); the book prints `u₂ = Λ_tw_t`, which contradicts (1.58a) whenever `A_t ≠ 1`
  (`eq_1_57b_printed_false`).
* **(1.57) ⇒ (1.58)** (`eq_1_58`): with the corrected (1.57b) and the factor prices (1.54),
  the household's conditions and budget give the planner's conditions (1.37), (1.38) and the
  resource constraint (1.58c).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, (1.53), p. 44: **the firm's first-order condition.** With constant returns, the
marginal product of capital at `(K, AL)` equals that at `(K/(AL), 1)`: `F₁(K, AL) = F₁(k̃, 1)`,
`k̃ = K/(AL)` (`AL > 0`). -/
theorem eq_1_53 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A L K d₁ d₂ : ℝ} (hAL : 0 < A * L) (h1 : HasDerivAt (fun k => F k (A * L)) d₁ K)
    (h2 : HasDerivAt (fun k => F k 1) d₂ (K / (A * L))) : d₁ = d₂ := by
  have h1' : HasDerivAt (fun k => F k (A * L * 1)) d₁ K := by simpa using h1
  exact gr_F1_hom0 hF hAL h1' h2

/-- HM, footnote 25, p. 44: since `F₁(·, 1)` is strictly decreasing, the rental rate `r`
determines the scaled capital–labour ratio uniquely. -/
theorem dc_ratio_unique {F1 : ℝ → ℝ} (hF1 : StrictAntiOn F1 (Set.Ioi 0)) {k₁ k₂ r : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : F1 k₁ = r) (h₂ : F1 k₂ = r) : k₁ = k₂ :=
  hF1.injOn hk₁ hk₂ (h₁.trans h₂.symm)

/-- HM, footnote 26, p. 45: **Euler's theorem.** If `F(λx) = λF(x)` for `λ > 0` and `F` is
differentiable at `x = (K, N)`, then `F(K, N) = F₁(K, N)K + F₂(K, N)N` with
`F₁ = F′(1, 0)`, `F₂ = F′(0, 1)`. -/
theorem fn_26 {F : ℝ × ℝ → ℝ} (hF : ∀ l : ℝ, ∀ x : ℝ × ℝ, 0 < l → F (l • x) = l * F x)
    {K N : ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} (hd : HasFDerivAt F F' (K, N)) :
    F (K, N) = F' (1, 0) * K + F' (0, 1) * N := by
  have hpath : HasDerivAt (fun l : ℝ => l • ((K, N) : ℝ × ℝ)) ((1 : ℝ) • ((K, N) : ℝ × ℝ)) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const ((K, N) : ℝ × ℝ)
  rw [one_smul] at hpath
  have hd' : HasFDerivAt F F' ((fun l : ℝ => l • ((K, N) : ℝ × ℝ)) 1) := by simpa using hd
  have h1 := hd'.comp_hasDerivAt (1 : ℝ) hpath
  have heq : (fun l : ℝ => l * F (K, N)) =ᶠ[𝓝 1] F ∘ fun l : ℝ => l • ((K, N) : ℝ × ℝ) := by
    filter_upwards [lt_mem_nhds one_pos] with l hl
    simp only [Function.comp_apply, hF l (K, N) hl]
  have h2 : HasDerivAt (F ∘ fun l : ℝ => l • ((K, N) : ℝ × ℝ)) (F (K, N)) 1 := by
    have := (hasDerivAt_id (1 : ℝ)).mul_const (F (K, N))
    simp only [one_mul] at this
    exact this.congr_of_eventuallyEq heq.symm
  have := h2.unique h1
  rw [this]
  have hv : ((K, N) : ℝ × ℝ) = K • ((1 : ℝ), (0 : ℝ)) + N • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- HM, p. 45: **the profit identity.** With constant returns, `k̃ = K/(AL)`, the rental rate
`r = F₁(k̃, 1)` and Euler's theorem `F(k̃, 1) = F₁(k̃, 1)k̃ + F₂(k̃, 1)`, profits are
`D = F(K, AL) − rK − wAL = AL(F₂(k̃, 1) − w)`. -/
theorem dc_profit {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A L K w F1 F2 : ℝ} (hAL : 0 < A * L)
    (heuler : F (K / (A * L)) 1 = F1 * (K / (A * L)) + F2) :
    F K (A * L) - F1 * K - w * (A * L) = A * L * (F2 - w) := by
  have h := hF (A * L) (K / (A * L)) 1 hAL
  rw [mul_div_cancel₀ K hAL.ne', mul_one] at h
  rw [h, heuler]
  have e : A * L * (K / (A * L)) = K := mul_div_cancel₀ K hAL.ne'
  linear_combination F1 * e

/-- HM, (1.54), p. 45, **corrected**: the factor-market conditions are `w_t = F₂(K_t, A_tL_t)`
and `r_t = F₁(K_t, A_tL_t)`. **The printed version is wrong**: for `F(K, N) = K^{1/2}N^{1/2}` at
`(K, N) = (1, 4)`, `F₁ = 1` and `F₂ = 1/4`, so the printed `r = F₂` contradicts the firm's
condition (1.53) `r = F₁`, and the printed `w = F₁` exceeds the marginal product of labour. -/
theorem eq_1_54_printed_false :
    HasDerivAt (fun k => √k * √4) 1 1 ∧ HasDerivAt (fun n => √1 * √n) (1 / 4) 4 ∧
      (1 : ℝ) ≠ 1 / 4 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, by norm_num⟩
  · have := (Real.hasDerivAt_sqrt (one_ne_zero)).mul_const (√4)
    convert this using 1
    rw [h4, Real.sqrt_one]; norm_num
  · have := (Real.hasDerivAt_sqrt (by norm_num : (4 : ℝ) ≠ 0)).const_mul (√1)
    convert this using 1
    rw [h4, Real.sqrt_one]; norm_num

/-- HM, p. 46: **the representative household.** If every household `h ∈ [0, 1]` chooses the
same `x̄`, the aggregate `∫₀¹ x(h) dh` equals `x̄`. -/
theorem dc_representative (xbar : ℝ) : ∫ _ in (0 : ℝ)..1, xbar = xbar := by
  simp

/-- HM, (1.57b), p. 46, **corrected**: the derivative of the Lagrangian
`u(C_t, 1 − L_t) + Λ_t(w_tA_tL_t + (1 − δ + r_t)K_t − C_t − K_{t+1})` with respect to `L_t` is
`−u₂ + Λ_tw_tA_t`, so the first-order condition is `u₂ = Λ_tw_tA_t`. -/
theorem eq_1_57b {u : ℝ → ℝ → ℝ} {C L u2 Λ w A rest : ℝ}
    (hu : HasDerivAt (fun x => u C x) u2 (1 - L)) :
    HasDerivAt (fun y => u C (1 - y) + Λ * (w * A * y + rest)) (-u2 + Λ * w * A) L := by
  have hl : HasDerivAt (fun y : ℝ => 1 - y) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub 1
  have h1 : HasDerivAt (fun y => u C (1 - y)) (u2 * -1) L := hu.comp L hl
  have h2 : HasDerivAt (fun y => Λ * (w * A * y + rest)) (Λ * (w * A)) L := by
    simpa using (((hasDerivAt_id L).const_mul (w * A)).add_const rest).const_mul Λ
  convert h1.add h2 using 1
  ring

/-- HM, (1.57b), p. 46: **the printed first-order condition is wrong.** With the printed
`u₂ = Λ_tw_t` and `u₁ = Λ_t ≠ 0`, `u₂/u₁ = w_t`, which differs from (1.58a)
`u₂/u₁ = A_tF₂` (with `w_t = F₂ ≠ 0`) whenever `A_t ≠ 1`. -/
theorem eq_1_57b_printed_false {u1 u2 Λ w A : ℝ} (hΛ : Λ ≠ 0) (hw : w ≠ 0) (hA : A ≠ 1)
    (h57a : u1 = Λ) (h57b : u2 = Λ * w) : u2 / u1 ≠ A * w := by
  rw [h57a, h57b, mul_div_cancel_left₀ w hΛ]
  intro h
  exact hA (by
    have := mul_right_cancel₀ hw (show 1 * w = A * w by rw [one_mul]; exact h)
    exact this.symm)

/-- HM, (1.57)–(1.58), pp. 46–47: **the decentralised equilibrium satisfies the planner's
conditions.** With (1.57a) `u₁ = Λ_t`, the corrected (1.57b) `u₂ = Λ_tw_tA_t`, (1.57c)
`Λ_t = βΛ_{t+1}(1 − δ + r_{t+1})`, factor prices `w_t = F₂`, `r_{t+1} = F₁′`, the budget (1.55)
at equality and Euler's theorem `F = F₁K + F₂AL`: (1.58a) `u₂/u₁ = A_tF₂`, (1.58b)
`u₁/u₁′ = β(1 − δ + F₁′)` and (1.58c) `K_{t+1} = F + (1 − δ)K_t − C_t`. -/
theorem eq_1_58 {u1 u2 u1' Λ Λ' w r r' A L K K' C β δ F F1 F2 F1' : ℝ} (hu1 : 0 < u1)
    (hu1' : 0 < u1') (h57a : u1 = Λ) (h57b : u2 = Λ * w * A) (h57a' : u1' = Λ')
    (h57c : Λ = β * Λ' * (1 - δ + r')) (hw : w = F2) (hr : r = F1) (hr' : r' = F1')
    (h55 : K' - K = w * A * L + (r - δ) * K - C) (heuler : F = F1 * K + F2 * (A * L)) :
    u2 / u1 = A * F2 ∧ u1 / u1' = β * (1 - δ + F1') ∧ K' = F + (1 - δ) * K - C := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h57b, ← h57a, hw, div_eq_iff hu1.ne']; ring
  · rw [div_eq_iff hu1'.ne', h57a, h57c, h57a', hr']; ring
  · rw [heuler]; rw [hw, hr] at h55; linarith

end HM.BasicModels
