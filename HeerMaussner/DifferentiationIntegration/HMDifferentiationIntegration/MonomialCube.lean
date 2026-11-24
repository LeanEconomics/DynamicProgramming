/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.MonomialRules
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Monomial rules on the hypercube

HM, §14.3.3, pp. 801–803, (14.24)–(14.26) (Stroud (1971), pp. 230, 233). The integral over
`Cₙ = [−1, 1]ⁿ` with weight `1` (`cubeInt`) of a monomial is `∏ₖ ∫₋₁¹ z^{αₖ} dz`
(`cube_mono_integral`), with the one-dimensional moments `2/(k + 1)` for even `k` and `0` for odd
`k` (`cubeMoment`, `cube_moment_odd`, `cube_moment_even`).

* (14.25): the rule `B₀ f(0) + B₁ ∑ᵢ (f(eᵢ) + f(−eᵢ))`, `B₀ = 2ⁿ(3 − n)/3`, `B₁ = 2ⁿ/6`, has
  degree 3 (`eq_14_25`).
* (14.26): the rule with `r = √(2/5)`, `B₀ = 2ⁿ(8 − 5n)/9`, `B₁ = 2ⁿ·5/18`, `B₂ = 1/9` and the
  vertices `V` has degree 5 (`eq_14_26`).
* `cube_vertex_card`: `V` has `2ⁿ` distinct points (p. 803).

Both printed rules are correct; the node counts `2n + 1` and `2n + 2ⁿ + 1` are those of the sums.
-/

namespace HM.DifferentiationIntegration

open MeasureTheory Finset

/-- HM, p. 802: `I_{Cₙ}(f) = ∫_{[−1,1]ⁿ} f(x) dx`, the integral against the product of the
Lebesgue measures on `[−1, 1]`. -/
noncomputable def cubeInt {n : ℕ} (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, f x ∂(Measure.pi fun _ : Fin n => volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- The one-dimensional moments `∫₋₁¹ zᵏ dz`. -/
noncomputable def cubeMoment (k : ℕ) : ℝ := ∫ z in Set.Icc (-1 : ℝ) 1, z ^ k

/-- `∫₋₁¹ zᵏ dz = (1 − (−1)^{k+1})/(k + 1)`. -/
theorem cube_moment_eq (k : ℕ) : cubeMoment k = (1 - (-1) ^ (k + 1)) / (k + 1) := by
  rw [cubeMoment, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow]
  norm_num

/-- Odd moments vanish. -/
theorem cube_moment_odd {k : ℕ} (hk : Odd k) : cubeMoment k = 0 := by
  rw [cube_moment_eq, (hk.add_one).neg_one_pow]; ring

/-- Even moments are `2/(k + 1)`. -/
theorem cube_moment_even {k : ℕ} (hk : Even k) : cubeMoment k = 2 / (k + 1) := by
  rw [cube_moment_eq, (hk.add_one).neg_one_pow]; ring

/-- HM, p. 802: the integral of a monomial over `Cₙ` is `∏ₖ ∫₋₁¹ z^{αₖ} dz`. -/
theorem cube_mono_integral {n : ℕ} (α : Fin n → ℕ) :
    cubeInt (msMono α) = ∏ k, cubeMoment (α k) := by
  rw [cubeInt]
  exact integral_fintype_prod_eq_prod (fun k (x : ℝ) => x ^ α k)

/-- HM, p. 803: the set `V = {−1, 1}ⁿ` (scaled by `t ≠ 0`) has `2ⁿ` distinct points. -/
theorem cube_vertex_card (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (univ.image (msVertex (n := n) t)).card = 2 ^ n := by
  rw [card_image_of_injective _ (fun σ σ' h => ?_), card_univ, Fintype.card_pi,
    Fintype.card_bool, prod_const, card_univ, Fintype.card_fin]
  funext k
  have e := congrFun h k
  simp only [msVertex, mul_right_inj' ht, msSgn] at e
  cases hσ : σ k <;> cases hσ' : σ' k <;> simp_all <;> norm_num at e

/-- **(14.25)** (HM, p. 802; Stroud, p. 230): for `n ≥ 1` the rule
`B₀ f(0) + B₁ ∑ᵢ (f(eᵢ) + f(−eᵢ))`, `B₀ = 2ⁿ(3 − n)/3`, `B₁ = 2ⁿ/6`, has degree 3 for `I_{Cₙ}`. -/
theorem eq_14_25 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => msRule (2 ^ n * (3 - n) / 3) (2 ^ n / 6) 1 0 0 0 0 (msMono α))
      (fun α => cubeInt (msMono α)) 3 := by
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  constructor
  · intro α hα
    beta_reduce
    rw [cube_mono_integral]
    refine ms_exact3 cubeMoment (fun k hk => cube_moment_odd hk) ?_ ?_ α hα
    · rw [cube_moment_even (by decide)]; norm_num; ring
    · rw [cube_moment_even (by decide), cube_moment_even (by decide), hpow]; norm_num; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 4, by simp, ?_⟩
    beta_reduce
    rw [ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), cube_mono_integral,
      ms_prod_single, cube_moment_even (by decide), cube_moment_even (by decide)]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    norm_num
    intro h
    rw [pow_succ] at h
    have : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith

/-- **(14.26)** (HM, p. 802; Stroud, p. 233): for `n ≥ 1` the rule with `r = √(2/5)`,
`B₀ = 2ⁿ(8 − 5n)/9`, `B₁ = 2ⁿ·5/18`, `B₂ = 1/9`,
`B₀ f(0) + B₁ ∑ᵢ (f(reᵢ) + f(−reᵢ)) + B₂ ∑_{v ∈ V} f(v)`, has degree 5 for `I_{Cₙ}`. -/
theorem eq_14_26 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => msRule (2 ^ n * (8 - 5 * n) / 9) (2 ^ n * 5 / 18) √(2 / 5)
        (1 / 9) 1
        0 0 (msMono α)) (fun α => cubeInt (msMono α)) 5 := by
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hr2 : √(2 / 5 : ℝ) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hr4 : √(2 / 5 : ℝ) ^ 4 = 4 / 25 := by
    rw [show √(2 / 5 : ℝ) ^ 4 = (√(2 / 5 : ℝ) ^ 2) ^ 2 by ring, hr2]; norm_num
  have hr6 : √(2 / 5 : ℝ) ^ 6 = 8 / 125 := by
    rw [show √(2 / 5 : ℝ) ^ 6 = (√(2 / 5 : ℝ) ^ 2) ^ 3 by ring, hr2]; norm_num
  constructor
  · intro α hα
    beta_reduce
    rw [cube_mono_integral]
    refine ms_exact5 cubeMoment (fun k hk => cube_moment_odd hk) ?_ ?_ ?_ ?_ α hα
    · rw [cube_moment_even (by decide)]; norm_num; ring
    · rw [cube_moment_even (by decide), cube_moment_even (by decide), hpow, hr2]; norm_num; ring
    · rw [cube_moment_even (by decide), cube_moment_even (by decide), hpow, hr4]; norm_num; ring
    · intro h2
      have hpow2 : (2 : ℝ) ^ n = 4 * 2 ^ (n - 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      rw [cube_moment_even (by decide), cube_moment_even (by decide), hpow2]; norm_num; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 6, by simp, ?_⟩
    beta_reduce
    rw [ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), cube_mono_integral,
      ms_prod_single, cube_moment_even (by decide), cube_moment_even (by decide), hr6]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    norm_num
    intro h
    have : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith

end HM.DifferentiationIntegration
