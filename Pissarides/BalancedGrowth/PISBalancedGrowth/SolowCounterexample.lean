/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISBalancedGrowth.SolowSign
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# §3.4: a counterexample to the printed sign formula (3.36)

Pissarides, (3.36), p. 80. We exhibit an actual differentiable equilibrium path of (3.29)–(3.30)
along which tightness rises with the growth rate while the printed (3.36) predicts a fall.

Parameters: `f(k) = k^{1/4}`, `q(θ) = θ^{−1/2}`, `s = 3/5`, `δ = 1/5`, `λ = 2/5`, `β = 4/5`,
`ζ = 1/2`, `c = 3`. Writing `k = t⁴` and `y = √θ`, (3.29) gives
`g = (3/5)t^{−3} − (6/5)yt^{−4} − 1/5` and (3.30) becomes `A(t)y² + B(t)y − C(t) = 0` with
`A = 24/5 + (18/5)t^{−4}`, `B = 3(−(7/20)t^{−3} + 2/5)`, `C = (3/20)t`, so
`y(t) = (−B + √(B² + 4AC))/(2A)`. At `t = 1`: `y = 1/8`, `g = 1/4`, `y′ = −1/120`,
`dg/dt = −119/100 ≠ 0`; the inverse function theorem turns `t ↦ g` into a path `g ↦ (k, θ)`
near `g = 1/4`.

* `solowcex_root`: `y(t) > 0` is a root of `Ay² + By − C` for `t > 0`.
* `solowcex_derivs`: the strict derivatives of `y` and `g` at `t = 1`.
* `eq_3_36_printed_counterexample`: along the path, `k = 1` and `θ = 1/64` at `g = 1/4`,
  `∂θ/∂g > 0` (by the corrected `eq_3_36`, which gives the sign of the corrected expression
  `1/64`), while the printed (3.36) evaluates to `−31/64`. Here `r = 1/20 < g = 1/4`, as
  `solow_positive_effect` requires.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology

/-- Pissarides, (3.30), p. 78, for the counterexample: `A(t) = 24/5 + (18/5)/t⁴`. -/
noncomputable def solowcex_A (t : ℝ) : ℝ := 24 / 5 + 18 / 5 / t ^ 4

/-- Pissarides, (3.30), p. 78, for the counterexample: `B(t) = 3(−(7/20)/t³ + 2/5)`. -/
noncomputable def solowcex_B (t : ℝ) : ℝ := 3 * (-(7 / 20) / t ^ 3 + 2 / 5)

/-- Pissarides, (3.30), p. 78, for the counterexample: `C(t) = (3/20)t`. -/
noncomputable def solowcex_C (t : ℝ) : ℝ := 3 / 20 * t

/-- Pissarides, (3.30), p. 78, for the counterexample: `y(t) = √θ`, the positive root. -/
noncomputable def solowcex_Y (t : ℝ) : ℝ :=
  (-solowcex_B t + Real.sqrt (solowcex_B t ^ 2 + 4 * solowcex_A t * solowcex_C t)) /
    (2 * solowcex_A t)

/-- Pissarides, (3.29), p. 78, for the counterexample: the growth rate at which `(t⁴, y(t)²)`
solves (3.29), `g(t) = (3/5)/t³ − (6/5)y(t)/t⁴ − 1/5`. -/
noncomputable def solowcex_G (t : ℝ) : ℝ := 3 / 5 / t ^ 3 - 6 / 5 * solowcex_Y t / t ^ 4 - 1 / 5

/-- Pissarides, (3.30), p. 78 (counterexample): for `t > 0`, `y(t) > 0` and
`A(t)y(t)² + B(t)y(t) − C(t) = 0`. -/
theorem solowcex_root {t : ℝ} (ht : 0 < t) :
    0 < solowcex_Y t ∧
      solowcex_A t * solowcex_Y t ^ 2 + solowcex_B t * solowcex_Y t - solowcex_C t = 0 := by
  have hA : 0 < solowcex_A t := by unfold solowcex_A; positivity
  have hC : 0 < solowcex_C t := by unfold solowcex_C; positivity
  set A := solowcex_A t
  set B := solowcex_B t
  set C := solowcex_C t
  have hD : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  have hs := Real.sq_sqrt hD
  have hsB : |B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hpos : 0 < -B + Real.sqrt (B ^ 2 + 4 * A * C) := by
    have := le_abs_self B; linarith
  have hY : solowcex_Y t = (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := rfl
  refine ⟨by rw [hY]; exact div_pos hpos (by positivity), ?_⟩
  have hA0 : A ≠ 0 := hA.ne'
  have e : A * solowcex_Y t ^ 2 + B * solowcex_Y t - C =
      (Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 - (B ^ 2 + 4 * A * C)) / (4 * A) := by
    rw [hY]; field_simp; ring
  rw [e, hs, sub_self, zero_div]

/-- Pissarides, (3.36), p. 80 (counterexample): at `t = 1`, `y = 1/8`, `g = 1/4`, and `y` and `g`
have strict derivatives `−1/120` and `−119/100`. -/
theorem solowcex_derivs :
    solowcex_Y 1 = 1 / 8 ∧ solowcex_G 1 = 1 / 4 ∧ HasStrictDerivAt solowcex_Y (-1 / 120) 1 ∧
      HasStrictDerivAt solowcex_G (-119 / 100) 1 := by
  have hA1 : solowcex_A 1 = 42 / 5 := by unfold solowcex_A; norm_num
  have hB1 : solowcex_B 1 = 3 / 20 := by unfold solowcex_B; norm_num
  have hC1 : solowcex_C 1 = 3 / 20 := by unfold solowcex_C; norm_num
  have hs1 : Real.sqrt (solowcex_B 1 ^ 2 + 4 * solowcex_A 1 * solowcex_C 1) = 9 / 4 := by
    rw [hA1, hB1, hC1, show ((3 : ℝ) / 20) ^ 2 + 4 * (42 / 5) * (3 / 20) = (9 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hY1 : solowcex_Y 1 = 1 / 8 := by
    simp only [solowcex_Y]; rw [hs1, hB1, hA1]; norm_num
  have hp4 : HasStrictDerivAt (fun t : ℝ => t ^ 4) 4 1 :=
    (hasStrictDerivAt_pow 4 (1 : ℝ)).congr_deriv (by norm_num)
  have hp3 : HasStrictDerivAt (fun t : ℝ => t ^ 3) 3 1 :=
    (hasStrictDerivAt_pow 3 (1 : ℝ)).congr_deriv (by norm_num)
  have hAd : HasStrictDerivAt solowcex_A (-72 / 5) 1 := by
    have := ((hasStrictDerivAt_const (1 : ℝ) (18 / 5 : ℝ)).fun_div hp4 (by norm_num)).const_add
      (24 / 5 : ℝ)
    exact this.congr_deriv (by norm_num)
  have hBd : HasStrictDerivAt solowcex_B (63 / 20) 1 := by
    have := (((hasStrictDerivAt_const (1 : ℝ) (-(7 / 20) : ℝ)).fun_div hp3 (by norm_num)).add_const
      (2 / 5 : ℝ)).const_mul (3 : ℝ)
    exact this.congr_deriv (by norm_num)
  have hCd : HasStrictDerivAt solowcex_C (3 / 20) 1 := by
    have := (hasStrictDerivAt_id (1 : ℝ)).const_mul (3 / 20 : ℝ)
    exact this.congr_deriv (by norm_num)
  have hDd : HasStrictDerivAt (fun t => solowcex_B t ^ 2 + 4 * solowcex_A t * solowcex_C t)
      (-531 / 200) 1 := by
    have := (hBd.pow 2).add ((hAd.const_mul 4).mul hCd)
    refine this.congr_deriv ?_
    rw [hA1, hB1, hC1]; norm_num
  have hsq := hDd.sqrt (by rw [hA1, hB1, hC1]; norm_num)
  have hYd : HasStrictDerivAt solowcex_Y (-1 / 120) 1 := by
    have := (hBd.neg.add hsq).fun_div (hAd.const_mul 2) (by rw [hA1]; norm_num)
    refine this.congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [hs1, hA1, hB1]; norm_num
  have hGd : HasStrictDerivAt solowcex_G (-119 / 100) 1 := by
    have h1 := (hasStrictDerivAt_const (1 : ℝ) (3 / 5 : ℝ)).fun_div hp3 (by norm_num)
    have h2 := (hYd.const_mul (6 / 5 : ℝ)).fun_div hp4 (by norm_num)
    have := (h1.sub h2).sub (hasStrictDerivAt_const (1 : ℝ) (1 / 5 : ℝ))
    refine this.congr_deriv ?_
    rw [hY1]; norm_num
  refine ⟨hY1, ?_, hYd, hGd⟩
  simp only [solowcex_G]; rw [hY1]; norm_num

/-- Pissarides, (3.36), p. 80, as printed, is false. With `f(k) = k^{1/4}`,
`q(θ) = θ^{−1/2}`, `s = 3/5`, `δ = 1/5`, `λ = 2/5`, `β = 4/5`, `ζ = 1/2`, `c = 3`, there is a
path `g ↦ (k(g), θ(g))` solving (3.29) and (3.30) for all growth rates near `g = 1/4`, with
`k(1/4) = 1`, `θ(1/4) = 1/64` (so `r = 1/20 < g`), along which `∂θ/∂g > 0`; the corrected
(3.36) is `1/64 > 0` while the printed (3.36) is `−31/64 < 0`. -/
theorem eq_3_36_printed_counterexample :
    let q : ℝ → ℝ := fun x => x ^ (-1 / 2 : ℝ)
    ∃ (k θ : ℝ → ℝ) (θ' : ℝ), k (1 / 4) = 1 ∧ θ (1 / 4) = 1 / 64 ∧
      HasDerivAt θ θ' (1 / 4) ∧ 0 < θ' ∧
      (∀ᶠ x in 𝓝 (1 / 4 : ℝ), 0 < k x ∧
        3 / 5 * k x ^ (1 / 4 : ℝ) - (x + 1 / 5) * k x - 2 / 5 * 3 / q (θ x) = 0 ∧
        income_jc q (1 / 4 * k x ^ ((1 / 4 : ℝ) - 1) - 1 / 5 + 2 / 5 - x) (4 / 5) (1 / 2) 3
          ((1 - 1 / 4) * k x ^ (1 / 4 : ℝ)) (θ x) = 0) ∧
      1 / 4 * (1 - 1 / 4) * (1 - 4 / 5) * k (1 / 4) ^ (1 / 4 : ℝ) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) +
        (1 / 4 * (1 - 1 / 4 + 3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) *
          (3 / q (θ (1 / 4))) = 1 / 64 ∧
      1 / 4 * (1 - 1 / 4) * k (1 / 4) ^ (1 / 4 : ℝ) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) +
        (1 / 4 * (1 - 1 / 4 + 3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) *
          (3 / q (θ (1 / 4))) = -31 / 64 ∧
      1 / 4 * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - 1 / 5 < 1 / 4 := by
  intro q
  obtain ⟨hY1, hG1, hYd, hGd⟩ := solowcex_derivs
  have hne : (-119 / 100 : ℝ) ≠ 0 := by norm_num
  set Ti := hGd.localInverse solowcex_G (-119 / 100) 1 hne with hTi
  have hTid : HasStrictDerivAt Ti (-119 / 100)⁻¹ (solowcex_G 1) := hGd.to_localInverse hne
  have hright := hGd.eventually_right_inverse hne
  have hT1 : Ti (solowcex_G 1) = 1 := (hGd.eventually_left_inverse hne).self_of_nhds
  rw [hG1] at hTid hright hT1
  have hev : ∀ᶠ x in 𝓝 (1 / 4 : ℝ), 0 < Ti x := by
    have hc : Tendsto Ti (𝓝 (1 / 4)) (𝓝 1) := by
      have := hTid.hasDerivAt.continuousAt.tendsto; rwa [hT1] at this
    exact hc.eventually (lt_mem_nhds one_pos)
  -- rpow identities on the path
  have rk : ∀ T : ℝ, 0 < T → (T ^ 4) ^ (1 / 4 : ℝ) = T := fun T hT => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have rk' : ∀ T : ℝ, 0 < T → (T ^ 4) ^ ((1 / 4 : ℝ) - 1) = 1 / T ^ 3 := fun T hT => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, show ((4 : ℕ) : ℝ) * ((1 / 4 : ℝ) - 1) = -3 by
      norm_num, Real.rpow_neg hT.le]
    norm_num
  have rq : ∀ Y : ℝ, 0 < Y → q (Y ^ 2) = 1 / Y := fun Y hY => by
    simp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le, show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by
      norm_num, Real.rpow_neg_one, one_div]
  set k : ℝ → ℝ := fun x => Ti x ^ 4 with hk
  set θ : ℝ → ℝ := fun x => solowcex_Y (Ti x) ^ 2 with hθ
  have hk14 : k (1 / 4) = 1 := by simp only [hk, hT1]; norm_num
  have hθ14 : θ (1 / 4) = 1 / 64 := by simp only [hθ, hT1, hY1]; norm_num
  have hq64 : q (θ (1 / 4)) = 8 := by
    rw [hθ14, show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, rq _ (by norm_num)]; norm_num
  -- the path solves (3.29) and (3.30) near `g = 1/4`
  have hpath : ∀ᶠ x in 𝓝 (1 / 4 : ℝ), 0 < k x ∧
      3 / 5 * k x ^ (1 / 4 : ℝ) - (x + 1 / 5) * k x - 2 / 5 * 3 / q (θ x) = 0 ∧
      income_jc q (1 / 4 * k x ^ ((1 / 4 : ℝ) - 1) - 1 / 5 + 2 / 5 - x) (4 / 5) (1 / 2) 3
        ((1 - 1 / 4) * k x ^ (1 / 4 : ℝ)) (θ x) = 0 := by
    have kekey : ∀ T Y x : ℝ, 0 < T → 0 < Y → x = 3 / 5 / T ^ 3 - 6 / 5 * Y / T ^ 4 - 1 / 5 →
        3 / 5 * (T ^ 4) ^ (1 / 4 : ℝ) - (x + 1 / 5) * T ^ 4 - 2 / 5 * 3 / q (Y ^ 2) = 0 := by
      intro T Y x hT hY hx
      rw [rk T hT, rq Y hY, hx]
      field_simp
      ring
    have jckey : ∀ T Y x : ℝ, 0 < T → 0 < Y → x = 3 / 5 / T ^ 3 - 6 / 5 * Y / T ^ 4 - 1 / 5 →
        income_jc q (1 / 4 * (T ^ 4) ^ ((1 / 4 : ℝ) - 1) - 1 / 5 + 2 / 5 - x) (4 / 5) (1 / 2) 3
          ((1 - 1 / 4) * (T ^ 4) ^ (1 / 4 : ℝ)) (Y ^ 2) =
          -(solowcex_A T * Y ^ 2 + solowcex_B T * Y - solowcex_C T) := by
      intro T Y x hT hY hx
      simp only [income_jc, solowcex_A, solowcex_B, solowcex_C]
      rw [rk T hT, rk' T hT, rq Y hY, hx]
      field_simp
      ring
    filter_upwards [hev, hright] with x hx hgx
    obtain ⟨hY, hroot⟩ := solowcex_root hx
    have hgx' : x = 3 / 5 / Ti x ^ 3 - 6 / 5 * solowcex_Y (Ti x) / Ti x ^ 4 - 1 / 5 :=
      calc x = solowcex_G (Ti x) := hgx.symm
        _ = _ := rfl
    refine ⟨by simp only [hk]; positivity, ?_, ?_⟩
    · exact kekey _ _ _ hx hY hgx'
    · simp only [hk, hθ]
      rw [jckey _ _ _ hx hY hgx', hroot, neg_zero]
  -- derivatives along the path
  have hTd : HasDerivAt Ti (-100 / 119) (1 / 4) := by
    have := hTid.hasDerivAt; rwa [show ((-119 / 100 : ℝ))⁻¹ = -100 / 119 by norm_num] at this
  have hkd : HasDerivAt k (4 * Ti (1 / 4) ^ 3 * (-100 / 119)) (1 / 4) := by
    have := (hasDerivAt_pow 4 (Ti (1 / 4))).comp (1 / 4) hTd
    exact this.congr_deriv (by norm_num)
  have hYd' : HasDerivAt solowcex_Y (-1 / 120) (Ti (1 / 4)) := by rw [hT1]; exact hYd.hasDerivAt
  have hθd : HasDerivAt θ (2 * solowcex_Y (Ti (1 / 4)) * (-1 / 120 * (-100 / 119))) (1 / 4) := by
    have := (hasDerivAt_pow 2 (solowcex_Y (Ti (1 / 4)))).comp (1 / 4) (hYd'.comp (1 / 4) hTd)
    exact this.congr_deriv (by norm_num)
  have hqd : HasDerivAt q ((-1 / 2) * (1 / 64 : ℝ) ^ ((-1 / 2 : ℝ) - 1)) (θ (1 / 4)) := by
    rw [hθ14]; exact Real.hasDerivAt_rpow_const (Or.inl (by norm_num))
  have hq'neg : (-1 / 2) * (1 / 64 : ℝ) ^ ((-1 / 2 : ℝ) - 1) < 0 := by
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 1 / 64 by norm_num) ((-1 / 2 : ℝ) - 1)
    linarith
  have h36 := eq_3_36 (s := 3 / 5) (δ := 1 / 5) (lam := 2 / 5) (β := 4 / 5) (ζ := 1 / 2) (c := 3)
    (α := 1 / 4) hkd hθd hqd (by rw [hk14]; norm_num) (by rw [hq64]; norm_num) hq'neg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hk14, Real.one_rpow]; norm_num) (by rw [hk14, Real.one_rpow]; norm_num)
    (hpath.mono fun x hx => hx.2.1) (hpath.mono fun x hx => hx.2.2)
  have hEc : 1 / 4 * (1 - 1 / 4) * (1 - 4 / 5) * k (1 / 4) ^ (1 / 4 : ℝ) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) +
        (1 / 4 * (1 - 1 / 4 + 3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) *
          (3 / q (θ (1 / 4))) = 1 / 64 := by
    rw [hk14, Real.one_rpow, Real.one_rpow, hq64]; norm_num
  have hpos : 0 < 2 * solowcex_Y (Ti (1 / 4)) * (-1 / 120 * (-100 / 119)) :=
    h36.1.2 (by rw [hEc]; norm_num)
  refine ⟨k, θ, _, hk14, hθ14, hθd, hpos, hpath, hEc, ?_, ?_⟩
  · rw [hk14, Real.one_rpow, Real.one_rpow, hq64]; norm_num
  · rw [hk14, Real.one_rpow]; norm_num

end Pissarides.BalancedGrowth
