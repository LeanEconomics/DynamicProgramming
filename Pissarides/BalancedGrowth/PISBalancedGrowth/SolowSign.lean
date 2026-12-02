/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISBalancedGrowth.SolowClosure

/-!
# §3.4: the sign of the growth effect with a constant saving rate, (3.36)–(3.37)

Pissarides, pp. 80–81. Cobb–Douglas production `f(k) = k^α`, `0 < α < 1`, so (3.29) and (3.30)
read `sk^α − (g + δ)k = λc/q(θ)` and
`(1 − β)(1 − α)k^α − βcθ/(1 − ζ) − ((αk^{α−1} − δ + λ − g)/q(θ))c = 0`.

* `eq_3_36_linear`: differentiating both along a solution path `(k(g), θ(g))` gives the linear
  system `Dk′ + aθ′ = k`, `Pk′ + bθ′ = −c/q(θ)` with `D = αsk^{α−1} − (g + δ)`,
  `a = λcq′/q²`, `P = α(1 − α)k^{α−2}[(1 − β)k + c/q]`, `b = −βc/(1 − ζ) + ρcq′/q²`.
* `solow_cramer`, `eq_3_36`: on the KE branch (`D < 0`) the sign of `∂θ/∂g` is the sign of the
  corrected (3.36),
  `α(1 − α)(1 − β)k^α/D + ([α(1 − α + s)k^{α−1} − (g + δ)]/D)(c/q(θ))`;
  the printed first term lacks `(1 − β)` (`eq_3_36_printed`).
* `solow_growth_lowers_theta`: when `r = αk^{α−1} − δ > g` (the book's maintained `g < r`), both
  the corrected and the printed expressions are negative, so `∂θ/∂g < 0`;
  `solow_positive_effect`: a positive effect of growth on tightness needs `r ≤ g`.
* `eq_3_37`: `α(1 − α + s)k^{α−1} − (g + δ) = (1 − α + s)(r + δ) − (g + δ)`;
  `solow_plausible_values`: the book's values give `0.0145` and satisfy `k₀ < k < k₁`
  (`solow_plausible_range`), and `∂θ/∂g < 0` there (`solow_plausible_negative`).

Corrections: (3.36) lacks the factor `(1 − β)` in its first term. The book's remark that "a
positive effect ... is within the range of feasible parameter values" holds only with `r ≤ g`,
outside the maintained `g < r` of §3.3; a printed-sign counterexample (with `r < g`) is in
`SolowCounterexample`.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology

/-- Pissarides, (3.36), p. 80 ("differentiation of (3.29) and (3.30)"): let `k(g) > 0` and
`θ(g)` be differentiable at `g` and solve (3.29) and (3.30) with `f(k) = k^α` for all growth
rates near `g`, with `q` differentiable at `θ(g)`, `q(θ(g)) ≠ 0`. Then
`(αsk^{α−1} − (g + δ))k′ + (λcq′/q²)θ′ = k` and
`[(1 − β)α(1 − α)k^{α−1} + α(1 − α)k^{α−2}(c/q)]k′ + (−βc/(1 − ζ) + ρcq′/q²)θ′ = −c/q`, with
`ρ = αk^{α−1} − δ + λ − g`. -/
theorem eq_3_36_linear {q k θ : ℝ → ℝ} {s δ lam β ζ c α g k' θ' q' : ℝ}
    (hk : HasDerivAt k k' g) (hθ : HasDerivAt θ θ' g) (hq : HasDerivAt q q' (θ g))
    (hk0 : 0 < k g) (hq0 : q (θ g) ≠ 0)
    (hKE : ∀ᶠ x in 𝓝 g, s * k x ^ α - (x + δ) * k x - lam * c / q (θ x) = 0)
    (hJC : ∀ᶠ x in 𝓝 g,
      income_jc q (α * k x ^ (α - 1) - δ + lam - x) β ζ c ((1 - α) * k x ^ α) (θ x) = 0) :
    (α * s * k g ^ (α - 1) - (g + δ)) * k' + lam * c * q' / q (θ g) ^ 2 * θ' = k g ∧
      ((1 - β) * (α * (1 - α) * k g ^ (α - 1)) +
          α * (1 - α) * k g ^ (α - 2) * (c / q (θ g))) * k' +
        (-(β * c / (1 - ζ)) + (α * k g ^ (α - 1) - δ + lam - g) * c * q' / q (θ g) ^ 2) * θ' =
        -(c / q (θ g)) := by
  have hkα : HasDerivAt (fun x => k x ^ α) (k' * α * k g ^ (α - 1)) g :=
    hk.rpow_const (Or.inl hk0.ne')
  have hkα1 : HasDerivAt (fun x => k x ^ (α - 1)) (k' * (α - 1) * k g ^ (α - 1 - 1)) g :=
    hk.rpow_const (Or.inl hk0.ne')
  have hqθ : HasDerivAt (fun x => q (θ x)) (q' * θ') g := hq.comp g hθ
  have hinv : HasDerivAt (fun x => (q (θ x))⁻¹) (-(q' * θ') / q (θ g) ^ 2) g := hqθ.inv hq0
  have e2 : α - 1 - 1 = α - 2 := by ring
  rw [e2] at hkα1
  refine ⟨?_, ?_⟩
  · have hD : HasDerivAt (fun x => s * k x ^ α - (x + δ) * k x - lam * c * (q (θ x))⁻¹)
        (s * (k' * α * k g ^ (α - 1)) - (1 * k g + (g + δ) * k') -
          lam * c * (-(q' * θ') / q (θ g) ^ 2)) g :=
      ((hkα.const_mul s).sub (((hasDerivAt_id g).add_const δ).mul hk)).sub
        (hinv.const_mul (lam * c))
    have h0 : HasDerivAt (fun x => s * k x ^ α - (x + δ) * k x - lam * c * (q (θ x))⁻¹) 0 g :=
      (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq
        (hKE.mono fun x hx => by rw [← hx]; ring)
    have := hD.unique h0
    linear_combination this
  · have hρ : HasDerivAt (fun x => (α * k x ^ (α - 1) - δ + lam - x) * c)
        ((α * (k' * (α - 1) * k g ^ (α - 2)) - 1) * c) g :=
      (((((hkα1.const_mul α).sub_const δ).add_const lam).sub (hasDerivAt_id g))).mul_const c
    have hD : HasDerivAt (fun x => (1 - β) * ((1 - α) * k x ^ α) - β * c * θ x / (1 - ζ) -
          (α * k x ^ (α - 1) - δ + lam - x) * c * (q (θ x))⁻¹)
        ((1 - β) * ((1 - α) * (k' * α * k g ^ (α - 1))) - β * c * θ' / (1 - ζ) -
          ((α * (k' * (α - 1) * k g ^ (α - 2)) - 1) * c * (q (θ g))⁻¹ +
            (α * k g ^ (α - 1) - δ + lam - g) * c * (-(q' * θ') / q (θ g) ^ 2))) g :=
      (((hkα.const_mul (1 - α)).const_mul (1 - β)).sub
        ((hθ.const_mul (β * c)).div_const (1 - ζ))).sub (hρ.mul hinv)
    have h0 : HasDerivAt (fun x => (1 - β) * ((1 - α) * k x ^ α) - β * c * θ x / (1 - ζ) -
        (α * k x ^ (α - 1) - δ + lam - x) * c * (q (θ x))⁻¹) 0 g :=
      (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq
        (hJC.mono fun x hx => by rw [← hx, income_jc]; ring)
    have := hD.unique h0
    linear_combination this

/-- Pissarides, (3.36), p. 80 (Cramer's rule): if `Dk′ + aθ′ = k` and `Pk′ + bθ′ = −X` with
`D < 0`, `a < 0`, `P > 0`, `b < 0`, then `θ′ = −D·E/(bD − aP)` where `E = (kP + DX)/D`, and
`bD − aP > 0`; so `θ′` has the sign of `E`. -/
theorem solow_cramer {D a P b k X k' θ' : ℝ} (hD : D < 0) (ha : a < 0) (hP : 0 < P) (hb : b < 0)
    (h1 : D * k' + a * θ' = k) (h2 : P * k' + b * θ' = -X) :
    0 < b * D - a * P ∧ θ' = -(D * ((k * P + D * X) / D)) / (b * D - a * P) ∧
      (0 < θ' ↔ 0 < (k * P + D * X) / D) ∧ (θ' < 0 ↔ (k * P + D * X) / D < 0) := by
  have hdet : 0 < b * D - a * P := by nlinarith
  have hθ : θ' * (b * D - a * P) = -(k * P + D * X) := by linear_combination (-P) * h1 + D * h2
  have hE : D * ((k * P + D * X) / D) = k * P + D * X := mul_div_cancel₀ _ hD.ne
  have hθ' : θ' = -(D * ((k * P + D * X) / D)) / (b * D - a * P) := by
    rw [hE, eq_div_iff hdet.ne', hθ]
  refine ⟨hdet, hθ', ?_, ?_⟩
  · rw [hθ', lt_div_iff₀ hdet, zero_mul, neg_pos]
    constructor
    · intro h; by_contra hc; nlinarith [not_lt.mp hc]
    · intro h; nlinarith
  · rw [hθ', div_lt_iff₀ hdet, zero_mul, neg_lt_zero]
    constructor
    · intro h; by_contra hc; nlinarith [not_lt.mp hc]
    · intro h; nlinarith

/-- Pissarides, (3.36), p. 80, corrected: for `f(k) = k^α`, `k > 0`,
`D = αsk^{α−1} − (g + δ)` and `P = (1 − β)α(1 − α)k^{α−1} + α(1 − α)k^{α−2}X`, the
quantity `(kP + DX)/D` is
`α(1 − α)(1 − β)k^α/D + ([α(1 − α + s)k^{α−1} − (g + δ)]/D)X` (real division, so the
identity holds also at `D = 0`). -/
theorem solow_corrected_form {α s g δ β k X : ℝ} (hk : 0 < k) :
    (k * ((1 - β) * (α * (1 - α) * k ^ (α - 1)) + α * (1 - α) * k ^ (α - 2) * X) +
        (α * s * k ^ (α - 1) - (g + δ)) * X) / (α * s * k ^ (α - 1) - (g + δ)) =
      α * (1 - α) * (1 - β) * k ^ α / (α * s * k ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k ^ (α - 1) - (g + δ)) / (α * s * k ^ (α - 1) - (g + δ)) * X := by
  have e1 : k * k ^ (α - 1) = k ^ α := by
    rw [Real.rpow_sub_one hk.ne']; field_simp
  have e2 : k * k ^ (α - 2) = k ^ (α - 1) := by
    rw [show α - 2 = α - 1 - 1 by ring, Real.rpow_sub_one hk.ne' (α - 1)]; field_simp
  rw [div_mul_eq_mul_div, ← add_div]
  congr 1
  linear_combination (1 - β) * α * (1 - α) * e1 + α * (1 - α) * X * e2

/-- Pissarides, (3.36), p. 80: along a solution path of (3.29)–(3.30) with `f(k) = k^α`, on the
KE branch `αsk^{α−1} < g + δ`, with `q′ < 0`, `λ, c, β > 0`, `β < 1`, `ζ < 1`, `q > 0` and
`ρ = αk^{α−1} − δ + λ − g ≥ 0`, the sign of `∂θ/∂g` is the sign of the corrected (3.36),
`α(1 − α)(1 − β)k^α/D + ([α(1 − α + s)k^{α−1} − (g + δ)]/D)(c/q(θ))`. -/
theorem eq_3_36 {q k θ : ℝ → ℝ} {s δ lam β ζ c α g k' θ' q' : ℝ}
    (hk : HasDerivAt k k' g) (hθ : HasDerivAt θ θ' g) (hq : HasDerivAt q q' (θ g))
    (hk0 : 0 < k g) (hq0 : 0 < q (θ g)) (hq' : q' < 0) (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hβ1 : β < 1) (hζ1 : ζ < 1)
    (hρ : 0 ≤ α * k g ^ (α - 1) - δ + lam - g) (hD : α * s * k g ^ (α - 1) < g + δ)
    (hKE : ∀ᶠ x in 𝓝 g, s * k x ^ α - (x + δ) * k x - lam * c / q (θ x) = 0)
    (hJC : ∀ᶠ x in 𝓝 g,
      income_jc q (α * k x ^ (α - 1) - δ + lam - x) β ζ c ((1 - α) * k x ^ α) (θ x) = 0) :
    (0 < θ' ↔ 0 < α * (1 - α) * (1 - β) * k g ^ α / (α * s * k g ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k g ^ (α - 1) - (g + δ)) / (α * s * k g ^ (α - 1) - (g + δ)) *
          (c / q (θ g))) ∧
    (θ' < 0 ↔ α * (1 - α) * (1 - β) * k g ^ α / (α * s * k g ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k g ^ (α - 1) - (g + δ)) / (α * s * k g ^ (α - 1) - (g + δ)) *
          (c / q (θ g)) < 0) := by
  obtain ⟨h1, h2⟩ := eq_3_36_linear hk hθ hq hk0 hq0.ne' hKE hJC
  have hD' : α * s * k g ^ (α - 1) - (g + δ) < 0 := by linarith
  have hq2 : 0 < q (θ g) ^ 2 := by positivity
  have ha : lam * c * q' / q (θ g) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hlam hc) hq') hq2
  have hP : 0 < (1 - β) * (α * (1 - α) * k g ^ (α - 1)) +
      α * (1 - α) * k g ^ (α - 2) * (c / q (θ g)) := by
    have : 0 < 1 - α := by linarith
    have : 0 < 1 - β := by linarith
    have := Real.rpow_pos_of_pos hk0 (α - 1)
    have := Real.rpow_pos_of_pos hk0 (α - 2)
    have : 0 < c / q (θ g) := div_pos hc hq0
    positivity
  have hb : -(β * c / (1 - ζ)) + (α * k g ^ (α - 1) - δ + lam - g) * c * q' / q (θ g) ^ 2 < 0 := by
    have h1 : 0 < β * c / (1 - ζ) := div_pos (mul_pos hβ hc) (by linarith)
    have h2 : (α * k g ^ (α - 1) - δ + lam - g) * c * q' / q (θ g) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρ hc.le)
        hq'.le) hq2.le
    linarith
  obtain ⟨-, -, hpos, hneg⟩ := solow_cramer hD' ha hP hb h1 h2
  rw [solow_corrected_form hk0] at hpos hneg
  exact ⟨hpos, hneg⟩

/-- Pissarides, (3.36), p. 80, as printed: the printed expression (first term without `1 − β`)
exceeds the corrected one by `βα(1 − α)k^α/D`, which is negative on the KE branch `D < 0`. -/
theorem eq_3_36_printed {α β k D Y X : ℝ} (hD : D ≠ 0) :
    α * (1 - α) * k / D + Y / D * X - (α * (1 - α) * (1 - β) * k / D + Y / D * X) =
      β * (α * (1 - α) * k) / D := by
  field_simp
  ring

/-- Pissarides, pp. 80–81: if `r = αk^{α−1} − δ > g` (the maintained `g < r` of §3.3), and
(3.29) holds with `λc/q(θ) > 0` (so `sk^{α−1} > g + δ`), then
`α(1 − α + s)k^{α−1} − (g + δ) ≥ 0`; hence on the KE branch (`D < 0`) both the corrected and
the printed (3.36) are negative: growth lowers tightness. -/
theorem solow_growth_lowers_theta {α s g δ β k X : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (hβ1 : β < 1) (hX : 0 ≤ X) (hr : g < α * k ^ (α - 1) - δ)
    (hKE : g + δ < s * k ^ (α - 1)) (hD : α * s * k ^ (α - 1) < g + δ) :
    0 ≤ α * (1 - α + s) * k ^ (α - 1) - (g + δ) ∧
      α * (1 - α) * (1 - β) * k ^ α / (α * s * k ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k ^ (α - 1) - (g + δ)) / (α * s * k ^ (α - 1) - (g + δ)) * X < 0 ∧
      α * (1 - α) * k ^ α / (α * s * k ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k ^ (α - 1) - (g + δ)) / (α * s * k ^ (α - 1) - (g + δ)) * X < 0 := by
  set K : ℝ := k ^ (α - 1) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hk _
  have hnum : 0 ≤ α * (1 - α + s) * K - (g + δ) := by
    by_contra hc
    have hc' : α * (1 - α + s) * K < g + δ := by linarith [not_le.mp hc]
    -- from `r > g`: `1 − α + s < 1`, i.e. `s < α`
    have h1 : s < α := by
      have : α * (1 - α + s) * K < α * K := by linarith
      have := lt_of_mul_lt_mul_right (by linarith : (1 - α + s) * (α * K) < 1 * (α * K))
        (by positivity)
      linarith
    -- from (3.29): `α(1 − α + s) < s`, i.e. `α < s`
    have h2 : α < s := by
      have : α * (1 - α + s) * K < s * K := by linarith
      have h3 := lt_of_mul_lt_mul_right this hK0.le
      nlinarith
    linarith
  have hD' : α * s * K - (g + δ) < 0 := by linarith
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk _
  have t1 : α * (1 - α) * (1 - β) * k ^ α / (α * s * K - (g + δ)) < 0 :=
    div_neg_of_pos_of_neg (by have : 0 < 1 - α := by linarith
                              have : 0 < 1 - β := by linarith
                              positivity) hD'
  have t1' : α * (1 - α) * k ^ α / (α * s * K - (g + δ)) < 0 :=
    div_neg_of_pos_of_neg (by have : 0 < 1 - α := by linarith
                              positivity) hD'
  have t2 : (α * (1 - α + s) * K - (g + δ)) / (α * s * K - (g + δ)) * X ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hnum hD'.le) hX
  exact ⟨hnum, by linarith, by linarith⟩

/-- Pissarides, p. 81: "A positive effect, however, is within the range of feasible parameter
values": by `solow_growth_lowers_theta`, a positive corrected (3.36) on the KE branch with
(3.29) requires `r = αk^{α−1} − δ ≤ g`. -/
theorem solow_positive_effect {α s g δ β k X : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (hβ1 : β < 1) (hX : 0 ≤ X) (hKE : g + δ < s * k ^ (α - 1))
    (hD : α * s * k ^ (α - 1) < g + δ)
    (hpos : 0 < α * (1 - α) * (1 - β) * k ^ α / (α * s * k ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k ^ (α - 1) - (g + δ)) / (α * s * k ^ (α - 1) - (g + δ)) * X) :
    α * k ^ (α - 1) - δ ≤ g := by
  by_contra h
  have := (solow_growth_lowers_theta hα0 hα1 hk hβ1 hX (not_le.mp h) hKE hD).2.1
  linarith

/-- Pissarides, (3.37), p. 80: with (3.25), `r + δ = αk^{α−1}`,
`α(1 − α + s)k^{α−1} − (g + δ) = (1 − α + s)(r + δ) − (g + δ)`. -/
theorem eq_3_37 {α s g δ r k : ℝ} (h325 : α * k ^ (α - 1) = r + δ) :
    α * (1 - α + s) * k ^ (α - 1) - (g + δ) = (1 - α + s) * (r + δ) - (g + δ) := by
  rw [← h325]; ring

/-- Pissarides, p. 81: "A plausible set of values that satisfies (3.31) and (3.32) is `α = 0.3`,
`s = 0.25`, `r = 0.04`, `δ = 0.07`, and `g = 0.02`. This set of parameter values gives 0.0145 for
the sum in (3.37)": exactly `29/2000`; and `s(r + δ) < g + δ < (s/α)(r + δ)` (which is
`k₀ < k < k₁`, `solow_plausible_range`), with `s < α`. -/
theorem solow_plausible_values :
    (1 - 3 / 10 + 1 / 4 : ℝ) * (1 / 25 + 7 / 100) - (1 / 50 + 7 / 100) = 29 / 2000 ∧
      (1 / 4 : ℝ) * (1 / 25 + 7 / 100) < 1 / 50 + 7 / 100 ∧
      (1 / 50 + 7 / 100 : ℝ) < (1 / 4) / (3 / 10) * (1 / 25 + 7 / 100) ∧
      (1 / 4 : ℝ) < 3 / 10 := by
  norm_num

/-- Pissarides, (3.31)–(3.32), p. 79, for `f(k) = k^α`: with `r + δ = αk^{α−1}` (3.25),
`sαk₀^{α−1} = g + δ` (3.31) and `sk₁^{α−1} = g + δ` (3.32), and all stocks positive,
`k₀ < k ↔ s(r + δ) < g + δ` and `k < k₁ ↔ g + δ < (s/α)(r + δ)`. -/
theorem solow_plausible_range {α s g δ r k k₀ k₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hk : 0 < k) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (h325 : α * k ^ (α - 1) = r + δ)
    (h331 : s * α * k₀ ^ (α - 1) = g + δ) (h332 : s * k₁ ^ (α - 1) = g + δ) :
    (k₀ < k ↔ s * (r + δ) < g + δ) ∧ (k < k₁ ↔ g + δ < s / α * (r + δ)) := by
  have hneg : α - 1 < 0 := by linarith
  have hsα : 0 < s * α := mul_pos hs hα0
  constructor
  · rw [← Real.rpow_lt_rpow_iff_of_neg hk hk₀ hneg, ← h325, ← h331]
    rw [show s * (α * k ^ (α - 1)) = s * α * k ^ (α - 1) by ring]
    constructor
    · intro h; exact mul_lt_mul_of_pos_left h hsα
    · intro h; by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.mp hc) hsα.le
      linarith
  · rw [← Real.rpow_lt_rpow_iff_of_neg hk₁ hk hneg, ← h325, ← h332]
    have e : s / α * (α * k ^ (α - 1)) = s * k ^ (α - 1) := by field_simp
    rw [e]
    constructor
    · intro h; exact mul_lt_mul_of_pos_left h hs
    · intro h; by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.mp hc) hs.le
      linarith

/-- Pissarides, p. 81: "This implies, as in the classical case, that plausible parameter values
give a negative effect of growth on job creation and unemployment": at `α = 0.3`, `s = 0.25`,
`r = 0.04`, `δ = 0.07`, `g = 0.02`, for any `k > 0` with `αk^{α−1} = r + δ` and any
`X = c/q(θ) ≥ 0`, the corrected (3.36) is negative. -/
theorem solow_plausible_negative {k β X : ℝ} (hk : 0 < k) (hβ1 : β < 1) (hX : 0 ≤ X)
    (h325 : (3 / 10 : ℝ) * k ^ ((3 / 10 : ℝ) - 1) = 1 / 25 + 7 / 100) :
    (3 / 10 : ℝ) * (1 - 3 / 10) * (1 - β) * k ^ (3 / 10 : ℝ) /
        (3 / 10 * (1 / 4) * k ^ ((3 / 10 : ℝ) - 1) - (1 / 50 + 7 / 100)) +
      (3 / 10 * (1 - 3 / 10 + 1 / 4) * k ^ ((3 / 10 : ℝ) - 1) - (1 / 50 + 7 / 100)) /
        (3 / 10 * (1 / 4) * k ^ ((3 / 10 : ℝ) - 1) - (1 / 50 + 7 / 100)) * X < 0 := by
  have hK : k ^ ((3 / 10 : ℝ) - 1) = 11 / 30 := by
    have : (3 / 10 : ℝ) * k ^ ((3 / 10 : ℝ) - 1) = 3 / 10 * (11 / 30) := by
      rw [h325]; norm_num
    exact mul_left_cancel₀ (by norm_num) this
  rw [hK]
  have hkα : 0 < k ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hk _
  have hd : (3 / 10 * (1 / 4) * (11 / 30) - (1 / 50 + 7 / 100) : ℝ) < 0 := by norm_num
  have t1 : (3 / 10 : ℝ) * (1 - 3 / 10) * (1 - β) * k ^ (3 / 10 : ℝ) /
      (3 / 10 * (1 / 4) * (11 / 30) - (1 / 50 + 7 / 100)) < 0 :=
    div_neg_of_pos_of_neg (by have : 0 < 1 - β := by linarith
                              positivity) hd
  have t2 : (3 / 10 * (1 - 3 / 10 + 1 / 4) * (11 / 30) - (1 / 50 + 7 / 100) : ℝ) /
      (3 / 10 * (1 / 4) * (11 / 30) - (1 / 50 + 7 / 100)) * X ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) hX
  linarith

end Pissarides.BalancedGrowth
