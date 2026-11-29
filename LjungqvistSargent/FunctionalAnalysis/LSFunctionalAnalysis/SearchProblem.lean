/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFunctionalAnalysis.Blackwell
import AdditionalApplications.ContinuationValues
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# A search problem

LS, Appendix A.2.2, pp. 1383–1384: the McCall functional equation (A.2.2),
`v(w) = max{w/(1 − β), β ∫ v(w′) dF(w′)}`, and its operator (A.2.3).

Wage offers lie in `[0, w̄]` with distribution `F` (`F(0) = 0`, `F(w̄) = 1`), here any
probability measure `μ` on `[0, w̄]` (a distribution function on `[0, w̄]` is one,
through its Lebesgue–Stieltjes measure). `C[0, w̄]` is `Icc 0 w̄ →ᵇ ℝ`, the continuous
functions on the compact interval with the sup distance.

* `mcCall`: the operator (A.2.3); `Tz` is continuous, so `T` maps `C[0, w̄]` into itself.
* `mcCall_mono`: `T` is monotone.
* `mcCall_add_const`, `mcCall_disc`: the book's computation
  `T(f + c) = max{w/(1 − β), β∫f dF + βc} ≤ Tf + βc`.
* `section_A_2_2`: `T` is a contraction, so `Tv = v` has a unique solution in `C[0, w̄]`,
  approached uniformly by `Tⁿv⁰` from any `v⁰`.
* `mcCall_fixedPoint_eq`: the solution is `v(w) = max{w/(1 − β), h*}`, where `h* = β∫v dF` is
  the optimal continuation value `SargentStachurski.AdditionalApplications.hstar` (with zero
  unemployment compensation) of Sargent–Stachurski's §8.1.2.1; the reservation wage is
  `(1 − β)h*`.
-/

open Filter Topology MeasureTheory BoundedContinuousFunction

namespace LS.FunctionalAnalysis

variable {wbar : ℝ}

/-- LS, (A.2.3), p. 1383: `(Tz)(w) = max{w/(1 − β), β ∫ z(w′) dF(w′)}` on `C[0, w̄]`. -/
noncomputable def mcCall (β : ℝ) (μ : Measure (Set.Icc 0 wbar)) (z : Set.Icc 0 wbar →ᵇ ℝ) :
    Set.Icc 0 wbar →ᵇ ℝ :=
  mkOfCompact ⟨fun w => max ((w : ℝ) / (1 - β)) (β * ∫ w', z w' ∂μ),
    (continuous_subtype_val.div_const _).max continuous_const⟩

theorem mcCall_apply (β : ℝ) (μ : Measure (Set.Icc 0 wbar)) (z : Set.Icc 0 wbar →ᵇ ℝ)
    (w : Set.Icc 0 wbar) : mcCall β μ z w = max ((w : ℝ) / (1 - β)) (β * ∫ w', z w' ∂μ) :=
  rfl

variable {β : ℝ} {μ : Measure (Set.Icc 0 wbar)} [IsProbabilityMeasure μ]

/-- LS, p. 1383: `T` is **monotone**: `f ≥ g` implies `Tf ≥ Tg`. -/
theorem mcCall_mono (hβ : 0 ≤ β) {f g : Set.Icc 0 wbar →ᵇ ℝ} (h : g ≤ f) :
    mcCall β μ g ≤ mcCall β μ f := fun w => by
  change max _ _ ≤ max _ _
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (MeasureTheory.integral_mono (g.integrable μ) (f.integrable μ) h) hβ)

/-- LS, p. 1384: `T(f + c) = max{w/(1 − β), β∫f dF + βc}`. -/
theorem mcCall_add_const (f : Set.Icc 0 wbar →ᵇ ℝ) (c : ℝ) (w : Set.Icc 0 wbar) :
    mcCall β μ (f + const _ c) w = max ((w : ℝ) / (1 - β)) (β * ∫ w', f w' ∂μ + β * c) := by
  rw [mcCall_apply]
  congr 1
  have : ∫ w', (f + const (Set.Icc 0 wbar) c) w' ∂μ = ∫ w', f w' ∂μ + c := by
    simp only [BoundedContinuousFunction.add_apply, const_apply]
    rw [MeasureTheory.integral_add (f.integrable μ) (integrable_const c),
      MeasureTheory.integral_const]
    simp
  rw [this]
  ring

/-- LS, p. 1384: `T` **discounts**: `T(f + c) ≤ Tf + βc` for `c > 0`. -/
theorem mcCall_disc (hβ : 0 ≤ β) (f : Set.Icc 0 wbar →ᵇ ℝ) (c : ℝ) (hc : 0 < c) :
    mcCall β μ (f + const _ c) ≤ mcCall β μ f + const _ (β * c) := fun w => by
  change mcCall β μ (f + const _ c) w ≤ mcCall β μ f w + β * c
  rw [mcCall_add_const]
  rw [mcCall_apply]
  have hβc : 0 ≤ β * c := mul_nonneg hβ hc.le
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hβc))
    (add_le_add (le_max_right _ _) le_rfl)

/-- **§A.2.2** (LS, pp. 1383–1384): `T` satisfies Blackwell's conditions, so it is a
contraction of modulus `β`. The functional equation `Tv = v` has a unique solution in
`C[0, w̄]`, and `Tⁿv⁰ → v` uniformly from any `v⁰`, with `d_∞(Tⁿv⁰, v) ≤ βⁿ d_∞(v⁰, v)`. -/
theorem section_A_2_2 (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsContractionLS (mcCall β μ) β ∧
      ∃ v, mcCall β μ v = v ∧ (∀ w, mcCall β μ w = w → w = v) ∧
        (∀ v₀ (n : ℕ), dist ((mcCall β μ)^[n] v₀) v ≤ β ^ n * dist v₀ v) ∧
        ∀ v₀, TendstoUniformly (fun n => ⇑((mcCall β μ)^[n] v₀)) v atTop :=
  ⟨(blackwell_contractingWith hβ0.le hβ1 (fun _ _ h => mcCall_mono hβ0.le h)
      (mcCall_disc hβ0.le)).1,
    blackwell_fixedPoint hβ0.le hβ1 (fun _ _ h => mcCall_mono hβ0.le h) (mcCall_disc hβ0.le)⟩

/-- The wage `w ↦ w` on `[0, w̄]` is integrable. -/
theorem lsfa_integrable_wage :
    Integrable (fun w : Set.Icc 0 wbar => (w : ℝ)) μ :=
  (mkOfCompact (⟨fun w : Set.Icc 0 wbar => (w : ℝ), continuous_subtype_val⟩ :
    C(Set.Icc 0 wbar, ℝ))).integrable μ

/-- LS, (A.2.2), p. 1383: the solution is `v(w) = max{w/(1 − β), h}` with `h = β∫v dF`, and `h`
is Sargent–Stachurski's optimal continuation value `h*` (§8.1.2.1, unemployment compensation
`0`), the unique fixed point of `h ↦ β ∫ max{w/(1 − β), h} dF`. -/
theorem mcCall_fixedPoint_eq (hβ0 : 0 ≤ β) (hβ1 : β < 1) {v : Set.Icc 0 wbar →ᵇ ℝ}
    (hv : mcCall β μ v = v) :
    β * ∫ w, v w ∂μ = SargentStachurski.AdditionalApplications.hstar μ lsfa_integrable_wage 0
        hβ0 hβ1 ∧
      ∀ w, v w = max ((w : ℝ) / (1 - β))
        (SargentStachurski.AdditionalApplications.hstar μ lsfa_integrable_wage 0 hβ0 hβ1) := by
  have hpt : ∀ w, v w = max ((w : ℝ) / (1 - β)) (β * ∫ w', v w' ∂μ) := fun w => by
    conv_lhs => rw [← hv]
    rfl
  have hfix : SargentStachurski.AdditionalApplications.gfun μ (fun w => (w : ℝ)) 0 β
      (β * ∫ w, v w ∂μ) = β * ∫ w, v w ∂μ := by
    unfold SargentStachurski.AdditionalApplications.gfun
    rw [zero_add]
    congr 1
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => (hpt w).symm)
  have hh := SargentStachurski.AdditionalApplications.hstar_unique μ lsfa_integrable_wage 0
    hβ0 hβ1 hfix
  exact ⟨hh, fun w => by rw [hpt w, hh]⟩

end LS.FunctionalAnalysis
