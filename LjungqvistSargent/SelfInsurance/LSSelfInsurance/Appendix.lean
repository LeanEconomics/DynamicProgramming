/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Martingale.Convergence

/-!
# Appendix A: the supermartingale convergence theorem

Ljungqvist and Sargent (LS), Chapter 17, Appendix A, p. 779. The definitions of martingales,
submartingales and supermartingales (conditions (i)–(iii)) are Mathlib's `Martingale`,
`Submartingale` and `Supermartingale` with respect to a filtration `ℱ`.

* `theorem_17_A`: a nonnegative supermartingale `Z_t` converges almost surely to a random
  variable `Z` with `E|Z| < ∞` (obtained from Mathlib's martingale convergence theorem applied to
  the submartingale `−Z_t`, whose `L¹` norms are bounded by `E Z₀`); moreover `Z ≥ 0` a.s.
* `app_martingale_is_super`: every martingale is a supermartingale (and a submartingale).
-/

open MeasureTheory Filter Topology

namespace LS.SelfInsurance

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- The `L¹` norms of a nonnegative supermartingale are bounded by `E Z₀`. -/
theorem app_eLpNorm_le (Z : ℕ → Ω → ℝ) (hZ : Supermartingale Z ℱ μ) (hnn : ∀ t ω, 0 ≤ Z t ω)
    (n : ℕ) : eLpNorm ((-Z) n) 1 μ ≤ ((∫ ω, Z 0 ω ∂μ).toNNReal : ENNReal) := by
  have hneg : eLpNorm ((-Z) n) 1 μ = eLpNorm (Z n) 1 μ := by
    rw [Pi.neg_apply, eLpNorm_neg]
  rw [hneg, eLpNorm_one_eq_lintegral_enorm (hZ.integrable n).aestronglyMeasurable]
  have hcongr : ∫⁻ ω, ‖Z n ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Z n ω) ∂μ :=
    lintegral_congr fun ω => Real.enorm_eq_ofReal (hnn n ω)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable n)
    (Eventually.of_forall (hnn n))]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hZ.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  simpa using h

/-- **Supermartingale Convergence Theorem** (LS, Appendix A, p. 779). Let `{Z_t, ℱ_t}` be a
nonnegative supermartingale. Then there is a random variable `Z` with `E|Z| < ∞` (indeed
integrable) such that `Z_t → Z` almost surely; moreover `Z ≥ 0` almost surely. -/
theorem theorem_17_A (Z : ℕ → Ω → ℝ) (hZ : Supermartingale Z ℱ μ) (hnn : ∀ t ω, 0 ≤ Z t ω) :
    ∃ Zinf : Ω → ℝ, Integrable Zinf μ ∧ (∀ᵐ ω ∂μ, 0 ≤ Zinf ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t => Z t ω) atTop (𝓝 (Zinf ω)) := by
  have hsub : Submartingale (-Z) ℱ μ := hZ.neg
  have hbdd := app_eLpNorm_le Z hZ hnn
  set W := ℱ.limitProcess (-Z) μ
  have hconv := hsub.ae_tendsto_limitProcess hbdd
  have hint : Integrable W μ := (memLp_one_iff_integrable).1 (hsub.memLp_limitProcess hbdd)
  have hconv' : ∀ᵐ ω ∂μ, Tendsto (fun t => Z t ω) atTop (𝓝 (-W ω)) := by
    filter_upwards [hconv] with ω hω
    have := hω.neg
    simpa using this
  refine ⟨fun ω => -W ω, hint.neg, ?_, hconv'⟩
  filter_upwards [hconv'] with ω hω
  exact ge_of_tendsto hω (Eventually.of_forall fun t => hnn t ω)

omit [IsProbabilityMeasure μ] in
/-- LS, Appendix A, p. 779: a martingale is both a supermartingale and a submartingale. -/
theorem app_martingale_is_super (Z : ℕ → Ω → ℝ) (hZ : Martingale Z ℱ μ) :
    Supermartingale Z ℱ μ ∧ Submartingale Z ℱ μ :=
  ⟨hZ.supermartingale, hZ.submartingale⟩

end LS.SelfInsurance
