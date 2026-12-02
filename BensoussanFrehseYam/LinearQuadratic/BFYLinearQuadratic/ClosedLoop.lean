/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYLinearQuadratic.Setting
import Monetarism.TidyR12SDEExist
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The optimal closed loop (6.62)–(6.64)

Bensoussan, Frehse and Yam (2013), Section 6.5, p. 57 (and Section 6.2, p. 46), at level (a) for
the drift and level (b) for the stochastic differential equation, in dimension one.

* **The closed-loop drift** (`eq_6_63_drift`): with the feedback (6.62)
  `v̂(x) = −R⁻¹Bᵀ(P(t)x + r(t))`, the drift `g(x, m, v̂(x)) = Ax + Āz + Bv̂(x)` of (6.2) is
  `(A − BR⁻¹BᵀP(t))x − BR⁻¹Bᵀr(t) + Āz(t)`. **Correction**: (6.63) prints the term
  `−R⁻¹B*r(t)`, which is not even dimensionally consistent (`R⁻¹Bᵀr ∈ ℝᵈ` is added to a state
  in `ℝⁿ`); the drift is `−BR⁻¹B*r(t)`, as in (6.5) and (6.7).
* **Affine drifts with continuous coefficients are admissible SDE coefficients**
  (`lq_cl_sdeCoeff`): `(t, x) ↦ α(t)x + β(t)` with `α`, `β` continuous on `[0, T]` is Lipschitz
  in `x` uniformly in `t`, bounded at `0`, and uniformly continuous in `t` against `1 + |x|`
  (Heine–Cantor), as `Cochrane.Monetarism.TidyR12SDEPicard.SDECoeff` requires.
* **The closed loop (6.63) is well posed for `n = d = 1`** (`eq_6_63`): for continuous `P`, `r`,
  `z` on `[0, T]` (solutions of (6.9), (6.12), (6.10)) and a constant volatility `σ`, the scalar
  SDE `dx̂ = ((a − b²P(t)/R)x̂ − b²r(t)/R + āz(t))dt + σ dw`, `x̂(0) = ξ`, has a mean-square
  continuous solution, unique a.s. at every time
  (`Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`); on the constructed Brownian motion of
  `Monetarism` from a deterministic `x₀` (`lq_cl_bmPath`).

Departures: `n = d = 1` (one Brownian motion; the multivariate SDE theory is not available); the
coefficient paths `P`, `r`, `z` are taken continuous, which holds for the ODE solutions of
(6.9), (6.10), (6.12). That the law of `x̂(t)` is Gaussian with mean `z(t)` (p. 47, "it is a
gaussian") needs the expectation of the mean-square time integral, which is not proved here.
-/

namespace BFY.LinearQuadratic

open Set Matrix MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProducts
  Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR12SDEPicard Cochrane.Monetarism.TidyR12SDEExist
  Cochrane.Monetarism.TidyR12SDETools
open scoped NNReal

/-- BFY, (6.62)–(6.63), p. 57 [level (a)], corrected: **the closed-loop drift.** With the
feedback `v̂(x) = −R⁻¹Bᵀ(Px + r)` (6.62), `Ax + Āz + Bv̂(x) = (A − BR⁻¹BᵀP)x − BR⁻¹Bᵀr + Āz`;
the book prints `−R⁻¹B*r` in (6.63). -/
theorem eq_6_63_drift {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A Abar P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (x z r : ι → ℝ) :
    lq_g A Abar B x z (-(R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x + r)))) =
      (A - B * R⁻¹ * Bᵀ * P) *ᵥ x - (B * R⁻¹ * Bᵀ) *ᵥ r + Abar *ᵥ z := by
  simp only [lq_g, mulVec_neg, mulVec_add, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- BFY, (6.63), p. 57 [level (b)]: **affine drifts are admissible SDE coefficients.** If `α`, `β`
are continuous on `[0, T]`, then `(t, x) ↦ α(t)x + β(t)` satisfies the conditions of the scalar
SDE theory on `[0, T]` for some `L ≥ 0` and `K`. -/
theorem lq_cl_sdeCoeff {α β : ℝ → ℝ} {T : ℝ} (hα : ContinuousOn α (Icc 0 T))
    (hβ : ContinuousOn β (Icc 0 T)) :
    ∃ L K : ℝ, 0 ≤ L ∧ SDECoeff (fun t x => α t * x + β t) 0 T L K := by
  obtain ⟨La, hLa⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ
  have ua := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hα)
  have ub := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hβ)
  refine ⟨|La|, Kb, abs_nonneg _, ⟨fun u hu x y => ?_, fun u hu => ?_, fun ε hε => ?_⟩⟩
  · have h1 : α u * x + β u - (α u * y + β u) = α u * (x - y) := by ring
    rw [h1, abs_mul]
    have h2 : |α u| ≤ |La| := ((Real.norm_eq_abs _).symm.le.trans (hLa u hu)).trans (le_abs_self _)
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  · simpa using hKb u hu
  · obtain ⟨d1, hd1, h1⟩ := ua (ε / 2) (by positivity)
    obtain ⟨d2, hd2, h2⟩ := ub (ε / 2) (by positivity)
    refine ⟨min d1 d2 / 2, by positivity, fun u hu v hv huv x => ?_⟩
    have hd : dist u v < min d1 d2 := by
      rw [Real.dist_eq]
      have := half_lt_self (lt_min hd1 hd2)
      linarith
    have e1 := h1 u hu v hv (hd.trans_le (min_le_left _ _))
    have e2 := h2 u hu v hv (hd.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at e1 e2
    have h3 : α u * x + β u - (α v * x + β v) = (α u - α v) * x + (β u - β v) := by ring
    rw [h3]
    calc |(α u - α v) * x + (β u - β v)| ≤ |α u - α v| * |x| + |β u - β v| := by
          rw [← abs_mul]
          exact abs_add_le _ _
      _ ≤ ε / 2 * |x| + ε / 2 := by gcongr
      _ ≤ ε * (1 + |x|) := by nlinarith [abs_nonneg x]

/-- BFY, (2.2)–(2.4) for (6.63) [level (b)]: a constant volatility is an admissible SDE
coefficient for every `L ≥ 0`. -/
theorem lq_cl_vol_sdeCoeff (σ : ℝ) {L : ℝ} (hL : 0 ≤ L) (T : ℝ) :
    SDECoeff (fun _ _ => σ) 0 T L |σ| where
  lip _ _ x y := by
    simp only [sub_self, abs_zero]
    positivity
  bound0 _ _ := le_rfl
  time ε hε := ⟨1, one_pos, fun _ _ _ _ _ x => by
    simp only [sub_self, abs_zero]
    exact mul_nonneg hε.le (by positivity)⟩

/-- BFY, (6.63), p. 57 [level (b)]: the drift of the scalar closed loop,
`(a − nP(t))x − nr(t) + āz(t)` with `n = b²/R` (the scalar `BR⁻¹Bᵀ`). -/
def lq_cl_drift (a abar n : ℝ) (P r z : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (a - n * P t) * x + (-(n * r t) + abar * z t)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (6.63), p. 57 [level (b)], `n = d = 1`: **the optimal closed loop is well posed.** For
`P`, `r`, `z` continuous on `[0, T]`, a Brownian motion `W` with an admissible filtration and a
square-integrable `𝓕₀`-measurable `ξ`, the SDE
`dx̂ = ((a − nP(t))x̂ − nr(t) + āz(t))dt + σ dw`, `x̂(0) = ξ`, has a mean-square continuous
solution on `[0, T]`, and every mean-square continuous solution agrees with it a.s. at every
`t ∈ [0, T]`. -/
theorem eq_6_63 (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (a abar n σ : ℝ) {P r z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ContinuousOn P (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T)) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 μ)
    (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ X : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 X 0 T ∧ X 0 =ᵐ[μ] ξ ∧
      (∀ t ∈ Icc 0 T, X t =ᵐ[μ] fun ω => ξ ω
        + dtInt μ 𝓕 (fun u ω => lq_cl_drift a abar n P r z u (X u ω)) 0 t ω
        + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) ∧
      ∀ Y : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 Y 0 T →
        (∀ t ∈ Icc 0 T, Y t =ᵐ[μ] fun ω => ξ ω
          + dtInt μ 𝓕 (fun u ω => lq_cl_drift a abar n P r z u (Y u ω)) 0 t ω
          + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) →
        ∀ t ∈ Icc 0 T, Y t =ᵐ[μ] X t := by
  have hα : ContinuousOn (fun t => a - n * P t) (Icc 0 T) :=
    continuousOn_const.sub (continuousOn_const.mul hP)
  have hβ : ContinuousOn (fun t => -(n * r t) + abar * z t) (Icc 0 T) :=
    (continuousOn_const.mul hr).neg.add (continuousOn_const.mul hz)
  obtain ⟨L, K, hL, hb⟩ := lq_cl_sdeCoeff hα hβ
  have hb' : SDECoeff (lq_cl_drift a abar n P r z) 0 T L K := hb
  have hv : SDECoeff (fun (_ : ℝ) (_ : ℝ) => σ) 0 T L |σ| := lq_cl_vol_sdeCoeff σ hL T
  exact sde_existsUnique (b := lq_cl_drift a abar n P r z) (σ := fun _ _ => σ) hB hW h𝓕 le_rfl
    hT hb' hv hξ2 hξ

/-- BFY, (6.63), p. 57 [level (b)] (non-vacuity on a constructed probability space): on the
Brownian motion `bmPath` of `Monetarism` with its natural filtration, the scalar closed loop
started from a deterministic `x₀` has a mean-square continuous solution on `[0, T]`. -/
theorem lq_cl_bmPath (a abar n σ x₀ : ℝ) {P r z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ContinuousOn P (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T)) :
    ∃ X : ℝ → (ℕ → ℝ) → ℝ, MSIntegrand Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath) X 0 T ∧
      X 0 =ᵐ[Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq] fun _ => x₀ := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X, h1, h2, -, -⟩ := eq_6_63 hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a abar n σ hT hP hr hz (memLp_const x₀) stronglyMeasurable_const
  exact ⟨X, h1, h2⟩

end BFY.LinearQuadratic
