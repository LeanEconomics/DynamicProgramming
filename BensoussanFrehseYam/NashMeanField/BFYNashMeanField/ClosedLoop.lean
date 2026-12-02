/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYPopulations.MajorClosedLoop

/-!
# The equilibrium trajectories (9.15), (9.20), (9.25) in dimension one

Bensoussan, Frehse and Yam (2013), Sections 9.3, 9.4 and 9.6, pp. 93–96, at level (b) in
dimension one, for linear drifts and affine feedbacks.

Player `i`'s state moves by `dxⁱ = gⁱ(xⁱ, v(xⁱ))dt + σ dwⁱ`, where all players' feedbacks act on
`xⁱ`. For a linear drift `gⁱ(x, v) = a x + Σ_k b_k vᵏ` and affine feedbacks
`v̂ᵏ(t, x) = −(Pᵏ(t)x + rᵏ(t))` (the form of a linear–quadratic Nash equilibrium), the closed loop
(9.20) is `dx̂ⁱ = (a x̂ⁱ − Σ_k b_k(Pᵏ(t)x̂ⁱ + rᵏ(t)))dt + σ dwⁱ`.

* **The closed loop is well posed** (`eq_9_20_closedLoop`): for continuous `Pᵏ`, `rᵏ` it has a
  mean-square continuous solution on `[0, T]`, unique a.s. at every time. It is the closed loop
  of Chapter 8 (`BFYPopulations.eq_8_22_closedLoop`, from the scalar SDE theorem
  `TidyR12SDEExist.sde_existsUnique` of `Monetarism`) with slope `Σ_k b_k Pᵏ` and intercept
  `Σ_k b_k rᵏ`. The same holds for each replica `x̂^{i,j}` of (9.25) on its own Brownian motion.
* **Non-vacuity** (`eq_9_20_bmPath`): on the constructed Brownian motion of `Monetarism`.

The state equations (9.15), (9.17), (9.25) in `ℝⁿ` with general Lipschitz feedbacks, and the
statement that the law of `x̂ⁱ(t)` solves (9.6), are level (c) (SDEs in `ℝⁿ`, Fokker–Planck
well-posedness).
-/

namespace BFY.NashMeanField

open Set MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProducts
  Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR12SDEPicard Cochrane.Monetarism.TidyR12SDEExist
  Cochrane.Monetarism.TidyR12SDETools
open scoped NNReal

/-- The closed-loop drift with affine feedbacks is Chapter 8's drift with slope `Σ_k b_k Pᵏ`
and intercept `Σ_k b_k rᵏ`. -/
theorem nmf_cl_drift_eq {N : ℕ} (a : ℝ) (b : Fin N → ℝ) (P r : Fin N → ℝ → ℝ) (u x : ℝ) :
    a * x + ∑ k, b k * -(P k u * x + r k u) =
      a * x + 0 * (fun _ : ℝ => (0 : ℝ)) u + 0 * (fun _ : ℝ => (0 : ℝ)) u -
        1 * ((fun s => ∑ k, b k * P k s) u * x + (fun s => ∑ k, b k * r k s) u) := by
  simp only [mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  ring_nf

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (9.20), p. 94, and (9.25), p. 95 [level (b)], dimension one: **the equilibrium
closed loop is well posed.** For the drift `a x + Σ_k b_k vᵏ` and continuous affine feedbacks
`v̂ᵏ = −(Pᵏ(t)x + rᵏ(t))`, a Brownian motion `W` with an admissible filtration and a
square-integrable `𝓕₀`-measurable `ξ`, the SDE
`dx = (a x + Σ_k b_k(−(Pᵏ(t)x + rᵏ(t))))dt + σ dw`, `x(0) = ξ`, has a mean-square continuous
solution on `[0, T]`, and every mean-square continuous solution agrees with it a.s. at every
`t ∈ [0, T]`. -/
theorem eq_9_20_closedLoop {N : ℕ} (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (a σ : ℝ) (b : Fin N → ℝ) {P r : Fin N → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ k, ContinuousOn (P k) (Icc 0 T)) (hr : ∀ k, ContinuousOn (r k) (Icc 0 T))
    {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 μ) (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ X : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 X 0 T ∧ X 0 =ᵐ[μ] ξ ∧
      (∀ t ∈ Icc 0 T, X t =ᵐ[μ] fun ω => ξ ω
        + dtInt μ 𝓕 (fun u ω => a * X u ω + ∑ k, b k * -(P k u * X u ω + r k u)) 0 t ω
        + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) ∧
      ∀ Y : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 Y 0 T →
        (∀ t ∈ Icc 0 T, Y t =ᵐ[μ] fun ω => ξ ω
          + dtInt μ 𝓕 (fun u ω => a * Y u ω + ∑ k, b k * -(P k u * Y u ω + r k u)) 0 t ω
          + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) →
        ∀ t ∈ Icc 0 T, Y t =ᵐ[μ] X t := by
  have hPs : ContinuousOn (fun s => ∑ k, b k * P k s) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hP k)
  have hrs : ContinuousOn (fun s => ∑ k, b k * r k s) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hr k)
  have hdrift : ∀ Z : ℝ → Ω → ℝ,
      (fun u ω => a * Z u ω + ∑ k, b k * -(P k u * Z u ω + r k u)) =
        fun u ω => a * Z u ω + 0 * (fun _ : ℝ => (0 : ℝ)) u + 0 * (fun _ : ℝ => (0 : ℝ)) u -
          1 * ((fun s => ∑ k, b k * P k s) u * Z u ω + (fun s => ∑ k, b k * r k s) u) :=
    fun Z => by
      funext u ω
      exact nmf_cl_drift_eq a b P r u (Z u ω)
  obtain ⟨X, h1, h2, h3, h4⟩ := BFY.Populations.eq_8_22_closedLoop hB hW h𝓕 a 0 0 1 σ hT hPs
    hrs continuousOn_const continuousOn_const hξ2 hξ
  refine ⟨X, h1, h2, fun t ht => ?_, fun Y hY hYeq t ht => h4 Y hY (fun s hs => ?_) t ht⟩
  · rw [hdrift X]
    exact h3 t ht
  · have := hYeq s hs
    rwa [hdrift Y] at this

/-- BFY, (9.20), p. 94 [level (b)] (non-vacuity of `eq_9_20_closedLoop` on a constructed
probability space): on the Brownian motion `bmPath` of `Monetarism` with its natural filtration,
the equilibrium closed loop from a deterministic initial state `x₀` has a mean-square continuous
solution on `[0, T]`. -/
theorem eq_9_20_bmPath {N : ℕ} (a σ x₀ : ℝ) (b : Fin N → ℝ) {P r : Fin N → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ k, ContinuousOn (P k) (Icc 0 T))
    (hr : ∀ k, ContinuousOn (r k) (Icc 0 T)) :
    ∃ X : ℝ → (ℕ → ℝ) → ℝ, MSIntegrand Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath) X 0 T ∧
      ∀ t ∈ Icc 0 T, X t =ᵐ[Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq] fun ω => x₀
        + dtInt Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
          (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
            Cochrane.Monetarism.TidyR7BrownianExist.bmPath
            Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
          (fun u ω => a * X u ω + ∑ k, b k * -(P k u * X u ω + r k u)) 0 t ω
        + itoInt Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
          (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
            Cochrane.Monetarism.TidyR7BrownianExist.bmPath
            Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
          Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fun _ _ => σ) 0 t ω := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X, h1, -, h3, -⟩ := eq_9_20_closedLoop hB
    Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a σ b hT hP hr (memLp_const x₀) stronglyMeasurable_const
  exact ⟨X, h1, h3⟩

end BFY.NashMeanField
