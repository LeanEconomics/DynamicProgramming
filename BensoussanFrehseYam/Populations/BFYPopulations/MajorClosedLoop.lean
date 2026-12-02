/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYLinearQuadratic.ClosedLoop
import Monetarism.TidyR12SDEExist

/-!
# The representative agent's optimal closed loop with a major player (BFY (8.22), (8.80))

Bensoussan, Frehse and Yam (2013), Chapter 8, (8.22), (8.62), (8.69) and (8.80), pp. 73–86, at
level (b) in dimension one and without common noise (`σ₀ = 0`, so the major player's state
`x₀(·)` and the mean `z(·)` are deterministic continuous paths).

* **The closed-loop drift** (`pop_cl_drift_eq`): with the optimal feedback (8.80)
  `v̂ = −R⁻¹B(P(t)x + r(t))`, the drift (8.62) is
  `G(x, x₀, m, Px + r) = ax + γ̃x₀(t) + fz(t) − n(P(t)x + r(t))` (`n = b²/R`), which is the drift
  `BFY.LinearQuadratic.lq_cl_drift` of Chapter 6 with the "mean" `γ̃x₀(t) + fz(t)`.
* **The closed loop (8.22) is well posed** (`eq_8_22_closedLoop`): for continuous `P`, `r`,
  `x₀`, `z` on `[0, T]` and a constant volatility `σ`, the scalar SDE
  `dx = (ax + γ̃x₀(t) + fz(t) − n(P(t)x + r(t)))dt + σ dw`, `x(0) = ξ`, has a mean-square
  continuous solution, unique a.s. at every time (`BFY.LinearQuadratic.eq_6_63`, from
  `Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`); on the constructed Brownian motion of
  `Monetarism` from a deterministic initial state (`pop_cl_bmPath`).

With a common noise (`σ₀ ≠ 0`) the coefficients `x₀(t)`, `z(t)`, `r(t)` are random and adapted to
`w₀`, and the representative agent's equation is driven by two independent Brownian motions;
that case is level (c) here (the backward equations for `r` have no existence theory).
-/

namespace BFY.Populations

open Set MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProducts
  Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR12SDEPicard Cochrane.Monetarism.TidyR12SDEExist
  Cochrane.Monetarism.TidyR12SDETools
open scoped NNReal

/-- BFY, (8.62), (8.69), (8.80), pp. 82–86 [level (a)], dimension one: **the closed-loop drift.**
`ax + γ̃x₀ + fz − n(Px + r)` is Chapter 6's closed-loop drift with `ā = 1` and the "mean"
`γ̃x₀(t) + fz(t)`. -/
theorem pop_cl_drift_eq (a gam f n : ℝ) (P r x0 z : ℝ → ℝ) (t x : ℝ) :
    BFY.LinearQuadratic.lq_cl_drift a 1 n P r (fun s => gam * x0 s + f * z s) t x =
      a * x + gam * x0 t + f * z t - n * (P t * x + r t) := by
  simp only [BFY.LinearQuadratic.lq_cl_drift]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (8.22), (8.80), pp. 73–86 [level (b)], dimension one, `σ₀ = 0`: **the representative
agent's optimal closed loop is well posed.** For continuous `P`, `r` (solutions of (8.71),
(8.72)) and continuous major-player and mean paths `x₀`, `z`, a Brownian motion `W` with an
admissible filtration and a square-integrable `𝓕₀`-measurable `ξ`, the SDE
`dx = (ax + γ̃x₀(t) + fz(t) − n(P(t)x + r(t)))dt + σ dw`, `x(0) = ξ`, has a mean-square continuous
solution on `[0, T]`, and every mean-square continuous solution agrees with it a.s. at every
`t ∈ [0, T]`. -/
theorem eq_8_22_closedLoop (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (a gam f n σ : ℝ) {P r x0 z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ContinuousOn P (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hx0 : ContinuousOn x0 (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T)) {ξ : Ω → ℝ}
    (hξ2 : MemLp ξ 2 μ) (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ X : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 X 0 T ∧ X 0 =ᵐ[μ] ξ ∧
      (∀ t ∈ Icc 0 T, X t =ᵐ[μ] fun ω => ξ ω
        + dtInt μ 𝓕 (fun u ω => a * X u ω + gam * x0 u + f * z u - n * (P u * X u ω + r u))
          0 t ω
        + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) ∧
      ∀ Y : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 Y 0 T →
        (∀ t ∈ Icc 0 T, Y t =ᵐ[μ] fun ω => ξ ω
          + dtInt μ 𝓕 (fun u ω => a * Y u ω + gam * x0 u + f * z u - n * (P u * Y u ω + r u))
            0 t ω
          + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) →
        ∀ t ∈ Icc 0 T, Y t =ᵐ[μ] X t := by
  have hm : ContinuousOn (fun s => gam * x0 s + f * z s) (Icc 0 T) :=
    (continuousOn_const.mul hx0).add (continuousOn_const.mul hz)
  have hdrift : ∀ Z : ℝ → Ω → ℝ,
      (fun u ω => a * Z u ω + gam * x0 u + f * z u - n * (P u * Z u ω + r u)) =
        fun u ω => BFY.LinearQuadratic.lq_cl_drift a 1 n P r (fun s => gam * x0 s + f * z s) u
          (Z u ω) := fun Z => by
    funext u ω
    rw [pop_cl_drift_eq]
  obtain ⟨X, h1, h2, h3, h4⟩ :=
    BFY.LinearQuadratic.eq_6_63 hB hW h𝓕 a 1 n σ hT hP hr hm hξ2 hξ
  refine ⟨X, h1, h2, fun t ht => ?_, fun Y hY hYeq t ht => h4 Y hY (fun s hs => ?_) t ht⟩
  · rw [hdrift X]
    exact h3 t ht
  · have := hYeq s hs
    rwa [hdrift Y] at this

/-- BFY, (8.22), (8.80) [level (b)] (non-vacuity of `eq_8_22_closedLoop` on a constructed
probability space): on the Brownian motion `bmPath` of `Monetarism` with its natural filtration,
the representative agent's closed loop from a deterministic initial state `x₀` has a mean-square
continuous solution on `[0, T]`. -/
theorem pop_cl_bmPath (a gam f n σ x₀ : ℝ) {P r x0 z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ContinuousOn P (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hx0 : ContinuousOn x0 (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T)) :
    ∃ X : ℝ → (ℕ → ℝ) → ℝ, MSIntegrand Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath) X 0 T ∧
      ∀ t ∈ Icc 0 T, X t =ᵐ[Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq] fun ω => x₀
        + dtInt Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
          (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
            Cochrane.Monetarism.TidyR7BrownianExist.bmPath
            Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
          (fun u ω => a * X u ω + gam * x0 u + f * z u - n * (P u * X u ω + r u)) 0 t ω
        + itoInt Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
          (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
            Cochrane.Monetarism.TidyR7BrownianExist.bmPath
            Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
          Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fun _ _ => σ) 0 t ω := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X, h1, -, h3, -⟩ := eq_8_22_closedLoop hB
    Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a gam f n σ hT hP hr hx0 hz (memLp_const x₀) stronglyMeasurable_const
  exact ⟨X, h1, h3⟩

end BFY.Populations
