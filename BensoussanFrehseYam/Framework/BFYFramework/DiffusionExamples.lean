/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFramework.Diffusion

/-!
# The Ornstein–Uhlenbeck / scalar linear–quadratic instance

Bensoussan, Frehse and Yam (2013), Sections 2.1–2.2, pp. 7–9, at level (b): the hypothesis
structures of `BFYFramework.Diffusion` have a proved instance, and the abstract MFG and MFTC
notions are realised in the diffusion setting.

The model `fw_ouModel a s q r`: drift `g(x, m, v) = ax + v`, volatility `σ = s ≠ 0`, running cost
`f(x, m, v) = qx² + rv²`, no terminal cost.

* It satisfies the coefficient conditions (2.2), (2.4) (Lipschitz form), (2.6)
  (`fw_ou_coeff`), every linear feedback `v = kx` satisfies the feedback conditions against
  every flow (`fw_ou_feedback`), and the cost satisfies (2.6) (`fw_ou_cost`).
* The closed loop `dx = (a + k)x dt + s dw` (an Ornstein–Uhlenbeck process) has a law flow,
  whose running cost `(q + rk²)E[x(t)²]` is continuous on `[0, T]`, so the pair is admissible
  in the diffusion problem (`fw_ou_adm`); on the constructed Brownian motion of `Monetarism`
  with its natural filtration and a deterministic initial state (`fw_ou_adm_bmPath`).
* With `q = 0` and `r ≥ 0` (pure effort cost), the zero feedback with its law flow is both an MFG
  equilibrium (2.7)–(2.8) and an optimal MFTC (2.9)–(2.12) (`fw_ou_mfg_mftc`,
  `fw_ou_mfg_mftc_bmPath`).
-/

namespace BFY.Framework

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR10DoobFubini
open scoped NNReal

/-- The Ornstein–Uhlenbeck / scalar LQ model: `g(x, m, v) = ax + v`, `σ = s`,
`f(x, m, v) = qx² + rv²`, `h = 0`; the mean field argument is a law on `ℝ` (unused). -/
noncomputable def fw_ouModel (a s q r : ℝ) : fw_ScalarModel (Measure ℝ) where
  g x _ w := a * x + w
  sig _ := s
  f x _ w := q * x ^ 2 + r * w ^ 2
  h _ _ := 0

/-- BFY, (2.2), (2.4), (2.6), pp. 7–8 [level (b)] (non-vacuity): the OU model satisfies the
coefficient conditions with `L = |a| + 1` and `K = |a| + 1 + |s| + |s|⁻¹`. -/
theorem fw_ou_coeff (a q r : ℝ) {s : ℝ} (hs : s ≠ 0) :
    fw_CoeffAssumptions (fw_ouModel a s q r) (|a| + 1) (|a| + 1 + |s| + |s|⁻¹) where
  L_nonneg := by positivity
  g_lip x x' _ w w' := by
    simp only [fw_ouModel]
    have h1 : a * x + w - (a * x' + w') = a * (x - x') + (w - w') := by ring
    rw [h1]
    have h2 := abs_add_le (a * (x - x')) (w - w')
    rw [abs_mul] at h2
    nlinarith [abs_nonneg a, abs_nonneg (x - x'), abs_nonneg (w - w')]
  g_growth x _ w := by
    simp only [fw_ouModel]
    have h2 := abs_add_le (a * x) w
    rw [abs_mul] at h2
    have hsi := inv_nonneg.2 (abs_nonneg s)
    nlinarith [abs_nonneg a, abs_nonneg x, abs_nonneg w, abs_nonneg s,
      mul_nonneg (abs_nonneg s) (abs_nonneg x), mul_nonneg (abs_nonneg s) (abs_nonneg w),
      mul_nonneg hsi (abs_nonneg x), mul_nonneg hsi (abs_nonneg w),
      mul_nonneg (abs_nonneg a) (abs_nonneg w)]
  sig_lip x y := by
    simp only [fw_ouModel, sub_self, abs_zero]
    positivity
  sig_bdd _ := by
    simp only [fw_ouModel]
    have := inv_nonneg.2 (abs_nonneg s)
    linarith [abs_nonneg a]
  sig_inv_bdd _ := by
    simp only [fw_ouModel]
    have hs' : 0 < |s| := abs_pos.2 hs
    have h1 : |s|⁻¹ * |s| = 1 := inv_mul_cancel₀ hs'.ne'
    nlinarith [abs_nonneg a, mul_nonneg (abs_nonneg a) hs'.le]

/-- BFY, (2.3)–(2.4), pp. 7–8 [level (b)] (non-vacuity): a linear feedback `v(t, x) = kx`
satisfies the feedback conditions in the OU model against every flow, with `Lv = |k|`,
`Kv = 0`. -/
theorem fw_ou_feedback (a s q r k T : ℝ) (m : ℝ → Measure ℝ) :
    fw_FeedbackAssumptions (fw_ouModel a s q r) m (fun _ x => k * x) T |k| 0 where
  lip _ _ x x' := by rw [← mul_sub, abs_mul]
  bound0 _ _ := by simp
  time ε hε := ⟨1, one_pos, fun _ _ _ _ _ x => by
    simp only [fw_ouModel, sub_self, abs_zero]
    exact mul_nonneg hε.le (by positivity)⟩

/-- BFY, (2.6), p. 8 [level (b)] (non-vacuity): the quadratic costs of the OU model satisfy the
cost conditions with `K = |q| + |r|`. -/
theorem fw_ou_cost (a s q r : ℝ) : fw_CostAssumptions (fw_ouModel a s q r) (|q| + |r|) where
  f_meas _ := by
    simp only [fw_ouModel]
    fun_prop
  h_meas _ := measurable_const
  f_growth x _ w := by
    simp only [fw_ouModel]
    have h1 := abs_add_le (q * x ^ 2) (r * w ^ 2)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg w)] at h1
    nlinarith [abs_nonneg q, abs_nonneg r, sq_nonneg x, sq_nonneg w,
      mul_nonneg (abs_nonneg q) (sq_nonneg w), mul_nonneg (abs_nonneg r) (sq_nonneg x)]
  h_growth _ _ := by
    simp only [fw_ouModel, abs_zero]
    positivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (2.3)–(2.6), pp. 7–8 [level (b)]: in the OU model, for every flow `m` and linear
feedback `v = kx`, the closed loop `dx = (a + k)x dt + s dw`, `x(0) = ξ`, has a law flow `p`
whose running cost `(q + rk²)E[x(t)²]` is continuous on `[0, T]`: the pair is admissible in the
diffusion problem. -/
theorem fw_ou_adm (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (a q r k : ℝ) {s : ℝ} (hs : s ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (m : ℝ → Measure ℝ) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P) (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ p, (fw_diffProblem P 𝓕 W (fw_ouModel a s q r) T ξ).adm (fun _ x => k * x) m p := by
  obtain ⟨⟨p, hp⟩, -⟩ := fw_lawFlow_existsUnique hB hW h𝓕 hT (fw_ou_coeff a q r hs)
    (fw_ou_feedback a s q r k T m) hξ2 hξ
  refine ⟨p, hp, ?_, ?_⟩
  · obtain ⟨X, hX, hpX⟩ := id hp
    have heq : Set.EqOn (fw_runCost (fw_ouModel a s q r) m (fun _ x => k * x) p)
        (fun t => (q + r * k ^ 2) * ∫ ω, X t ω ^ 2 ∂P) (Set.Icc 0 T) := by
      intro t ht
      have hFm : Measurable fun x : ℝ => q * x ^ 2 + r * (k * x) ^ 2 := by fun_prop
      have h1 : (fun ω => q * X t ω ^ 2 + r * (k * X t ω) ^ 2) =
          fun ω => (q + r * k ^ 2) * X t ω ^ 2 := by
        funext ω
        ring
      simp only [fw_runCost, fw_ouModel]
      rw [hpX t ht, integral_map (hX.1.measurable ht).aemeasurable hFm.aestronglyMeasurable,
        h1, integral_const_mul]
    exact ((continuousOn_const.mul (continuousOn_integral_sq_ms hX.1)).congr
      heq).intervalIntegrable_of_Icc hT
  · exact integrable_zero _ _ _

/-- BFY, (2.3)–(2.6), pp. 7–8 [level (b)] (non-vacuity on a constructed probability space): on
the Brownian motion `bmPath` of `Monetarism` with its natural filtration, the OU closed loop
started from a deterministic state `x₀` is admissible. -/
theorem fw_ou_adm_bmPath (a q r k : ℝ) {s : ℝ} (hs : s ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (m : ℝ → Measure ℝ) (x₀ : ℝ) :
    ∃ p, (fw_diffProblem Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
      Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fw_ouModel a s q r) T
      fun _ => x₀).adm (fun _ x => k * x) m p := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  exact fw_ou_adm hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a q r k hs hT m (memLp_const x₀) stronglyMeasurable_const

/-- With no state cost and `r ≥ 0`, every cost in the OU model is nonnegative. -/
theorem fw_ou_cost_nonneg (a s : ℝ) {r : ℝ} (hr : 0 ≤ r) {T : ℝ} (hT : 0 ≤ T)
    (m : ℝ → Measure ℝ) (v : ℝ → ℝ → ℝ) (p : ℝ → Measure ℝ) :
    0 ≤ fw_cost (fw_ouModel a s 0 r) T m v p := by
  simp only [fw_cost, fw_runCost, fw_ouModel, zero_mul, zero_add, integral_zero, add_zero]
  exact intervalIntegral.integral_nonneg hT fun t _ =>
    integral_nonneg fun x => mul_nonneg hr (sq_nonneg _)

/-- With no state cost, the zero feedback costs nothing in the OU model. -/
theorem fw_ou_cost_zero (a s r T : ℝ) (m : ℝ → Measure ℝ) (p : ℝ → Measure ℝ) :
    fw_cost (fw_ouModel a s 0 r) T m (fun _ _ => 0) p = 0 := by
  simp [fw_cost, fw_runCost, fw_ouModel]

/-- BFY, (2.7)–(2.12), pp. 8–9 [level (b)] (non-vacuity): in the OU model with a pure effort
cost (`q = 0`, `r ≥ 0`), the zero feedback with the law flow of `dx = ax dt + s dw` is a mean
field game equilibrium (2.8) and an optimal mean field type control (2.12). -/
theorem fw_ou_mfg_mftc (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (a : ℝ) {s r : ℝ} (hs : s ≠ 0) (hr : 0 ≤ r) {T : ℝ}
    (hT : 0 ≤ T) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P) (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ p, fw_IsMFG (fw_diffProblem P 𝓕 W (fw_ouModel a s 0 r) T ξ) (fun _ _ => 0) p ∧
      fw_IsMFTC (fw_diffProblem P 𝓕 W (fw_ouModel a s 0 r) T ξ) (fun _ _ => 0) p := by
  obtain ⟨p, hp⟩ := fw_ou_adm hB hW h𝓕 a 0 r 0 hs hT (fun _ => 0) hξ2 hξ
  have hv : (fun (_ : ℝ) (x : ℝ) => (0 : ℝ) * x) = fun _ _ => 0 := by
    funext _ x
    exact zero_mul x
  rw [hv] at hp
  have hadm : (fw_diffProblem P 𝓕 W (fw_ouModel a s 0 r) T ξ).adm (fun _ _ => 0) p p := hp
  refine ⟨p, ⟨hadm, fun v p' _ => ?_⟩, ⟨hadm, fun v p' _ => ?_⟩⟩
  · change fw_cost _ T p (fun _ _ => 0) p ≤ fw_cost _ T p v p'
    rw [fw_ou_cost_zero]
    exact fw_ou_cost_nonneg a s hr hT p v p'
  · change fw_cost _ T p (fun _ _ => 0) p ≤ fw_cost _ T p' v p'
    rw [fw_ou_cost_zero]
    exact fw_ou_cost_nonneg a s hr hT p' v p'

/-- BFY, (2.7)–(2.12), pp. 8–9 [level (b)] (non-vacuity on a constructed probability space): on
the Brownian motion `bmPath` with its natural filtration and a deterministic initial state, the
OU model with a pure effort cost has an MFG equilibrium that is also an optimal MFTC. -/
theorem fw_ou_mfg_mftc_bmPath (a : ℝ) {s r : ℝ} (hs : s ≠ 0) (hr : 0 ≤ r) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : ℝ) :
    ∃ p, fw_IsMFG (fw_diffProblem Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
        (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
          Cochrane.Monetarism.TidyR7BrownianExist.bmPath
          Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fw_ouModel a s 0 r) T fun _ => x₀)
        (fun _ _ => 0) p ∧
      fw_IsMFTC (fw_diffProblem Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
        (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
          Cochrane.Monetarism.TidyR7BrownianExist.bmPath
          Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fw_ouModel a s 0 r) T fun _ => x₀)
        (fun _ _ => 0) p := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  exact fw_ou_mfg_mftc hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a hs hr hT (memLp_const x₀) stronglyMeasurable_const

end BFY.Framework
