/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFramework.Abstract
import Monetarism.TidyR12SDEGBM
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The diffusion model (2.1)–(2.6) in dimension one

Bensoussan, Frehse and Yam (2013), Section 2.1, pp. 7–8, and Section 2.2, pp. 8–9, at
level (b), for a scalar state (`n = 1`) and a scalar control (`d = 1`), with the scalar SDE theory
of the `Monetarism` library (`Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`: Picard
iteration in mean square for one Brownian motion).

* The data (2.1): `fw_ScalarModel Mf`: drift `g(x, m, v)`, volatility `σ(x)`, running cost
  `f(x, m, v)`, terminal cost `h(x, m)`, with the mean field argument `m` in an arbitrary type
  `Mf` (densities, measures, moments, ...).
* The coefficient conditions (2.2), (2.4), (2.6) (`fw_CoeffAssumptions`): `g` Lipschitz in
  `(x, v)` uniformly in `m` and of linear growth, `σ` Lipschitz, bounded, with bounded inverse;
  the feedback (`fw_FeedbackAssumptions`): Lipschitz in `x`, bounded at `x = 0`, and the drift
  along the frozen flow `t ↦ g(x, m(t), v(t, x))` continuous in `t` (in the form the scalar SDE
  theory needs).
* **(2.3) is well posed** (`eq_2_3`): for a Brownian motion with an admissible filtration and a
  square-integrable `𝓕₀`-measurable initial state `ξ` (hence independent of the Wiener
  increments), there is a mean-square continuous solution, unique a.s. at every `t ∈ [0, T]`.
  Hence the **law flow** `p(t) = law(x(t))` of the state under `v` against the frozen flow `m`
  exists and is unique on `[0, T]` (`fw_lawFlow_existsUnique`), with `p(0) = law(ξ)`, the `m₀` of
  the book (`fw_lawFlow_zero`).
* **The cost (2.5) is well defined under (2.6)** (`eq_2_5`): with `f, h` measurable of quadratic
  growth, the second moments `E[x(t)²]` are bounded on `[0, T]`
  (`Cochrane.Monetarism.TidyR12SDETools.exists_bound_integral_sq_ms`), so for every `t ∈ [0, T]`
  the running cost `x ↦ f(x, m(t), v(t, x))` is integrable for the law `p(t)` with
  `|E f| ≤ C` uniformly, the terminal cost is integrable, and `|J| ≤ CT + C`. Written in law form,
  `J = ∫₀ᵀ ∫ f(x, m(t), v(t, x)) p(t)(dx) dt + ∫ h(x, m(T)) p(T)(dx)` (`fw_cost`); the running
  cost is interval integrable as soon as it is measurable in `t`
  (`fw_runCost_intervalIntegrable`).
* **The diffusion problem as an abstract problem** (`fw_diffProblem`): flows of laws
  `ℝ → Measure ℝ`, `m(t)` entering `g, f, h` as a measure; `fw_IsMFG` is then (2.7)–(2.8) and
  `fw_IsMFTC` is (2.9)–(2.12) for `n = 1`, and the comparison `fw_mftc_le_mfg` applies
  (`fw_diff_mftc_le_mfg`).
* **Correction** (the "differentiable" of (2.4)): differentiability with linear growth does not
  give the Lipschitz condition of the existence theorem the text invokes: `x ↦ x sin x` is
  differentiable, `|x sin x| ≤ |x|`, and is not Lipschitz, so it is not an admissible
  coefficient (`fw_xsin_not_lipschitz`, `fw_xsin_not_sdeCoeff`). We assume Lipschitz.

Departures: the running cost is written `∫₀ᵀ E[f] dt` (the Fubini form of `E ∫₀ᵀ f dt`), since a
mean-square continuous solution carries no joint measurability in `(t, ω)`; the feedback and
the frozen flow enter the drift continuously in `t` (the book only asks measurability in `t`),
because the scalar SDE theory used requires time continuity.
-/

namespace BFY.Framework

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProducts
  Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR12SDEPicard Cochrane.Monetarism.TidyR12SDEExist
  Cochrane.Monetarism.TidyR12SDETools
open scoped NNReal ENNReal

/-- BFY, (2.1), p. 7 [level (b)]: the data of the diffusion model with a scalar state and a
scalar control: drift `g(x, m, v)`, volatility `σ(x)` (`sig`), running cost `f(x, m, v)` and
terminal cost `h(x, m)`; the mean field argument `m` lives in a type `Mf`. -/
structure fw_ScalarModel (Mf : Type*) where
  /-- The drift `g(x, m, v)`. -/
  g : ℝ → Mf → ℝ → ℝ
  /-- The volatility `σ(x)`. -/
  sig : ℝ → ℝ
  /-- The running cost `f(x, m, v)`. -/
  f : ℝ → Mf → ℝ → ℝ
  /-- The terminal cost `h(x, m)`. -/
  h : ℝ → Mf → ℝ

variable {Mf : Type*}

/-- BFY, (2.2), (2.4), (2.6), pp. 7–8 [level (b)]: the coefficient conditions, with the
"differentiable" of (2.4) replaced by Lipschitz: `g` is `L`-Lipschitz in `(x, v)` uniformly in
`m` and has linear growth; `σ` is `L`-Lipschitz, bounded by `K`, with `|σ⁻¹| ≤ K`. -/
structure fw_CoeffAssumptions (Mo : fw_ScalarModel Mf) (L K : ℝ) : Prop where
  /-- The Lipschitz constant is nonnegative. -/
  L_nonneg : 0 ≤ L
  /-- `g` is Lipschitz in `(x, v)`, uniformly in `m` ((2.4), corrected). -/
  g_lip : ∀ x x' μ w w', |Mo.g x μ w - Mo.g x' μ w'| ≤ L * (|x - x'| + |w - w'|)
  /-- `g` has linear growth in `(x, v)` ((2.6)). -/
  g_growth : ∀ x μ w, |Mo.g x μ w| ≤ K * (1 + |x| + |w|)
  /-- `σ` is Lipschitz ((2.4), corrected). -/
  sig_lip : ∀ x y, |Mo.sig x - Mo.sig y| ≤ L * |x - y|
  /-- `σ` is bounded ((2.2)). -/
  sig_bdd : ∀ x, |Mo.sig x| ≤ K
  /-- `σ⁻¹` is bounded ((2.2)). -/
  sig_inv_bdd : ∀ x, 1 ≤ K * |Mo.sig x|

variable (Mo : fw_ScalarModel Mf) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ) (T Lv Kv : ℝ) in
/-- BFY, (2.3)–(2.4), pp. 7–8 [level (b)]: the conditions on a feedback `v(t, x)` against the
frozen flow `m(·)` on `[0, T]`: `v(t, ·)` is `Lv`-Lipschitz, `|v(t, 0)| ≤ Kv`, and the drift
`t ↦ g(x, m(t), v(t, x))` is uniformly continuous in `t` with modulus growing like `1 + |x|`. -/
structure fw_FeedbackAssumptions : Prop where
  /-- The feedback is Lipschitz in the state. -/
  lip : ∀ t ∈ Set.Icc 0 T, ∀ x x', |v t x - v t x'| ≤ Lv * |x - x'|
  /-- The feedback is bounded at the origin. -/
  bound0 : ∀ t ∈ Set.Icc 0 T, |v t 0| ≤ Kv
  /-- The drift along the frozen flow is continuous in time. -/
  time : ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Set.Icc 0 T, ∀ u' ∈ Set.Icc 0 T, |u - u'| ≤ δ → ∀ x,
    |Mo.g x (m u) (v u x) - Mo.g x (m u') (v u' x)| ≤ ε * (1 + |x|)

/-- The drift of (2.3) along the frozen flow `m` under the feedback `v`:
`(t, x) ↦ g(x, m(t), v(t, x))`. -/
def fw_drift (Mo : fw_ScalarModel Mf) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => Mo.g x (m t) (v t x)

/-- The volatility of (2.3), `(t, x) ↦ σ(x)`. -/
def fw_vol (Mo : fw_ScalarModel Mf) : ℝ → ℝ → ℝ := fun _ x => Mo.sig x

/-- BFY, (2.3)–(2.4), p. 8 [level (b)]: under the coefficient and feedback conditions the drift
of (2.3) is an admissible SDE coefficient on `[0, T]` (Lipschitz with constant `L(1 + Lv)`,
`|b(t, 0)| ≤ K(1 + Kv)`, continuous in `t`). -/
theorem fw_drift_sdeCoeff {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ}
    {T L K Lv Kv : ℝ} (hA : fw_CoeffAssumptions Mo L K)
    (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) :
    SDECoeff (fw_drift Mo m v) 0 T (L * (1 + Lv)) (K * (1 + Kv)) where
  lip u hu x y := by
    have h1 := hA.g_lip x y (m u) (v u x) (v u y)
    have h2 := hv.lip u hu x y
    have h3 : L * (|x - y| + |v u x - v u y|) ≤ L * (|x - y| + Lv * |x - y|) :=
      mul_le_mul_of_nonneg_left (by linarith) hA.L_nonneg
    have h4 : L * (|x - y| + Lv * |x - y|) = L * (1 + Lv) * |x - y| := by ring
    simp only [fw_drift]
    linarith
  bound0 u hu := by
    have hK : 0 ≤ K := (abs_nonneg _).trans (hA.sig_bdd 0)
    have h1 := hA.g_growth 0 (m u) (v u 0)
    have h2 := hv.bound0 u hu
    rw [abs_zero, add_zero] at h1
    simp only [fw_drift]
    calc _ ≤ K * (1 + |v u 0|) := h1
      _ ≤ K * (1 + Kv) := mul_le_mul_of_nonneg_left (by linarith) hK
  time := hv.time

/-- BFY, (2.2), (2.4), pp. 7–8 [level (b)]: the volatility of (2.3) is an admissible SDE
coefficient (`L`-Lipschitz, `|σ(0)| ≤ K`, constant in time). -/
theorem fw_vol_sdeCoeff {Mo : fw_ScalarModel Mf} {L K : ℝ} (hA : fw_CoeffAssumptions Mo L K)
    (T : ℝ) : SDECoeff (fw_vol Mo) 0 T L K where
  lip _ _ x y := hA.sig_lip x y
  bound0 _ _ := hA.sig_bdd 0
  time ε hε := ⟨1, one_pos, fun _ _ _ _ _ x => by
    simp only [fw_vol, sub_self, abs_zero]
    exact mul_nonneg hε.le (by positivity)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- BFY, (2.3), p. 7 [level (b)]: `X` is a mean-square continuous solution on `[0, T]` of
`dx = g(x, m(t), v(t, x)) dt + σ(x) dw`, `x(0) = ξ`. -/
def fw_IsSolution (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : fw_ScalarModel Mf) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (T : ℝ)
    (X : ℝ → Ω → ℝ) : Prop :=
  MSIntegrand P 𝓕 X 0 T ∧ X 0 =ᵐ[P] ξ ∧
    ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω => ξ ω
      + dtInt P 𝓕 (fun u ω => fw_drift Mo m v u (X u ω)) 0 t ω
      + itoInt P 𝓕 W (fun u ω => fw_vol Mo u (X u ω)) 0 t ω

variable {P : Measure Ω} {𝓕 : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (2.3)–(2.4), pp. 7–8 [level (b)]: **the state equation is well posed** for `n = 1`:
with the mean field term frozen at the flow `m(·)` and a Lipschitz feedback, (2.3) has a
mean-square continuous solution on `[0, T]`, and every mean-square continuous solution agrees
with it a.s. at every `t ∈ [0, T]` (`Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`). -/
theorem eq_2_3 (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ}
    {T L K Lv Kv : ℝ} (hT : 0 ≤ T) (hA : fw_CoeffAssumptions Mo L K)
    (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P)
    (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ X, fw_IsSolution P 𝓕 W Mo m v ξ T X ∧
      ∀ Y, fw_IsSolution P 𝓕 W Mo m v ξ T Y → ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] X t := by
  obtain ⟨X, h1, h2, h3, h4⟩ := sde_existsUnique hB hW h𝓕 le_rfl hT
    (Cochrane.Monetarism.TidyR12SDEGBM.SDECoeff.mono_lip (fw_drift_sdeCoeff hA hv)
      (le_max_left _ L))
    (Cochrane.Monetarism.TidyR12SDEGBM.SDECoeff.mono_lip (fw_vol_sdeCoeff hA T)
      (le_max_right (L * (1 + Lv)) _)) hξ2 hξ
  exact ⟨X, ⟨h1, h2, h3⟩, fun Y hY => h4 Y hY.1 hY.2.2⟩

/-- BFY, (2.3), p. 7, and (2.8), p. 8 [level (b)]: `p` is the law flow of the state under the
feedback `v` against the frozen flow `m`: `p(t) = law(x(t))` on `[0, T]` for a solution `x`
of (2.3). -/
def fw_IsLawFlow (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : fw_ScalarModel Mf) (T : ℝ) (ξ : Ω → ℝ) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ)
    (p : ℝ → Measure ℝ) : Prop :=
  ∃ X, fw_IsSolution P 𝓕 W Mo m v ξ T X ∧ ∀ t ∈ Set.Icc 0 T, p t = P.map (X t)

/-- BFY, (2.3)–(2.4), p. 8 [level (b)]: under the conditions of `eq_2_3` the law flow of the
state against the frozen flow exists and is unique on `[0, T]`. -/
theorem fw_lawFlow_existsUnique (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ}
    {T L K Lv Kv : ℝ} (hT : 0 ≤ T) (hA : fw_CoeffAssumptions Mo L K)
    (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P)
    (hξ : StronglyMeasurable[𝓕 0] ξ) :
    (∃ p, fw_IsLawFlow P 𝓕 W Mo T ξ m v p) ∧ ∀ p p', fw_IsLawFlow P 𝓕 W Mo T ξ m v p →
      fw_IsLawFlow P 𝓕 W Mo T ξ m v p' → ∀ t ∈ Set.Icc 0 T, p t = p' t := by
  obtain ⟨X, hX, hu⟩ := eq_2_3 hB hW h𝓕 hT hA hv hξ2 hξ
  refine ⟨⟨fun t => P.map (X t), X, hX, fun _ _ => rfl⟩, ?_⟩
  rintro p p' ⟨Y, hY, hp⟩ ⟨Y', hY', hp'⟩ t ht
  rw [hp t ht, hp' t ht, Measure.map_congr (hu Y hY t ht), Measure.map_congr (hu Y' hY' t ht)]

/-- BFY, p. 8 [level (b)]: the law flow starts at the law of the initial state,
`p(0) = law(x₀) = m₀`. -/
theorem fw_lawFlow_zero {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) {ξ : Ω → ℝ} {p : ℝ → Measure ℝ} (hp : fw_IsLawFlow P 𝓕 W Mo T ξ m v p) :
    p 0 = P.map ξ := by
  obtain ⟨X, hX, hpX⟩ := hp
  rw [hpX 0 ⟨le_rfl, hT⟩, Measure.map_congr hX.2.1]

/-- BFY, (2.6), p. 8 [level (b)]: the cost conditions: `f` and `h` are measurable in the state
(and control) and have quadratic growth with constant `K`. -/
structure fw_CostAssumptions (Mo : fw_ScalarModel Mf) (K : ℝ) : Prop where
  /-- `f(·, m, ·)` is measurable. -/
  f_meas : ∀ μ, Measurable fun q : ℝ × ℝ => Mo.f q.1 μ q.2
  /-- `h(·, m)` is measurable. -/
  h_meas : ∀ μ, Measurable fun x => Mo.h x μ
  /-- `f` has quadratic growth in `(x, v)`. -/
  f_growth : ∀ x μ w, |Mo.f x μ w| ≤ K * (1 + x ^ 2 + w ^ 2)
  /-- `h` has quadratic growth in `x`. -/
  h_growth : ∀ x μ, |Mo.h x μ| ≤ K * (1 + x ^ 2)

/-- The running cost at time `t` in law form, `∫ f(x, m(t), v(t, x)) p(t)(dx)`. -/
noncomputable def fw_runCost (Mo : fw_ScalarModel Mf) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ)
    (p : ℝ → Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, Mo.f x (m t) (v t x) ∂(p t)

/-- BFY, (2.5), p. 8 [level (b)]: the cost of the feedback `v` against the frozen flow `m` when
the state has the law flow `p`:
`J = ∫₀ᵀ ∫ f(x, m(t), v(t, x)) p(t)(dx) dt + ∫ h(x, m(T)) p(T)(dx)`. -/
noncomputable def fw_cost (Mo : fw_ScalarModel Mf) (T : ℝ) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ)
    (p : ℝ → Measure ℝ) : ℝ :=
  (∫ t in (0)..T, fw_runCost Mo m v p t) + ∫ x, Mo.h x (m T) ∂(p T)

/-- The squared feedback is controlled by the state: `v(t, x)² ≤ 2Kv² + 2Lv²x²`. -/
theorem fw_feedback_sq_le {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ}
    {T Lv Kv : ℝ} (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x : ℝ) : v t x ^ 2 ≤ 2 * Kv ^ 2 + 2 * Lv ^ 2 * x ^ 2 := by
  have h1 := hv.lip t ht x 0
  have h2 := hv.bound0 t ht
  rw [sub_zero] at h1
  have h3 : |v t x| ≤ Kv + Lv * |x| := by
    have := abs_sub_abs_le_abs_sub (v t x) (v t 0)
    linarith
  have h4 : |v t x| ^ 2 ≤ (Kv + Lv * |x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h4
  have h5 : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg (Kv - Lv * |x|)]

/-- BFY, (2.5)–(2.6), p. 8 [level (b)]: **the cost is well defined under the growth condition
(2.6)**. Along a law flow of (2.3) against the frozen flow `m`, there is a `C` such that, for
every `t ∈ [0, T]`, the running cost `x ↦ f(x, m(t), v(t, x))` is `p(t)`-integrable with
`|∫ f dp(t)| ≤ C`; the terminal cost is `p(T)`-integrable with `|∫ h dp(T)| ≤ C`; and
`|J| ≤ CT + C`. The proof bounds `f` by `K(1 + 2Kv²) + K(1 + 2Lv²)x²` and uses the bound on the
second moments `E[x(t)²]` on `[0, T]`. -/
theorem eq_2_5 [IsProbabilityMeasure P] {Mo : fw_ScalarModel Mf} {m : ℝ → Mf}
    {v : ℝ → ℝ → ℝ} {T Lv Kv Kc : ℝ} (hT : 0 ≤ T) (hv : fw_FeedbackAssumptions Mo m v T Lv Kv)
    (hC : fw_CostAssumptions Mo Kc) {ξ : Ω → ℝ} {p : ℝ → Measure ℝ}
    (hp : fw_IsLawFlow P 𝓕 W Mo T ξ m v p) :
    ∃ C, (∀ t ∈ Set.Icc 0 T, Integrable (fun x => Mo.f x (m t) (v t x)) (p t) ∧
      |fw_runCost Mo m v p t| ≤ C) ∧ Integrable (fun x => Mo.h x (m T)) (p T) ∧
      |∫ x, Mo.h x (m T) ∂(p T)| ≤ C ∧ |fw_cost Mo T m v p| ≤ C * T + C := by
  obtain ⟨X, hX, hpX⟩ := hp
  obtain ⟨Cm, hCm0, hCm⟩ := exists_bound_integral_sq_ms hX.1
  have hKc : 0 ≤ Kc := by
    have := hC.h_growth 0 (m 0)
    nlinarith [abs_nonneg (Mo.h 0 (m 0))]
  set C := Kc * (1 + 2 * Kv ^ 2) + Kc * (1 + 2 * Lv ^ 2) * Cm with hCdef
  have hrun : ∀ t ∈ Set.Icc 0 T, Integrable (fun x => Mo.f x (m t) (v t x)) (p t) ∧
      |fw_runCost Mo m v p t| ≤ C := by
    intro t ht
    have hY2 : MemLp (X t) 2 P := hX.1.memLp t ht
    have hYm : Measurable (X t) := hX.1.measurable ht
    have hvc : Continuous (v t) := by
      refine (LipschitzWith.of_dist_le_mul (K := Lv.toNNReal) fun x y => ?_).continuous
      rw [Real.dist_eq, Real.dist_eq]
      exact (hv.lip t ht x y).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Lv) (abs_nonneg _))
    have hFm : Measurable fun x => Mo.f x (m t) (v t x) :=
      (hC.f_meas (m t)).comp (measurable_id.prodMk hvc.measurable)
    set gb : Ω → ℝ := fun ω => Kc * (1 + 2 * Kv ^ 2) + Kc * (1 + 2 * Lv ^ 2) * X t ω ^ 2
      with hgb
    have hgi : Integrable gb P := (integrable_const _).add (hY2.integrable_sq.const_mul _)
    have hpt : ∀ ω, |Mo.f (X t ω) (m t) (v t (X t ω))| ≤ gb ω := by
      intro ω
      have h1 := hC.f_growth (X t ω) (m t) (v t (X t ω))
      have h2 := fw_feedback_sq_le hv ht (X t ω)
      have h3 : Kc * (1 + X t ω ^ 2 + v t (X t ω) ^ 2) ≤
          Kc * (1 + X t ω ^ 2 + (2 * Kv ^ 2 + 2 * Lv ^ 2 * X t ω ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hKc
      simp only [hgb]
      linarith
    have hcomp : Integrable (fun ω => Mo.f (X t ω) (m t) (v t (X t ω))) P :=
      hgi.mono' (hFm.comp hYm).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hpt ω)
    have hint : Integrable (fun x => Mo.f x (m t) (v t x)) (P.map (X t)) :=
      (integrable_map_measure hFm.aestronglyMeasurable hYm.aemeasurable).2 hcomp
    refine ⟨by rw [hpX t ht]; exact hint, ?_⟩
    have heq : fw_runCost Mo m v p t = ∫ ω, Mo.f (X t ω) (m t) (v t (X t ω)) ∂P := by
      simp only [fw_runCost]
      rw [hpX t ht, integral_map hYm.aemeasurable hFm.aestronglyMeasurable]
    have hgint : ∫ ω, gb ω ∂P = Kc * (1 + 2 * Kv ^ 2) + Kc * (1 + 2 * Lv ^ 2) *
        ∫ ω, X t ω ^ 2 ∂P := by
      simp only [hgb]
      rw [integral_add (integrable_const _) (hY2.integrable_sq.const_mul _), integral_const,
        integral_const_mul]
      simp
    have hcoef : 0 ≤ Kc * (1 + 2 * Lv ^ 2) := by positivity
    rw [heq]
    calc |∫ ω, Mo.f (X t ω) (m t) (v t (X t ω)) ∂P|
        ≤ ∫ ω, |Mo.f (X t ω) (m t) (v t (X t ω))| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, gb ω ∂P := integral_mono hcomp.abs hgi hpt
      _ ≤ C := by
          rw [hgint, hCdef]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCm t ht) hcoef)
  have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hterm : Integrable (fun x => Mo.h x (m T)) (p T) ∧ |∫ x, Mo.h x (m T) ∂(p T)| ≤ C := by
    have hY2 : MemLp (X T) 2 P := hX.1.memLp T hTm
    have hYm : Measurable (X T) := hX.1.measurable hTm
    have hHm : Measurable fun x => Mo.h x (m T) := hC.h_meas (m T)
    have hgi : Integrable (fun ω => Kc + Kc * X T ω ^ 2) P :=
      (integrable_const _).add (hY2.integrable_sq.const_mul _)
    have hpt : ∀ ω, |Mo.h (X T ω) (m T)| ≤ Kc + Kc * X T ω ^ 2 := by
      intro ω
      have := hC.h_growth (X T ω) (m T)
      linarith
    have hcomp : Integrable (fun ω => Mo.h (X T ω) (m T)) P :=
      hgi.mono' (hHm.comp hYm).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hpt ω)
    have hint : Integrable (fun x => Mo.h x (m T)) (P.map (X T)) :=
      (integrable_map_measure hHm.aestronglyMeasurable hYm.aemeasurable).2 hcomp
    refine ⟨by rw [hpX T hTm]; exact hint, ?_⟩
    rw [hpX T hTm, integral_map hYm.aemeasurable hHm.aestronglyMeasurable]
    have hgint : ∫ ω, (Kc + Kc * X T ω ^ 2) ∂P = Kc + Kc * ∫ ω, X T ω ^ 2 ∂P := by
      rw [integral_add (integrable_const _) (hY2.integrable_sq.const_mul _), integral_const,
        integral_const_mul]
      simp
    have hb : Kc + Kc * Cm ≤ C := by
      rw [hCdef]
      have : 0 ≤ Kc * (2 * Kv ^ 2) := by positivity
      have : 0 ≤ Kc * (2 * Lv ^ 2) * Cm := by positivity
      nlinarith
    calc |∫ ω, Mo.h (X T ω) (m T) ∂P| ≤ ∫ ω, |Mo.h (X T ω) (m T)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (Kc + Kc * X T ω ^ 2) ∂P := integral_mono hcomp.abs hgi hpt
      _ ≤ Kc + Kc * Cm := by
          rw [hgint]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCm T hTm) hKc)
      _ ≤ C := hb
  refine ⟨C, hrun, hterm.1, hterm.2, ?_⟩
  have hI : ‖∫ t in (0)..T, fw_runCost Mo m v p t‖ ≤ C * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le hT] at ht
      rw [Real.norm_eq_abs]
      exact (hrun t ⟨ht.1.le, ht.2⟩).2
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at hI
  simp only [fw_cost]
  calc |(∫ t in (0)..T, fw_runCost Mo m v p t) + ∫ x, Mo.h x (m T) ∂(p T)|
      ≤ |∫ t in (0)..T, fw_runCost Mo m v p t| + |∫ x, Mo.h x (m T) ∂(p T)| := abs_add_le _ _
    _ ≤ C * T + C := add_le_add hI hterm.2

/-- BFY, (2.5)–(2.6), p. 8 [level (b)]: the running cost of a law flow of (2.3) is interval
integrable on `[0, T]` as soon as it is measurable in `t` (it is bounded by `eq_2_5`). -/
theorem fw_runCost_intervalIntegrable [IsProbabilityMeasure P] {Mo : fw_ScalarModel Mf}
    {m : ℝ → Mf} {v : ℝ → ℝ → ℝ} {T Lv Kv Kc : ℝ} (hT : 0 ≤ T)
    (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) (hC : fw_CostAssumptions Mo Kc) {ξ : Ω → ℝ}
    {p : ℝ → Measure ℝ} (hp : fw_IsLawFlow P 𝓕 W Mo T ξ m v p)
    (hmeas : AEStronglyMeasurable (fw_runCost Mo m v p) (volume.restrict (Set.uIoc 0 T))) :
    IntervalIntegrable (fw_runCost Mo m v p) volume 0 T := by
  obtain ⟨C, hrun, -⟩ := eq_2_5 hT hv hC hp
  rw [intervalIntegrable_iff]
  refine ⟨hmeas, HasFiniteIntegral.restrict_of_bounded C ?_ ?_⟩
  · rw [Set.uIoc_of_le hT]
    exact measure_Ioc_lt_top
  · rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hT] at ht
    rw [Real.norm_eq_abs]
    exact (hrun t ⟨ht.1.le, ht.2⟩).2

/-- BFY, (2.7)–(2.12), pp. 8–9 [level (b)]: the diffusion model with a scalar state as an
abstract mean field problem: feedbacks `v(t, x)`, flows of laws `t ↦ m(t)` on `ℝ`;
`adm v m p`: `p` is the law flow of (2.3) under `v` against the frozen flow `m`, with an
integrable running cost and an integrable terminal cost; the cost is (2.5) (`fw_cost`). -/
noncomputable def fw_diffProblem (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : fw_ScalarModel (Measure ℝ)) (T : ℝ) (ξ : Ω → ℝ) :
    fw_Problem (ℝ → ℝ → ℝ) (ℝ → Measure ℝ) where
  adm v m p := fw_IsLawFlow P 𝓕 W Mo T ξ m v p ∧
    IntervalIntegrable (fw_runCost Mo m v p) volume 0 T ∧ Integrable (fun x => Mo.h x (m T)) (p T)
  J v m p := fw_cost Mo T m v p

/-- BFY, (2.8) vs (2.12), p. 9 [level (b)]: in the scalar diffusion model, the cost of an
optimal mean field type control is at most the cost at any mean field game equilibrium
(`fw_mftc_le_mfg` applied to `fw_diffProblem`). -/
theorem fw_diff_mftc_le_mfg {Mo : fw_ScalarModel (Measure ℝ)} {T : ℝ} {ξ : Ω → ℝ}
    {w vhat : ℝ → ℝ → ℝ} {mw m : ℝ → Measure ℝ}
    (hw : fw_IsMFTC (fw_diffProblem P 𝓕 W Mo T ξ) w mw)
    (hv : fw_IsMFG (fw_diffProblem P 𝓕 W Mo T ξ) vhat m) :
    fw_cost Mo T mw w mw ≤ fw_cost Mo T m vhat m :=
  fw_mftc_le_mfg _ hw hv

/-! ## Correction: "differentiable" in (2.4) does not give the Lipschitz condition -/

/-- BFY, (2.4), (2.6), p. 8 [level (b)], correction: `g(x) = x sin x` is differentiable and of
linear growth, `|x sin x| ≤ |x|`, but is not Lipschitz: its derivative `sin x + x cos x` equals
`2πn` at `x = 2πn`. -/
theorem fw_xsin_not_lipschitz : (Differentiable ℝ fun x : ℝ => x * Real.sin x) ∧
    (∀ x : ℝ, |x * Real.sin x| ≤ |x|) ∧
      ∀ C : ℝ≥0, ¬ LipschitzWith C fun x : ℝ => x * Real.sin x := by
  refine ⟨differentiable_id.mul Real.differentiable_sin, fun x => ?_, fun C hC => ?_⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one x)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) / (2 * Real.pi))
    set x : ℝ := n * (2 * Real.pi) with hx
    have hd : HasDerivAt (fun x : ℝ => x * Real.sin x) (1 * Real.sin x + x * Real.cos x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_sin x)
    have hb := norm_deriv_le_of_lipschitz (x₀ := x) hC
    have hs : Real.sin (n * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_nat_mul_two_pi_sub 0 n
    rw [hd.deriv, hx, hs, Real.cos_nat_mul_two_pi] at hb
    have hpi : 0 < 2 * Real.pi := by positivity
    have hn' : (C : ℝ) < n * (2 * Real.pi) := by rwa [div_lt_iff₀ hpi] at hn
    have hx0 : 0 ≤ (n : ℝ) * (2 * Real.pi) := by positivity
    simp only [mul_zero, zero_add, mul_one, Real.norm_eq_abs, abs_of_nonneg hx0] at hb
    linarith

/-- BFY, (2.4), (2.6), p. 8 [level (b)], correction: the differentiable, linearly growing drift
`b(t, x) = x sin x` is not an admissible coefficient of the existence theorem on any interval
`[0, T]`: the Lipschitz condition fails for every constant. -/
theorem fw_xsin_not_sdeCoeff (T L K : ℝ) (hT : 0 ≤ T) :
    ¬ SDECoeff (fun _ x => x * Real.sin x) 0 T L K := by
  intro hb
  refine fw_xsin_not_lipschitz.2.2 L.toNNReal (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  exact (hb.lip 0 ⟨le_rfl, hT⟩ x y).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

end BFY.Framework
