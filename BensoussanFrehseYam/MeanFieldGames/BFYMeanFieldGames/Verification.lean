/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYMeanFieldGames.Duality
import BFYMeanFieldGames.Hamiltonian
import Monetarism.TidyR9ItoFormulaVariants

/-!
# The HJB equation, verification (3.9)–(3.10) and the HJB–FP system (3.11) for `n = 1`

Bensoussan, Frehse and Yam (2013), Section 3.1, p. 12, at level (b), for a scalar state and a
scalar control, with the one-dimensional Itô formula of `Monetarism`
(`Cochrane.Monetarism.TidyR9ItoFormulaVariants.ito_formula_time_pathwise`).

* The **controlled state** (`mfg_IsState`): `X` is an Itô process on `[0, T]` with drift
  `g(X, m(t), V)` and diffusion `σ(X)` (the state equation (2.3) driven by the control process
  `V`; a feedback `v(t, x)` is `V(t) = v(t, X(t))`), with a.s. continuous paths. The Itô process
  structure of `Monetarism` asks the drift and diffusion to be bounded along the state.
* The cost (2.5) in pathwise form, `J = E[∫₀ᵀ f(X, m(t), V) dt + h(X(T), m(T))]`
  (`mfg_pathCost`, `mfg_cost`).
* The **HJB equation (3.9)** with `m` as a parameter (`mfg_HJBSol`):
  `−∂u/∂t + Au = H(x, m(t), ∂u/∂x)`, `Au = −a u_xx`, `a = σ²/2`, `u(x, T) = h(x, m(T))`, with a
  minimising feedback `v̂(t, x)` attaining `H` (3.7), for `u ∈ C^{1,2}` with `u_t, u_x, u_xx`
  bounded on `[0, T] × ℝ` (the book's "sufficiently smooth").
* The key identity (`mfg_hjb_drift`): the Itô drift of `u(t, X)` plus the running cost is
  `L(X, m, V, u_x) − L(X, m, v̂, u_x) ≥ 0`.
* **Verification (3.10)**: the cost of the feedback `v̂` is `E u(0, X(0))` (`mfg_verification_eq`)
  and every admissible control costs at least as much (`mfg_verification_le`); with a common
  initial state of law `m₀`: `J(v̂, m) = ∫ u(x, 0) m₀(dx) ≤ J(v, m)` (`eq_3_10`).
* **The HJB–FP system (3.11) gives a mean field game equilibrium** (`eq_3_11`): if moreover
  `m(t)` is the law of the optimal state (the forward equation (3.4), whose derivation from the
  SDE is out of reach, replaced by its meaning: `m(t) = P_{x̂(t)}`), then `(v̂, m)` is an
  equilibrium (`mfg_IsEquilibrium`, the pathwise form of (2.7)–(2.8)).

Departures: `n = d = 1`; drifts bounded along the state (the Itô processes of the library used);
the cost is in pathwise form (a.s. continuous paths make `∫₀ᵀ f dt` a pathwise integral) whereas
`BFY.Framework.fw_cost` uses the Fubini form; competitors are control processes `V(t)` (more
general than the book's feedbacks), each with its own integrability. The finite-state forms are
`BFY.FiniteStateMFG.eq_3_10` and `BFY.FiniteStateMFG.eq_3_11` (level (a)).
-/

namespace BFY.MeanFieldGames

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProcess
  Cochrane.Monetarism.TidyR7BrownianQV Cochrane.Monetarism.TidyR7ItoProductRule
  Cochrane.Monetarism.TidyR9ItoFormula Cochrane.Monetarism.TidyR9ItoTaylor
  Cochrane.Monetarism.TidyR9ItoFormulaVariants
open scoped NNReal

variable {Mf : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- BFY, (2.3) and (3.12), pp. 7, 13 [level (b)]: `X` is the state under the control process `V`
against the frozen flow `m` on `[0, T]`: an Itô process with drift `g(X(t), m(t), V(t))` and
diffusion `σ(X(t))`, with a.s. continuous paths. -/
def mfg_IsState (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf) (T : ℝ) (V X : ℝ → Ω → ℝ) : Prop :=
  (∃ Ca CH, ItoProcess P 𝓕 W X (fun t ω => Mo.g (X t ω) (m t) (V t ω))
      (fun t ω => Mo.sig (X t ω)) 0 T Ca CH) ∧
    ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc 0 T)

/-- The pathwise cost `∫₀ᵀ f(X(t), m(t), V(t)) dt + h(X(T), m(T))`. -/
noncomputable def mfg_pathCost (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf) (T : ℝ)
    (V X : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  (∫ t in (0)..T, Mo.f (X t ω) (m t) (V t ω)) + Mo.h (X T ω) (m T)

/-- BFY, (2.5), p. 8 [level (b)]: the cost of the control process `V` with state `X` against the
frozen flow `m`: `J = E[∫₀ᵀ f(X, m(t), V) dt + h(X(T), m(T))]`. -/
noncomputable def mfg_cost (P : Measure Ω) (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf)
    (T : ℝ) (V X : ℝ → Ω → ℝ) : ℝ :=
  ∫ ω, mfg_pathCost Mo m T V X ω ∂P

variable (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf) (T : ℝ)
  (u ut ux uxx vhat : ℝ → ℝ → ℝ) in
/-- BFY, (3.9), p. 12 [level (b)]: `n = d = 1`: `u` is a `C^{1,2}` solution, with `u_t`, `u_x`,
`u_xx` continuous and bounded on `[0, T] × ℝ`, of the HJB equation with `m` as a parameter,
`−∂u/∂t + Au = H(x, m(t), u_x)` (`Au = −a u_xx`, `a = σ²/2`), `u(x, T) = h(x, m(T))`, and
`v̂(t, x)` attains the infimum in `H(x, m(t), u_x(t, x))` (3.7). -/
structure mfg_HJBSol : Prop where
  /-- `u_t` is the time derivative of `u`. -/
  deriv_t : ∀ t x, HasDerivAt (fun r => u r x) (ut t x) t
  /-- `u_x` is the space derivative of `u`. -/
  deriv_x : ∀ t x, HasDerivAt (u t) (ux t x) x
  /-- `u_xx` is the space derivative of `u_x`. -/
  deriv_xx : ∀ t x, HasDerivAt (ux t) (uxx t x) x
  /-- `u` is jointly continuous. -/
  cont : Continuous (Function.uncurry u)
  /-- `u_t` is jointly continuous. -/
  cont_t : Continuous (Function.uncurry ut)
  /-- `u_x` is jointly continuous. -/
  cont_x : Continuous (Function.uncurry ux)
  /-- `u_xx` is jointly continuous. -/
  cont_xx : Continuous (Function.uncurry uxx)
  /-- `u_t` is bounded on `[0, T] × ℝ`. -/
  bdd_t : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |ut t x| ≤ C
  /-- `u_x` is bounded on `[0, T] × ℝ`. -/
  bdd_x : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |ux t x| ≤ C
  /-- `u_xx` is bounded on `[0, T] × ℝ`. -/
  bdd_xx : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |uxx t x| ≤ C
  /-- `v̂(t, x)` minimises `L(x, m(t), ·, u_x(t, x))` (3.7). -/
  min : ∀ t ∈ Set.Icc 0 T, ∀ x w,
    mfg_lag Mo x (m t) (vhat t x) (ux t x) ≤ mfg_lag Mo x (m t) w (ux t x)
  /-- The HJB equation (3.9). -/
  hjb : ∀ t ∈ Set.Icc 0 T, ∀ x, -ut t x - mfg_a Mo.sig x * uxx t x = mfg_ham Mo x (m t) (ux t x)
  /-- The terminal condition (3.9). -/
  terminal : ∀ x, u T x = Mo.h x (m T)

variable {Mo : BFY.Framework.fw_ScalarModel Mf} {m : ℝ → Mf} {T : ℝ}
  {u ut ux uxx vhat : ℝ → ℝ → ℝ}

/-- BFY, (3.9)–(3.10), p. 12 [level (b)]: the Itô drift of `u(t, X)` under the control `w`, plus
the running cost, is the excess of the Lagrangian over its minimum:
`u_t + u_x g(x, m, w) + ½u_xx σ² = L(x, m, w, u_x) − L(x, m, v̂, u_x) − f(x, m, w)`. -/
theorem mfg_hjb_drift (hu : mfg_HJBSol Mo m T u ut ux uxx vhat) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x w : ℝ) :
    ut t x + ux t x * Mo.g x (m t) w + uxx t x / 2 * (Mo.sig x * Mo.sig x)
      = mfg_lag Mo x (m t) w (ux t x) - mfg_lag Mo x (m t) (vhat t x) (ux t x)
        - Mo.f x (m t) w := by
  have h := hu.hjb t ht x
  rw [eq_3_7 Mo (hu.min t ht x)] at h
  simp only [mfg_lag, mfg_a] at h ⊢
  linear_combination -h

variable {P : Measure Ω} {𝓕 : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- `u(0, X(0))` is integrable for a state `X` (`u(0, ·)` is Lipschitz and `X(0) ∈ L²`). -/
theorem mfg_integrable_u0 [IsFiniteMeasure P] (hT : 0 < T)
    (hu : mfg_HJBSol Mo m T u ut ux uxx vhat) {X a H : ℝ → Ω → ℝ} {Ca CH : ℝ}
    (hXI : ItoProcess P 𝓕 W X a H 0 T Ca CH) : Integrable (fun ω => u 0 (X 0 ω)) P := by
  obtain ⟨L1, hL1⟩ := hu.bdd_x
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hL : 0 ≤ L1 := (abs_nonneg _).trans (hL1 0 h0 0)
  exact (memLp_comp_lipschitz hXI.init (hu.cont.comp (continuous_const.prodMk continuous_id))
    hL (abs_sub_le_of_deriv_bound (hu.deriv_x 0) (hL1 0 h0))).integrable one_le_two

/-- BFY, (3.10), p. 12 [level (b)]: **the optimal cost**: if `X` is the state under the feedback
`v̂` of the HJB solution `u`, then `J(v̂, m) = E u(0, X(0))`. Itô's formula on `u(t, X)`, the HJB
equation along the path, and `E ∫ u_x σ dW = 0`. -/
theorem mfg_verification_eq (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    {X : ℝ → Ω → ℝ} (hX : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (X t ω)) X) :
    mfg_cost P Mo m T (fun t ω => vhat t (X t ω)) X = ∫ ω, u 0 (X 0 ω) ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨⟨Ca, CH, hXI⟩, hXc⟩ := hX
  obtain ⟨Lt, hLt⟩ := hu.bdd_t
  obtain ⟨L1, hL1⟩ := hu.bdd_x
  obtain ⟨L2, hL2⟩ := hu.bdd_xx
  have hito := ito_formula_time_pathwise hB hW h𝓕 le_rfl hT hXI hXc hu.deriv_t hu.deriv_x
    hu.deriv_xx hu.cont hu.cont_t hu.cont_x hu.cont_xx hLt hL1 hL2
  have hI : ItoIntegrand P 𝓕 (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T (L1 * CH) :=
    itoIntegrand_mul (itoIntegrand_comp hXI.adapted hXc hu.cont_x hL1) hXI.diff
  have hIint := (memLp_itoInt hB hW h𝓕 le_rfl hI).integrable one_le_two
  have hpath : mfg_pathCost Mo m T (fun t ω => vhat t (X t ω)) X =ᵐ[P]
      fun ω => u 0 (X 0 ω) + itoInt P 𝓕 W (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T ω := by
    filter_upwards [hito] with ω hω
    have hint : (∫ t in (0)..T, (ut t (X t ω)
        + ux t (X t ω) * Mo.g (X t ω) (m t) (vhat t (X t ω))
        + uxx t (X t ω) / 2 * (Mo.sig (X t ω) * Mo.sig (X t ω))))
        = -∫ t in (0)..T, Mo.f (X t ω) (m t) (vhat t (X t ω)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [mfg_hjb_drift hu ht, sub_self, zero_sub]
    simp only [mfg_pathCost]
    rw [← hu.terminal]
    linarith
  rw [mfg_cost, integral_congr_ae hpath, integral_add (mfg_integrable_u0 hT hu hXI) hIint,
    integral_itoInt hB hW h𝓕 le_rfl hI, add_zero]

/-- BFY, (3.10), p. 12 [level (b)]: **every admissible control costs at least `E u(0, X(0))`**:
if `X` is the state under the control process `V` against `m`, with an integrable cost and an
a.s. integrable running cost path, then `E u(0, X(0)) ≤ J(V, m)`. -/
theorem mfg_verification_le (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    {V X : ℝ → Ω → ℝ} (hX : mfg_IsState P 𝓕 W Mo m T V X)
    (hint : Integrable (mfg_pathCost Mo m T V X) P)
    (hf : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => Mo.f (X t ω) (m t) (V t ω)) volume 0 T) :
    ∫ ω, u 0 (X 0 ω) ∂P ≤ mfg_cost P Mo m T V X := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨⟨Ca, CH, hXI⟩, hXc⟩ := hX
  obtain ⟨Lt, hLt⟩ := hu.bdd_t
  obtain ⟨L1, hL1⟩ := hu.bdd_x
  obtain ⟨L2, hL2⟩ := hu.bdd_xx
  have hito := ito_formula_time_pathwise hB hW h𝓕 le_rfl hT hXI hXc hu.deriv_t hu.deriv_x
    hu.deriv_xx hu.cont hu.cont_t hu.cont_x hu.cont_xx hLt hL1 hL2
  have hI : ItoIntegrand P 𝓕 (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T (L1 * CH) :=
    itoIntegrand_mul (itoIntegrand_comp hXI.adapted hXc hu.cont_x hL1) hXI.diff
  have hIint := (memLp_itoInt hB hW h𝓕 le_rfl hI).integrable one_le_two
  have hpath : (fun ω => u 0 (X 0 ω)
      + itoInt P 𝓕 W (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T ω)
      ≤ᵐ[P] mfg_pathCost Mo m T V X := by
    filter_upwards [hito, hf, hXc, hXI.drift.cont, hXI.diff.cont] with ω hω hfω hc ha hH
    have c0 : ContinuousOn (fun t => (t, X t ω)) (Set.Icc 0 T) := continuousOn_id.prodMk hc
    have hKc : ContinuousOn (fun t => ut t (X t ω)
        + ux t (X t ω) * Mo.g (X t ω) (m t) (V t ω)
        + uxx t (X t ω) / 2 * (Mo.sig (X t ω) * Mo.sig (X t ω))) (Set.Icc 0 T) :=
      ((hu.cont_t.comp_continuousOn c0).add ((hu.cont_x.comp_continuousOn c0).mul ha)).add
        (((hu.cont_xx.comp_continuousOn c0).div_const 2).mul (hH.mul hH))
    have hKi := hKc.intervalIntegrable_of_Icc (μ := volume) hT.le
    have hsum : 0 ≤ (∫ t in (0)..T, Mo.f (X t ω) (m t) (V t ω)) + ∫ t in (0)..T, (ut t (X t ω)
        + ux t (X t ω) * Mo.g (X t ω) (m t) (V t ω)
        + uxx t (X t ω) / 2 * (Mo.sig (X t ω) * Mo.sig (X t ω))) := by
      rw [← intervalIntegral.integral_add hfω hKi]
      refine intervalIntegral.integral_nonneg hT.le fun t ht => ?_
      rw [mfg_hjb_drift hu ht]
      have := hu.min t ht (X t ω) (V t ω)
      linarith
    simp only [mfg_pathCost]
    rw [← hu.terminal]
    linarith
  calc ∫ ω, u 0 (X 0 ω) ∂P
      = ∫ ω, (u 0 (X 0 ω)
          + itoInt P 𝓕 W (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T ω) ∂P := by
        rw [integral_add (mfg_integrable_u0 hT hu hXI) hIint, integral_itoInt hB hW h𝓕 le_rfl hI,
          add_zero]
    _ ≤ mfg_cost P Mo m T V X := integral_mono_ae ((mfg_integrable_u0 hT hu hXI).add hIint) hint
        hpath

/-- `E u(0, X(0)) = ∫ u(x, 0) m₀(dx)` when `X(0) = ξ` a.s. and `m₀` is the law of `ξ`. -/
theorem mfg_integral_u0_eq [IsFiniteMeasure P] (hT : 0 < T)
    (hu : mfg_HJBSol Mo m T u ut ux uxx vhat) {X a H : ℝ → Ω → ℝ} {Ca CH : ℝ}
    (hXI : ItoProcess P 𝓕 W X a H 0 T Ca CH) {ξ : Ω → ℝ} (hX0 : X 0 =ᵐ[P] ξ) :
    ∫ ω, u 0 (X 0 ω) ∂P = ∫ x, u 0 x ∂(P.map ξ) := by
  have hm : Measurable (X 0) := ((hXI.adapted 0 ⟨le_rfl, hT.le⟩).mono (𝓕.le 0)).measurable
  have hξ : AEMeasurable ξ P := hm.aemeasurable.congr hX0
  have hc : Continuous (u 0) := hu.cont.comp (continuous_const.prodMk continuous_id)
  rw [integral_map hξ hc.aestronglyMeasurable]
  exact integral_congr_ae (hX0.fun_comp (u 0))

/-- BFY, (3.10), p. 12 [level (b)]: **the verification theorem** for `n = 1`. If `u` solves the
HJB equation (3.9) with the minimising feedback `v̂`, `X̂` is the state under `v̂` and every
competitor starts from the same initial state `ξ` (of law `m₀ = law(ξ)`), then
`J(v̂, m) = ∫ u(x, 0) m₀(dx) ≤ J(V, m)` for every admissible control `V`. -/
theorem eq_3_10 (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    {Xh : ℝ → Ω → ℝ} (hXh : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (Xh t ω)) Xh)
    {ξ : Ω → ℝ} (hXh0 : Xh 0 =ᵐ[P] ξ) :
    mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh = ∫ x, u 0 x ∂(P.map ξ) ∧
      ∀ V X, mfg_IsState P 𝓕 W Mo m T V X → X 0 =ᵐ[P] ξ →
        Integrable (mfg_pathCost Mo m T V X) P →
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Mo.f (X t ω) (m t) (V t ω)) volume 0 T) →
        mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh ≤ mfg_cost P Mo m T V X := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have heq : mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh = ∫ x, u 0 x ∂(P.map ξ) := by
    rw [mfg_verification_eq hB hW h𝓕 hT hu hXh]
    obtain ⟨⟨Ca, CH, hXI⟩, -⟩ := hXh
    exact mfg_integral_u0_eq hT hu hXI hXh0
  refine ⟨heq, fun V X hX hX0 hint hf => ?_⟩
  rw [heq]
  have h := mfg_verification_le hB hW h𝓕 hT hu hX hint hf
  obtain ⟨⟨Ca, CH, hXI⟩, -⟩ := hX
  rwa [mfg_integral_u0_eq hT hu hXI hX0] at h

/-- BFY, (2.7)–(2.8), p. 8, with (3.11), p. 12 [level (b)]: pathwise form of a mean field game
equilibrium for `n = 1`: `X̂` is the state under the feedback `v̂` against the flow of laws `m`,
started at `ξ`; `m(t)` is the law of `X̂(t)` on `[0, T]`; and no admissible control started at
`ξ` costs less against `m`. -/
def mfg_IsEquilibrium (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : BFY.Framework.fw_ScalarModel (Measure ℝ)) (T : ℝ) (ξ : Ω → ℝ) (vhat : ℝ → ℝ → ℝ)
    (m : ℝ → Measure ℝ) (Xh : ℝ → Ω → ℝ) : Prop :=
  mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (Xh t ω)) Xh ∧ Xh 0 =ᵐ[P] ξ ∧
    (∀ t ∈ Set.Icc 0 T, m t = P.map (Xh t)) ∧
    ∀ V X, mfg_IsState P 𝓕 W Mo m T V X → X 0 =ᵐ[P] ξ →
      Integrable (mfg_pathCost Mo m T V X) P →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Mo.f (X t ω) (m t) (V t ω)) volume 0 T) →
      mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh ≤ mfg_cost P Mo m T V X

/-- BFY, (3.11), p. 12 [level (b)]: **the HJB–FP system gives the mean field game**: if `u`
solves the HJB equation (3.9) against the flow `m` with minimising feedback `v̂`, `X̂` is the
state under `v̂` started at `ξ`, and `m(t)` is the law of `X̂(t)` (the meaning of the forward
equation (3.4)), then `(v̂, m)` is an equilibrium, with value `∫ u(x, 0) m₀(dx)`. -/
theorem eq_3_11 {Mo : BFY.Framework.fw_ScalarModel (Measure ℝ)} {m : ℝ → Measure ℝ}
    (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    {Xh : ℝ → Ω → ℝ} (hXh : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (Xh t ω)) Xh)
    {ξ : Ω → ℝ} (hXh0 : Xh 0 =ᵐ[P] ξ) (hm : ∀ t ∈ Set.Icc 0 T, m t = P.map (Xh t)) :
    mfg_IsEquilibrium P 𝓕 W Mo T ξ vhat m Xh ∧
      mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh = ∫ x, u 0 x ∂(P.map ξ) := by
  obtain ⟨heq, hle⟩ := eq_3_10 hB hW h𝓕 hT hu hXh hXh0
  exact ⟨⟨hXh, hXh0, hm, hle⟩, heq⟩

end BFY.MeanFieldGames
