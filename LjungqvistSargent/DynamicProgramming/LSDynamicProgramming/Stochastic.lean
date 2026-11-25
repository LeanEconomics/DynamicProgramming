/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSDynamicProgramming.BrockMirman
import StochasticDP.BoundedReturns
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stochastic control problems

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §3.2 (pp. 112–113): the
problem `max E₀ ∑ βᵗ r(x_t, u_t)` subject to `x_{t+1} = g(x_t, u_t, ε_{t+1})`.

* **The Bellman equation (3.2.3) and its iteration (3.2.4)** (SLP Theorem 9.6): under bounded
  continuous returns and a continuous compact-valued constraint the stochastic Bellman operator
  has a unique bounded continuous fixed point, iterations converge from any bounded continuous
  `V₀`, and the policy correspondence is nonempty, compact-valued and u.h.c. (`eq_3_2_4`).
* **The first-order condition**, obtained by passing the derivative under the expectation
  (dominated convergence), `r₂(x, u) + βE[V′(g(x, u, ε))g₂(x, u, ε)] = 0` (`sto_foc`).
* **The envelope condition with a differentiable policy** (`sto_envelope`), and, when `x` does
  not enter the transition, the Benveniste–Scheinkman formula `V′(x) = r₁(x, h(x))` without a
  differentiable policy (`sto_bs`).
* **The stochastic Euler equation** `r₂(x, u) + βE[r₁(x̃, ũ)g₂(u, ε)] = 0` (`sto_euler`), with the
  stochastic Brock–Mirman instance (`sto_euler_log`).

The book's i.i.d. shocks with distribution `F` are a probability measure `μ` on a shock space
`Ω`; only integrability and domination hypotheses are used. State and control are real numbers
in the calculus results (the book's vectors are handled in the deterministic case,
`LS.DynamicProgramming.eq_3_1_7`).
-/

namespace LS.DynamicProgramming

open MeasureTheory Filter Topology

open StokeyLucasPrescott.StochasticDP ProbabilityTheory BoundedContinuousFunction in
/-- LS, (3.2.3)–(3.2.4), p. 113 (SLP Theorem 9.6): with a Markov shock kernel `Q` (i.i.d. shocks
are the case of a constant kernel), a nonempty, compact-valued, continuous constraint `Γ`, a
bounded continuous return and `0 < β < 1`, the Bellman operator of (3.2.3) has a unique bounded
continuous fixed point `v`; the iterations (3.2.4) converge to it from any bounded continuous
`V₀` at rate `βⁿ`; and the maximisers form a nonempty, compact-valued, u.h.c. correspondence. -/
theorem eq_3_2_4 {X Z : Type*} [MetricSpace X] [MetricSpace Z] [MeasurableSpace X]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (Q : Kernel Z Z) [IsMarkovKernel Q]
    (Γ : X × Z → Set X)
    (F : X × X × Z → ℝ) (β : ℝ) (hΓne : ∀ s, (Γ s).Nonempty) (hΓc : ∀ s, IsCompact (Γ s))
    (hΓl : ∀ s, IsLHC Γ s) (hΓu : ∀ s, IsUHC Γ s)
    (hF : ContinuousOn F (graphA (Model.first Q Γ F β)))
    (hFb : ∃ B, ∀ p ∈ graphA (Model.first Q Γ F β), |F p| ≤ B) (hβ : 0 < β) (hβ1 : β < 1)
    (hQ : PreservesBC X Q) :
    ∃ h : BoundedDP (Model.first Q Γ F β), ∃ v : X × Z →ᵇ ℝ,
      bellman (Model.first Q Γ F β) h v = v ∧
      (∀ w, bellman (Model.first Q Γ F β) h w = w → w = v) ∧
      (∀ v₀ (n : ℕ), dist ((bellman (Model.first Q Γ F β) h)^[n] v₀) v ≤ β ^ n * dist v₀ v) ∧
      ∀ s, (policy (Model.first Q Γ F β) v s).Nonempty ∧
        IsCompact (policy (Model.first Q Γ F β) v s) ∧
        IsUHC (policy (Model.first Q Γ F β) v) s :=
  theorem_9_6 Q Γ F β hΓne hΓc hΓl hΓu hF hFb hβ hβ1 hQ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- LS, p. 113: **the stochastic first-order condition.** Let
`Q(w) = r(x, w) + β∫V(g(x, w, ε)) dμ(ε)` have a local maximum at `u`. If `r(x, ·)` has derivative
`r₂` at `u`, and on a ball around `u` the integrand is differentiable with derivative
`V′(g)g₂` dominated by an integrable function (so the derivative passes under `E`), then
`r₂ + β∫V′(g(x, u, ε))g₂(x, u, ε) dμ = 0`. -/
theorem sto_foc {r : ℝ → ℝ → ℝ} {V V' : ℝ → ℝ} {g g2 : ℝ → ℝ → Ω → ℝ} {bound : Ω → ℝ}
    {β x u r2 δ : ℝ} (hδ : 0 < δ) (hr : HasDerivAt (r x) r2 u)
    (hmeas : ∀ᶠ w in 𝓝 u, AEStronglyMeasurable (fun e => V (g x w e)) μ)
    (hint : Integrable (fun e => V (g x u e)) μ)
    (hmeas' : AEStronglyMeasurable (fun e => V' (g x u e) * g2 x u e) μ)
    (hbound : ∀ᵐ e ∂μ, ∀ w ∈ Metric.ball u δ, ‖V' (g x w e) * g2 x w e‖ ≤ bound e)
    (hbint : Integrable bound μ)
    (hdV : ∀ᵐ e ∂μ, ∀ w ∈ Metric.ball u δ, HasDerivAt V (V' (g x w e)) (g x w e))
    (hdg : ∀ᵐ e ∂μ, ∀ w ∈ Metric.ball u δ, HasDerivAt (fun w' => g x w' e) (g2 x w e) w)
    (hmax : IsLocalMax (fun w => r x w + β * ∫ e, V (g x w e) ∂μ) u) :
    r2 + β * ∫ e, V' (g x u e) * g2 x u e ∂μ = 0 := by
  have hdiff : ∀ᵐ e ∂μ, ∀ w ∈ Metric.ball u δ,
      HasDerivAt (fun w' => V (g x w' e)) (V' (g x w e) * g2 x w e) w := by
    filter_upwards [hdV, hdg] with e h1 h2 w hw
    exact (h1 w hw).comp w (h2 w hw)
  obtain ⟨-, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u hδ) hmeas hint hmeas' hbound hbint hdiff
  exact hmax.hasDerivAt_eq_zero (hr.add (hI.const_mul β))

/-- LS, p. 113: **the stochastic envelope condition with a differentiable policy.** If
`V(y) = r(y, h(y)) + β∫V(g(y, h(y), ε)) dμ` for all `y`, `h` is differentiable near `x`, `r` is
differentiable at `(x, h(x))` with partials `r₁, r₂`, `g(·, ·, ε)` is differentiable at
`(y, h(y))` with partials `g₁, g₂`, and the derivative of the integrand is dominated, then
`V′(x) = r₁ + r₂h′(x) + β∫V′(g)(g₁ + g₂h′(x)) dμ`. -/
theorem sto_envelope {r : ℝ → ℝ → ℝ} {V V' h h' : ℝ → ℝ} {g : ℝ → ℝ → Ω → ℝ}
    {g1 g2 : ℝ → Ω → ℝ} {bound : Ω → ℝ} {β x r1 r2 Vx δ : ℝ} (hδ : 0 < δ)
    (hbell : ∀ y, V y = r y (h y) + β * ∫ e, V (g y (h y) e) ∂μ)
    (hh : ∀ y ∈ Metric.ball x δ, HasDerivAt h (h' y) y)
    (hr : HasFDerivAt (fun p : ℝ × ℝ => r p.1 p.2)
      (r1 • ContinuousLinearMap.fst ℝ ℝ ℝ + r2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, h x))
    (hg : ∀ᵐ e ∂μ, ∀ y ∈ Metric.ball x δ, HasFDerivAt (fun p : ℝ × ℝ => g p.1 p.2 e)
      (g1 y e • ContinuousLinearMap.fst ℝ ℝ ℝ + g2 y e • ContinuousLinearMap.snd ℝ ℝ ℝ) (y, h y))
    (hdV : ∀ᵐ e ∂μ, ∀ y ∈ Metric.ball x δ, HasDerivAt V (V' (g y (h y) e)) (g y (h y) e))
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun e => V (g y (h y) e)) μ)
    (hint : Integrable (fun e => V (g x (h x) e)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun e => V' (g x (h x) e) * (g1 x e + g2 x e * h' x)) μ)
    (hbound : ∀ᵐ e ∂μ, ∀ y ∈ Metric.ball x δ,
      ‖V' (g y (h y) e) * (g1 y e + g2 y e * h' y)‖ ≤ bound e)
    (hbint : Integrable bound μ) (hVx : HasDerivAt V Vx x) :
    Vx = r1 + r2 * h' x + β * ∫ e, V' (g x (h x) e) * (g1 x e + g2 x e * h' x) ∂μ := by
  have hpath : ∀ y ∈ Metric.ball x δ, HasDerivAt (fun y => (y, h y)) ((1 : ℝ), h' y) y :=
    fun y hy => (hasDerivAt_id y).prodMk (hh y hy)
  have hdiff : ∀ᵐ e ∂μ, ∀ y ∈ Metric.ball x δ, HasDerivAt (fun y' => V (g y' (h y') e))
      (V' (g y (h y) e) * (g1 y e + g2 y e * h' y)) y := by
    filter_upwards [hdV, hg] with e h1 h2 y hy
    have hc := (h2 y hy).comp_hasDerivAt y (hpath y hy)
    have e1 : (g1 y e • ContinuousLinearMap.fst ℝ ℝ ℝ + g2 y e • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), h' y) = g1 y e + g2 y e * h' y := by simp
    have hc' : HasDerivAt (fun y' => g y' (h y') e) (g1 y e + g2 y e * h' y) y := by
      rw [← e1]; exact hc
    exact (h1 y hy).comp y hc'
  obtain ⟨-, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x hδ) hmeas hint hmeas' hbound hbint hdiff
  have hrd : HasDerivAt (fun y => r y (h y)) (r1 + r2 * h' x) x := by
    have hc := hr.comp_hasDerivAt x (hpath x (Metric.mem_ball_self hδ))
    have e1 : (r1 • ContinuousLinearMap.fst ℝ ℝ ℝ + r2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), h' x) = r1 + r2 * h' x := by simp
    rw [← e1]; exact hc
  have hsum : HasDerivAt (fun y => r y (h y) + β * ∫ e, V (g y (h y) e) ∂μ)
      (r1 + r2 * h' x + β * ∫ e, V' (g x (h x) e) * (g1 x e + g2 x e * h' x) ∂μ) x :=
    hrd.add (hI.const_mul β)
  have hfun : V = fun y => r y (h y) + β * ∫ e, V (g y (h y) e) ∂μ := funext hbell
  rw [← hfun] at hsum
  exact hVx.unique hsum

/-- LS, p. 113: **the stochastic Benveniste–Scheinkman formula.** When `x` does not appear in the
transition, `x̃ = g(u, ε)`: if `u₀` is optimal at `x`, `V(x) = r(x, u₀) + β∫V(g(u₀, ε)) dμ`, and
feasible near `x`, `r(y, u₀) + β∫V(g(u₀, ε)) dμ ≤ V(y)`, and `V` and `r(·, u₀)` are
differentiable at `x`, then `V′(x) = r₁(x, u₀)`. No differentiability of the policy is used. -/
theorem sto_bs {r : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {g : ℝ → Ω → ℝ} {β x u₀ Vx r1 : ℝ}
    (hVx : HasDerivAt V Vx x) (hr : HasDerivAt (fun y => r y u₀) r1 x)
    (hle : ∀ᶠ y in 𝓝 x, r y u₀ + β * ∫ e, V (g u₀ e) ∂μ ≤ V y)
    (heq : V x = r x u₀ + β * ∫ e, V (g u₀ e) ∂μ) : Vx = r1 := by
  have hmin : IsLocalMin (fun y => V y - (r y u₀ + β * ∫ e, V (g u₀ e) ∂μ)) x := by
    filter_upwards [hle] with y hy
    simp only [heq, sub_self]
    linarith
  have := hmin.hasDerivAt_eq_zero (hVx.sub (hr.add_const _))
  linarith

/-- LS, p. 113: **the stochastic Euler equation.** With `x̃ = g(u, ε)`: if the stochastic
first-order condition `r₂(x, u) + β∫V′(g(u, ε))g₂(u, ε) dμ = 0` holds and the
Benveniste–Scheinkman formula `V′(x̃) = r₁(x̃, h(x̃))` holds at almost every next-period state,
then `r₂(x, u) + β∫r₁(x̃, ũ)g₂(u, ε) dμ = 0` with `x̃ = g(u, ε)`, `ũ = h(x̃)`. -/
theorem sto_euler {r1 : ℝ → ℝ → ℝ} {h Vd : ℝ → ℝ} {g g2 : ℝ → Ω → ℝ} {β u r2 : ℝ}
    (hfoc : r2 + β * ∫ e, Vd (g u e) * g2 u e ∂μ = 0)
    (hbs : ∀ᵐ e ∂μ, Vd (g u e) = r1 (g u e) (h (g u e))) :
    r2 + β * ∫ e, r1 (g u e) (h (g u e)) * g2 u e ∂μ = 0 := by
  have : ∫ e, Vd (g u e) * g2 u e ∂μ = ∫ e, r1 (g u e) (h (g u e)) * g2 u e ∂μ :=
    integral_congr_ae (hbs.mono fun e he => by simp only [he])
  rw [← this]
  exact hfoc

/-- LS, p. 113, in the stochastic Brock–Mirman model (Exercise 3.1): **the stochastic Euler
equation holds for the policy `k′ = αβy`.** With wealth `y = Ak^αθ` as the state, `r(y, k′) =
ln(y − k′)`, `x̃ = g(k′, ε) = Ak′^α e^ε` and `h(ỹ) = αβỹ`, for any probability measure `μ` on
the shocks, `−1/(y − k′) + β∫ 1/(x̃ − h(x̃)) · αAk′^{α−1}e^ε dμ = 0` at `k′ = αβy`. -/
theorem sto_euler_log [IsProbabilityMeasure μ] {A α β y : ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) (e : Ω → ℝ) :
    -1 / (y - α * β * y) + β * ∫ w, 1 / (A * (α * β * y) ^ α * Real.exp (e w) -
        α * β * (A * (α * β * y) ^ α * Real.exp (e w))) *
        (α * A * (α * β * y) ^ (α - 1) * Real.exp (e w)) ∂μ = 0 := by
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  have hu : 0 < α * β * y := by positivity
  have hup : 0 < (α * β * y) ^ α := Real.rpow_pos_of_pos hu α
  have hpow : (α * β * y) ^ (α - 1) = (α * β * y) ^ α / (α * β * y) := by
    rw [Real.rpow_sub hu, Real.rpow_one]
  have hconst : ∀ w, 1 / (A * (α * β * y) ^ α * Real.exp (e w) -
      α * β * (A * (α * β * y) ^ α * Real.exp (e w))) *
      (α * A * (α * β * y) ^ (α - 1) * Real.exp (e w)) = α / ((1 - α * β) * (α * β * y)) := by
    intro w
    have he := Real.exp_pos (e w)
    rw [hpow]
    field_simp
  simp only [hconst, integral_const, probReal_univ, one_smul]
  field_simp
  ring

end LS.DynamicProgramming
