/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.Basics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Martingale.Basic

/-!
# Euler equations and martingale theories of consumption and stock prices

Ljungqvist and Sargent, §§13.2–13.3, pp. 504–507.

* (13.2.4)–(13.2.5) (`eq_13_2_4`, `eq_13_2_5`): the household chooses bond and equity holdings
  `L, N` to maximise `u(A − R⁻¹L − pN) + β Σ_{s'} π(s') V_{s'}(L + (p' + y')N)` over the finite
  set of next-period states; at an interior maximum, with the envelope condition
  `V'_{s'} = u'(c_{t+1}(s'))` (Benveniste–Scheinkman), the two first-order conditions are the
  Euler equations `u'(c)R⁻¹ = βEu'(c')` and `u'(c)p = βE(y' + p')u'(c')`.
* (13.3.1) (`eq_13_3_1`, `eq_13_3_1_crra`): Hall's martingale `Eu'(c') = (βR)⁻¹u'(c)`, and its
  CRRA form `(βR)⁻¹ = E(c'/c)^{−γ}`.
* (13.3.2) (`eq_13_3_2`): the risk adjustment of the stock-price Euler equation by the
  covariance of `y' + p'` with `u'(c')/u'(c)`; (13.3.3) (`eq_13_3_3`): under risk neutrality
  `p = βE(y' + p')`.
* (13.3.4) (`eq_13_3_4`): on a filtered probability space, given one solution `f` of
  `pₜ = βEₜ(yₜ₊₁ + pₜ₊₁)`, an adapted integrable `p` solves the same equation iff
  `ξₜ = βᵗ(pₜ − fₜ)` is a martingale, i.e. `pₜ = fₜ + ξₜβ^{−t}` with `ξ` a martingale. With
  `f` the expected discounted dividends this is the class of solutions (13.3.4).
* `eu_bubble_solves`, `eu_bubble_violates_tvc`: a deterministic instance, the bubble
  `pₜ = βy/(1 − β) + ξβ^{−t}` with a constant (hence martingale) `ξ ≠ 0`, solves (13.3.3) but
  violates the transversality condition (13.2.7) with `N = 1` and constant marginal utility.

The transversality conditions (13.2.6)–(13.2.7) are not proved necessary (the text states them
with a reference to Benveniste–Scheinkman and Brock); they are used as hypotheses where the
text uses them.
-/

namespace LS.AssetPricingTheory

open Filter Topology MeasureTheory

variable {S : Type*} [Fintype S]

/-- The household's objective in (13.2.1)–(13.2.3), one period ahead: consumption
`A − R⁻¹L − pN` today and next-period wealth `L + (p'(s') + y'(s'))N`, valued by `V_{s'}`. -/
noncomputable def eu_obj (u : ℝ → ℝ) (V : S → ℝ → ℝ) (pr p' y' : S → ℝ) (β A Rinv p L N : ℝ) :
    ℝ :=
  u (A - Rinv * L - p * N) + β * ∑ s, pr s * V s (L + (p' s + y' s) * N)

/-- LS, (13.2.4), p. 505: at an interior optimum for the bond holding `L`, with `u'(c) = du`
and the envelope condition `V'_{s'}(A'(s')) = u'(c'(s')) = du' s'`,
`u'(c)R⁻¹ = βE u'(c')`. -/
theorem eq_13_2_4 {u : ℝ → ℝ} {V : S → ℝ → ℝ} {pr p' y' du' : S → ℝ} {β A Rinv p L N du : ℝ}
    (hu : HasDerivAt u du (A - Rinv * L - p * N))
    (hV : ∀ s, HasDerivAt (V s) (du' s) (L + (p' s + y' s) * N))
    (hmax : IsLocalMax (fun L' => eu_obj u V pr p' y' β A Rinv p L' N) L) :
    du * Rinv = β * ∑ s, pr s * du' s := by
  have h1 : HasDerivAt (fun L' => A - Rinv * L' - p * N) (-Rinv) L := by
    simpa using ((hasDerivAt_id L).const_mul Rinv).const_sub A |>.sub_const (p * N)
  have h2 : ∀ s ∈ Finset.univ, HasDerivAt (fun L' => pr s * V s (L' + (p' s + y' s) * N))
      (pr s * du' s) L := fun s _ => by
    have := (hV s).comp L ((hasDerivAt_id L).add_const ((p' s + y' s) * N))
    simpa using this.const_mul (pr s)
  have hd : HasDerivAt (fun L' => eu_obj u V pr p' y' β A Rinv p L' N)
      (du * -Rinv + β * ∑ s, pr s * du' s) L := by
    exact (hu.comp L h1).add ((HasDerivAt.fun_sum h2).const_mul β)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, (13.2.5), p. 505: at an interior optimum for the equity holding `N`,
`u'(c)p = βE(y' + p')u'(c')`. -/
theorem eq_13_2_5 {u : ℝ → ℝ} {V : S → ℝ → ℝ} {pr p' y' du' : S → ℝ} {β A Rinv p L N du : ℝ}
    (hu : HasDerivAt u du (A - Rinv * L - p * N))
    (hV : ∀ s, HasDerivAt (V s) (du' s) (L + (p' s + y' s) * N))
    (hmax : IsLocalMax (fun N' => eu_obj u V pr p' y' β A Rinv p L N') N) :
    du * p = β * ∑ s, pr s * ((y' s + p' s) * du' s) := by
  have h1 : HasDerivAt (fun N' => A - Rinv * L - p * N') (-p) N := by
    simpa using ((hasDerivAt_id N).const_mul p).const_sub (A - Rinv * L)
  have h2 : ∀ s ∈ Finset.univ, HasDerivAt (fun N' => pr s * V s (L + (p' s + y' s) * N'))
      (pr s * ((y' s + p' s) * du' s)) N := fun s _ => by
    have := (hV s).comp N (((hasDerivAt_id N).const_mul (p' s + y' s)).const_add L)
    exact (this.const_mul (pr s)).congr_deriv (by ring)
  have hd : HasDerivAt (fun N' => eu_obj u V pr p' y' β A Rinv p L N')
      (du * -p + β * ∑ s, pr s * ((y' s + p' s) * du' s)) N := by
    exact (hu.comp N h1).add ((HasDerivAt.fun_sum h2).const_mul β)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, (13.3.1), p. 506 (Hall): with a constant gross rate `R`, (13.2.4) becomes
`E u'(c') = (βR)⁻¹ u'(c)`. -/
theorem eq_13_3_1 {pr du' : S → ℝ} {β R du : ℝ} (hβ : β ≠ 0) (hR : R ≠ 0)
    (h : du * R⁻¹ = β * ∑ s, pr s * du' s) :
    apb_E pr du' = (β * R)⁻¹ * du := by
  unfold apb_E
  field_simp
  field_simp at h
  linarith

/-- LS, p. 506: with CRRA utility, `u'(c) = c^{−γ}`, Hall's equation (13.3.1) reads
`(βR)⁻¹ = E(c'/c)^{−γ}`. -/
theorem eq_13_3_1_crra {pr c' : S → ℝ} {β R c γ : ℝ} (hβ : β ≠ 0) (hR : R ≠ 0) (hc : 0 < c)
    (hc' : ∀ s, 0 < c' s)
    (h : c ^ (-γ) * R⁻¹ = β * ∑ s, pr s * c' s ^ (-γ)) :
    (β * R)⁻¹ = apb_E pr fun s => (c' s / c) ^ (-γ) := by
  have h1 := eq_13_3_1 (du' := fun s => c' s ^ (-γ)) hβ hR h
  have hcpos : 0 < c ^ (-γ) := Real.rpow_pos_of_pos hc _
  have e : (apb_E pr fun s => (c' s / c) ^ (-γ)) = apb_E pr (fun s => c' s ^ (-γ)) / c ^ (-γ) := by
    unfold apb_E
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only
    rw [Real.div_rpow (hc' s).le hc.le, mul_div_assoc]
  rw [e, h1]
  field_simp

/-- LS, (13.3.2), p. 507: the Euler equation `p = βE(y' + p')m` with `m = u'(c')/u'(c)` is
`p = βE(y' + p')Em + β cov(y' + p', m)`. -/
theorem eq_13_3_2 {pr x m : S → ℝ} (hpr : ∑ s, pr s = 1) {β p : ℝ}
    (h : p = β * apb_E pr (fun s => x s * m s)) :
    β * apb_E pr x * apb_E pr m + β * apb_cov pr x m = p := by
  rw [h, apb_E_mul_eq_add_cov hpr]
  ring

/-- LS, (13.3.3), p. 507: under risk neutrality (`u'` constant, so `m = 1`), (13.3.2) gives
`p = βE(y' + p')`. -/
theorem eq_13_3_3 {pr x : S → ℝ} (hpr : ∑ s, pr s = 1) {β p : ℝ}
    (h : p = β * apb_E pr (fun s => x s * 1)) : p = β * apb_E pr x := by
  have := eq_13_3_2 (m := fun _ => 1) hpr h
  rw [apb_cov_const_right hpr] at this
  have hE : apb_E pr (fun _ => (1 : ℝ)) = 1 := by simp [apb_E, hpr]
  rw [hE] at this
  linarith

/-- The expectational difference equation (13.3.3) on a filtered probability space:
`pₜ = β Eₜ(yₜ₊₁ + pₜ₊₁)` almost surely, for every `t`. -/
def eu_Solves {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (β : ℝ) (y p : ℕ → Ω → ℝ) : Prop :=
  ∀ t, p t =ᵐ[μ] β • μ[y (t + 1) + p (t + 1) | ℱ t]

/-- LS, (13.3.4), p. 507: given a solution `f` of (13.3.3) (for example the expected discounted
dividend stream), an adapted integrable process `p` solves (13.3.3) iff
`ξₜ = βᵗ(pₜ − fₜ)` is a martingale; that is, the solutions are exactly `pₜ = fₜ + ξₜ(1/β)ᵗ` with
`Eₜξₜ₊₁ = ξₜ`. -/
theorem eq_13_3_4 {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {β : ℝ} (hβ : 0 < β) {y p f : ℕ → Ω → ℝ}
    (hy : ∀ t, Integrable (y t) μ) (hp : ∀ t, Integrable (p t) μ) (hf : ∀ t, Integrable (f t) μ)
    (hpa : StronglyAdapted ℱ p) (hfa : StronglyAdapted ℱ f) (hfs : eu_Solves μ ℱ β y f) :
    eu_Solves μ ℱ β y p ↔ Martingale (fun t => (β ^ t) • (p t - f t)) ℱ μ := by
  -- the key one-step identity for the conditional expectation of `ξₜ₊₁`
  have key : ∀ t, μ[(β ^ (t + 1)) • (p (t + 1) - f (t + 1)) | ℱ t] =ᵐ[μ]
      (β ^ t) • (β • μ[p (t + 1) | ℱ t] - β • μ[f (t + 1) | ℱ t]) := fun t => by
    filter_upwards [condExp_smul (μ := μ) (β ^ (t + 1)) (p (t + 1) - f (t + 1)) (ℱ t),
      condExp_sub (hp (t + 1)) (hf (t + 1)) (ℱ t)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit : ∀ (g : ℕ → Ω → ℝ), (∀ t, Integrable (g t) μ) → ∀ t,
      μ[y (t + 1) + g (t + 1) | ℱ t] =ᵐ[μ] μ[y (t + 1) | ℱ t] + μ[g (t + 1) | ℱ t] :=
    fun g hg t => condExp_add (hy (t + 1)) (hg (t + 1)) (ℱ t)
  have hadp : StronglyAdapted ℱ (fun t => (β ^ t) • (p t - f t)) := fun t =>
    ((hpa t).sub (hfa t)).const_smul _
  constructor
  · intro hps
    refine martingale_nat hadp (fun t => ((hp t).sub (hf t)).smul _) fun t => ?_
    filter_upwards [key t, hps t, hfs t, hsplit p hp t, hsplit f hf t] with ω hk h1 h2 h3 h4
    rw [hk]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.add_apply] at h1 h2 h3 h4 ⊢
    rw [h3] at h1
    rw [h4] at h2
    rw [h1, h2]
    ring
  · intro hm t
    have hmt := (hm.2 t (t + 1) (Nat.le_succ t)).symm
    filter_upwards [key t, hmt, hfs t, hsplit p hp t, hsplit f hf t] with ω hk h1 h2 h3 h4
    rw [hk] at h1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.add_apply] at h1 h2 h3 h4 ⊢
    rw [h3]
    rw [h4] at h2
    have hβt : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    have h5 : p t ω - f t ω = β * (μ[p (t + 1)|ℱ t]) ω - β * (μ[f (t + 1)|ℱ t]) ω :=
      mul_left_cancel₀ hβt (by rw [h1])
    linarith

/-- LS, (13.3.4), p. 507, a deterministic instance: with a constant dividend `y` and a
constant `ξ` (a martingale), `pₜ = βy/(1 − β) + ξβ^{−t}` solves `pₜ = β(y + pₜ₊₁)`. -/
theorem eu_bubble_solves {β y ξ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℕ) :
    β * y / (1 - β) + ξ * (β ^ t)⁻¹ = β * (y + (β * y / (1 - β) + ξ * (β ^ (t + 1))⁻¹)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : β ^ t ≠ 0 := pow_ne_zero _ hβ0.ne'
  rw [pow_succ]
  field_simp
  ring

/-- LS, (13.2.7) and p. 507: the bubble of `eu_bubble_solves` is ruled out by the
transversality condition: with `u'` constant and `N = 1`, `βᵏpₜ₊ₖ → ξβ^{−t} ≠ 0`. -/
theorem eu_bubble_violates_tvc {β y ξ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hξ : ξ ≠ 0) (t : ℕ) :
    Tendsto (fun k : ℕ => β ^ k * (β * y / (1 - β) + ξ * (β ^ (t + k))⁻¹)) atTop
      (𝓝 (ξ * (β ^ t)⁻¹)) ∧ ξ * (β ^ t)⁻¹ ≠ 0 := by
  refine ⟨?_, mul_ne_zero hξ (inv_ne_zero (pow_ne_zero _ hβ0.ne'))⟩
  have e : ∀ k : ℕ, β ^ k * (β * y / (1 - β) + ξ * (β ^ (t + k))⁻¹) =
      β ^ k * (β * y / (1 - β)) + ξ * (β ^ t)⁻¹ := fun k => by
    have : β ^ k ≠ 0 := pow_ne_zero _ hβ0.ne'
    rw [pow_add]
    field_simp
  simp only [e]
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (β * y / (1 - β))).add_const
    (ξ * (β ^ t)⁻¹)
  simpa using this

end LS.AssetPricingTheory
