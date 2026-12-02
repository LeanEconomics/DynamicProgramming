/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISStochasticMatchings.Equilibrium
import PISJobDestruction.Shifts
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# §6.5: comparative statics of the equilibrium block

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.5, pp. 157–160, (6.35)–(6.36) and
Figure 6.2. An equilibrium is a `θ > 0` with `H(θ) = 0` and `α_r = RP(θ)` (`equilibrium_iff_H`).
Most results are proved globally (comparing two equilibria, using that `H` is strictly
decreasing); (6.35) and (6.36) are proved by implicit differentiation along a differentiable
solution path, as in Chapter 2.

* `statics_root_le`: the comparison principle for zeros of strictly decreasing functions.
* `z/p` (pp. 158–159): `statics_x`: a higher `z/p` lowers `θ` and raises `α_r`, by less than the
  rise in `z/p` (the global form of `0 < ∂α_r/∂(z/p) < 1`); `statics_p`: higher `p` raises `θ`
  and lowers `α_r` (`z > 0`); `statics_z_proportional`; `eq_6_35`: the derivative formula (6.35)
  with `0 < ∂α_r/∂(z/p) < 1` and `∂θ/∂(z/p) < 0`.
* Distribution shifts (p. 159): `statics_Phi_le` (a distribution with a larger option value at the
  equilibrium has weakly higher `θ` and `α_r`), `statics_shift` (additive shifts raise both,
  strictly) and `statics_mps` (mean-preserving spreads raise both, weakly).
* Correction (p. 159): `statics_mps_condMean_counterexample`: a mean-preserving spread can lower
  the conditional mean `α^e` (`G = ½δ_{1/5} + ½δ_{9/10}`, `α_r = 2/5`: `9/10 → 99/130`) while
  `1 − G(α_r)` rises (`1/2 → 13/18`) and the option value rises (`1/4 → 47/180`); the book's
  argument fails but its conclusion (`statics_mps`) holds.
* The share `β` (pp. 159–160): `statics_beta` (higher `β` lowers `θ`); `eq_6_36`: the derivative
  formula (6.36), whose sign is that of `η − β` (`α_r` maximal at `β = η`), and `∂θ/∂β < 0`.
* `statics_c` (correction, p. 160): higher hiring cost `c` lowers `θ` and, whenever the job-finding
  rate `θq(θ)` is increasing (every constant-returns matching function), also `α_r`; the book
  calls the effect on `α_r` ambiguous.
* `statics_rl` (p. 160): higher `r` or `λ` lowers both `θ` and `α_r`.
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- The comparison principle used for all global comparative statics: if `H₂` is strictly
decreasing on `θ > 0`, `H₁(θ₁) = 0 = H₂(θ₂)` and `H₂(θ₁) ≤ H₁(θ₁)`, then `θ₂ ≤ θ₁`; if
`H₂(θ₁) < H₁(θ₁)` then `θ₂ < θ₁`. -/
theorem statics_root_le {H₁ H₂ : ℝ → ℝ} {θ₁ θ₂ : ℝ} (hanti : StrictAntiOn H₂ (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : H₁ θ₁ = 0) (h₂ : H₂ θ₂ = 0) :
    (H₂ θ₁ ≤ H₁ θ₁ → θ₂ ≤ θ₁) ∧ (H₂ θ₁ < H₁ θ₁ → θ₂ < θ₁) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have := hanti hθ₁ hθ₂ (not_le.mp hc)
    linarith
  · by_contra hc
    rcases (not_lt.mp hc).lt_or_eq with hlt | heq
    · have := hanti hθ₁ hθ₂ hlt; linarith
    · subst heq; linarith

/-- Pissarides, p. 158 and Figure 6.2: "Higher ratio of unemployment income to productivity, `z/p`,
shifts the `RP` line ... up and the `θ` line to the left ... market tightness falls"; by (6.35)
"the reservation productivity increases", with `∂α_r/∂(z/p) < 1`. Globally: if `θᵢ > 0` are the
equilibria at `x₁ < x₂` (`x = z/p`), then `θ₂ < θ₁`, `α_r` rises, and it rises by less than `x`. -/
theorem statics_x {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c x₁ x₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hx : x₁ < x₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β c x₁ θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c x₂ θ₂ = 0) :
    θ₂ < θ₁ ∧ equilibrium_RP β c x₁ θ₁ < equilibrium_RP β c x₂ θ₂ ∧
      equilibrium_RP β c x₂ θ₂ - equilibrium_RP β c x₁ θ₁ < x₂ - x₁ := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hΦ₁ := equilibrium_Phi_pos hrl hβ1 hc (hq θ₁ hθ₁) h₁
  have hlt : equilibrium_RP β c x₁ θ₁ < equilibrium_RP β c x₂ θ₁ := by
    unfold equilibrium_RP; linarith
  have hΦ := jd_Phi_strictAnti_of_pos hint hlt hΦ₁
  have hθ : θ₂ < θ₁ := by
    refine (statics_root_le (equilibrium_H_strictAnti hint hrl hβ0.le hβ1 hc hq hanti) hθ₁ hθ₂
      h₁ h₂).2 ?_
    unfold equilibrium_H
    have := mul_lt_mul_of_pos_left hΦ (by linarith : (0 : ℝ) < 1 - β)
    linarith
  have hdiff : equilibrium_RP β c x₂ θ₂ - equilibrium_RP β c x₁ θ₁ < x₂ - x₁ := by
    unfold equilibrium_RP
    have := mul_lt_mul_of_pos_left hθ (mul_pos hb hc)
    nlinarith
  refine ⟨hθ, ?_, hdiff⟩
  -- `q(θ₂) > q(θ₁)`, so `Φ(α₂) < Φ(α₁)`, so `α₂ > α₁`
  have hq12 := hanti hθ₂ hθ₁ hθ
  have e₁ : (1 - β) * jd_Phi μ (equilibrium_RP β c x₁ θ₁) = (r + lam) * c / q θ₁ := by
    unfold equilibrium_H at h₁; linarith
  have e₂ : (1 - β) * jd_Phi μ (equilibrium_RP β c x₂ θ₂) = (r + lam) * c / q θ₂ := by
    unfold equilibrium_H at h₂; linarith
  have hcost : (r + lam) * c / q θ₂ < (r + lam) * c / q θ₁ :=
    div_lt_div_of_pos_left (mul_pos hrl hc) (hq θ₁ hθ₁) hq12
  by_contra hcon
  have h := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint (not_lt.mp hcon))
    (by linarith : (0 : ℝ) ≤ 1 - β)
  linarith

/-- Pissarides, p. 163 (and p. 157, "`z` and `p` ... enter in ratio form and have a similar—but
with opposite sign—influence"): with `z > 0`, higher productivity `p₁ < p₂` raises tightness and
lowers the reservation productivity. -/
theorem statics_p {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c z p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hz : 0 < z)
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c (z / p₁) θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c (z / p₂) θ₂ = 0) :
    θ₁ < θ₂ ∧ equilibrium_RP β c (z / p₂) θ₂ < equilibrium_RP β c (z / p₁) θ₁ := by
  have hx : z / p₂ < z / p₁ := div_lt_div_of_pos_left hz hp₁ hp
  obtain ⟨h1, h2, -⟩ := statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₂ hθ₁ h₂ h₁
  exact ⟨h1, h2⟩

/-- Pissarides, p. 158: "if unemployment income was proportional to average productivity ... both
these effects would disappear": with `z = ρp` the equilibrium block depends on `z/p = ρ` only. -/
theorem statics_z_proportional {ρ p : ℝ} (hp : p ≠ 0) : ρ * p / p = ρ := by
  field_simp

/-- Pissarides, (6.35), p. 158: implicit differentiation of (6.33)–(6.34) with respect to
`x = z/p`. Let `θ(s)`, `α(s)` solve `α(s) = s + β/(1 − β)cθ(s)` and
`(1 − β)Φ(α(s)) = (r + λ)c/q(θ(s))` for all `s`, be differentiable at `t`, `q` differentiable at
`θ(t)` with elasticity `η = −θq′/q > 0`, and `G` without atom at `α(t)`. Then
`α′ = (r + λ)η/((r + λ)η + βθq(θ)[1 − G(α_r)])`, which lies in `(0, 1)`, and `θ′ < 0`. -/
theorem eq_6_35 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q θ α : ℝ → ℝ} {r lam β c q' θ' α' η t : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hθd : HasDerivAt θ θ' t) (hαd : HasDerivAt α α' t)
    (hqd : HasDerivAt q q' (θ t)) (hθ : 0 < θ t) (hq : 0 < q (θ t))
    (hatom : μ {α t} = 0) (hpos : 0 < 1 - jd_G μ (α t)) (hη : η = -(θ t) * q' / q (θ t))
    (hη0 : 0 < η) (hRP : ∀ s, α s = s + β / (1 - β) * c * θ s)
    (hJC : ∀ s, (1 - β) * jd_Phi μ (α s) = (r + lam) * c / q (θ s)) :
    α' = (r + lam) * η / ((r + lam) * η + β * θ t * q (θ t) * (1 - jd_G μ (α t))) ∧
      0 < α' ∧ α' < 1 ∧ θ' < 0 := by
  have h1b : (1 - β) ≠ 0 := by linarith
  -- differentiate (6.33)
  have hR : HasDerivAt α (1 + β / (1 - β) * c * θ') t := by
    have := (hasDerivAt_id' t).add (hθd.const_mul (β / (1 - β) * c))
    rw [show α = fun s => s + β / (1 - β) * c * θ s from funext hRP]
    exact this
  have e1 : α' = 1 + β / (1 - β) * c * θ' := hαd.unique hR
  -- differentiate (6.34) in integral form
  have hL : HasDerivAt (fun s => (1 - β) * jd_Phi μ (α s))
      ((1 - β) * (-(1 - jd_G μ (α t)) * α')) t := by
    have := Pissarides.JobDestruction.shifts_Phi_hasDerivAt hint hαd hatom
    exact this.const_mul (1 - β)
  have hRt : HasDerivAt (fun s => (r + lam) * c / q (θ s))
      ((r + lam) * c * η / (θ t * q (θ t)) * θ') t :=
    Pissarides.JobDestruction.shifts_cost_hasDerivAt hθd hqd hq.ne' hθ.ne' hη
  have e2 : (1 - β) * (-(1 - jd_G μ (α t)) * α') =
      (r + lam) * c * η / (θ t * q (θ t)) * θ' := by
    have hfun : (fun s => (1 - β) * jd_Phi μ (α s)) = fun s => (r + lam) * c / q (θ s) :=
      funext hJC
    rw [hfun] at hL
    exact hL.unique hRt
  set A := 1 - jd_G μ (α t) with hA
  set Q := θ t * q (θ t) with hQ
  have hQ0 : 0 < Q := mul_pos hθ hq
  set D := (r + lam) * η + β * Q * A with hD
  have hD0 : 0 < D := by
    have := mul_pos (mul_pos hβ0 hQ0) hpos
    have := mul_pos hrl hη0
    linarith
  have key : α' * D = (r + lam) * η := by
    have e2' : (1 - β) * A * α' * Q = -((r + lam) * c * η * θ') := by
      have h3 : (r + lam) * c * η / Q * θ' * Q = (r + lam) * c * η * θ' := by field_simp
      have := congrArg (· * Q) e2
      linear_combination -this - h3
    have e1' : (1 - β) * α' = (1 - β) + β * c * θ' := by
      rw [e1]; field_simp
    have h0 : (1 - β) * (α' * D - (r + lam) * η) = 0 := by
      rw [hD]; linear_combination β * e2' + (r + lam) * η * e1'
    have := (mul_eq_zero.mp h0).resolve_left h1b
    linarith
  have hα : α' = (r + lam) * η / D := by
    rw [eq_div_iff hD0.ne']; exact key
  have hα' : α' = (r + lam) * η / ((r + lam) * η + β * θ t * q (θ t) * A) := by
    rw [hα, hD, hQ]; ring
  have hα0 : 0 < α' := by rw [hα]; exact div_pos (mul_pos hrl hη0) hD0
  have hα1 : α' < 1 := by
    rw [hα, div_lt_one hD0]
    have := mul_pos (mul_pos hβ0 hQ0) hpos
    linarith
  refine ⟨hα', hα0, hα1, ?_⟩
  have e1' : β * c * θ' = (1 - β) * (α' - 1) := by
    rw [e1]; field_simp; ring
  have : β * c * θ' < 0 := by rw [e1']; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  by_contra hcon
  have := mul_nonneg (mul_pos hβ0 hc).le (not_lt.mp hcon)
  linarith

/-- Pissarides, p. 159 (the general principle behind the distribution shifts): if `θ₁` and `θ₂`
are the equilibria under distributions `μ₁`, `μ₂` (other parameters equal) and the option value
at the first equilibrium is at least as large under `μ₂`, `Φ₁(α₁) ≤ Φ₂(α₁)`, then `θ₁ ≤ θ₂` and
`α₁ ≤ α₂`; if `Φ₁(α₁) < Φ₂(α₁)` both inequalities are strict. -/
theorem statics_Phi_le {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₂]
    (hint₂ : Integrable (fun s => s) μ₂) {q : ℝ → ℝ} {r lam β c x θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ₁ q r lam β c x θ₁ = 0) (h₂ : equilibrium_H μ₂ q r lam β c x θ₂ = 0)
    (hΦ : jd_Phi μ₁ (equilibrium_RP β c x θ₁) ≤ jd_Phi μ₂ (equilibrium_RP β c x θ₁)) :
    (θ₁ ≤ θ₂ ∧ equilibrium_RP β c x θ₁ ≤ equilibrium_RP β c x θ₂) ∧
      (jd_Phi μ₁ (equilibrium_RP β c x θ₁) < jd_Phi μ₂ (equilibrium_RP β c x θ₁) →
        θ₁ < θ₂ ∧ equilibrium_RP β c x θ₁ < equilibrium_RP β c x θ₂) := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hanti₂ := equilibrium_H_strictAnti (x := x) hint₂ hrl hβ0.le hβ1 hc hq hanti
  have hcmp := statics_root_le (H₁ := equilibrium_H μ₂ q r lam β c x)
    (H₂ := equilibrium_H μ₂ q r lam β c x) hanti₂ hθ₂ hθ₁ h₂
  have hRP : ∀ {a b : ℝ}, a ≤ b → equilibrium_RP β c x a ≤ equilibrium_RP β c x b :=
    fun hab => by
      unfold equilibrium_RP
      have := mul_le_mul_of_nonneg_left hab (mul_pos hb hc).le
      nlinarith
  have hRPs : ∀ {a b : ℝ}, a < b → equilibrium_RP β c x a < equilibrium_RP β c x b :=
    fun hab => by
      unfold equilibrium_RP
      have := mul_lt_mul_of_pos_left hab (mul_pos hb hc)
      nlinarith
  -- `H₂(θ₁) ≥ H₁(θ₁) = 0`
  have hH : 0 ≤ equilibrium_H μ₂ q r lam β c x θ₁ := by
    unfold equilibrium_H at h₁ ⊢
    have := mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 - β)
    linarith
  have hle : θ₁ ≤ θ₂ := by
    by_contra hcon
    have := hanti₂ hθ₂ hθ₁ (not_le.mp hcon)
    linarith
  refine ⟨⟨hle, hRP hle⟩, fun hlt => ?_⟩
  have hH' : 0 < equilibrium_H μ₂ q r lam β c x θ₁ := by
    unfold equilibrium_H at h₁ ⊢
    have := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 1 - β)
    linarith
  have hlt' : θ₁ < θ₂ := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · subst h; linarith
  exact ⟨hlt', hRPs hlt'⟩

/-- Pissarides, p. 159: "Additive shifts in the distribution of productivities `G(α)` ... shift
the `θ` line ... to the right. This increases both market tightness and, through it, the
reservation productivity": shifting `G` to the right by `d > 0` strictly raises the equilibrium
`θ` and `α_r`. -/
theorem statics_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c x d θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hd : 0 < d)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β c x θ₁ = 0)
    (h₂ : equilibrium_H (μ.map fun s => s + d) q r lam β c x θ₂ = 0) :
    θ₁ < θ₂ ∧ equilibrium_RP β c x θ₁ < equilibrium_RP β c x θ₂ := by
  have hm : Measurable fun s : ℝ => s + d := measurable_add_const d
  have hint₂ : Integrable (fun s => s) (μ.map fun s => s + d) :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr
      (hint.add (integrable_const d))
  have hΦ₁ := equilibrium_Phi_pos hrl hβ1 hc (hq θ₁ hθ₁) h₁
  have hsh := distribution_shift_Phi_ge hint hd.le (equilibrium_RP β c x θ₁)
  exact (statics_Phi_le hint₂ hrl hβ0 hβ1 hc hq hanti hθ₁ hθ₂ h₁ h₂ hsh.1).2 (hsh.2 hd hΦ₁)

/-- Pissarides, p. 159: "The `θ` line in figure 6.1 shifts to the right, increasing both
labor-market tightness and the reservation productivity": if `ψ` is a mean-preserving spread of
`φ`, the equilibrium `θ` and `α_r` under `ψ` are at least those under `φ` (via the integral form
of (6.34): the spread raises `∫(α − α_r)⁺dG`). -/
theorem statics_mps {ψ φ : Measure ℝ} [IsProbabilityMeasure ψ] [IsProbabilityMeasure φ]
    (hiφ : Integrable (fun s => s) φ) (hiψ : Integrable (fun s => s) ψ)
    (hmps : SargentStachurski.AdditionalApplications.IsMPS ψ φ) {q : ℝ → ℝ}
    {r lam β c x θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H φ q r lam β c x θ₁ = 0)
    (h₂ : equilibrium_H ψ q r lam β c x θ₂ = 0) :
    θ₁ ≤ θ₂ ∧ equilibrium_RP β c x θ₁ ≤ equilibrium_RP β c x θ₂ :=
  (statics_Phi_le hiψ hrl hβ0 hβ1 hc hq hanti hθ₁ hθ₂ h₁ h₂
    (distribution_mps_Phi hiφ hiψ hmps _)).1

/-- A distribution with three atoms, `w₁δ_{a₁} + w₂δ_{a₂} + w₃δ_{a₃}`. -/
noncomputable def statics_threePoint (w₁ a₁ w₂ a₂ w₃ a₃ : ℝ) : Measure ℝ :=
  ENNReal.ofReal w₁ • Measure.dirac a₁ + ENNReal.ofReal w₂ • Measure.dirac a₂ +
    ENNReal.ofReal w₃ • Measure.dirac a₃

/-- Integrals against a three-point distribution with nonnegative weights. -/
theorem statics_threePoint_integral {w₁ a₁ w₂ a₂ w₃ a₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂)
    (h₃ : 0 ≤ w₃) (f : ℝ → ℝ) :
    Integrable f (statics_threePoint w₁ a₁ w₂ a₂ w₃ a₃) ∧
      ∫ s, f s ∂statics_threePoint w₁ a₁ w₂ a₂ w₃ a₃ = w₁ * f a₁ + w₂ * f a₂ + w₃ * f a₃ := by
  have i₁ : Integrable f (ENNReal.ofReal w₁ • Measure.dirac a₁) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have i₂ : Integrable f (ENNReal.ofReal w₂ • Measure.dirac a₂) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have i₃ : Integrable f (ENNReal.ofReal w₃ • Measure.dirac a₃) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(i₁.add_measure i₂).add_measure i₃, ?_⟩
  unfold statics_threePoint
  rw [integral_add_measure (i₁.add_measure i₂) i₃, integral_add_measure i₁ i₂,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂,
    ENNReal.toReal_ofReal h₃, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Set integrals against a three-point distribution with nonnegative weights. -/
theorem statics_threePoint_setIntegral {w₁ a₁ w₂ a₂ w₃ a₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂)
    (h₃ : 0 ≤ w₃) {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂statics_threePoint w₁ a₁ w₂ a₂ w₃ a₃ =
      w₁ * s.indicator f a₁ + w₂ * s.indicator f a₂ + w₃ * s.indicator f a₃ := by
  rw [← integral_indicator hs, (statics_threePoint_integral h₁ h₂ h₃ _).2]

/-- The image of a three-point distribution under a measurable map. -/
theorem statics_threePoint_map {w₁ a₁ w₂ a₂ w₃ a₃ : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    (statics_threePoint w₁ a₁ w₂ a₂ w₃ a₃).map f =
      statics_threePoint w₁ (f a₁) w₂ (f a₂) w₃ (f a₃) := by
  unfold statics_threePoint
  rw [Measure.map_add _ _ hf, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac' hf, Measure.map_dirac' hf, Measure.map_dirac' hf]
  all_goals exact hf.aemeasurable

/-- Pissarides, p. 159 (correction): "a mean-preserving spread increases [`α^e`]" is false in
general, and so is "(6.34) ... influences the equilibrium `θ` only through ... `α^e`". Let
`φ = ½δ_{1/5} + ½δ_{9/10}` (written with the atom at `1/5` split as `5/18 + 2/9`) and let `ψ`
spread the atom at `1/5` to `0` (weight `5/18`) and `9/20` (weight `2/9`). Then `ψ` is a
mean-preserving spread of `φ` (Sargent–Stachurski's `IsMPS`), and at `α_r = 2/5` the conditional
mean falls from `9/10` to `99/130`, while `1 − G(α_r)` rises from `1/2` to `13/18` and the option
value `∫(α − α_r)⁺dG` rises from `1/4` to `47/180` (as `statics_mps` requires). -/
theorem statics_mps_condMean_counterexample :
    statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10) =
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 5 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (9 / 10 : ℝ) ∧
    SargentStachurski.AdditionalApplications.IsMPS
      (statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10))
      (statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10)) ∧
    distribution_condMean (statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10))
      (2 / 5) = 9 / 10 ∧
    distribution_condMean (statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10))
      (2 / 5) = 99 / 130 ∧
    (99 / 130 : ℝ) < 9 / 10 ∧
    (statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10)).real (Set.Ioi (2 / 5))
      = 1 / 2 ∧
    (statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10)).real (Set.Ioi (2 / 5))
      = 13 / 18 ∧
    jd_Phi (statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10)) (2 / 5) = 1 / 4 ∧
    jd_Phi (statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10)) (2 / 5) =
      47 / 180 := by
  set φ := statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10) with hφ
  set ψ := statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10) with hψ
  have w₁ : (0 : ℝ) ≤ 5 / 18 := by norm_num
  have w₂ : (0 : ℝ) ≤ 2 / 9 := by norm_num
  have w₃ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hrealφ : φ.real (Set.Ioi (2 / 5)) = 1 / 2 := by
    rw [← integral_indicator_one measurableSet_Ioi, (statics_threePoint_integral w₁ w₂ w₃ _).2]
    norm_num [Set.indicator]
  have hrealψ : ψ.real (Set.Ioi (2 / 5)) = 13 / 18 := by
    rw [← integral_indicator_one measurableSet_Ioi, (statics_threePoint_integral w₁ w₂ w₃ _).2]
    norm_num [Set.indicator]
  -- the coupling: `W` maps `ψ` to `φ`, `Z = id − W`
  set W : ℝ → ℝ := fun s => if s < 3 / 5 then 1 / 5 else s with hW
  have hWm : Measurable W := Measurable.ite measurableSet_Iio measurable_const measurable_id
  set Z : ℝ → ℝ := fun s => s - W s with hZ
  have hZm : Measurable Z := measurable_id.sub hWm
  have hmps : SargentStachurski.AdditionalApplications.IsMPS ψ φ := by
    have hP : IsProbabilityMeasure ψ := by
      constructor
      simp only [hψ, statics_threePoint, Measure.add_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hm : MeasurableSpace.comap W (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace ℝ) := hWm.comap_le
    refine ⟨ℝ, inferInstance, ψ, hP, W, Z, hWm, hZm, (statics_threePoint_integral w₁ w₂ w₃ W).1,
      (statics_threePoint_integral w₁ w₂ w₃ Z).1, ?_, ?_, ?_⟩
    · rw [hψ, statics_threePoint_map hWm]
      norm_num [hW]
      rfl
    · have : W + Z = fun s => s := by funext s; simp [hZ]
      rw [this, Measure.map_id']
    · refine (ae_eq_condExp_of_forall_setIntegral_eq hm
        (statics_threePoint_integral w₁ w₂ w₃ Z).1 (fun s _ _ => integrableOn_zero)
        (fun s hs _ => ?_) aestronglyMeasurable_const).symm
      obtain ⟨t, ht, rfl⟩ := hs
      rw [integral_zero, statics_threePoint_setIntegral w₁ w₂ w₃ (hWm ht) Z]
      have hW0 : W 0 = 1 / 5 := by norm_num [hW]
      have hW1 : W (9 / 20) = 1 / 5 := by norm_num [hW]
      have hZ2 : Z (9 / 10) = 0 := by norm_num [hZ, hW]
      have hiff : (9 / 20 : ℝ) ∈ W ⁻¹' t ↔ (0 : ℝ) ∈ W ⁻¹' t := by
        simp only [Set.mem_preimage, hW0, hW1]
      simp only [Set.indicator, hZ2]
      split_ifs <;> first | (exfalso; tauto) | norm_num [hZ, hW]
  refine ⟨?_, hmps, ?_, ?_, by norm_num, hrealφ, hrealψ, ?_, ?_⟩
  · rw [hφ, statics_threePoint, ← add_smul, ← ENNReal.ofReal_add w₁ w₂]
    norm_num
  · rw [distribution_condMean, distribution_condAvg, hrealφ,
      statics_threePoint_setIntegral w₁ w₂ w₃ measurableSet_Ioi]
    norm_num [Set.indicator]
  · rw [distribution_condMean, distribution_condAvg, hrealψ,
      statics_threePoint_setIntegral w₁ w₂ w₃ measurableSet_Ioi]
    norm_num [Set.indicator]
  · rw [jd_Phi, (statics_threePoint_integral w₁ w₂ w₃ _).2]
    norm_num
  · rw [jd_Phi, (statics_threePoint_integral w₁ w₂ w₃ _).2]
    norm_num

/-- Pissarides, p. 159: "Higher `β` shifts the `θ` line in figure 6.1 to the left, unambiguously
reducing market tightness": for `0 < β₁ < β₂ < 1`, the equilibria satisfy `θ₂ < θ₁`. -/
theorem statics_beta {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam c x β₁ β₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β₁) (hβ : β₁ < β₂)
    (hβ1 : β₂ < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β₁ c x θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β₂ c x θ₂ = 0) : θ₂ < θ₁ := by
  have hΦ₁ := equilibrium_Phi_pos hrl (hβ.trans hβ1) hc (hq θ₁ hθ₁) h₁
  have hb : β₁ / (1 - β₁) ≤ β₂ / (1 - β₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hRP : equilibrium_RP β₁ c x θ₁ ≤ equilibrium_RP β₂ c x θ₁ := by
    unfold equilibrium_RP
    have := mul_le_mul_of_nonneg_right hb (mul_pos hc hθ₁).le
    nlinarith
  have hΦ := jd_Phi_antitone hint hRP
  refine (statics_root_le (equilibrium_H_strictAnti hint hrl (hβ0.trans hβ).le hβ1 hc hq hanti)
    hθ₁ hθ₂ h₁ h₂).2 ?_
  unfold equilibrium_H
  have h1 := mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 - β₂)
  have h2 := mul_lt_mul_of_pos_right (by linarith : 1 - β₂ < 1 - β₁) hΦ₁
  linarith

/-- Pissarides, (6.36), p. 159: implicit differentiation of (6.33)–(6.34) with respect to `β`. Let
`θ(s)`, `α(s)` solve `α(s) = x + s/(1 − s)·cθ(s)` and `(1 − s)Φ(α(s)) = (r + λ)c/q(θ(s))` for all
`s`, be differentiable at `t ∈ (0, 1)`, `q` differentiable at `θ(t)` with elasticity
`η = −θq′/q ≥ 0`, and `G` without atom at `α(t)`. Then
`α′ = (r + λ)cθ/(1 − β)² · (η − β)/(βθq(θ)[1 − G(α_r)] + (r + λ)η)`, so `α_r` rises with `β` iff
`β < η` and falls iff `β > η` ("reaches a maximum at the point `β = η(θ)`"), and `θ′ < 0`. -/
theorem eq_6_36 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q θ α : ℝ → ℝ} {r lam c x q' θ' α' η t : ℝ} (hrl : 0 < r + lam) (ht0 : 0 < t) (ht1 : t < 1)
    (hc : 0 < c) (hθd : HasDerivAt θ θ' t) (hαd : HasDerivAt α α' t)
    (hqd : HasDerivAt q q' (θ t)) (hθ : 0 < θ t) (hq : 0 < q (θ t))
    (hatom : μ {α t} = 0) (hpos : 0 < 1 - jd_G μ (α t)) (hη : η = -(θ t) * q' / q (θ t))
    (hη0 : 0 ≤ η) (hRP : ∀ s, α s = x + s / (1 - s) * c * θ s)
    (hJC : ∀ s, (1 - s) * jd_Phi μ (α s) = (r + lam) * c / q (θ s)) :
    α' = (r + lam) * c * θ t / (1 - t) ^ 2 *
        ((η - t) / (t * θ t * q (θ t) * (1 - jd_G μ (α t)) + (r + lam) * η)) ∧
      θ' < 0 ∧ (0 < α' ↔ t < η) ∧ (α' < 0 ↔ η < t) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have h1t' : 0 < 1 - t := by linarith
  -- derivative of `s/(1 − s)`
  have hb : HasDerivAt (fun s => s / (1 - s)) (1 / (1 - t) ^ 2) t := by
    have := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) h1t
    convert this using 1
    field_simp
    ring
  -- differentiate (6.33)
  have hR : HasDerivAt α (1 / (1 - t) ^ 2 * c * θ t + t / (1 - t) * c * θ') t := by
    have := ((hb.mul_const c).mul hθd).const_add x
    rw [show α = fun s => x + s / (1 - s) * c * θ s from funext hRP]
    convert this using 1
  have e1 : α' = 1 / (1 - t) ^ 2 * c * θ t + t / (1 - t) * c * θ' := hαd.unique hR
  -- differentiate (6.34) in integral form
  have hL : HasDerivAt (fun s => (1 - s) * jd_Phi μ (α s))
      ((0 - 1) * jd_Phi μ (α t) + (1 - t) * (-(1 - jd_G μ (α t)) * α')) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul
      (Pissarides.JobDestruction.shifts_Phi_hasDerivAt hint hαd hatom)
  have hRt : HasDerivAt (fun s => (r + lam) * c / q (θ s))
      ((r + lam) * c * η / (θ t * q (θ t)) * θ') t :=
    Pissarides.JobDestruction.shifts_cost_hasDerivAt hθd hqd hq.ne' hθ.ne' hη
  have e2 : (0 - 1) * jd_Phi μ (α t) + (1 - t) * (-(1 - jd_G μ (α t)) * α') =
      (r + lam) * c * η / (θ t * q (θ t)) * θ' := by
    rw [show (fun s => (1 - s) * jd_Phi μ (α s)) = fun s => (r + lam) * c / q (θ s) from
      funext hJC] at hL
    exact hL.unique hRt
  have e3 := hJC t
  set A := 1 - jd_G μ (α t) with hA
  set P := jd_Phi μ (α t) with hP
  set Q := θ t * q (θ t) with hQ
  have hQ0 : 0 < Q := mul_pos hθ hq
  have hP0 : 0 < P := by
    have : 0 < (r + lam) * c / q (θ t) := div_pos (mul_pos hrl hc) hq
    rw [← e3] at this
    exact pos_of_mul_pos_right this h1t'.le
  set D := t * Q * A + (r + lam) * η with hD
  have hD0 : 0 < D := by
    have := mul_pos (mul_pos ht0 hQ0) hpos
    have := mul_nonneg hrl.le hη0
    linarith
  have e1' : (1 - t) ^ 2 * α' = c * θ t + t * (1 - t) * c * θ' := by
    rw [e1]; field_simp
  have e2' : -(P * Q) - (1 - t) * A * α' * Q = (r + lam) * c * η * θ' := by
    have h3 : (r + lam) * c * η / Q * θ' * Q = (r + lam) * c * η * θ' := by field_simp
    have := congrArg (· * Q) e2
    linear_combination this + h3
  have e3' : (1 - t) * P * Q = (r + lam) * c * θ t := by
    have := congrArg (· * Q) e3
    rw [this, hQ]
    field_simp
  have key : (1 - t) ^ 2 * α' * D = (r + lam) * c * θ t * (η - t) := by
    rw [hD]
    linear_combination (r + lam) * η * e1' - t * (1 - t) * e2' - t * e3'
  have hα : α' = (r + lam) * c * θ t / (1 - t) ^ 2 * ((η - t) / D) := by
    field_simp
    linear_combination key
  have hα' : α' = (r + lam) * c * θ t / (1 - t) ^ 2 *
      ((η - t) / (t * θ t * q (θ t) * A + (r + lam) * η)) := by
    rw [hα, hD, hQ]; ring_nf
  have hK : 0 < (r + lam) * c * θ t / (1 - t) ^ 2 := by positivity
  have hθ' : θ' < 0 := by
    by_contra hcon
    have hθ'0 : 0 ≤ θ' := not_lt.mp hcon
    have hα0 : 0 < α' := by
      have : 0 < (1 - t) ^ 2 * α' := by
        rw [e1']; have := mul_nonneg (mul_nonneg (mul_nonneg ht0.le h1t'.le) hc.le) hθ'0
        have := mul_pos hc hθ; linarith
      exact pos_of_mul_pos_right this (by positivity)
    have h1 : 0 ≤ (r + lam) * c * η * θ' :=
      mul_nonneg (mul_nonneg (mul_pos hrl hc).le hη0) hθ'0
    have h2 : 0 < (1 - t) * A * α' * Q := by positivity
    have h3 : 0 < P * Q := mul_pos hP0 hQ0
    linarith
  refine ⟨hα', hθ', ?_, ?_⟩
  · rw [hα]
    constructor
    · intro h
      by_contra hc'
      have : (η - t) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
      have := mul_nonpos_of_nonneg_of_nonpos hK.le this
      linarith
    · intro h
      exact mul_pos hK (div_pos (by linarith) hD0)
  · rw [hα]
    constructor
    · intro h
      by_contra hc'
      have : 0 ≤ (η - t) / D := div_nonneg (by linarith) hD0.le
      have := mul_nonneg hK.le this
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hK (div_neg_of_neg_of_pos (by linarith) hD0)

/-- Pissarides, p. 160 (correction): "Higher recruitment costs for firms shift the `θ` line to the
left and the `RP` line up, with ambiguous effects on the reservation productivity". Tightness falls,
and the effect on `α_r` is not ambiguous: whenever the job-finding rate `θq(θ)` is strictly
increasing (as for every constant-returns matching function, Chapter 1's
`matching_rates_monotone`), `c₁ < c₂` lowers `α_r` too. (Along `RP`, `α_r − z/p` is proportional to
`cθ`, and `c/q(θ) = cθ/(θq(θ))`; if `α_r` rose, `cθ` would rise and `θq(θ)` fall, so the expected
hiring cost `c/q(θ)` would rise, forcing `∫(α − α_r)⁺dG` up and `α_r` down.) -/
theorem statics_c {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β x c₁ c₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c₁ x θ₁ = 0) (h₂ : equilibrium_H μ q r lam β c₂ x θ₂ = 0) :
    θ₂ < θ₁ ∧ equilibrium_RP β c₂ x θ₂ < equilibrium_RP β c₁ x θ₁ := by
  have hc₂ : 0 < c₂ := hc₁.trans hc
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hRP : equilibrium_RP β c₁ x θ₁ ≤ equilibrium_RP β c₂ x θ₁ := by
    unfold equilibrium_RP
    have := mul_le_mul_of_nonneg_right hc.le (mul_pos hb hθ₁).le
    nlinarith
  have hΦ := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hRP) (by linarith : (0 : ℝ) ≤ 1 - β)
  have hcost : (r + lam) * c₁ / q θ₁ < (r + lam) * c₂ / q θ₁ :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hc hrl) (hq θ₁ hθ₁)
  have hθ : θ₂ < θ₁ := by
    refine (statics_root_le (equilibrium_H_strictAnti hint hrl hβ0.le hβ1 hc₂ hq hanti) hθ₁ hθ₂
      h₁ h₂).2 ?_
    unfold equilibrium_H
    linarith
  refine ⟨hθ, ?_⟩
  by_contra hcon
  have hle : equilibrium_RP β c₁ x θ₁ ≤ equilibrium_RP β c₂ x θ₂ := not_lt.mp hcon
  have hcθ : c₁ * θ₁ ≤ c₂ * θ₂ := by
    unfold equilibrium_RP at hle
    have : β / (1 - β) * (c₁ * θ₁) ≤ β / (1 - β) * (c₂ * θ₂) := by nlinarith
    exact le_of_mul_le_mul_left this hb
  have e₁ : (1 - β) * jd_Phi μ (equilibrium_RP β c₁ x θ₁) = (r + lam) * c₁ / q θ₁ := by
    unfold equilibrium_H at h₁; linarith
  have e₂ : (1 - β) * jd_Phi μ (equilibrium_RP β c₂ x θ₂) = (r + lam) * c₂ / q θ₂ := by
    unfold equilibrium_H at h₂; linarith
  have hΦ' := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hle) (by linarith : (0 : ℝ) ≤ 1 - β)
  -- `c₁/q(θ₁) < c₂/q(θ₂)`
  have hf12 : θ₂ * q θ₂ < θ₁ * q θ₁ := hf hθ₂ hθ₁ hθ
  have hf2 : 0 < θ₂ * q θ₂ := mul_pos hθ₂ (hq θ₂ hθ₂)
  have hlt : c₁ / q θ₁ < c₂ / q θ₂ := by
    have ea : c₁ / q θ₁ = c₁ * θ₁ / (θ₁ * q θ₁) := by
      field_simp [(hq θ₁ hθ₁).ne', hθ₁.ne']
    have eb : c₂ / q θ₂ = c₂ * θ₂ / (θ₂ * q θ₂) := by
      field_simp [(hq θ₂ hθ₂).ne', hθ₂.ne']
    rw [ea, eb]
    calc c₁ * θ₁ / (θ₁ * q θ₁) < c₁ * θ₁ / (θ₂ * q θ₂) :=
          div_lt_div_of_pos_left (mul_pos hc₁ hθ₁) hf2 hf12
      _ ≤ c₂ * θ₂ / (θ₂ * q θ₂) := div_le_div_of_nonneg_right hcθ hf2.le
  have : (r + lam) * c₁ / q θ₁ < (r + lam) * c₂ / q θ₂ := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_lt_mul_of_pos_left hlt hrl
  linarith

/-- Pissarides, p. 160: "Higher interest rate or job destruction rate shifts only the `θ` line to
the left, giving rise to a fall in both `θ` and the reservation productivity": if
`r₁ + λ₁ < r₂ + λ₂`, the equilibria satisfy `θ₂ < θ₁` and `α_r` falls. -/
theorem statics_rl {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {β c x r₁ r₂ lam₁ lam₂ θ₁ θ₂ : ℝ} (hrl : 0 < r₁ + lam₁)
    (hlt : r₁ + lam₁ < r₂ + lam₂) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r₁ lam₁ β c x θ₁ = 0)
    (h₂ : equilibrium_H μ q r₂ lam₂ β c x θ₂ = 0) :
    θ₂ < θ₁ ∧ equilibrium_RP β c x θ₂ < equilibrium_RP β c x θ₁ := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hθ : θ₂ < θ₁ := by
    refine (statics_root_le (equilibrium_H_strictAnti hint (hrl.trans hlt) hβ0.le hβ1 hc hq
      hanti) hθ₁ hθ₂ h₁ h₂).2 ?_
    unfold equilibrium_H
    have : (r₁ + lam₁) * c / q θ₁ < (r₂ + lam₂) * c / q θ₁ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hc) (hq θ₁ hθ₁)
    linarith
  refine ⟨hθ, ?_⟩
  unfold equilibrium_RP
  have := mul_lt_mul_of_pos_left hθ (mul_pos hb hc)
  nlinarith

end Pissarides.StochasticMatchings
