/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISStochasticMatchings.Distribution
import PISJobDestruction.Distribution
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# §6.5: equilibrium

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.5, pp. 156–157, (6.32)–(6.34) and
Figure 6.1. Writing `x = z/p`, the equilibrium block is the reservation productivity line
`RP(θ) = x + β/(1 − β)cθ` (6.33) (`equilibrium_RP`) and the job creation condition (6.34),

  `(1 − β)(α^e − x) − βcθ − (r + λ)c/(q(θ)[1 − G(α_r)]) = 0`  (`equilibrium_JC`),

with `α^e = E(α | α ≥ α_r)`.

* `eq_6_32`: `u = λ/(λ + θq(θ)[1 − G(α_r)])` once `θ` and `α_r` are known (the system is recursive).
* `eq_6_34`: (6.25) with the average wage (6.31) and `q_f = q(θ)[1 − G(α_r)]`, divided by `p`, is
  (6.34).
* `equilibrium_JC_mul`, `equilibrium_integral_form`: the key identity
  `[1 − G(a)]·JC(θ, a) = (1 − β)Φ(a) + (1 − β)(a − RP(θ))[1 − G(a)] − (r + λ)c/q(θ)`, so on the
  `RP` line (6.34) is `(1 − β)∫(α − α_r)⁺dG = (r + λ)c/q(θ)`, free of the conditional mean.
* `equilibrium_iff_H`, `equilibrium_Phi_pos`: an equilibrium is a zero of `H` below, and then
  `Φ(α_r) > 0`.
* `equilibrium_H`, `equilibrium_H_strictAnti`: `H(θ) = (1 − β)Φ(RP(θ)) − (r + λ)c/q(θ)` is strictly
  decreasing.
* `equilibrium_exists_unique`: under `0 < β < 1`, `c > 0`, `r + λ > 0`, support in `[0, 1]`,
  `G(z/p) < 1` (some matches beat `z/p`) and `q` positive, strictly decreasing, continuous with
  `q(θ) → ∞` as `θ → 0⁺`, there is exactly one `(θ, α_r)` with `θ > 0` solving (6.33)–(6.34)
  (with `G(α_r) < 1`).
* The envelope property (p. 156): `equilibrium_K_hasDerivAt`, `equilibrium_JC_hasDerivAt`:
  `∂JC/∂α_r = g(α_r)/[1 − G(α_r)]·(JC − (1 − β)(α_r − RP(θ)))` at a non-atom where `G′ = g`;
  `equilibrium_envelope`: on the `RP` line this is `g/(1 − G)·JC`, hence `0` at the equilibrium.
* Corrections (p. 157, "(6.34) is a vertical line ... independent of `α_r`"):
  `equilibrium_locus_slope`: on the locus `JC = 0` the slope in `α_r` is
  `−(1 − β)(α_r − RP(θ))g/(1 − G)`, nonzero off the `RP` line wherever `g > 0`;
  `equilibrium_not_vertical`: an explicit economy (two-point `G`) and `θ` with
  `JC(θ, 7/10) = 0 ≠ JC(θ, 3/10)`. Uniqueness is unaffected (`equilibrium_exists_unique`).
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (6.33), p. 156: the reservation productivity line `RP(θ) = z/p + β/(1 − β)cθ`,
with `x = z/p`. -/
noncomputable def equilibrium_RP (β c x θ : ℝ) : ℝ := x + β / (1 - β) * c * θ

/-- Pissarides, (6.34), p. 156: the left-hand side of the job creation condition,
`(1 − β)(α^e − z/p) − βcθ − (r + λ)c/(q(θ)[1 − G(α_r)])`, at tightness `θ` and reservation
productivity `a`, with `x = z/p`. -/
noncomputable def equilibrium_JC (μ : Measure ℝ) (q : ℝ → ℝ) (r lam β c x θ a : ℝ) : ℝ :=
  (1 - β) * (distribution_condMean μ a - x) - β * c * θ - (r + lam) * c / (q θ * (1 - jd_G μ a))

/-- Pissarides, (6.33)–(6.34), p. 156: the job creation condition along the `RP` line in integral
form, `H(θ) = (1 − β)∫(α − RP(θ))⁺dG − (r + λ)c/q(θ)`. -/
noncomputable def equilibrium_H (μ : Measure ℝ) (q : ℝ → ℝ) (r lam β c x θ : ℝ) : ℝ :=
  (1 - β) * jd_Phi μ (equilibrium_RP β c x θ) - (r + lam) * c / q θ

/-- Pissarides, (6.32), p. 156: the system is recursive: given `θ` and `α_r`, the flow
equilibrium `λ(1 − u) = θq(θ)[1 − G(α_r)]u` gives `u = λ/(λ + θq(θ)[1 − G(α_r)])`. -/
theorem eq_6_32 {q : ℝ → ℝ} {μ : Measure ℝ} {lam θ ar u : ℝ} (hlam : 0 < lam)
    (hf : 0 ≤ θ * q θ * (1 - jd_G μ ar)) :
    lam * (1 - u) = θ * q θ * (1 - jd_G μ ar) * u ↔
      u = lam / (lam + θ * q θ * (1 - jd_G μ ar)) := by
  have hs : 0 < lam + θ * q θ * (1 - jd_G μ ar) := by linarith
  rw [eq_div_iff hs.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (6.34), p. 156: "after substituting wages from (6.31) into the condition for job
creation, (6.25)": with `w^e = (1 − β)z + βp(α^e + cθ)` and `q_f = q(θ)[1 − G(α_r)] ≠ 0`,
`pα^e − w^e − (r + λ)pc/q_f = 0` iff (6.34) holds (`p > 0`). -/
theorem eq_6_34 {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z θ ar : ℝ} (hp : 0 < p) :
    p * distribution_condMean μ ar -
        ((1 - β) * z + β * p * (distribution_condMean μ ar + c * θ)) -
          (r + lam) * (p * c / (q θ * (1 - jd_G μ ar))) = 0 ↔
      equilibrium_JC μ q r lam β c (z / p) θ ar = 0 := by
  unfold equilibrium_JC
  have e : p * distribution_condMean μ ar -
        ((1 - β) * z + β * p * (distribution_condMean μ ar + c * θ)) -
          (r + lam) * (p * c / (q θ * (1 - jd_G μ ar))) =
      p * ((1 - β) * (distribution_condMean μ ar - z / p) - β * c * θ -
        (r + lam) * c / (q θ * (1 - jd_G μ ar))) := by
    field_simp
    ring
  rw [e, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hp.ne', Or.inr⟩

/-- Pissarides, (6.34), p. 156 (the identity behind the envelope property): if `1 − G(a) > 0`,
`q(θ) ≠ 0` and `β ≠ 1`, then
`[1 − G(a)]·JC(θ, a) = (1 − β)Φ(a) + (1 − β)(a − RP(θ))[1 − G(a)] − (r + λ)c/q(θ)`. -/
theorem equilibrium_JC_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ a : ℝ} (hβ1 : β ≠ 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ a) :
    (1 - jd_G μ a) * equilibrium_JC μ q r lam β c x θ a =
      (1 - β) * jd_Phi μ a + (1 - β) * (a - equilibrium_RP β c x θ) * (1 - jd_G μ a) -
        (r + lam) * c / q θ := by
  have hspec := distribution_condMean_spec hint hpos
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  unfold equilibrium_JC equilibrium_RP
  rw [← hspec]
  field_simp
  ring

/-- Pissarides, (6.33)–(6.34), p. 156 (the integral form): on the `RP` line `a = RP(θ)`, with
`1 − G(a) > 0` and `q(θ) ≠ 0`, the job creation condition (6.34) holds iff
`(1 − β)∫(α − α_r)⁺dG(α) = (r + λ)c/q(θ)`. -/
theorem equilibrium_integral_form {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ : ℝ} (hβ1 : β ≠ 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ (equilibrium_RP β c x θ)) :
    equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0 ↔
      (1 - β) * jd_Phi μ (equilibrium_RP β c x θ) = (r + lam) * c / q θ := by
  have h := equilibrium_JC_mul (c := c) (x := x) (r := r) (lam := lam) hint hβ1 hq hpos
  rw [sub_self, mul_zero, zero_mul, add_zero] at h
  constructor
  · intro h0; rw [h0, mul_zero] at h; linarith
  · intro h0
    have : (1 - jd_G μ (equilibrium_RP β c x θ)) *
        equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0 := by rw [h]; linarith
    exact (mul_eq_zero.mp this).resolve_left hpos.ne'

/-- Pissarides, p. 156 ("(6.34) can be solved uniquely for `θ`, as in chapter 1"): with
`0 ≤ β < 1`, `c > 0`, `r + λ > 0` and `q` positive and strictly decreasing on `θ > 0`, the
integral form `H(θ) = (1 − β)Φ(RP(θ)) − (r + λ)c/q(θ)` is strictly decreasing on `θ > 0`. -/
theorem equilibrium_H_strictAnti {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictAntiOn (equilibrium_H μ q r lam β c x) (Set.Ioi 0) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  have hb : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have hRP : equilibrium_RP β c x θ₁ ≤ equilibrium_RP β c x θ₂ := by
    unfold equilibrium_RP
    have := mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hb hc.le)
    nlinarith
  have hΦ := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hRP) (by linarith : 0 ≤ 1 - β)
  have hcost : (r + lam) * c / q θ₁ < (r + lam) * c / q θ₂ :=
    div_lt_div_of_pos_left (mul_pos hrl hc) (hq θ₂ h₂) (hanti h₁ h₂ hlt)
  unfold equilibrium_H
  linarith

/-- Pissarides, (6.33)–(6.34), p. 156: with `β < 1`, `c > 0`, `r + λ > 0` and `q(θ) > 0`, the
pair `(θ, RP(θ))` solves (6.34) with `G(RP(θ)) < 1` iff `H(θ) = 0`. -/
theorem equilibrium_iff_H {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hc : 0 < c) (hq : 0 < q θ) :
    (0 < 1 - jd_G μ (equilibrium_RP β c x θ) ∧
      equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0) ↔
      equilibrium_H μ q r lam β c x θ = 0 := by
  constructor
  · rintro ⟨hpos, hJC⟩
    have := (equilibrium_integral_form hint hβ1.ne hq.ne' hpos).mp hJC
    unfold equilibrium_H; linarith
  · intro hH
    have hH' : (1 - β) * jd_Phi μ (equilibrium_RP β c x θ) = (r + lam) * c / q θ := by
      unfold equilibrium_H at hH; linarith
    have hΦpos : 0 < jd_Phi μ (equilibrium_RP β c x θ) := by
      have : 0 < (r + lam) * c / q θ := div_pos (mul_pos hrl hc) hq
      rw [← hH'] at this
      exact pos_of_mul_pos_right this (by linarith)
    have hpos : 0 < 1 - jd_G μ (equilibrium_RP β c x θ) := by
      rw [jd_one_sub_G]; exact (jd_Phi_pos_iff_real hint _).mp hΦpos
    exact ⟨hpos, (equilibrium_integral_form hint hβ1.ne hq.ne' hpos).mpr hH'⟩

/-- Pissarides, p. 156: at an equilibrium (`H(θ) = 0`) the option value is positive,
`Φ(RP(θ)) = (r + λ)c/((1 − β)q(θ)) > 0`. -/
theorem equilibrium_Phi_pos {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β c x θ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hc : 0 < c) (hq : 0 < q θ) (hH : equilibrium_H μ q r lam β c x θ = 0) :
    0 < jd_Phi μ (equilibrium_RP β c x θ) := by
  have hH' : (1 - β) * jd_Phi μ (equilibrium_RP β c x θ) = (r + lam) * c / q θ := by
    unfold equilibrium_H at hH; linarith
  have : 0 < (r + lam) * c / q θ := div_pos (mul_pos hrl hc) hq
  rw [← hH'] at this
  exact pos_of_mul_pos_right this (by linarith)

/-- Pissarides, pp. 156–157 ("Hence, with knowledge of `r`, (6.34) can be solved uniquely for `θ`
... Then, with knowledge of `θ`, equation (6.33) gives the reservation productivity";
"Equilibrium is given by the intersection of the two lines and is unique"): with
`0 < β < 1`, `c > 0`, `r + λ > 0`, `G` supported in `[0, 1]`, `G(z/p) < 1` and `q` positive,
strictly decreasing and continuous on `θ > 0` with `q(θ) → ∞` as `θ → 0⁺`, there is exactly one
pair `(θ, α_r)` with `θ > 0`, `α_r = RP(θ)` (6.33), `G(α_r) < 1` and (6.34). -/
theorem equilibrium_exists_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hx : 0 < μ.real (Set.Ioi x)) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! y : ℝ × ℝ, 0 < y.1 ∧ y.2 = equilibrium_RP β c x y.1 ∧ 0 < 1 - jd_G μ y.2 ∧
      equilibrium_JC μ q r lam β c x y.1 y.2 = 0 := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hiff : ∀ θ > 0, (0 < 1 - jd_G μ (equilibrium_RP β c x θ) ∧
      equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0) ↔
      equilibrium_H μ q r lam β c x θ = 0 := fun θ hθ =>
    equilibrium_iff_H hint hrl hβ1 hc (hq θ hθ)
  have hHanti := equilibrium_H_strictAnti (x := x) hint hrl hβ0.le hβ1 hc hq hanti
  -- existence by the intermediate value theorem
  have hΦx : 0 < jd_Phi μ x := (jd_Phi_pos_iff_real hint x).mpr hx
  set L : ℝ := (1 - β) * jd_Phi μ x with hL
  have hL0 : 0 < L := mul_pos (by linarith) hΦx
  have hRPcont : Continuous fun θ => equilibrium_RP β c x θ := by
    unfold equilibrium_RP; fun_prop
  have hlim : Tendsto (equilibrium_H μ q r lam β c x) (𝓝[>] 0) (𝓝 L) := by
    have h1' : Tendsto (fun θ => (1 - β) * jd_Phi μ (equilibrium_RP β c x θ)) (𝓝[>] 0)
        (𝓝 ((1 - β) * jd_Phi μ (equilibrium_RP β c x 0))) :=
      ((continuous_const.mul ((jd_Phi_continuous hint).comp hRPcont)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h2' : Tendsto (fun θ => (r + lam) * c * (q θ)⁻¹) (𝓝[>] 0) (𝓝 ((r + lam) * c * 0)) :=
      hinada.inv_tendsto_atTop.const_mul _
    have h3 := h1'.sub h2'
    have e0 : equilibrium_RP β c x 0 = x := by unfold equilibrium_RP; ring
    rw [e0, mul_zero, sub_zero] at h3
    refine h3.congr' (Eventually.of_forall fun θ => ?_)
    simp only [equilibrium_H, div_eq_mul_inv]
  obtain ⟨a, haH, ha0⟩ := ((hlim.eventually (lt_mem_nhds hL0)).and self_mem_nhdsWithin).exists
  have ha0 : 0 < a := ha0
  set b : ℝ := max a ((1 - x) / (β / (1 - β) * c)) + 1 with hbdef
  have hab : a < b := by have := le_max_left a ((1 - x) / (β / (1 - β) * c)); linarith
  have hb0 : 0 < b := by linarith
  have hRPb : 1 ≤ equilibrium_RP β c x b := by
    have h2 : (1 - x) / (β / (1 - β) * c) < b := by
      have := le_max_right a ((1 - x) / (β / (1 - β) * c)); linarith
    rw [div_lt_iff₀ (mul_pos hb hc)] at h2
    unfold equilibrium_RP; nlinarith
  have hHb : equilibrium_H μ q r lam β c x b < 0 := by
    unfold equilibrium_H
    rw [Pissarides.JobDestruction.distribution_Phi_eq_zero h1 hRPb, mul_zero, zero_sub,
      neg_lt_zero]
    exact div_pos (mul_pos hrl hc) (hq b hb0)
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun y hy => lt_of_lt_of_le ha0 hy.1
  have hHcont : ContinuousOn (equilibrium_H μ q r lam β c x) (Set.Icc a b) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuous_const.mul ((jd_Phi_continuous hint).comp hRPcont)).continuousOn
    · exact continuousOn_const.div (hcont.mono hsub) fun y hy => (hq y (hsub hy)).ne'
  obtain ⟨θ, hθab, hθ⟩ := intermediate_value_Icc' hab.le hHcont ⟨hHb.le, haH.le⟩
  have hθ0 : 0 < θ := hsub hθab
  obtain ⟨hpos, hJC⟩ := (hiff θ hθ0).mpr hθ
  refine ⟨(θ, equilibrium_RP β c x θ), ⟨hθ0, rfl, hpos, hJC⟩, ?_⟩
  rintro ⟨θ', a'⟩ ⟨hθ', ha', hpos', hJC'⟩
  simp only at hθ' ha' hpos' hJC'
  subst ha'
  have hH' := (hiff θ' hθ').mp ⟨hpos', hJC'⟩
  have : θ' = θ := hHanti.injOn hθ' hθ0 (hH'.trans hθ.symm)
  subst this
  rfl

/-- Pissarides, p. 156 (the envelope property): at a non-atom `a₀` of `G` where `G′(a₀) = g`, the
numerator `K(a) = (1 − β)Φ(a) + (1 − β)(a − R)[1 − G(a)]` of `[1 − G(a)]·JC(θ, a)` has derivative
`−(1 − β)(a₀ − R)g` (`R = RP(θ)`): the effects of `a` through `Φ` and through `1 − G` cancel
except for the term `(a − R)`. -/
theorem equilibrium_K_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {β R a₀ g : ℝ} (hatom : μ {a₀} = 0)
    (hg : HasDerivAt (jd_G μ) g a₀) :
    HasDerivAt (fun a => (1 - β) * jd_Phi μ a + (1 - β) * (a - R) * (1 - jd_G μ a))
      (-(1 - β) * (a₀ - R) * g) a₀ := by
  have hΦ := jd_Phi_hasDerivAt hint hatom
  rw [← jd_one_sub_G] at hΦ
  have h1 := hΦ.const_mul (1 - β)
  have hlin : HasDerivAt (fun a => (1 - β) * (a - R)) (1 - β) a₀ := by
    simpa using ((hasDerivAt_id a₀).sub_const R).const_mul (1 - β)
  have h2 := hlin.mul (hg.const_sub 1)
  convert h1.add h2 using 1
  ring

/-- Pissarides, p. 156: the derivative of the left-hand side of (6.34) with respect to the
reservation productivity. At a non-atom `a₀` with `G′(a₀) = g`, `1 − G(a₀) > 0`, `q(θ) ≠ 0` and
`β ≠ 1`, `∂JC/∂a = g/[1 − G(a₀)]·(JC(θ, a₀) − (1 − β)(a₀ − RP(θ)))`. -/
theorem equilibrium_JC_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ a₀ g : ℝ} (hβ1 : β ≠ 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ a₀) (hatom : μ {a₀} = 0)
    (hg : HasDerivAt (jd_G μ) g a₀) :
    HasDerivAt (fun a => equilibrium_JC μ q r lam β c x θ a)
      (g / (1 - jd_G μ a₀) * (equilibrium_JC μ q r lam β c x θ a₀ -
        (1 - β) * (a₀ - equilibrium_RP β c x θ))) a₀ := by
  set R := equilibrium_RP β c x θ with hR
  set K : ℝ → ℝ := fun a => (1 - β) * jd_Phi μ a + (1 - β) * (a - R) * (1 - jd_G μ a) -
    (r + lam) * c / q θ with hK
  have hKd : HasDerivAt K (-(1 - β) * (a₀ - R) * g) a₀ := by
    have := (equilibrium_K_hasDerivAt (β := β) (R := R) hint hatom hg).sub_const
      ((r + lam) * c / q θ)
    exact this
  have hDd : HasDerivAt (fun a => 1 - jd_G μ a) (-g) a₀ := hg.const_sub 1
  have hquot := hKd.div hDd hpos.ne'
  have hev : ∀ᶠ a in 𝓝 a₀, 0 < 1 - jd_G μ a :=
    hDd.continuousAt.eventually (lt_mem_nhds hpos)
  have heq : (fun a => equilibrium_JC μ q r lam β c x θ a) =ᶠ[𝓝 a₀]
      fun a => K a / (1 - jd_G μ a) := by
    filter_upwards [hev] with a ha
    rw [eq_div_iff ha.ne', mul_comm]
    exact equilibrium_JC_mul hint hβ1 hq ha
  have hK0 : K a₀ = (1 - jd_G μ a₀) * equilibrium_JC μ q r lam β c x θ a₀ :=
    (equilibrium_JC_mul hint hβ1 hq hpos).symm
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hK0]
  field_simp
  ring

/-- Pissarides, p. 156: "By differentiating equation (6.34) with respect to the reservation
productivity, we find that the two effects that `α_r` has on it, through `α^e` and through
`G(α_r)`, cancel each other out ... (an envelope property implied by the optimality of `α_r`)":
on the `RP` line `∂JC/∂α_r = g/[1 − G(α_r)]·JC`, which is `0` at an equilibrium (`JC = 0`). -/
theorem equilibrium_envelope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ g : ℝ} (hβ1 : β ≠ 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ (equilibrium_RP β c x θ))
    (hatom : μ {equilibrium_RP β c x θ} = 0)
    (hg : HasDerivAt (jd_G μ) g (equilibrium_RP β c x θ)) :
    HasDerivAt (fun a => equilibrium_JC μ q r lam β c x θ a)
      (g / (1 - jd_G μ (equilibrium_RP β c x θ)) *
        equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ)) (equilibrium_RP β c x θ) ∧
      (equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0 →
        HasDerivAt (fun a => equilibrium_JC μ q r lam β c x θ a) 0
          (equilibrium_RP β c x θ)) := by
  have h := equilibrium_JC_hasDerivAt (c := c) (r := r) (lam := lam) (x := x) hint hβ1 hq hpos
    hatom hg
  rw [sub_self, mul_zero, sub_zero] at h
  refine ⟨h, fun h0 => ?_⟩
  rw [h0, mul_zero] at h
  exact h

/-- Pissarides, p. 157 (correction to "The equation for tightness, (6.34), is a vertical line"):
on the locus `JC(θ, a₀) = 0` the slope of `JC` in the reservation productivity is
`−(1 − β)(a₀ − RP(θ))g/[1 − G(a₀)]`, which is nonzero whenever `a₀ ≠ RP(θ)`, `g > 0` and `β < 1`;
the locus is vertical only where it crosses the `RP` line. -/
theorem equilibrium_locus_slope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ a₀ g : ℝ} (hβ1 : β < 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ a₀) (hatom : μ {a₀} = 0)
    (hg : HasDerivAt (jd_G μ) g a₀) (h0 : equilibrium_JC μ q r lam β c x θ a₀ = 0) :
    HasDerivAt (fun a => equilibrium_JC μ q r lam β c x θ a)
      (-(1 - β) * (a₀ - equilibrium_RP β c x θ) * g / (1 - jd_G μ a₀)) a₀ ∧
      (0 < g → a₀ ≠ equilibrium_RP β c x θ →
        -(1 - β) * (a₀ - equilibrium_RP β c x θ) * g / (1 - jd_G μ a₀) ≠ 0) := by
  have h := equilibrium_JC_hasDerivAt (c := c) (r := r) (lam := lam) (x := x) hint hβ1.ne hq
    hpos hatom hg
  rw [h0, zero_sub] at h
  refine ⟨h.congr_deriv (by field_simp), fun hg0 hne => ?_⟩
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : a₀ - equilibrium_RP β c x θ ≠ 0 := sub_ne_zero.mpr hne
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1) h2) hg0.ne') hpos.ne'

/-- Pissarides, p. 157 (correction, an explicit economy): "(6.34) is a vertical line" and
"(6.34) is independent of `α_r`" fail away from the `RP` line. With `G = ½δ_{1/2} + ½δ_1`,
`q(θ) = 1/(1 + θ)`, `β = 1/2`, `r = 1/2`, `λ = 1/4`, `c = 1/15`, `z/p = 0` and `θ = 3`,
`JC(3, 7/10) = 0` but `JC(3, 3/10) = 3/40 ≠ 0`. -/
theorem equilibrium_not_vertical :
    equilibrium_JC (Pissarides.JobDestruction.distribution_twoPoint (1 / 2) (1 / 2))
        (fun θ => 1 / (1 + θ)) (1 / 2) (1 / 4) (1 / 2) (1 / 15) 0 3 (7 / 10) = 0 ∧
      equilibrium_JC (Pissarides.JobDestruction.distribution_twoPoint (1 / 2) (1 / 2))
        (fun θ => 1 / (1 + θ)) (1 / 2) (1 / 4) (1 / 2) (1 / 15) 0 3 (3 / 10) = 3 / 40 := by
  obtain ⟨hG₁, -, hm₁⟩ := distribution_twoPoint_above (a := 1 / 2) (w := 1 / 2) (R := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hG₂, -, hm₂⟩ := distribution_twoPoint_below (a := 1 / 2) (w := 1 / 2) (R := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold equilibrium_JC
  rw [hG₁, hm₁, hG₂, hm₂]
  norm_num

end Pissarides.StochasticMatchings
