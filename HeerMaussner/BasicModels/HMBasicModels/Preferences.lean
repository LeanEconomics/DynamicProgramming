/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.AppendixA2
import AKMMDynamicOptimization.CRRA

/-!
# Parameterisations of utility and important elasticities

HM, §1.5.3, pp. 39–43, and (1.49a) on p. 36.

* **Risk aversion**: for strictly concave `u` a gamble is worse than its mean,
  `pu(C₁) + (1 − p)u(C₂) < u(C̄)`, the certainty equivalent is below the mean, and for linear `u`
  they coincide (`pr_risk_aversion`). The CRRA function (1.45) has `R(C) = η` (`eq_1_45`) and tends
  to `ln C` as `η → 1` (`fn_19`, from AKMM).
* **The intertemporal elasticity of substitution** (1.46): along an indifference curve through
  `C₁ = C₂ = C`, the ratio of the derivatives of `ln(C₂/C₁)` and `ln MRS` is
  `−u′(C)/(Cu″(C)) = 1/R(C)` (`eq_1_46`), so `1/η` for (1.45) (`eq_1_46_crra`).
* **Frisch elasticity** (1.48): solving the differentials of footnote 22 gives
  `dL = −u₁u₁₁/(u₂₂u₁₁ − u₁₂u₂₁) dw` (`eq_1_48`); the printed footnote omits the factor `w` on
  `u₁₁dC + u₁₂dL`, which is harmless since that bracket is `du₁ = 0`. Strict concavity makes the
  elasticity positive (`pr_frisch_pos`).
* **Power utility** `κC^p(1 − L)^q + d` (covering (1.49a) and (1.49b)): partial derivatives
  (`pw_partials`), the Frisch elasticity `(1 − p)/(1 − p − q) · (1 − L)/L`, Swanson's
  `λ = (1 − L)/C` and `R = 1 − p − q` (`pw_frisch_swanson`). Hence (1.50a), (1.50b), (1.52a),
  (1.52b) (`eq_1_50a_1_52a`, `eq_1_50b_1_52b`), and for (1.49a) the second-order conditions
  `u₁₁ < 0`, `u₁₁u₂₂ − u₁₂² > 0` hold iff `η > θ/(1 + θ)` (`eq_1_49a_concave`).
* **GHH** (1.49c): partials (`ghh_partials`), Frisch `1/ν₁` (`eq_1_50c`), `λ = 0` and the
  consumption-only relative risk aversion `ηC/(C − ν₀L^{1+ν₁}/(1 + ν₁))` (`ghh_swanson`).
* **Separable** (1.49d): partials (`sep_partials`), Frisch `(1 − L)/(γ₁L)` (`eq_1_50d`), and
  Swanson's `R = ηγ₁(1 + s)/(γ₁ + ηs)` with `s = γ₀(1 − L)^{1−γ₁}C^{η−1}` (`sep_swanson`).

Swanson's result that the IES equals `1/R` iff `λ = (L̄ − L)/C` is cited and not formalised; we
prove that `λ = (1 − L)/C` holds for (1.49a) and (1.49b).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, p. 40: **risk aversion.** For `u` strictly concave on `D`, `C₁ ≠ C₂` in `D` and
`p ∈ (0, 1)`, the expected utility of the gamble is below the utility of its mean,
`pu(C₁) + (1 − p)u(C₂) < u(C̄)`; if `u` is also strictly increasing, the certainty equivalent
`C̃` (`u(C̃) = E(u)`) is below `C̄`. For linear `u` the two coincide. -/
theorem pr_risk_aversion {u : ℝ → ℝ} {D : Set ℝ} {p C₁ C₂ Ct : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h1 : C₁ ∈ D) (h2 : C₂ ∈ D) (hne : C₁ ≠ C₂) :
    (StrictConcaveOn ℝ D u → p * u C₁ + (1 - p) * u C₂ < u (p * C₁ + (1 - p) * C₂)) ∧
      (StrictConcaveOn ℝ D u → StrictMono u → u Ct = p * u C₁ + (1 - p) * u C₂ →
        Ct < p * C₁ + (1 - p) * C₂) ∧
      (∀ a b : ℝ, p * (a * C₁ + b) + (1 - p) * (a * C₂ + b) = a * (p * C₁ + (1 - p) * C₂) + b) := by
  have hlt : StrictConcaveOn ℝ D u → p * u C₁ + (1 - p) * u C₂ < u (p * C₁ + (1 - p) * C₂) :=
    fun hu => by simpa [smul_eq_mul] using hu.2 h1 h2 hne hp0 (by linarith) (by ring)
  refine ⟨hlt, fun hu hmono hCt => ?_, fun a b => by ring⟩
  have := hlt hu
  rw [← hCt] at this
  exact hmono.lt_iff_lt.1 this

/-- HM, (1.45), p. 41: the CRRA function `u(C) = (C^{1−η} − 1)/(1 − η)` (`η ≠ 1`, `C > 0`) has
`u′(C) = C^{−η}`, `u″(C) = −ηC^{−η−1}`, and relative risk aversion `R(C) = −Cu″/u′ = η`. -/
theorem eq_1_45 {η C : ℝ} (hη : η ≠ 1) (hC : 0 < C) :
    HasDerivAt (fun x => (x ^ (1 - η) - 1) / (1 - η)) (C ^ (-η)) C ∧
      HasDerivAt (fun x => x ^ (-η)) (-η * C ^ (-η - 1)) C ∧
      -(C * (-η * C ^ (-η - 1))) / C ^ (-η) = η := by
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  refine ⟨?_, Real.hasDerivAt_rpow_const (Or.inl hC.ne'), ?_⟩
  · have := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).sub_const 1).div_const
      (1 - η)
    convert this using 1
    rw [show (1 : ℝ) - η - 1 = -η by ring]
    field_simp
  · rw [Real.rpow_sub_one hC.ne']
    have : C ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
    field_simp

/-- HM, footnote 19, p. 41: `(C^{1−η} − 1)/(1 − η) → ln C` as `η → 1` (from AKMM). -/
theorem fn_19 {C : ℝ} (hC : 0 < C) :
    Tendsto (fun η => (C ^ (1 - η) - 1) / (1 - η)) (𝓝[≠] 1) (𝓝 (Real.log C)) :=
  AKMM.DynamicOptimization.crra_tendsto_log hC

/-- HM, (1.46) and footnote 21, p. 42: **the IES equals `1/R`.** Let `u` have derivative `u′`
near `C > 0`, `u′` have derivative `u″ ≠ 0` at `C`, `u′ > 0`, and let `C₂ = g(C₁)` describe the
indifference curve `u(C₁) + βu(C₂) = Ū` through `(C, C)` (`g(C) = C`, `g` differentiable at `C`).
Then `g′(C) = −1/β`, and the derivatives of `ln(C₂/C₁) = ln g(C₁) − ln C₁` and of
`ln MRS = ln u′(C₁) − ln β − ln u′(g(C₁))` at `C` have ratio `−u′(C)/(Cu″(C))`. -/
theorem eq_1_46 {u u' g : ℝ → ℝ} {β C u'' g' Ubar : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hu : ∀ᶠ x in 𝓝 C, HasDerivAt u (u' x) x) (hu' : HasDerivAt u' u'' C) (hpos : 0 < u' C)
    (hu'' : u'' ≠ 0) (hgC : g C = C) (hg : HasDerivAt g g' C)
    (hind : ∀ᶠ x in 𝓝 C, u x + β * u (g x) = Ubar) :
    g' = -1 / β ∧
      HasDerivAt (fun x => Real.log (g x) - Real.log x) (g' / C - 1 / C) C ∧
      HasDerivAt (fun x => Real.log (u' x) - Real.log β - Real.log (u' (g x)))
        (u'' / u' C - u'' * g' / u' C) C ∧
      (g' / C - 1 / C) / (u'' / u' C - u'' * g' / u' C) = -u' C / (C * u'') := by
  have huC : HasDerivAt u (u' C) C := hu.self_of_nhds
  have hug : HasDerivAt u (u' (g C)) (g C) := by rw [hgC]; exact huC
  have hI : HasDerivAt (fun x => u x + β * u (g x)) (u' C + β * (u' (g C) * g')) C :=
    huC.add ((hug.comp C hg).const_mul β)
  have hI0 : HasDerivAt (fun x => u x + β * u (g x)) 0 C :=
    (hasDerivAt_const C Ubar).congr_of_eventuallyEq hind
  have hg' : g' = -1 / β := by
    have := hI.unique hI0
    rw [hgC] at this
    field_simp
    nlinarith [this]
  have hu'g : HasDerivAt u' u'' (g C) := by rw [hgC]; exact hu'
  refine ⟨hg', ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => Real.log (g x) - Real.log x) (g' / g C - C⁻¹) C :=
      (hg.log (by rw [hgC]; exact hC.ne')).sub (Real.hasDerivAt_log hC.ne')
    rw [hgC] at h1
    rw [one_div]
    exact h1
  · have ha : HasDerivAt (fun x => Real.log (u' x)) (u'' / u' C) C := hu'.log hpos.ne'
    have hb : HasDerivAt (fun x => Real.log (u' (g x))) (u'' * g' / u' C) C := by
      have := (hu'g.comp C hg).log (by simp only [Function.comp_apply, hgC]; exact hpos.ne')
      simpa only [Function.comp_apply, hgC] using this
    exact (ha.sub_const _).sub hb
  · have hden : u'' / u' C - u'' * (-1 / β) / u' C = u'' * (β + 1) / (β * u' C) := by
      field_simp; ring
    have hβ1 : β + 1 ≠ 0 := by linarith
    rw [hg', hden, div_eq_div_iff (by positivity) (mul_ne_zero hC.ne' hu'')]
    field_simp
    ring

/-- HM, p. 42: for the isoelastic function (1.45), `−u′(C)/(Cu″(C)) = 1/η`. -/
theorem eq_1_46_crra {η C : ℝ} (hη : η ≠ 0) (hC : 0 < C) :
    -C ^ (-η) / (C * (-η * C ^ (-η - 1))) = 1 / η := by
  rw [Real.rpow_sub_one hC.ne']
  have : C ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  field_simp

/-- HM, (1.48) and footnote 22, pp. 42–43: **the Frisch elasticity.** If the differentials
satisfy `du₁ = u₁₁dC + u₁₂dL = 0` and the differential of the labour-supply condition
`wu₁ = −u₂`, `u₁dw + w(u₁₁dC + u₁₂dL) = −u₂₁dC − u₂₂dL` (with `u₂₁ = u₁₂`, `u₁₁ ≠ 0`,
`u₂₂u₁₁ − u₁₂u₂₁ ≠ 0`), then `dL = −u₁u₁₁/(u₂₂u₁₁ − u₁₂u₂₁) dw`, so
`d ln L/d ln w = −u₁u₁₁/(u₂₂u₁₁ − u₁₂u₂₁) · w/L`. The footnote prints the second differential
without the factor `w`; since `u₁₁dC + u₁₂dL = 0` the conclusion is the same. -/
theorem eq_1_48 {u1 u11 u12 u21 u22 w dC dL dw : ℝ} (hD : u22 * u11 - u12 * u21 ≠ 0)
    (hdu1 : u11 * dC + u12 * dL = 0) :
    (u1 * dw + w * (u11 * dC + u12 * dL) = -u21 * dC - u22 * dL ↔
      u1 * dw + (u11 * dC + u12 * dL) = -u21 * dC - u22 * dL) ∧
    (u1 * dw + w * (u11 * dC + u12 * dL) = -u21 * dC - u22 * dL →
      dL = -(u1 * u11) / (u22 * u11 - u12 * u21) * dw) := by
  have hz : w * (u11 * dC + u12 * dL) = 0 := by rw [hdu1, mul_zero]
  refine ⟨by rw [hz, hdu1], fun h => ?_⟩
  have key : u1 * u11 * dw = -(u22 * u11 - u12 * u21) * dL := by
    linear_combination u11 * h - u21 * hdu1 - u11 * w * hdu1
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hD]
  linarith [key]

/-- HM, p. 42: **strict concavity makes the Frisch elasticity positive**: with `u₁ > 0`,
`u₁₁ < 0`, `u₁₁u₂₂ − u₁₂² > 0`, `u₂ < 0`, `L > 0`, the elasticity
`−u₁u₁₁/(u₂₂u₁₁ − u₁₂²) · w/L` with `w = −u₂/u₁` is positive. -/
theorem pr_frisch_pos {u1 u2 u11 u12 u22 L : ℝ} (hu1 : 0 < u1) (hu2 : u2 < 0) (hu11 : u11 < 0)
    (hD : 0 < u22 * u11 - u12 ^ 2) (hL : 0 < L) :
    0 < -(u1 * u11) / (u22 * u11 - u12 ^ 2) * ((-u2 / u1) / L) := by
  have h1 : 0 < -(u1 * u11) := by nlinarith
  have h2 : 0 < -u2 / u1 := div_pos (by linarith) hu1
  positivity

/-! ### Power utility: (1.49a) and (1.49b) -/

/-- Power utility `κC^p(1 − L)^q + d` (HM, (1.49a)–(1.49b), pp. 42–43). -/
noncomputable def pwU (κ p q d C L : ℝ) : ℝ := κ * C ^ p * (1 - L) ^ q + d

/-- HM, (1.49a)–(1.49b): **partial derivatives of power utility.** For `C > 0`, `L < 1`:
`u₁ = κpC^{p−1}(1 − L)^q`, `u₂ = −κqC^p(1 − L)^{q−1}`, `u₁₁ = κp(p − 1)C^{p−2}(1 − L)^q`,
`u₁₂ = −κpqC^{p−1}(1 − L)^{q−1}`, `u₂₂ = κq(q − 1)C^p(1 − L)^{q−2}`. -/
theorem pw_partials {κ p q d C L : ℝ} (hC : 0 < C) (hL : L < 1) :
    HasDerivAt (fun x => pwU κ p q d x L) (κ * p * C ^ (p - 1) * (1 - L) ^ q) C ∧
    HasDerivAt (fun y => pwU κ p q d C y) (-(κ * q * C ^ p * (1 - L) ^ (q - 1))) L ∧
    HasDerivAt (fun x => κ * p * x ^ (p - 1) * (1 - L) ^ q)
      (κ * p * (p - 1) * C ^ (p - 2) * (1 - L) ^ q) C ∧
    HasDerivAt (fun y => κ * p * C ^ (p - 1) * (1 - y) ^ q)
      (-(κ * p * q * C ^ (p - 1) * (1 - L) ^ (q - 1))) L ∧
    HasDerivAt (fun y => -(κ * q * C ^ p * (1 - y) ^ (q - 1)))
      (κ * q * (q - 1) * C ^ p * (1 - L) ^ (q - 2)) L := by
  have hx : 0 < 1 - L := by linarith
  have hl : HasDerivAt (fun y : ℝ => 1 - y) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub 1
  have hxq := hl.rpow_const (p := q) (Or.inl hx.ne')
  have hxq1 := hl.rpow_const (p := q - 1) (Or.inl hx.ne')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pwU
    convert ((((Real.hasDerivAt_rpow_const (p := p) (Or.inl hC.ne')).const_mul κ).mul_const
      ((1 - L) ^ q)).add_const d) using 1
    ring
  · unfold pwU
    convert ((hxq.const_mul (κ * C ^ p)).add_const d) using 1
    ring
  · convert (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hC.ne')).const_mul
      (κ * p)).mul_const ((1 - L) ^ q)) using 1
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  · convert hxq.const_mul (κ * p * C ^ (p - 1)) using 1
    ring
  · convert (hxq1.const_mul (κ * q * C ^ p)).neg using 1
    rw [show q - 1 - 1 = q - 2 by ring]; ring

/-- HM, (1.48), (1.51): **Frisch elasticity and Swanson's risk aversion for power utility.**
At the partial derivatives of `κC^p(1 − L)^q + d` (`pw_partials`; `C > 0`, `0 < L < 1`,
`κ, p, q ≠ 0`, `p + q ≠ 0`, `p + q ≠ 1`), with `w = −u₂/u₁`:
the Frisch elasticity is `(1 − p)/(1 − p − q) · (1 − L)/L`, Swanson's `λ` is `(1 − L)/C`, and
`R(C, L) = 1 − p − q`. -/
theorem pw_frisch_swanson {κ p q C L : ℝ} (hκ : κ ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : p + q ≠ 0) (hpq1 : 1 - p - q ≠ 0) (hC : 0 < C) (hL0 : 0 < L) (hL1 : L < 1) :
    let u1 := κ * p * C ^ (p - 1) * (1 - L) ^ q
    let u2 := -(κ * q * C ^ p * (1 - L) ^ (q - 1))
    let u11 := κ * p * (p - 1) * C ^ (p - 2) * (1 - L) ^ q
    let u12 := -(κ * p * q * C ^ (p - 1) * (1 - L) ^ (q - 1))
    let u22 := κ * q * (q - 1) * C ^ p * (1 - L) ^ (q - 2)
    let w := -u2 / u1
    let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
    (-(u1 * u11) / (u22 * u11 - u12 ^ 2) * (w / L) = (1 - p) / (1 - p - q) * ((1 - L) / L)) ∧
      lam = (1 - L) / C ∧
      (-u11 + lam * u12) / u1 * ((C + w * (1 - L)) / (1 + w * lam)) = 1 - p - q := by
  intro u1 u2 u11 u12 u22 w lam
  have hx : 0 < 1 - L := by linarith
  set P := C ^ p with hP
  set Q := (1 - L) ^ q with hQ
  have hP0 : 0 < P := Real.rpow_pos_of_pos hC p
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hx q
  have e1 : C ^ (p - 1) = P / C := Real.rpow_sub_one hC.ne' p
  have e2 : C ^ (p - 2) = P / C ^ 2 := by
    rw [Real.rpow_sub hC, Real.rpow_two]
  have e3 : (1 - L) ^ (q - 1) = Q / (1 - L) := Real.rpow_sub_one hx.ne' q
  have e4 : (1 - L) ^ (q - 2) = Q / (1 - L) ^ 2 := by
    rw [Real.rpow_sub hx, Real.rpow_two]
  have hu1 : u1 = κ * p * P * Q / C := by simp only [u1, e1]; ring
  have hu2 : u2 = -(κ * q * P * Q / (1 - L)) := by simp only [u2, e3]; ring
  have hu11 : u11 = κ * p * (p - 1) * P * Q / C ^ 2 := by simp only [u11, e2]; ring
  have hu12 : u12 = -(κ * p * q * P * Q / (C * (1 - L))) := by
    simp only [u12, e1, e3]; field_simp
  have hu22 : u22 = κ * q * (q - 1) * P * Q / (1 - L) ^ 2 := by simp only [u22, e4]; ring
  have hx' := hx.ne'
  have hC' := hC.ne'
  have hw : w = q * C / (p * (1 - L)) := by
    simp only [w, hu1, hu2]; field_simp
  have hlam : lam = (1 - L) / C := by
    simp only [lam, hu1, hu2, hu11, hu12, hu22]
    have hk : κ * κ * p * q * P * P * Q * Q ≠ 0 := by positivity
    field_simp
    ring
  have hD : u22 * u11 - u12 ^ 2 =
      κ ^ 2 * p * q * (1 - p - q) * P ^ 2 * Q ^ 2 / (C ^ 2 * (1 - L) ^ 2) := by
    rw [hu22, hu11, hu12]; field_simp; ring
  have hP' := hP0.ne'
  have hQ' := hQ0.ne'
  refine ⟨?_, hlam, ?_⟩
  · rw [hD, hw, hu1, hu11]
    have hL' := hL0.ne'
    field_simp
    ring
  · rw [hlam, hw, hu1, hu11, hu12]
    have h1 : 1 + q * C / (p * (1 - L)) * ((1 - L) / C) = (p + q) / p := by field_simp
    have h2 : C + q * C / (p * (1 - L)) * (1 - L) = C * (p + q) / p := by field_simp
    rw [h1, h2]
    field_simp
    ring

/-- HM, (1.49a), p. 42: the KPR form `((C(1 − L)^θ)^{1−η} − 1)/(1 − η)` is the power utility
`κC^p(1 − L)^q + d` with `κ = 1/(1 − η)`, `p = 1 − η`, `q = θ(1 − η)`, `d = −1/(1 − η)`. -/
theorem eq_1_49a_form {η θ C L : ℝ} (hC : 0 < C) (hL : L < 1) :
    ((C * (1 - L) ^ θ) ^ (1 - η) - 1) / (1 - η) =
      pwU (1 / (1 - η)) (1 - η) (θ * (1 - η)) (-1 / (1 - η)) C L := by
  have hx : 0 < 1 - L := by linarith
  unfold pwU
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
  ring

/-- HM, (1.49b), p. 43: `((C^γ(1 − L)^{1−γ})^{1−η} − 1)/(1 − η)` is the power utility with
`κ = 1/(1 − η)`, `p = γ(1 − η)`, `q = (1 − γ)(1 − η)`, `d = −1/(1 − η)`. -/
theorem eq_1_49b_form {η γ C L : ℝ} (hC : 0 < C) (hL : L < 1) :
    ((C ^ γ * (1 - L) ^ (1 - γ)) ^ (1 - η) - 1) / (1 - η) =
      pwU (1 / (1 - η)) (γ * (1 - η)) ((1 - γ) * (1 - η)) (-1 / (1 - η)) C L := by
  have hx : 0 < 1 - L := by linarith
  unfold pwU
  rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hC.le]
  ring

/-- HM, (1.50a) and (1.52a), p. 43: for (1.49a) (`p = 1 − η`, `q = θ(1 − η)`), the Frisch
elasticity `(1 − p)/(1 − p − q) · (1 − L)/L` is `(1 − L)/L · η/(η − θ(1 − η))` and Swanson's
`R = 1 − p − q = η − θ(1 − η)`. -/
theorem eq_1_50a_1_52a {η θ L : ℝ} :
    (1 - (1 - η)) / (1 - (1 - η) - θ * (1 - η)) * ((1 - L) / L) =
        (1 - L) / L * (η / (η - θ * (1 - η))) ∧
      1 - (1 - η) - θ * (1 - η) = η - θ * (1 - η) := by
  constructor <;> ring

/-- HM, (1.50b) and (1.52b), p. 43: for (1.49b) (`p = γ(1 − η)`, `q = (1 − γ)(1 − η)`), the
Frisch elasticity is `(1 − L)/L · (1 − γ(1 − η))/η` and Swanson's `R = η`. -/
theorem eq_1_50b_1_52b {η γ L : ℝ} :
    (1 - γ * (1 - η)) / (1 - γ * (1 - η) - (1 - γ) * (1 - η)) * ((1 - L) / L) =
        (1 - L) / L * ((1 - γ * (1 - η)) / η) ∧
      1 - γ * (1 - η) - (1 - γ) * (1 - η) = η := by
  constructor <;> ring

/-- HM, p. 36 (and footnote 38, p. 61): **concavity of (1.49a).** For `θ > 0`, `η ≠ 1`,
`C > 0`, `L < 1`, the second partial derivatives of (1.49a) satisfy `u₁₁ < 0` iff `η > 0`, and
`u₁₁u₂₂ − u₁₂² > 0` iff `η > θ/(1 + θ)` (the book's restriction for strict concavity). -/
theorem eq_1_49a_concave {η θ C L : ℝ} (hθ : 0 < θ) (hη : η ≠ 1) (hC : 0 < C) (hL : L < 1) :
    let κ := 1 / (1 - η)
    let p := 1 - η
    let q := θ * (1 - η)
    let u11 := κ * p * (p - 1) * C ^ (p - 2) * (1 - L) ^ q
    let u12 := -(κ * p * q * C ^ (p - 1) * (1 - L) ^ (q - 1))
    let u22 := κ * q * (q - 1) * C ^ p * (1 - L) ^ (q - 2)
    (u11 < 0 ↔ 0 < η) ∧ (0 < u11 * u22 - u12 ^ 2 ↔ θ / (1 + θ) < η) := by
  intro κ p q u11 u12 u22
  have hx : 0 < 1 - L := by linarith
  have h1η : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hP0 : 0 < C ^ p := Real.rpow_pos_of_pos hC p
  have hQ0 : 0 < (1 - L) ^ q := Real.rpow_pos_of_pos hx q
  have e1 : C ^ (p - 1) = C ^ p / C := Real.rpow_sub_one hC.ne' p
  have e2 : C ^ (p - 2) = C ^ p / C ^ 2 := by rw [Real.rpow_sub hC, Real.rpow_two]
  have e3 : (1 - L) ^ (q - 1) = (1 - L) ^ q / (1 - L) := Real.rpow_sub_one hx.ne' q
  have e4 : (1 - L) ^ (q - 2) = (1 - L) ^ q / (1 - L) ^ 2 := by
    rw [Real.rpow_sub hx, Real.rpow_two]
  simp only [u11, u12, u22, e1, e2, e3, e4]
  generalize C ^ p = P at hP0 ⊢
  generalize (1 - L) ^ q = Q at hQ0 ⊢
  simp only [κ, p, q]
  have hC' := hC.ne'
  have hx' := hx.ne'
  have hu11 : 1 / (1 - η) * (1 - η) * (1 - η - 1) * (P / C ^ 2) * Q = -η * (P * Q / C ^ 2) := by
    field_simp; ring
  have hdet : 1 / (1 - η) * (1 - η) * (1 - η - 1) * (P / C ^ 2) * Q *
      (1 / (1 - η) * (θ * (1 - η)) * (θ * (1 - η) - 1) * P * (Q / (1 - L) ^ 2)) -
      (-(1 / (1 - η) * (1 - η) * (θ * (1 - η)) * (P / C) * (Q / (1 - L)))) ^ 2 =
      θ * (η * (1 + θ) - θ) * (P * Q / (C * (1 - L))) ^ 2 := by
    field_simp; ring
  rw [hdet, hu11]
  have hPQ : 0 < (P * Q / (C * (1 - L))) ^ 2 := by positivity
  have hPQ' : 0 < P * Q / C ^ 2 := by positivity
  refine ⟨⟨fun h => ?_, fun h => by nlinarith⟩, ?_⟩
  · by_contra h'
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    constructor <;> intro h
    · have h1 : 0 < θ * (η * (1 + θ) - θ) := pos_of_mul_pos_left h hPQ.le
      have h2 : 0 < η * (1 + θ) - θ := pos_of_mul_pos_right h1 hθ.le
      linarith
    · have : 0 < η * (1 + θ) - θ := by linarith
      positivity

/-- GHH utility `(C − ν₀L^{1+ν₁}/(1 + ν₁))^{1−η}/(1 − η)` (HM, (1.49c), p. 43). -/
noncomputable def ghhU (η ν₀ ν₁ C L : ℝ) : ℝ :=
  (C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) ^ (1 - η) / (1 - η)

/-- HM, (1.49c): **partial derivatives of GHH utility.** With `X = C − ν₀L^{1+ν₁}/(1 + ν₁) > 0`,
`L > 0`, `ν₁ ≠ −1`, `η ≠ 1`: `u₁ = X^{−η}`, `u₂ = −ν₀L^{ν₁}X^{−η}`, `u₁₁ = −ηX^{−η−1}`,
`u₁₂ = ην₀L^{ν₁}X^{−η−1}`, `u₂₂ = −ν₀ν₁L^{ν₁−1}X^{−η} − ην₀²L^{2ν₁}X^{−η−1}`. -/
theorem ghh_partials {η ν₀ ν₁ C L : ℝ} (hη : η ≠ 1) (hν : 1 + ν₁ ≠ 0) (hL : 0 < L)
    (hX : 0 < C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) :
    let X := C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)
    HasDerivAt (fun x => ghhU η ν₀ ν₁ x L) (X ^ (-η)) C ∧
    HasDerivAt (fun y => ghhU η ν₀ ν₁ C y) (-(ν₀ * L ^ ν₁ * X ^ (-η))) L ∧
    HasDerivAt (fun x => (x - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) ^ (-η)) (-η * X ^ (-η - 1)) C ∧
    HasDerivAt (fun y => (C - ν₀ / (1 + ν₁) * y ^ (1 + ν₁)) ^ (-η))
      (η * ν₀ * L ^ ν₁ * X ^ (-η - 1)) L ∧
    HasDerivAt (fun y => -(ν₀ * y ^ ν₁ * (C - ν₀ / (1 + ν₁) * y ^ (1 + ν₁)) ^ (-η)))
      (-(ν₀ * ν₁ * L ^ (ν₁ - 1) * X ^ (-η)) - η * ν₀ ^ 2 * L ^ (2 * ν₁) * X ^ (-η - 1)) L := by
  intro X
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hXL : HasDerivAt (fun y => C - ν₀ / (1 + ν₁) * y ^ (1 + ν₁)) (-(ν₀ * L ^ ν₁)) L := by
    have := ((Real.hasDerivAt_rpow_const (p := 1 + ν₁) (Or.inl hL.ne')).const_mul
      (ν₀ / (1 + ν₁))).const_sub C
    convert this using 1
    rw [show 1 + ν₁ - 1 = ν₁ by ring]; field_simp
  have hXC : HasDerivAt (fun x => x - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) 1 C := by
    simpa using (hasDerivAt_id C).sub_const (ν₀ / (1 + ν₁) * L ^ (1 + ν₁))
  have hL2 : L ^ (2 * ν₁) = L ^ ν₁ * L ^ ν₁ := by rw [two_mul, Real.rpow_add hL]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ghhU
    convert (hXC.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η) using 1
    rw [show 1 - η - 1 = -η by ring, one_mul, mul_div_cancel_left₀ _ hx]
  · unfold ghhU
    convert (hXL.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η) using 1
    simp only [X]
    rw [show 1 - η - 1 = -η by ring]
    field_simp
  · convert hXC.rpow_const (p := -η) (Or.inl hX.ne') using 1; ring
  · convert hXL.rpow_const (p := -η) (Or.inl hX.ne') using 1; ring
  · have h1 := (Real.hasDerivAt_rpow_const (p := ν₁) (Or.inl hL.ne')).const_mul ν₀
    have h2 := hXL.rpow_const (p := -η) (Or.inl hX.ne')
    convert (h1.mul h2).neg using 1
    rw [hL2]; ring

/-- HM, (1.50c), p. 43: for GHH utility the Frisch elasticity is `1/ν₁`. -/
theorem eq_1_50c {η ν₀ ν₁ X L : ℝ} (hη : 0 < η) (hν₀ : 0 < ν₀) (hν₁ : 0 < ν₁) (hX : 0 < X)
    (hL : 0 < L) :
    let u1 := X ^ (-η)
    let u2 := -(ν₀ * L ^ ν₁ * X ^ (-η))
    let u11 := -η * X ^ (-η - 1)
    let u12 := η * ν₀ * L ^ ν₁ * X ^ (-η - 1)
    let u22 := -(ν₀ * ν₁ * L ^ (ν₁ - 1) * X ^ (-η)) - η * ν₀ ^ 2 * L ^ (2 * ν₁) * X ^ (-η - 1)
    (-(u1 * u11) / (u22 * u11 - u12 ^ 2) * ((-u2 / u1) / L)) = 1 / ν₁ := by
  intro u1 u2 u11 u12 u22
  have hP0 : 0 < X ^ (-η) := Real.rpow_pos_of_pos hX _
  have hM0 : 0 < L ^ ν₁ := Real.rpow_pos_of_pos hL _
  have e1 : X ^ (-η - 1) = X ^ (-η) / X := Real.rpow_sub_one hX.ne' _
  have e2 : L ^ (ν₁ - 1) = L ^ ν₁ / L := Real.rpow_sub_one hL.ne' _
  have e3 : L ^ (2 * ν₁) = L ^ ν₁ * L ^ ν₁ := by rw [two_mul, Real.rpow_add hL]
  have hD : u22 * u11 - u12 ^ 2 = η * ν₀ * ν₁ * L ^ ν₁ * (X ^ (-η)) ^ 2 / (L * X) := by
    simp only [u11, u12, u22, e1, e2, e3]
    field_simp
    ring
  rw [hD]
  simp only [u1, u2, u11, e1]
  generalize X ^ (-η) = P at hP0 ⊢
  generalize L ^ ν₁ = M at hM0 ⊢
  have hX' := hX.ne'
  have hL' := hL.ne'
  have hP' := hP0.ne'
  have hM' := hM0.ne'
  have hη' := hη.ne'
  have hν₀' := hν₀.ne'
  have hν₁' := hν₁.ne'
  field_simp

/-- HM, Problem 1.2, part 2, p. 75: **Swanson's consumption-only risk aversion for GHH utility.**
At the GHH partials, `λ = (u₁u₁₂ − u₂u₁₁)/(u₁u₂₂ − u₂u₁₂) = 0`, and
`R(C) = (−u₁₁ + λu₁₂)/u₁ · C/(1 + wλ) = ηC/X` with `X = C − ν₀L^{1+ν₁}/(1 + ν₁)`. -/
theorem ghh_swanson {η ν₀ ν₁ X L C : ℝ} (hX : 0 < X) :
    let u1 := X ^ (-η)
    let u2 := -(ν₀ * L ^ ν₁ * X ^ (-η))
    let u11 := -η * X ^ (-η - 1)
    let u12 := η * ν₀ * L ^ ν₁ * X ^ (-η - 1)
    let u22 := -(ν₀ * ν₁ * L ^ (ν₁ - 1) * X ^ (-η)) - η * ν₀ ^ 2 * L ^ (2 * ν₁) * X ^ (-η - 1)
    let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
    lam = 0 ∧ (-u11 + lam * u12) / u1 * (C / (1 + (-u2 / u1) * lam)) = η * C / X := by
  intro u1 u2 u11 u12 u22 lam
  have hP0 : 0 < X ^ (-η) := Real.rpow_pos_of_pos hX _
  have e1 : X ^ (-η - 1) = X ^ (-η) / X := Real.rpow_sub_one hX.ne' _
  have hlam : lam = 0 := by
    simp only [lam, u1, u2, u11, u12]
    rw [div_eq_zero_iff]; left; ring
  refine ⟨hlam, ?_⟩
  rw [hlam]
  simp only [u1, u11, e1, zero_mul, add_zero, mul_zero, div_one]
  have := hX.ne'
  field_simp

/-! ### Separable utility (1.49d) -/

/-- Separable utility `C^{1−η}/(1 − η) + γ₀(1 − L)^{1−γ₁}/(1 − γ₁)` (HM, (1.49d), p. 43). -/
noncomputable def sepU (η γ₀ γ₁ C L : ℝ) : ℝ :=
  C ^ (1 - η) / (1 - η) + γ₀ * (1 - L) ^ (1 - γ₁) / (1 - γ₁)

/-- HM, (1.49d): **partial derivatives of separable utility.** For `C > 0`, `L < 1`, `η ≠ 1`,
`γ₁ ≠ 1`: `u₁ = C^{−η}`, `u₂ = −γ₀(1 − L)^{−γ₁}`, `u₁₁ = −ηC^{−η−1}`, `u₁₂ = 0`,
`u₂₂ = −γ₀γ₁(1 − L)^{−γ₁−1}`. -/
theorem sep_partials {η γ₀ γ₁ C L : ℝ} (hη : η ≠ 1) (hγ : γ₁ ≠ 1) (hC : 0 < C) (hL : L < 1) :
    HasDerivAt (fun x => sepU η γ₀ γ₁ x L) (C ^ (-η)) C ∧
    HasDerivAt (fun y => sepU η γ₀ γ₁ C y) (-(γ₀ * (1 - L) ^ (-γ₁))) L ∧
    HasDerivAt (fun x => x ^ (-η)) (-η * C ^ (-η - 1)) C ∧
    HasDerivAt (fun _ : ℝ => C ^ (-η)) 0 L ∧
    HasDerivAt (fun y => -(γ₀ * (1 - y) ^ (-γ₁))) (-(γ₀ * γ₁ * (1 - L) ^ (-γ₁ - 1))) L := by
  have hx : 0 < 1 - L := by linarith
  have h1η : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h1γ : (1 : ℝ) - γ₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have hl : HasDerivAt (fun y : ℝ => 1 - y) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub 1
  refine ⟨?_, ?_, Real.hasDerivAt_rpow_const (Or.inl hC.ne'), hasDerivAt_const _ _, ?_⟩
  · unfold sepU
    convert ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).div_const
      (1 - η)).add_const (γ₀ * (1 - L) ^ (1 - γ₁) / (1 - γ₁)) using 1
    rw [show 1 - η - 1 = -η by ring]; field_simp
  · unfold sepU
    convert (((hl.rpow_const (p := 1 - γ₁) (Or.inl hx.ne')).const_mul γ₀).div_const
      (1 - γ₁)).const_add (C ^ (1 - η) / (1 - η)) using 1
    rw [show 1 - γ₁ - 1 = -γ₁ by ring]; field_simp
  · convert ((hl.rpow_const (p := -γ₁) (Or.inl hx.ne')).const_mul γ₀).neg using 1
    ring

/-- HM, (1.50d), p. 43: for separable utility (1.49d) the Frisch elasticity is
`(1 − L)/L · 1/γ₁` (`u₁₂ = 0`). -/
theorem eq_1_50d {η γ₀ γ₁ C L : ℝ} (hη : 0 < η) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hC : 0 < C)
    (hL0 : 0 < L) (hL1 : L < 1) :
    let u1 := C ^ (-η)
    let u2 := -(γ₀ * (1 - L) ^ (-γ₁))
    let u11 := -η * C ^ (-η - 1)
    let u22 := -(γ₀ * γ₁ * (1 - L) ^ (-γ₁ - 1))
    (-(u1 * u11) / (u22 * u11 - 0 ^ 2) * ((-u2 / u1) / L)) = (1 - L) / L * (1 / γ₁) := by
  intro u1 u2 u11 u22
  have hx : 0 < 1 - L := by linarith
  have hP : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hQ : 0 < (1 - L) ^ (-γ₁) := Real.rpow_pos_of_pos hx _
  have e1 : C ^ (-η - 1) = C ^ (-η) / C := Real.rpow_sub_one hC.ne' _
  have e2 : (1 - L) ^ (-γ₁ - 1) = (1 - L) ^ (-γ₁) / (1 - L) := Real.rpow_sub_one hx.ne' _
  simp only [u1, u2, u11, u22, e1, e2]
  have := hC.ne'
  have := hx.ne'
  have := hL0.ne'
  have hk : η * γ₀ * γ₁ * C ^ (-η) * (1 - L) ^ (-γ₁) ≠ 0 := by positivity
  field_simp
  ring

/-- HM, Problem 1.2, part 1, p. 75: **Swanson's risk aversion (1.51) for separable utility
(1.49d).** At the partials of (1.49d), `λ = η(1 − L)/(γ₁C)` and
`R(C, L) = ηγ₁(1 + s)/(γ₁ + ηs)` with `s = w(1 − L)/C = γ₀(1 − L)^{1−γ₁}C^{η−1}`; `R = η` only
in the limit `s → 0`. -/
theorem sep_swanson {η γ₀ γ₁ C L : ℝ} (hη : 0 < η) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hC : 0 < C)
    (hL1 : L < 1) :
    let u1 := C ^ (-η)
    let u2 := -(γ₀ * (1 - L) ^ (-γ₁))
    let u11 := -η * C ^ (-η - 1)
    let u12 := (0 : ℝ)
    let u22 := -(γ₀ * γ₁ * (1 - L) ^ (-γ₁ - 1))
    let w := -u2 / u1
    let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
    let s := w * (1 - L) / C
    lam = η * (1 - L) / (γ₁ * C) ∧
      s = γ₀ * (1 - L) ^ (1 - γ₁) * C ^ (η - 1) ∧
      (-u11 + lam * u12) / u1 * ((C + w * (1 - L)) / (1 + w * lam)) =
        η * γ₁ * (1 + s) / (γ₁ + η * s) := by
  intro u1 u2 u11 u12 u22 w lam s
  have hx : 0 < 1 - L := by linarith
  have hP : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hQ : 0 < (1 - L) ^ (-γ₁) := Real.rpow_pos_of_pos hx _
  have e1 : C ^ (-η - 1) = C ^ (-η) / C := Real.rpow_sub_one hC.ne' _
  have e2 : (1 - L) ^ (-γ₁ - 1) = (1 - L) ^ (-γ₁) / (1 - L) := Real.rpow_sub_one hx.ne' _
  have hC' := hC.ne'
  have hx' := hx.ne'
  have hw : w = γ₀ * (1 - L) ^ (-γ₁) / C ^ (-η) := by simp only [w, u2, u1]; ring
  have hlam : lam = η * (1 - L) / (γ₁ * C) := by
    simp only [lam, u1, u2, u11, u12, u22, e1, e2]
    have hk : γ₀ * γ₁ * C ^ (-η) * (1 - L) ^ (-γ₁) ≠ 0 := by positivity
    field_simp
    ring
  have hs : s = γ₀ * (1 - L) ^ (1 - γ₁) * C ^ (η - 1) := by
    simp only [s, hw]
    rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le, Real.rpow_neg hC.le,
      Real.rpow_sub_one hC']
    field_simp
  refine ⟨hlam, hs, ?_⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hws : w = s * C / (1 - L) := by simp only [s]; field_simp
  rw [hlam, hws]
  simp only [u11, u1, u12, e1, mul_zero, add_zero]
  have hk : 0 < γ₁ + η * s := by positivity
  have h1 : 1 + s * C / (1 - L) * (η * (1 - L) / (γ₁ * C)) = (γ₁ + η * s) / γ₁ := by
    field_simp
  have h2 : C + s * C / (1 - L) * (1 - L) = C * (1 + s) := by field_simp
  rw [h1, h2]
  field_simp

end HM.BasicModels
