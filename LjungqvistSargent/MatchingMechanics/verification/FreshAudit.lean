import LSSearchMatchingLotteries.Matching
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.MonotoneConvergence
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The fundamental surplus

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.2.1-30.2.5,
pp. 1271-1277.

Discrete time, `β = 1/(1 + r)` (stated as `β(1 + r) = 1`), separation rate `s`, value of leisure
`z`, vacancy cost `c`, worker bargaining weight `φ`, vacancy-filling probability `q(θ)` with
constant elasticity `α = −q′(θ)θ/q(θ)`. The Cobb–Douglas `q(θ) = Aθ^{−α}` is Chapter 29's `cdq`.

* (30.2.1), the template: whenever the equilibrium equation has the form `y − x = K·H(θ)` with
  `H′ ≠ 0`, the implicit function theorem gives a differentiable local tightness function `θ(y)`
  (`eq_30_2_1`), any differentiable solution has the derivative `1/(KH′)` (`fs_implicit_unique`),
  and `η_{θ,y} = Υ·y/(y − x)` with `Υ = H/(θH′)`.
* §30.2.1: `du/dθ = −(1 − α)uq/(s + θq)` and `η_{u,θ} = −(1 − α)(1 − u)` (`fs_du_dtheta`).
* §30.2.2: (30.2.2)-(30.2.4), `Υ_Nash = ((r + s) + φθq)/(α(r + s) + φθq)` (`eq_30_2_4`), with
  the Cobb–Douglas instance (`eq_30_2_4_cd`).
* §30.2.3: `1 ≤ Υ_Nash ≤ 1/α`, and `Υ_Nash − 1 ≤ (1 − α)(r + s)/(φθq)`
  (`fs_upsilon_bounds`, `fs_upsilon_shimer`).
* §30.2.4: (30.2.5)-(30.2.7) and the footnote-4 Bellman system, which has a unique solution
  (`eq_30_2_5`, `fs_fn4_annuity`, `fs_fn4_unique`, `eq_30_2_7`, `fs_fn5`).
* §30.2.5: the annuitised match surplus fraction is the fundamental surplus fraction times
  `(r + s)/(r + s + φθq)`, so a small fundamental surplus fraction forces a small match surplus but
  not conversely (`fs_match_surplus_fraction`, `fs_match_surplus_not_conversely`).
-/

namespace LS.MatchingMechanics

open Filter Topology LS.SearchMatchingLotteries

/-- With `A > 0`, `α > 0`, for every `Q > 0` there is exactly one `θ > 0` with `Aθ^{−α} = Q`. -/
theorem fs_cdq_existsUnique {A α Q : ℝ} (hA : 0 < A) (hα : 0 < α) (hQ : 0 < Q) :
    ∃! θ, 0 < θ ∧ cdq A α θ = Q := by
  have hK : 0 < A / Q := div_pos hA hQ
  refine ⟨(A / Q) ^ α⁻¹, ⟨Real.rpow_pos_of_pos hK _, ?_⟩, ?_⟩
  · simp only [cdq]
    rw [Real.rpow_neg (Real.rpow_pos_of_pos hK _).le, Real.rpow_inv_rpow hK.le hα.ne']
    field_simp
  · rintro θ ⟨hθ, h⟩
    simp only [cdq] at h
    rw [Real.rpow_neg hθ.le] at h
    have hθα : θ ^ α = A / Q := by
      have hp := Real.rpow_pos_of_pos hθ α
      field_simp at h ⊢
      linarith
    rw [← hθα, Real.rpow_rpow_inv hθ.le hα.ne']

/-- The Cobb–Douglas `q(θ) = Aθ^{−α}` has a strict derivative at every `θ > 0`, with
`−q′(θ)θ/q(θ) = α` (LS, (29.3.1), as used throughout §30.2). -/
theorem fs_cdq_strict {A α θ : ℝ} (hA : 0 < A) (hθ : 0 < θ) :
    HasStrictDerivAt (cdq A α) (A * (-α * θ ^ (-α - 1))) θ ∧
    -(A * (-α * θ ^ (-α - 1))) * θ / cdq A α θ = α ∧ 0 < cdq A α θ := by
  refine ⟨(Real.hasStrictDerivAt_rpow_const_of_ne hθ.ne' (-α)).const_mul A,
    (eq_29_3_1 (u := 1) (v := 1) hA one_pos one_pos hθ).2.2.2.2, ?_⟩
  exact mul_pos hA (Real.rpow_pos_of_pos hθ _)

/-- LS, (30.2.1), p. 1271: the template for every variety of matching model. Suppose the
equilibrium equation reads `y − x = K·H(θ)` with `H` strictly differentiable at `θ₀`, `KH′ ≠ 0`
and `y₀ − x = K·H(θ₀) ≠ 0`. Then there is a tightness function `θ(y)` with `θ(y₀) = θ₀` that
solves the equation for all `y` near `y₀`, is differentiable at `y₀` with derivative
`1/(KH′(θ₀))`, and whose elasticity factors as `η_{θ,y} = Υ·y₀/(y₀ − x)` with
`Υ = H(θ₀)/(θ₀H′(θ₀))`. -/
theorem eq_30_2_1 {H : ℝ → ℝ} {H' K x y₀ θ₀ : ℝ} (hH : HasStrictDerivAt H H' θ₀)
    (hK : K ≠ 0) (hH' : H' ≠ 0) (hθ : θ₀ ≠ 0) (heq : y₀ - x = K * H θ₀) (hyx : y₀ - x ≠ 0) :
    ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧ (∀ᶠ y in 𝓝 y₀, y - x = K * H (θf y)) ∧
      HasDerivAt θf (K * H')⁻¹ y₀ ∧
      (K * H')⁻¹ * y₀ / θ₀ = H θ₀ / (θ₀ * H') * (y₀ / (y₀ - x)) := by
  set Y : ℝ → ℝ := fun θ ↦ x + K * H θ with hYdef
  have hY : HasStrictDerivAt Y (K * H') θ₀ := (hH.const_mul K).const_add x
  have hKH : K * H' ≠ 0 := mul_ne_zero hK hH'
  have hY0 : Y θ₀ = y₀ := by simp only [hYdef]; linarith
  have hH0 : H θ₀ ≠ 0 := by
    intro h; apply hyx; rw [heq, h, mul_zero]
  refine ⟨hY.localInverse Y (K * H') θ₀ hKH, ?_, ?_, ?_, ?_⟩
  · have := (hY.eventually_left_inverse hKH).self_of_nhds
    rwa [hY0] at this
  · have := hY.eventually_right_inverse hKH
    rw [hY0] at this
    filter_upwards [this] with y hy
    simp only [hYdef] at hy
    linarith
  · have := (hY.to_localInverse hKH).hasDerivAt
    rwa [hY0] at this
  · rw [heq]
    field_simp

/-- LS, (30.2.3), p. 1272, "implicit differentiation": if `θf` is differentiable at `y₀` with
`θf(y₀) = θ₀` and `y − x = K·H(θf(y))` near `y₀`, its derivative is `1/(KH′(θ₀))`. -/
theorem fs_implicit_unique {H θf : ℝ → ℝ} {H' K x y₀ θ₀ d : ℝ} (hH : HasDerivAt H H' θ₀)
    (hθf : HasDerivAt θf d y₀) (h0 : θf y₀ = θ₀)
    (heq : ∀ᶠ y in 𝓝 y₀, y - x = K * H (θf y)) : d = (K * H')⁻¹ := by
  have hH2 : HasDerivAt H H' (θf y₀) := by rwa [h0]
  have h1 : HasDerivAt (fun y ↦ x + K * H (θf y)) (K * (H' * d)) y₀ :=
    ((hH2.comp y₀ hθf).const_mul K).const_add x
  have h2 : HasDerivAt (fun y ↦ x + K * H (θf y)) 1 y₀ := by
    refine (hasDerivAt_id y₀).congr_of_eventuallyEq ?_
    filter_upwards [heq] with y hy
    simp only [id]
    linarith
  have := h1.unique h2
  exact eq_inv_of_mul_eq_one_right (by linear_combination this)

/-- LS, §30.2.1, p. 1272: steady-state unemployment `u(θ) = s/(s + θq(θ))` has
`du/dθ = −s[q + θq′]/(s + θq)² = −(1 − α)uq/(s + θq)`, and its elasticity is
`η_{u,θ} = −(1 − α)(1 − u)` when `−q′θ/q = α`. -/
theorem fs_du_dtheta {q : ℝ → ℝ} {q' s α θ : ℝ} (hq : HasDerivAt q q' θ) (hs : 0 < s)
    (hθ : 0 < θ) (hq0 : 0 < q θ) (hel : -q' * θ / q θ = α) :
    HasDerivAt (fun t ↦ s / (s + t * q t)) (-(s * (q θ + θ * q')) / (s + θ * q θ) ^ 2) θ ∧
    -(s * (q θ + θ * q')) / (s + θ * q θ) ^ 2 =
      -(1 - α) * (s / (s + θ * q θ)) * q θ / (s + θ * q θ) ∧
    -(s * (q θ + θ * q')) / (s + θ * q θ) ^ 2 * θ / (s / (s + θ * q θ)) =
      -(1 - α) * (1 - s / (s + θ * q θ)) := by
  have hd : 0 < s + θ * q θ := by positivity
  have hq' : q' = -α * q θ / θ := by
    rw [← hel]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t ↦ s + t * q t) (1 * q θ + θ * q') θ :=
      ((hasDerivAt_id θ).mul hq).const_add s
    have := (hasDerivAt_const θ s).div h1 hd.ne'
    convert this using 1
    ring
  · rw [hq']; field_simp; ring
  · rw [hq']; field_simp; ring

/-- The Nash-bargaining right side `H(θ) = (r + s)/q(θ) + φθ` of (30.2.2) has the strict
derivative `α(r + s)/(θq(θ)) + φ` when `−q′θ/q = α`. -/
theorem fs_nash_H {q : ℝ → ℝ} {q' r s φ α θ : ℝ} (hq : HasStrictDerivAt q q' θ)
    (hθ : 0 < θ) (hq0 : 0 < q θ) (hel : -q' * θ / q θ = α) :
    HasStrictDerivAt (fun t ↦ (r + s) / q t + φ * t) (α * (r + s) / (θ * q θ) + φ) θ := by
  have hq' : q' = -α * q θ / θ := by rw [← hel]; field_simp
  have h1 := ((hasStrictDerivAt_const θ (r + s)).div hq hq0.ne').add
    ((hasStrictDerivAt_id θ).const_mul φ)
  convert h1 using 1
  · funext t; simp only [Pi.add_apply, Pi.div_apply, id]
  · rw [hq']; field_simp; ring

/-- LS, (30.2.2)-(30.2.4), pp. 1272-1273: with Nash bargaining, the equilibrium equation
`(1 − φ)(y − z)/c = (r + s)/q(θ) + φθ` has, near any solution `θ₀ > 0`, a differentiable
solution `θ(y)` with `dθ/dy = Υ_Nash θ/(y − z)` and
`η_{θ,y} = Υ_Nash·y/(y − z)`, `Υ_Nash = ((r + s) + φθq)/(α(r + s) + φθq)`. -/
theorem eq_30_2_4 {q : ℝ → ℝ} {q' r s φ α c y₀ z θ₀ : ℝ} (hq : HasStrictDerivAt q q' θ₀)
    (hθ : 0 < θ₀) (hq0 : 0 < q θ₀) (hel : -q' * θ₀ / q θ₀ = α) (hα : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c)
    (h2 : (1 - φ) / c * (y₀ - z) = (r + s) / q θ₀ + φ * θ₀) :
    ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧
      (∀ᶠ y in 𝓝 y₀, (1 - φ) / c * (y - z) = (r + s) / q (θf y) + φ * θf y) ∧
      HasDerivAt θf ((r + s + φ * θ₀ * q θ₀) / (α * (r + s) + φ * θ₀ * q θ₀) *
        (θ₀ / (y₀ - z))) y₀ ∧
      (r + s + φ * θ₀ * q θ₀) / (α * (r + s) + φ * θ₀ * q θ₀) * (θ₀ / (y₀ - z)) * y₀ / θ₀ =
        (r + s + φ * θ₀ * q θ₀) / (α * (r + s) + φ * θ₀ * q θ₀) * (y₀ / (y₀ - z)) := by
  have h1φ : 0 < 1 - φ := by linarith
  set H : ℝ → ℝ := fun t ↦ (r + s) / q t + φ * t with hHdef
  have hH := fs_nash_H (r := r) (s := s) (φ := φ) hq hθ hq0 hel
  have hHpos : 0 < α * (r + s) / (θ₀ * q θ₀) + φ := by positivity
  have hH0 : 0 < H θ₀ := by simp only [hHdef]; positivity
  have heq : y₀ - z = c / (1 - φ) * H θ₀ := by
    simp only [hHdef]; rw [← h2]; field_simp
  have hyz : y₀ - z ≠ 0 := by rw [heq]; positivity
  obtain ⟨θf, h0, hev, hd, -⟩ := eq_30_2_1 hH (div_pos hc h1φ).ne' hHpos.ne' hθ.ne' heq hyz
  have hval : (c / (1 - φ) * (α * (r + s) / (θ₀ * q θ₀) + φ))⁻¹ =
      (r + s + φ * θ₀ * q θ₀) / (α * (r + s) + φ * θ₀ * q θ₀) * (θ₀ / (y₀ - z)) := by
    rw [heq]; simp only [hHdef]; field_simp
  refine ⟨θf, h0, ?_, hval ▸ hd, ?_⟩
  · filter_upwards [hev] with y hy
    rw [hy]; field_simp
  · field_simp

/-- LS, (30.2.4), p. 1273, Cobb–Douglas instance: for `q(θ) = Aθ^{−α}`, `y > z`, the unique
equilibrium tightness `θ₀ > 0` of (29.3.14) is locally a differentiable function of `y` with
elasticity `Υ_Nash·y/(y − z)`. -/
theorem eq_30_2_4_cd {A α r s φ c y₀ z : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hyz : z < y₀) :
    ∃ θ₀, 0 < θ₀ ∧ (1 - φ) / c * (y₀ - z) = (r + s) / cdq A α θ₀ + φ * θ₀ ∧
      ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧
        HasDerivAt θf ((r + s + φ * θ₀ * cdq A α θ₀) /
          (α * (r + s) + φ * θ₀ * cdq A α θ₀) * (θ₀ / (y₀ - z))) y₀ := by
  obtain ⟨θ, ⟨hθ, h14⟩, -⟩ := mp_cd_existsUnique hA hα hrs hφ0 hφ1 hc hyz
  obtain ⟨hs, hel, hq0⟩ := fs_cdq_strict (α := α) hA hθ
  have h1φ : 0 < 1 - φ := by linarith
  have h2 : (1 - φ) / c * (y₀ - z) = (r + s) / cdq A α θ + φ * θ := by
    rw [h14]; field_simp
  obtain ⟨θf, h0, -, hd, -⟩ := eq_30_2_4 hs hθ hq0 hel hα hrs hφ0 hφ1 hc h2
  exact ⟨θ, hθ, h2, θf, h0, hd⟩

/-- LS, §30.2.3, p. 1273: `1 ≤ Υ_Nash ≤ 1/α` for `0 < α ≤ 1`, `r + s > 0`, `φθq ≥ 0`; the upper
bound is attained when `φθq = 0`. -/
theorem fs_upsilon_bounds {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) :
    1 ≤ (a + b) / (α * a + b) ∧ (a + b) / (α * a + b) ≤ 1 / α ∧
    (b = 0 → (a + b) / (α * a + b) = 1 / α) := by
  have hd : 0 < α * a + b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_div_iff₀ hd hα0]; nlinarith
  · rintro rfl; rw [add_zero, add_zero]; field_simp

/-- LS, §30.2.3, p. 1273 (Shimer's critique): when the job-finding rate `θq` is large relative to
`r + s`, `Υ_Nash` is close to one: `Υ_Nash − 1 ≤ (1 − α)(r + s)/(φθq)`. -/
theorem fs_upsilon_shimer {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    (a + b) / (α * a + b) - 1 ≤ (1 - α) * a / b := by
  have hd : 0 < α * a + b := by positivity
  rw [div_sub_one hd.ne', div_le_div_iff₀ hd hb]
  have : 0 ≤ (1 - α) * a := mul_nonneg (by linarith) ha.le
  nlinarith [mul_nonneg this (mul_nonneg hα0.le ha.le)]

/-- LS, (30.2.5), p. 1274: from (29.3.8), `U = z + β[θqE + (1 − θq)U]`, and the Nash split
`E − U = φS`, the outside value is `U = z/(1 − β) + β/(1 − β)·θqφS`. -/
theorem eq_30_2_5 {β z f U E φ S : ℝ} (hβ1 : β < 1)
    (h8 : U = z + β * (f * E + (1 - f) * U)) (hN : E - U = φ * S) :
    U = z / (1 - β) + β / (1 - β) * (f * (φ * S)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [← hN]; field_simp; linear_combination h8

/-- LS, footnote 4, p. 1274: the annuity `ψ` with `∑ β^t(1 − s)^t ψ = φS` is
`ψ = (r + s)βφS` (with `β(1 + r) = 1`). -/
theorem fs_fn4_annuity {β r s ψ φS : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1) (hr : 0 < r)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (fun t : ℕ ↦ β ^ t * (1 - s) ^ t * ψ) φS ↔ ψ = (r + s) * β * φS := by
  have hb0 : 0 ≤ β * (1 - s) := mul_nonneg hβ0.le (by linarith)
  have hβ1 : β < 1 := by nlinarith
  have hb1 : β * (1 - s) < 1 := by nlinarith
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  have hgeo := (hasSum_geometric_of_lt_one hb0 hb1).mul_right ψ
  have hfun : (fun t : ℕ ↦ β ^ t * (1 - s) ^ t * ψ) = fun t ↦ (β * (1 - s)) ^ t * ψ := by
    funext t; rw [mul_pow]
  rw [hfun]
  have hpos : 0 < β * (r + s) := by positivity
  constructor
  · intro h
    have := hgeo.unique h
    rw [hk] at this
    rw [← this]; field_simp
  · intro h
    convert hgeo using 1
    rw [hk, h]; field_simp

/-- LS, footnote 4 and (30.2.6), pp. 1274-1275: the Bellman system
`Ψu = β[θqΨn + (1 − θq)Ψu]`, `Ψn = ψ + β[(1 − s)Ψn + sΨu]` with `ψ = (r + s)βφS` has the
**unique** solution `Ψu = (r + s)/r · θq/(r + s + θq) · φS`, `Ψn = φS + sΨu/(r + s)`. -/
theorem fs_fn4_unique {β r s f φS Ψu Ψn : ℝ} (hβ : β * (1 + r) = 1) (hr : 0 < r)
    (hs0 : 0 ≤ s) (hf : 0 ≤ f) :
    (Ψu = β * (f * Ψn + (1 - f) * Ψu) ∧
      Ψn = (r + s) * β * φS + β * ((1 - s) * Ψn + s * Ψu)) ↔
    (Ψu = (r + s) / r * (f / (r + s + f)) * φS ∧ Ψn = φS + s * Ψu / (r + s)) := by
  have hr1 : 0 < 1 + r := by linarith
  have hβe : β = 1 / (1 + r) := by field_simp; linarith
  have hrs : 0 < r + s := by linarith
  have hd : 0 < r + s + f := by linarith
  subst hβe
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : Ψu * (r + f) = f * Ψn := by field_simp at h1; linear_combination h1
    have e2 : Ψn * (r + s) = (r + s) * φS + s * Ψu := by
      field_simp at h2; linear_combination h2
    have hn : Ψn = φS + s * Ψu / (r + s) := by field_simp; linear_combination e2
    refine ⟨?_, hn⟩
    rw [hn] at e1
    field_simp at e1 ⊢
    nlinarith [e1]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h2, h1]; field_simp; ring
    · rw [h2]; field_simp; ring

/-- LS, (30.2.5)-(30.2.7), pp. 1274-1275: with `Ψu` as in (30.2.6) and
`Ψ_extra = U − z/(1 − β) − Ψu`, `Ψ_extra = θq/(r + s)·Ψu`; all three parts of `U` are
nonnegative when `z, φS, θq ≥ 0`. -/
theorem eq_30_2_7 {β r s z f φS U : ℝ} (hβ : β * (1 + r) = 1) (hr : 0 < r) (hs0 : 0 ≤ s)
    (hf : 0 ≤ f) (hz : 0 ≤ z) (hφS : 0 ≤ φS) (hU : U = z / (1 - β) + β / (1 - β) * (f * φS)) :
    U - z / (1 - β) - (r + s) / r * (f / (r + s + f)) * φS =
      f / (r + s) * ((r + s) / r * (f / (r + s + f)) * φS) ∧
    0 ≤ z / (1 - β) ∧ 0 ≤ (r + s) / r * (f / (r + s + f)) * φS ∧
    0 ≤ f / (r + s) * ((r + s) / r * (f / (r + s + f)) * φS) := by
  have hr1 : 0 < 1 + r := by linarith
  have hβe : β = 1 / (1 + r) := by field_simp; linarith
  have hrs : 0 < r + s := by linarith
  have hd : 0 < r + s + f := by linarith
  subst hβe
  have h1β : 0 < 1 - 1 / (1 + r) := by rw [one_sub_div hr1.ne']; apply div_pos <;> linarith
  have e : 1 - 1 / (1 + r) = r / (1 + r) := by field_simp; ring
  refine ⟨?_, div_nonneg hz h1β.le, by positivity, by positivity⟩
  rw [hU, e]; field_simp; ring

/-- LS, footnote 5, p. 1276: with `φ = 0` the worker receives no part of fundamental surpluses,
`Ψu + Ψ_extra = 0` and `U = z/(1 − β)`. -/
theorem fs_fn5 {β r s z f S U : ℝ} (hU : U = z / (1 - β) + β / (1 - β) * (f * (0 * S))) :
    U = z / (1 - β) ∧ (r + s) / r * (f / (r + s + f)) * (0 * S) = 0 := by
  constructor
  · rw [hU]; ring
  · ring

/-- LS, §30.2.5, p. 1276: in the Nash-bargaining equilibrium (zero profits
`(1 − φ)S = c/(βq)` and (29.3.14)), the annuitised match surplus fraction equals the fundamental
surplus fraction times `(r + s)/(r + s + φθq)`:
`β(r + s)S/y = ((y − z)/y)·(r + s)/(r + s + φθq)`. Hence it is at most `(y − z)/y`. -/
theorem fs_match_surplus_fraction {β r s φ y z c θ q S : ℝ} (hβ0 : 0 < β) (hq : 0 < q)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hrs : 0 < r + s) (hθ : 0 ≤ θ) (hy : 0 < y) (hyz : z ≤ y)
    (hJ : (1 - φ) * S = c / (β * q)) (h14 : y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q)) :
    β * (r + s) * S / y = (y - z) / y * ((r + s) / (r + s + φ * θ * q)) ∧
    β * (r + s) * S / y ≤ (y - z) / y := by
  have h1φ : 0 < 1 - φ := by linarith
  have hd : 0 < r + s + φ * θ * q := by positivity
  have hS : S = c / (β * q * (1 - φ)) := by
    rw [eq_div_iff (by positivity)]
    have h := hJ
    rw [eq_div_iff (by positivity)] at h
    linear_combination h
  have key : β * (r + s) * S / y = (y - z) / y * ((r + s) / (r + s + φ * θ * q)) := by
    rw [h14, hS]; field_simp
  refine ⟨key, ?_⟩
  rw [key]
  have : (r + s) / (r + s + φ * θ * q) ≤ 1 := by
    rw [div_le_one hd]; nlinarith [mul_nonneg (mul_nonneg hφ0 hθ) hq.le]
  have h0 : 0 ≤ (y - z) / y := div_nonneg (by linarith) hy.le
  nlinarith

/-- LS, §30.2.5, pp. 1276-1277: small match surpluses do not imply a small fundamental surplus.
With `q(θ) = θ^{−1/2}`, `θ = 1`, `φ = 49/100`, `r = s = 1/200`, `β = 200/201`, `y = 2`, `z = 1`,
`c = 51/50`, equation (29.3.14) holds, the fundamental surplus fraction is `1/2`, but the
annuitised match surplus fraction is `1/100`. -/
theorem fs_match_surplus_not_conversely :
    let β : ℝ := 200 / 201
    let r : ℝ := 1 / 200
    let s : ℝ := 1 / 200
    let φ : ℝ := 49 / 100
    let c : ℝ := 51 / 50
    let q : ℝ := cdq 1 (1 / 2) 1
    let S : ℝ := c / (β * q * (1 - φ))
    β * (1 + r) = 1 ∧ (2 : ℝ) - 1 = (r + s + φ * 1 * q) * c / ((1 - φ) * q) ∧
      ((2 : ℝ) - 1) / 2 = 1 / 2 ∧ β * (r + s) * S / 2 = 1 / 100 := by
  intro β r s φ c q S
  have hq : q = 1 := by simp [q, cdq]
  simp only [S, hq, β, r, s, φ, c]
  norm_num

end LS.MatchingMechanics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Reconfigured matching models: fixed matching costs, sticky wages, alternating offers

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.2.6-30.2.8,
pp. 1277-1282.

Each model's equilibrium equation is put in the template form `y − x = K·H(θ)` of (30.2.1)
(`eq_30_2_1`), which yields a differentiable local tightness function and the factorisation
`η_{θ,y} = Υ·y/(y − x)`.

* §30.2.6, fixed matching cost `H` (Pissarides): (30.2.8)-(30.2.14) and the annuity
  `a = β(r + s)H` (`eq_30_2_8` … `eq_30_2_14`, `rc_annuity`); `x = z + β(r + s)H`, `Υ = Υ_Nash`.
* §30.2.7, Hall's sticky wage `ŵ`: (30.2.15); an equilibrium with `q(θ) ≤ 1` exists iff
  `ŵ ≤ y − (r + s)c`, and it is unique (`rc_sticky_exists_iff`, `rc_sticky_unique`); (30.2.16)
  with `Υ_sticky = 1/α` (`eq_30_2_16`); `ŵ = z` is Nash bargaining with `φ = 0`
  (`rc_sticky_nash`).
* §30.2.8, Hall–Milgrom alternating offers: (30.2.17)-(30.2.26). The two indifference conditions
  have the unique solution (30.2.24) (`eq_30_2_24`); footnote 8 (`rc_hm_fn8`); with Cobb–Douglas
  matching an equilibrium exists and is unique iff `z + β̃γ < y` (`rc_hm_existsUnique`);
  (30.2.26) with `x = z + β̃γ` and `Υ = 1/α` (`eq_30_2_26`). The worker's outside value drops out
  of (30.2.21) exactly when `δ = s` (`rc_hm_U_dropout`).

The book takes the barely acceptable offers `w_f`, `w_w` as given; the subgame-perfect
alternating-offer game behind them is not formalised (see the source map).
-/

namespace LS.MatchingMechanics

open Filter Topology LS.SearchMatchingLotteries

/-- LS, (30.2.8), p. 1277: `∑ β^t(1 − s)^t[y − (1 − β)U] = [y − (1 − β)U]/(1 − β(1 − s))`, so
the match surplus net of the fixed cost is `S = [y − (1 − β)U − (1 − β(1 − s))H]/(1 − β(1 − s))`.
-/
theorem eq_30_2_8 {β s y U H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (fun t : ℕ ↦ β ^ t * (1 - s) ^ t * (y - (1 - β) * U))
      ((y - (1 - β) * U) / (1 - β * (1 - s))) ∧
    (y - (1 - β) * U) / (1 - β * (1 - s)) - H =
      (y - (1 - β) * U - (1 - β * (1 - s)) * H) / (1 - β * (1 - s)) := by
  have hb0 : 0 ≤ β * (1 - s) := mul_nonneg hβ0 (by linarith)
  have hb1 : β * (1 - s) < 1 := by nlinarith
  have hd : 0 < 1 - β * (1 - s) := by linarith
  refine ⟨?_, by field_simp⟩
  have := (hasSum_geometric_of_lt_one hb0 hb1).mul_right (y - (1 - β) * U)
  convert this using 1
  · funext t; rw [mul_pow]
  · field_simp

/-- LS, (30.2.10), p. 1277: `U = z + β[θqS_w + U]` with `S_w = φS`, `S_f = (1 − φ)S` gives
`U = [z + βθq·φ/(1 − φ)·S_f]/(1 − β)`. -/
theorem eq_30_2_10 {β z f U φ S : ℝ} (hβ1 : β < 1) (hφ1 : φ < 1)
    (hU : U = z + β * (f * (φ * S) + U)) :
    U = (z + β * f * (φ / (1 - φ)) * ((1 - φ) * S)) / (1 - β) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : (1 - φ) ≠ 0 := by linarith
  field_simp
  linear_combination hU

/-- LS, (30.2.11), p. 1278: from (30.2.8)-(30.2.10), with `β(1 + r) = 1` and
`1 − β(1 − s) = β(r + s)`, `S_f = (1 − φ)(y − z − β(r + s)H)/(β(r + s) + βθqφ)`. -/
theorem eq_30_2_11 {β r s y z f U φ S H : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1)
    (hrs : 0 < r + s) (hf : 0 ≤ f) (hφ0 : 0 ≤ φ)
    (h8 : S = (y - (1 - β) * U - (1 - β * (1 - s)) * H) / (1 - β * (1 - s)))
    (h10 : (1 - β) * U = z + β * f * (φ * S)) :
    (1 - φ) * S = (1 - φ) * (y - z - β * (r + s) * H) / (β * (r + s) + β * f * φ) := by
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  have hp : 0 < β * (r + s) := by positivity
  have hd : 0 < β * (r + s) + β * f * φ := by positivity
  rw [hk, h10] at h8
  have : S * (β * (r + s) + β * f * φ) = y - z - β * (r + s) * H := by
    field_simp at h8; linear_combination h8
  field_simp
  linear_combination (1 - φ) * this

/-- LS, (30.2.12), p. 1278: the zero-profit condition `c = βq(θ)S_f` iff `S_f = c/(βq(θ))`. -/
theorem eq_30_2_12 {β c q Sf : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    c = β * q * Sf ↔ Sf = c / (β * q) := by
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- LS, (30.2.13), p. 1278: (30.2.11) and (30.2.12) together give
`(1 − φ)/c·[y − z − β(r + s)H] = (r + s)/q(θ) + φθ`. -/
theorem eq_30_2_13 {β r s y z c θ q φ H Sf : ℝ} (hβ0 : 0 < β) (hq : 0 < q) (hc : 0 < c)
    (hrs : 0 < r + s) (hθ : 0 ≤ θ) (hφ0 : 0 ≤ φ)
    (h11 : Sf = (1 - φ) * (y - z - β * (r + s) * H) / (β * (r + s) + β * (θ * q) * φ))
    (h12 : Sf = c / (β * q)) :
    (1 - φ) / c * (y - z - β * (r + s) * H) = (r + s) / q + φ * θ := by
  have hd : 0 < β * (r + s) + β * (θ * q) * φ := by positivity
  rw [h12, eq_div_iff hd.ne'] at h11
  field_simp at h11 ⊢
  nlinarith [h11]

/-- LS, p. 1278: the annuity `a` with `∑ β^t(1 − s)^t a = H` is `a = [1 − β(1 − s)]H = β(r + s)H`.
-/
theorem rc_annuity {β r s a H : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1) (hr : 0 < r)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (fun t : ℕ ↦ β ^ t * (1 - s) ^ t * a) H ↔ a = β * (r + s) * H := by
  rw [fs_fn4_annuity hβ0 hβ hr hs0 hs1]
  constructor <;> intro h <;> rw [h] <;> ring

/-- LS, (30.2.14), p. 1278: with a fixed matching cost the elasticity of tightness is
`Υ_Nash·y/(y − z − β(r + s)H)`: near any solution `θ₀ > 0` of (30.2.13) there is a
differentiable solution `θ(y)` with `dθ/dy·y/θ` equal to that expression. -/
theorem eq_30_2_14 {q : ℝ → ℝ} {q' r s φ α c β H y₀ z θ₀ : ℝ} (hq : HasStrictDerivAt q q' θ₀)
    (hθ : 0 < θ₀) (hq0 : 0 < q θ₀) (hel : -q' * θ₀ / q θ₀ = α) (hα : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c)
    (h13 : (1 - φ) / c * (y₀ - z - β * (r + s) * H) = (r + s) / q θ₀ + φ * θ₀) :
    ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧
      (∀ᶠ y in 𝓝 y₀,
        (1 - φ) / c * (y - z - β * (r + s) * H) = (r + s) / q (θf y) + φ * θf y) ∧
      HasDerivAt θf ((r + s + φ * θ₀ * q θ₀) / (α * (r + s) + φ * θ₀ * q θ₀) *
        (θ₀ / (y₀ - z - β * (r + s) * H))) y₀ := by
  have h2 : (1 - φ) / c * (y₀ - (z + β * (r + s) * H)) = (r + s) / q θ₀ + φ * θ₀ := by
    rw [← h13]; ring
  obtain ⟨θf, h0, hev, hd, -⟩ := eq_30_2_4 hq hθ hq0 hel hα hrs hφ0 hφ1 hc h2
  refine ⟨θf, h0, ?_, ?_⟩
  · filter_upwards [hev] with y hy
    rw [← hy]; ring
  · convert hd using 3; ring

/-- LS, (30.2.15), p. 1279: with a constant wage `ŵ`, the firm's value `J = (y − ŵ)/(1 − β(1 − s))`
and zero profits `J = c/(βq(θ))` give `ŵ = y − (r + s)c/q(θ)` (with `β(1 + r) = 1`). -/
theorem eq_30_2_15 {β r s y w c q J : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1)
    (hrs : 0 < r + s) (hq : 0 < q)
    (hJ : J = (y - w) / (1 - β * (1 - s))) (h5 : J = c / (β * q)) :
    w = y - (r + s) * c / q := by
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  rw [hk, h5] at hJ
  have hp : 0 < β * (r + s) := by positivity
  field_simp at hJ ⊢
  nlinarith [hJ]

/-- LS, p. 1279: with Cobb–Douglas `q(θ) = Aθ^{−α}`, there is an equilibrium `θ > 0` of (30.2.15)
with a vacancy-filling probability `q(θ) ≤ 1` iff `ŵ ≤ y − (r + s)c`. -/
theorem rc_sticky_exists_iff {A α r s y w c : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hc : 0 < c) :
    (∃ θ, 0 < θ ∧ w = y - (r + s) * c / cdq A α θ ∧ cdq A α θ ≤ 1) ↔
      w ≤ y - (r + s) * c := by
  have hk : 0 < (r + s) * c := by positivity
  constructor
  · rintro ⟨θ, hθ, h15, hq1⟩
    have hq0 : 0 < cdq A α θ := (fs_cdq_strict (α := α) hA hθ).2.2
    have : (r + s) * c ≤ (r + s) * c / cdq A α θ := by
      rw [le_div_iff₀ hq0]; nlinarith
    linarith
  · intro hw
    have hyw : 0 < y - w := by linarith
    obtain ⟨θ, ⟨hθ, hq⟩, -⟩ := fs_cdq_existsUnique hA hα (div_pos hk hyw)
    refine ⟨θ, hθ, ?_, ?_⟩
    · rw [hq]; field_simp; ring
    · rw [hq, div_le_one hyw]; linarith

/-- LS, p. 1279: the sticky-wage equilibrium tightness is unique. -/
theorem rc_sticky_unique {A α r s y w c θ θ' : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hc : 0 < c) (hθ : 0 < θ) (hθ' : 0 < θ') (h : w = y - (r + s) * c / cdq A α θ)
    (h' : w = y - (r + s) * c / cdq A α θ') : θ = θ' := by
  have hq0 := (fs_cdq_strict (α := α) hA hθ).2.2
  have hq0' := (fs_cdq_strict (α := α) hA hθ').2.2
  have hk : 0 < (r + s) * c := by positivity
  have hyw : 0 < y - w := by
    have : y - w = (r + s) * c / cdq A α θ := by rw [h]; ring
    rw [this]; positivity
  obtain ⟨t, -, ht⟩ := fs_cdq_existsUnique hA hα (div_pos hk hyw)
  have e1 : cdq A α θ = (r + s) * c / (y - w) := by
    rw [h]; field_simp; ring
  have e2 : cdq A α θ' = (r + s) * c / (y - w) := by
    rw [h']; field_simp; ring
  exact (ht θ ⟨hθ, e1⟩).trans (ht θ' ⟨hθ', e2⟩).symm

/-- The function `θ ↦ 1/q(θ)` has the strict derivative `α/(θq(θ))` when `−q′θ/q = α`, and
`(1/q)/(θ·α/(θq)) = 1/α`. -/
theorem rc_inv_q {q : ℝ → ℝ} {q' α θ : ℝ} (hq : HasStrictDerivAt q q' θ) (hθ : 0 < θ)
    (hq0 : 0 < q θ) (hel : -q' * θ / q θ = α) (hα : 0 < α) :
    HasStrictDerivAt (fun t ↦ 1 / q t) (α / (θ * q θ)) θ ∧
    1 / q θ / (θ * (α / (θ * q θ))) = 1 / α := by
  have hq' : q' = -α * q θ / θ := by rw [← hel]; field_simp
  refine ⟨?_, by field_simp⟩
  have h1 := (hasStrictDerivAt_const θ (1 : ℝ)).div hq hq0.ne'
  convert h1 using 1
  rw [hq']; field_simp; ring

/-- LS, (30.2.16), p. 1279: near any sticky-wage equilibrium `θ₀ > 0`, the tightness is a
differentiable function of `y` with `η_{θ,y} = (1/α)·y/(y − ŵ)`; `Υ_sticky = 1/α`. -/
theorem eq_30_2_16 {q : ℝ → ℝ} {q' r s α c w y₀ θ₀ : ℝ} (hq : HasStrictDerivAt q q' θ₀)
    (hθ : 0 < θ₀) (hq0 : 0 < q θ₀) (hel : -q' * θ₀ / q θ₀ = α) (hα : 0 < α) (hrs : 0 < r + s)
    (hc : 0 < c) (h15 : w = y₀ - (r + s) * c / q θ₀) :
    ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧ (∀ᶠ y in 𝓝 y₀, w = y - (r + s) * c / q (θf y)) ∧
      ∃ d, HasDerivAt θf d y₀ ∧ d * y₀ / θ₀ = 1 / α * (y₀ / (y₀ - w)) := by
  obtain ⟨hH, hΥ⟩ := rc_inv_q hq hθ hq0 hel hα
  have hK : 0 < (r + s) * c := by positivity
  have heq : y₀ - w = (r + s) * c * (1 / q θ₀) := by rw [h15]; field_simp; ring
  have hyw : y₀ - w ≠ 0 := by rw [heq]; positivity
  obtain ⟨θf, h0, hev, hd, hel'⟩ :=
    eq_30_2_1 hH hK.ne' (by positivity) hθ.ne' heq hyw
  refine ⟨θf, h0, ?_, _, hd, by rw [hel', hΥ]⟩
  filter_upwards [hev] with y hy
  have : (r + s) * c / q (θf y) = (r + s) * c * (1 / q (θf y)) := by ring
  rw [this]; linarith

/-- LS, p. 1279: with `ŵ = z`, the sticky-wage equilibrium (30.2.15) is the Nash-bargaining
equilibrium (30.2.2) with `φ = 0`, and then `Υ_Nash = 1/α = Υ_sticky`. -/
theorem rc_sticky_nash {r s y z c θ q α : ℝ} (hc : 0 < c) (hq : 0 < q) (hα : 0 < α)
    (hrs : 0 < r + s) :
    (z = y - (r + s) * c / q ↔ (1 - 0) / c * (y - z) = (r + s) / q + 0 * θ) ∧
    (r + s + 0 * θ * q) / (α * (r + s) + 0 * θ * q) = 1 / α := by
  refine ⟨?_, by rw [zero_mul, zero_mul, add_zero, add_zero]; field_simp⟩
  constructor
  · intro h; rw [h]; field_simp; ring
  · intro h
    field_simp at h
    field_simp
    linarith

/-- LS, (30.2.17)-(30.2.18), p. 1281: (29.3.7) `E = w + β[(1 − s)E + sU]` iff
`E = (w + βsU)/(1 − β(1 − s))`, and (29.3.3) with `V = 0` iff `J = (y − w)/(1 − β(1 − s))`. -/
theorem eq_30_2_17_18 {β s w y U E J : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hs0 : 0 ≤ s) :
    (E = w + β * ((1 - s) * E + s * U) ↔ E = (w + β * s * U) / (1 - β * (1 - s))) ∧
    (J = y - w + β * ((1 - s) * J + s * 0) ↔ J = (y - w) / (1 - β * (1 - s))) := by
  have hd : 0 < 1 - β * (1 - s) := by nlinarith
  refine ⟨?_, ?_⟩ <;> rw [eq_div_iff hd.ne'] <;> constructor <;> intro h <;> linarith

/-- LS, (30.2.19)-(30.2.21), p. 1281: the worker's indifference condition (30.2.19) is
equivalent to (30.2.21), in which `U` enters with the coefficient
`β(1 − β)(δ − s)/(1 − β(1 − s))`. -/
theorem eq_30_2_21 {β s δ z U wf ww : ℝ} (hd : 1 - β * (1 - s) ≠ 0) :
    ((wf + β * s * U) / (1 - β * (1 - s)) =
        z + β * ((1 - δ) * ((ww + β * s * U) / (1 - β * (1 - s))) + δ * U)) ↔
      wf / (1 - β * (1 - s)) = z + β * (1 - δ) * (ww / (1 - β * (1 - s))) +
        β * ((1 - β) / (1 - β * (1 - s))) * (δ - s) * U := by
  constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h

/-- LS, p. 1281: the outside value `U` drops out of (30.2.21) iff `δ = s` (for `0 < β < 1`). -/
theorem rc_hm_U_dropout {β s δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < 1 - β * (1 - s)) :
    β * ((1 - β) / (1 - β * (1 - s))) * (δ - s) = 0 ↔ δ = s := by
  have : β * ((1 - β) / (1 - β * (1 - s))) ≠ 0 := by
    have : 0 < 1 - β := by linarith
    positivity
  rw [mul_eq_zero, or_iff_right this, sub_eq_zero]

/-- LS, (30.2.22)-(30.2.23), p. 1281: with `δ = s` and `β̃ = β(1 − s)`, (30.2.21) becomes
`w_f = (1 − β̃)z + β̃w_w` and (30.2.20) becomes `y − w_w = −(1 − β̃)γ + β̃(y − w_f)`. -/
theorem eq_30_2_22_23 {β s z γ y wf ww U : ℝ} (hd : 1 - β * (1 - s) ≠ 0) :
    (wf / (1 - β * (1 - s)) = z + β * (1 - s) * (ww / (1 - β * (1 - s))) +
        β * ((1 - β) / (1 - β * (1 - s))) * (s - s) * U ↔
      wf = (1 - β * (1 - s)) * z + β * (1 - s) * ww) ∧
    ((y - ww) / (1 - β * (1 - s)) = -γ + β * (1 - s) * ((y - wf) / (1 - β * (1 - s))) ↔
      y - ww = -(1 - β * (1 - s)) * γ + β * (1 - s) * (y - wf)) := by
  refine ⟨?_, ?_⟩ <;> constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h

/-- LS, (30.2.24), p. 1282: for `0 ≤ β̃ < 1`, the two indifference conditions (30.2.22)-(30.2.23)
have the unique solution `w_f = (1 − β̃)[z + β̃(y + γ)]/(1 − β̃²) = [z + β̃(y + γ)]/(1 + β̃)`,
`w_w = (y + γ + β̃z)/(1 + β̃)`. -/
theorem eq_30_2_24 {bt z γ y wf ww : ℝ} (hb0 : 0 ≤ bt) (hb1 : bt < 1) :
    ((wf = (1 - bt) * z + bt * ww ∧ y - ww = -(1 - bt) * γ + bt * (y - wf)) ↔
      (wf = (z + bt * (y + γ)) / (1 + bt) ∧ ww = (y + γ + bt * z) / (1 + bt))) ∧
    (1 - bt) * (z + bt * (y + γ)) / (1 - bt ^ 2) = (z + bt * (y + γ)) / (1 + bt) := by
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  have h2 : (1 : ℝ) - bt ^ 2 ≠ 0 := by nlinarith
  have h3 : (1 : ℝ) - bt ≠ 0 := by linarith
  refine ⟨⟨fun ⟨e1, e2⟩ ↦ ?_, fun ⟨e1, e2⟩ ↦ ?_⟩, ?_⟩
  · have hww : ww * (1 + bt) = y + γ + bt * z := by
      have : (1 - bt) * (ww * (1 + bt)) = (1 - bt) * (y + γ + bt * z) := by
        rw [e1] at e2; linear_combination (-1 : ℝ) * e2
      exact mul_left_cancel₀ h3 this
    refine ⟨?_, by field_simp; linarith⟩
    rw [e1, eq_div_iff h1.ne']
    linear_combination bt * hww
  · refine ⟨?_, ?_⟩
    · rw [e1, e2]; field_simp; ring
    · rw [e1, e2]; field_simp; ring
  · have : (1 : ℝ) - bt ^ 2 = (1 - bt) * (1 + bt) := by ring
    rw [this]; field_simp

/-- LS, footnote 8, p. 1282: the firm's first offer is below productivity, `w_f < y`, iff
`z + β̃γ < y`. -/
theorem rc_hm_fn8 {bt z γ y : ℝ} (hb0 : 0 ≤ bt) :
    (z + bt * (y + γ)) / (1 + bt) < y ↔ z + bt * γ < y := by
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  rw [div_lt_iff₀ h1]
  constructor <;> intro h <;> linarith

/-- LS, (30.2.25), p. 1282: substituting `w = w_f` into the no-profit condition
`w = y − (r + s)c/q(θ)` is equivalent to `y − z − β̃γ = (1 + β̃)(r + s)c/q(θ)`. -/
theorem eq_30_2_25 {bt z γ y r s c q : ℝ} (hb0 : 0 ≤ bt) (hq : 0 < q) :
    (z + bt * (y + γ)) / (1 + bt) = y - (r + s) / q * c ↔
      y - (z + bt * γ) = (1 + bt) * (r + s) * c * (1 / q) := by
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  rw [div_eq_iff h1.ne']
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith

/-- LS, (30.2.25), p. 1282, Cobb–Douglas: the Hall–Milgrom equilibrium tightness `θ > 0` exists
iff footnote 8's condition `z + β̃γ < y` holds, and it is then unique. -/
theorem rc_hm_existsUnique {A α bt z γ y r s c : ℝ} (hA : 0 < A) (hα : 0 < α) (hb0 : 0 ≤ bt)
    (hrs : 0 < r + s) (hc : 0 < c) :
    (∃! θ, 0 < θ ∧ (z + bt * (y + γ)) / (1 + bt) = y - (r + s) / cdq A α θ * c) ↔
      z + bt * γ < y := by
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  have hK : 0 < (1 + bt) * (r + s) * c := by positivity
  constructor
  · rintro ⟨θ, ⟨hθ, h⟩, -⟩
    have hq0 := (fs_cdq_strict (α := α) hA hθ).2.2
    rw [eq_30_2_25 hb0 hq0] at h
    have : 0 < (1 + bt) * (r + s) * c * (1 / cdq A α θ) := by positivity
    linarith
  · intro hy
    have hp : 0 < y - (z + bt * γ) := by linarith
    obtain ⟨θ, ⟨hθ, hq⟩, hu⟩ := fs_cdq_existsUnique hA hα (div_pos hK hp)
    refine ⟨θ, ⟨hθ, ?_⟩, fun θ' ⟨hθ', h'⟩ ↦ hu θ' ⟨hθ', ?_⟩⟩
    · rw [eq_30_2_25 hb0 (by rw [hq]; positivity), hq]; field_simp
    · have hq0 := (fs_cdq_strict (α := α) hA hθ').2.2
      rw [eq_30_2_25 hb0 hq0] at h'
      rw [eq_div_iff hp.ne', h']; field_simp

/-- LS, (30.2.26), p. 1282: near any Hall–Milgrom equilibrium `θ₀ > 0`, the tightness is a
differentiable function of `y` with `η_{θ,y} = (1/α)·y/(y − z − β̃γ)`: the fundamental surplus
deducts the leisure value `z` and the firm's discounted cost of delay `β̃γ`. -/
theorem eq_30_2_26 {q : ℝ → ℝ} {q' r s α c bt z γ y₀ θ₀ : ℝ} (hq : HasStrictDerivAt q q' θ₀)
    (hθ : 0 < θ₀) (hq0 : 0 < q θ₀) (hel : -q' * θ₀ / q θ₀ = α) (hα : 0 < α) (hrs : 0 < r + s)
    (hc : 0 < c) (hb0 : 0 ≤ bt)
    (h25 : (z + bt * (y₀ + γ)) / (1 + bt) = y₀ - (r + s) / q θ₀ * c) :
    ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧
      (∀ᶠ y in 𝓝 y₀, (z + bt * (y + γ)) / (1 + bt) = y - (r + s) / q (θf y) * c) ∧
      ∃ d, HasDerivAt θf d y₀ ∧ d * y₀ / θ₀ = 1 / α * (y₀ / (y₀ - (z + bt * γ))) := by
  obtain ⟨hH, hΥ⟩ := rc_inv_q hq hθ hq0 hel hα
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  have hK : 0 < (1 + bt) * (r + s) * c := by positivity
  have heq := (eq_30_2_25 hb0 hq0).1 h25
  have hyx : y₀ - (z + bt * γ) ≠ 0 := by rw [heq]; positivity
  obtain ⟨θf, h0, hev, hd, hel'⟩ := eq_30_2_1 hH hK.ne' (by positivity) hθ.ne' heq hyx
  refine ⟨θf, h0, ?_, _, hd, by rw [hel', hΥ]⟩
  have hc' : ContinuousAt θf y₀ := hd.continuousAt
  have hev2 : ∀ᶠ y in 𝓝 y₀, 0 < q (θf y) := by
    have hqc : ContinuousAt q θ₀ := hq.hasDerivAt.continuousAt
    have : ContinuousAt (fun y ↦ q (θf y)) y₀ := by
      apply ContinuousAt.comp (g := q) _ hc'
      rwa [h0]
    exact this.eventually (lt_mem_nhds (by change 0 < q (θf y₀); rw [h0]; exact hq0))
  filter_upwards [hev, hev2] with y hy hqy
  exact (eq_30_2_25 hb0 hqy).2 hy

end LS.MatchingMechanics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The productivity process of the business-cycle simulations

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.3, p. 1283.

The simulations of §30.3 are numerical and not formalised. What is exact is the five-state
Markov chain for productivity: `π₁₂ = π₄₅ = 2(1 − ρ)`, `π₂₃ = π₃₄ = 3(1 − ρ)`, symmetric, with the
diagonal making the rows sum to one (`simPi`).

* It is a stochastic matrix iff `5/6 ≤ ρ ≤ 1` (`sim_stochastic_iff`), and it is symmetric
  (`sim_symm`).
* The uniform distribution is stationary (`sim_uniform_stationary`).
* The centred grid `x = (−2, −1, 0, 1, 2)` is an eigenvector with eigenvalue `ρ`
  (`sim_eigen`), so for any uniformly spaced grid `y_k = μ + h x_k`, `h ≠ 0`, the stationary
  mean is `μ` and the first-order autocorrelation is exactly `ρ`, as the book states
  (`sim_autocorr`).
* The printed interval `[0.9935, 1.00565]` is not centred on one; `[0.9935, 1.0065]` is
  (`sim_grid_slip`).
-/

namespace LS.MatchingMechanics

/-- The off-diagonal probability between states `k + 1` and `k + 2` (1-based):
`π₁₂ = π₄₅ = 2(1 − ρ)` and `π₂₃ = π₃₄ = 3(1 − ρ)`. -/
def simOff (ρ : ℝ) (k : ℕ) : ℝ := if k = 0 ∨ k = 3 then 2 * (1 - ρ) else 3 * (1 - ρ)

/-- LS, p. 1283: the transition matrix of the five-state productivity process (states indexed
`0, …, 4`): tridiagonal and symmetric with off-diagonal entries `simOff`, and the diagonal equal
to one minus the off-diagonal entries of the row. -/
def simPi (ρ : ℝ) (i j : Fin 5) : ℝ :=
  if j.val = i.val + 1 then simOff ρ i.val
  else if i.val = j.val + 1 then simOff ρ j.val
  else if i.val = j.val then
    1 - (if i.val = 0 then 0 else simOff ρ (i.val - 1)) - (if i.val = 4 then 0 else simOff ρ i.val)
  else 0

/-- The centred productivity grid `(−2, −1, 0, 1, 2)`. -/
def simX (i : Fin 5) : ℝ := (i.val : ℝ) - 2

/-- LS, p. 1283: the matrix is symmetric ("the upper triangle … symmetrical to the lower"). -/
theorem sim_symm (ρ : ℝ) (i j : Fin 5) : simPi ρ i j = simPi ρ j i := by
  fin_cases i <;> fin_cases j <;> simp [simPi, simOff]

/-- LS, p. 1283: every row sums to one, and all entries are nonnegative iff `5/6 ≤ ρ ≤ 1`. -/
theorem sim_stochastic_iff (ρ : ℝ) :
    (∀ i, ∑ j, simPi ρ i j = 1) ∧ ((∀ i j, 0 ≤ simPi ρ i j) ↔ 5 / 6 ≤ ρ ∧ ρ ≤ 1) := by
  refine ⟨fun i ↦ ?_, ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ i j ↦ ?_⟩⟩
  · fin_cases i <;> simp [simPi, simOff, Fin.sum_univ_five] <;> ring
  · have a := h 2 2
    have b := h 0 1
    simp [simPi, simOff] at a b
    constructor <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [simPi, simOff] <;> linarith

/-- LS, p. 1283: the uniform distribution `(1/5, …, 1/5)` is stationary. -/
theorem sim_uniform_stationary (ρ : ℝ) (j : Fin 5) : ∑ i, (1 / 5) * simPi ρ i j = 1 / 5 := by
  fin_cases j <;> simp [simPi, simOff, Fin.sum_univ_five] <;> ring

/-- LS, p. 1283: `Πx = ρx` for the centred grid `x = (−2, −1, 0, 1, 2)`. -/
theorem sim_eigen (ρ : ℝ) (i : Fin 5) : ∑ j, simPi ρ i j * simX j = ρ * simX i := by
  fin_cases i <;> simp [simPi, simOff, simX, Fin.sum_univ_five] <;> ring

/-- LS, p. 1283: for productivities `y_k = μ + h x_k` uniformly spaced around `μ` (`h ≠ 0`), the
stationary mean is `μ`, and `Cov(y_t, y_{t+1}) = ρ Var(y_t)`, so the serial correlation of `y`
is exactly `ρ`. -/
theorem sim_autocorr (ρ μ h : ℝ) (hh : h ≠ 0) :
    ∑ i, (1 / 5 : ℝ) * (μ + h * simX i) = μ ∧
    (∑ i, ∑ j, (1 / 5 : ℝ) * simPi ρ i j * ((μ + h * simX i) - μ) * ((μ + h * simX j) - μ)) /
      (∑ i, (1 / 5 : ℝ) * ((μ + h * simX i) - μ) ^ 2) = ρ := by
  refine ⟨by simp [simX, Fin.sum_univ_five]; ring, ?_⟩
  have hv : ∑ i, (1 / 5 : ℝ) * ((μ + h * simX i) - μ) ^ 2 = 2 * h ^ 2 := by
    simp [simX, Fin.sum_univ_five]; ring
  rw [hv, div_eq_iff (by positivity)]
  simp [simPi, simOff, simX, Fin.sum_univ_five]
  ring

/-- LS, p. 1283 (printed slip): the interval `[0.9935, 1.00565]` has midpoint `0.999575 ≠ 1`, so
it is not "uniformly spaced around a mean of one"; `[0.9935, 1.0065]` has midpoint one, with grid
step `0.00325`. -/
theorem sim_grid_slip :
    ((0.9935 : ℝ) + 1.00565) / 2 = 0.999575 ∧ ((0.9935 : ℝ) + 1.00565) / 2 ≠ 1 ∧
    ((0.9935 : ℝ) + 1.0065) / 2 = 1 ∧ ((1.0065 : ℝ) - 0.9935) / 4 = 0.00325 := by
  norm_num

end LS.MatchingMechanics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Overlapping generations in one matching function: the market economy

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.4.1-30.4.3,
pp. 1291-1297 (after Chéron, Hairault and Langot).

Workers live `T` periods in the labour market, all in one matching function with job-finding
probability `f = θq(θ)`. Productivity is redrawn every period from a distribution `G`;
`Φ(R) = ∫_R^1 [1 − G(ε)] dε` (`olgPhi`). We index reservation productivities by the time to
retirement `n = T − i`: `R_T = b`, `R_{i} = b − kΦ(R_{i+1})` (`olgRes`); the market has `b = z`,
`k = β(1 − θqφ)`.

* (30.4.1): the unemployment rates stay in `[0, 1]` (`olgUnemp`, `eq_30_4_1`).
* (30.4.5)-(30.4.6), (30.4.9): the two forms of `U_i`, free entry, and the surplus recursion
  (`eq_30_4_5`, `eq_30_4_6`, `eq_30_4_9`).
* (30.4.10)-(30.4.14): `S_i(ε) = max{ε − R_i, 0}` (`eq_30_4_12`); integration by parts with a
  density, `∫_R^1 (ε − R) dG = Φ(R)` (`eq_30_4_13`, `olg_surplus_integral`), and the recursion
  (30.4.14) (`eq_30_4_14a`). Reservation productivity is strictly increasing in age and below `z`
  before the last period (`olg_res_strictAnti`, `eq_30_4_14`); footnote 15 (`olg_fn15`).
* (30.4.15)-(30.4.18): `U_i = z + βU_{i+1} + φθcκ_{i+1}/(1 − φ)`, `κ` and `U` decreasing in age,
  the wage `w_i(ε) = z + φ[ε − z + θcκ_{i+1}]`, decreasing in age (`eq_30_4_15`,
  `olg_kappa_anti`, `olg_U_strictMono`, `eq_30_4_18`, `olg_wage_decreasing`).
* Existence of a market tightness `θ` solving (30.4.6) with Cobb–Douglas matching, by the
  intermediate value theorem; `θ` and the `R_i`, `u_i` depend on each other
  (`olg_market_exists`).
* The uniform distribution satisfies all hypotheses on `G`, with `Φ(R) = (1 − R)²/2`
  (`olg_uniform`).
-/

namespace LS.MatchingMechanics

open Filter Topology MeasureTheory intervalIntegral LS.SearchMatchingLotteries

/-- `Φ(R) = ∫_R^1 [1 − G(ε)] dε`, the right side of (30.4.13). -/
noncomputable def olgPhi (G : ℝ → ℝ) (R : ℝ) : ℝ := ∫ e in R..1, (1 - G e)

/-- The reservation-productivity recursion indexed by time to retirement:
`R(0) = b`, `R(n + 1) = b − kΦ(R(n))` (LS, (30.4.14), (30.4.23)). -/
noncomputable def olgRes (b k : ℝ) (Φ : ℝ → ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => b - k * Φ (olgRes b k Φ n)

/-- The unemployment rates (30.4.1): `olgUnemp f gr n` is `u_{n+1}`, with `u₁ = 1` and
`gr m = G(R_{m+1})`. -/
noncomputable def olgUnemp (f : ℝ) (gr : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => olgUnemp f gr n * (1 - f * (1 - gr (n + 1))) + (1 - olgUnemp f gr n) * gr (n + 1)

/-- LS, (30.4.1), p. 1292: with `0 ≤ θq ≤ 1` and `0 ≤ G ≤ 1`, every `u_i ∈ [0, 1]`. -/
theorem eq_30_4_1 {f : ℝ} {gr : ℕ → ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hg : ∀ m, 0 ≤ gr m ∧ gr m ≤ 1) (n : ℕ) :
    0 ≤ olgUnemp f gr n ∧ olgUnemp f gr n ≤ 1 := by
  induction n with
  | zero => simp [olgUnemp]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨g0, g1⟩ := hg (n + 1)
    simp only [olgUnemp]
    have a : 0 ≤ f * (1 - gr (n + 1)) := mul_nonneg hf0 (by linarith)
    have b : f * (1 - gr (n + 1)) ≤ 1 := by nlinarith
    constructor
    · have := mul_nonneg h0 (by linarith : 0 ≤ 1 - f * (1 - gr (n + 1)))
      have := mul_nonneg (by linarith : 0 ≤ 1 - olgUnemp f gr n) g0
      linarith
    · nlinarith

/-- LS, (30.4.5), p. 1293: the two forms of the unemployed worker's value agree:
`z + βθq[∫E′ + G(R′)U′] + β(1 − θq)U′ = z + βU′ + βθq[∫E′ − (1 − G(R′))U′]`. -/
theorem eq_30_4_5 {z β f EI GR U' : ℝ} :
    z + β * f * (EI + GR * U') + β * (1 - f) * U' = z + β * U' + β * f * (EI - (1 - GR) * U') := by
  ring

/-- LS, (30.4.6), p. 1293: free entry `V = 0` in (30.4.3) gives `q(θ) = c/(βX)`, where
`X = ∑ (u_{i−1}/u)∫J_i dG` is the expected value of a new match. -/
theorem eq_30_4_6 {β c q X GV : ℝ} (hβ : 0 < β) (hX : 0 < X)
    (h3 : (0 : ℝ) = -c + β * q * (X + GV * 0) + β * (1 - q) * 0) : q = c / (β * X) := by
  rw [eq_div_iff (by positivity)]; linarith

/-- LS, (30.4.9), p. 1293: from (30.4.2), (30.4.4), the second form of (30.4.5) and the Nash
outcomes at age `i + 1` (`∫(E′ − U′) = φ∫S′`, `∫(J′ + E′ − U′) = ∫S′`, integrals over
`[R_{i+1}, 1]`), the match surplus is `S_i(ε) = ε − z + β[1 − θqφ]∫S′`. -/
theorem eq_30_4_9 {ε w z β f φ JI EI GR U' U SI J E : ℝ}
    (hJ : J = ε - w + β * (JI + GR * 0)) (hE : E = w + β * (EI + GR * U'))
    (hU : U = z + β * U' + β * f * (EI - (1 - GR) * U'))
    (hN1 : EI - (1 - GR) * U' = φ * SI) (hN2 : JI + EI - (1 - GR) * U' = SI) :
    J + E - U = ε - z + β * (1 - f * φ) * SI := by
  rw [hJ, hE, hU, hN1]; linear_combination β * hN2

/-- LS, (30.4.10)-(30.4.12), pp. 1294-1295: with `R_i = z − β[1 − θqφ]I` (30.4.11), the surplus
(30.4.10) is `S_i(ε) = max{ε − z + β[1 − θqφ]I, 0} = max{ε − R_i, 0}`. -/
theorem eq_30_4_12 {ε z k I R : ℝ} (h11 : R = z - k * I) :
    max (ε - z + k * I) 0 = max (ε - R) 0 := by
  rw [h11]; ring_nf

/-- LS, (30.4.13), p. 1295: **integration by parts.** If `G` has a density `g` on `[R, 1]`
(a one-sided derivative at the endpoints suffices) and `G(1) = 1`, then
`∫_R^1 (ε − R) dG(ε) = ∫_R^1 [1 − G(ε)] dε`. -/
theorem eq_30_4_13 {G g : ℝ → ℝ} {R : ℝ}
    (hG : ∀ x ∈ Set.uIcc R 1, HasDerivWithinAt G (g x) (Set.uIcc R 1) x)
    (hg : IntervalIntegrable g volume R 1) (hG1 : G 1 = 1) :
    ∫ e in R..1, (e - R) * g e = olgPhi G R := by
  have hu : ∀ x ∈ Set.uIcc R 1, HasDerivWithinAt (fun e ↦ e - R) 1 (Set.uIcc R 1) x :=
    fun x _ ↦ ((hasDerivAt_id x).sub_const R).hasDerivWithinAt
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hG
    (intervalIntegrable_const (c := (1 : ℝ))) hg
  have hGc : ContinuousOn G (Set.uIcc R 1) := fun x hx ↦ (hG x hx).continuousWithinAt
  have hGi : IntervalIntegrable G volume R 1 := hGc.intervalIntegrable
  rw [hIBP, olgPhi, integral_sub intervalIntegrable_const hGi, hG1]
  simp

/-- LS, (30.4.10)-(30.4.13), pp. 1294-1295: for `lo ≤ R ≤ 1`, integrating the surplus
`max{ε − R, 0}` against a density `g` over the whole support `[lo, 1]` is the same as integrating
`ε − R` over `[R, 1]`. -/
theorem olg_surplus_integral {g : ℝ → ℝ} {lo R : ℝ} (hlo : lo ≤ R) (hR : R ≤ 1)
    (hg : IntervalIntegrable g volume lo 1) :
    ∫ e in lo..1, max (e - R) 0 * g e = ∫ e in R..1, (e - R) * g e := by
  have hc : Continuous (fun e : ℝ ↦ max (e - R) 0) := by fun_prop
  have s1 : Set.uIcc lo R ⊆ Set.uIcc lo 1 := by
    rw [Set.uIcc_of_le hlo, Set.uIcc_of_le (hlo.trans hR)]
    exact Set.Icc_subset_Icc le_rfl hR
  have s2 : Set.uIcc R 1 ⊆ Set.uIcc lo 1 := by
    rw [Set.uIcc_of_le hR, Set.uIcc_of_le (hlo.trans hR)]
    exact Set.Icc_subset_Icc hlo le_rfl
  have h1 : IntervalIntegrable (fun e ↦ max (e - R) 0 * g e) volume lo R :=
    (hg.mono_set s1).continuousOn_mul hc.continuousOn
  have h2 : IntervalIntegrable (fun e ↦ max (e - R) 0 * g e) volume R 1 :=
    (hg.mono_set s2).continuousOn_mul hc.continuousOn
  rw [← integral_add_adjacent_intervals h1 h2]
  have e1 : ∫ e in lo..R, max (e - R) 0 * g e = 0 := by
    rw [← integral_zero (a := lo) (b := R) (μ := volume)]
    refine integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hlo] at hx
    simp [max_eq_right (by linarith [hx.2] : x - R ≤ 0)]
  have e2 : ∫ e in R..1, max (e - R) 0 * g e = ∫ e in R..1, (e - R) * g e := by
    refine integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hR] at hx
    simp [max_eq_left (by linarith [hx.1] : 0 ≤ x - R)]
  rw [e1, e2, zero_add]

/-- LS, (30.4.14a), p. 1295: (30.4.11) with the surplus `S_{i+1}(ε) = max{ε − R_{i+1}, 0}`
integrated over the support `[lo, 1]` gives `R_i = z − β[1 − θqφ]Φ(R_{i+1})`. -/
theorem eq_30_4_14a {G g : ℝ → ℝ} {lo R' z k : ℝ} (hlo : lo ≤ R') (hR : R' ≤ 1)
    (hG : ∀ x ∈ Set.uIcc R' 1, HasDerivWithinAt G (g x) (Set.uIcc R' 1) x)
    (hg : IntervalIntegrable g volume lo 1) (hG1 : G 1 = 1) :
    z - k * ∫ e in lo..1, max (e - R') 0 * g e = z - k * olgPhi G R' := by
  have s2 : Set.uIcc R' 1 ⊆ Set.uIcc lo 1 := by
    rw [Set.uIcc_of_le hR, Set.uIcc_of_le (hlo.trans hR)]
    exact Set.Icc_subset_Icc hlo le_rfl
  have hg' : IntervalIntegrable g volume R' 1 := hg.mono_set s2
  rw [olg_surplus_integral hlo hR hg, eq_30_4_13 hG hg' hG1]

/-- LS, footnote 16, p. 1299: `∫_R^1 ε dG(ε) = R[1 − G(R)] + ∫_R^1 [1 − G(ε)] dε`. -/
theorem olg_fn16 {G g : ℝ → ℝ} {R : ℝ}
    (hG : ∀ x ∈ Set.uIcc R 1, HasDerivWithinAt G (g x) (Set.uIcc R 1) x)
    (hg : IntervalIntegrable g volume R 1) (hG1 : G 1 = 1) :
    ∫ e in R..1, e * g e = R * (1 - G R) + olgPhi G R := by
  have hu : ∀ x ∈ Set.uIcc R 1, HasDerivWithinAt (fun e ↦ e) 1 (Set.uIcc R 1) x :=
    fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hG
    (intervalIntegrable_const (c := (1 : ℝ))) hg
  have hGc : ContinuousOn G (Set.uIcc R 1) := fun x hx ↦ (hG x hx).continuousWithinAt
  have hGi : IntervalIntegrable G volume R 1 := hGc.intervalIntegrable
  rw [hIBP, olgPhi, integral_sub intervalIntegrable_const hGi, hG1]
  simp
  ring

/-- Properties of `Φ` for a continuous `G` with `G(ε) < 1` below the top of the support:
`Φ(R) > 0` for `R < 1`, `Φ` is strictly decreasing on `(−∞, 1]`, and `Φ` is continuous. -/
theorem olg_phi_props {G : ℝ → ℝ} (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1) :
    (∀ R < 1, 0 < olgPhi G R) ∧ (∀ a b, a < b → b ≤ 1 → olgPhi G b < olgPhi G a) ∧
    Continuous (olgPhi G) := by
  have hint : ∀ a b, IntervalIntegrable (fun e ↦ 1 - G e) volume a b :=
    fun a b ↦ (continuous_const.sub hGc).intervalIntegrable a b
  have hpos : ∀ a b, a < b → b ≤ 1 → 0 < ∫ e in a..b, (1 - G e) := fun a b hab hb ↦
    intervalIntegral_pos_of_pos_on (hint a b)
      (fun x hx ↦ by have := hG1 x (by linarith [hx.2]); linarith) hab
  refine ⟨fun R hR ↦ hpos R 1 hR le_rfl, fun a b hab hb ↦ ?_, ?_⟩
  · simp only [olgPhi]
    rw [← integral_add_adjacent_intervals (hint a b) (hint b 1)]
    linarith [hpos a b hab hb]
  · have : olgPhi G = fun R ↦ -∫ e in (1 : ℝ)..R, (1 - G e) := by
      funext R; simp only [olgPhi]; rw [integral_symm]
    rw [this]
    exact (continuous_primitive hint 1).neg

/-- LS, (30.4.14) and (30.4.23), pp. 1295, 1299: **backward induction.** If `k > 0`, `b < 1`,
`Φ > 0` below one and `Φ` is strictly decreasing on `(−∞, 1]`, then `R(n + 1) = b − kΦ(R(n))`,
`R(0) = b` is strictly decreasing in the time to retirement `n` (strictly increasing in age), and
every `R(n + 1) < b`. -/
theorem olg_res_strictAnti {b k : ℝ} {Φ : ℝ → ℝ} (hk : 0 < k) (hb : b < 1)
    (hpos : ∀ R < 1, 0 < Φ R) (hanti : ∀ a c, a < c → c ≤ 1 → Φ c < Φ a) :
    StrictAnti (olgRes b k Φ) ∧ ∀ n, olgRes b k Φ (n + 1) < b := by
  have hle : ∀ n, olgRes b k Φ n ≤ b := by
    intro n
    induction n with
    | zero => simp [olgRes]
    | succ n ih =>
      simp only [olgRes]
      have := hpos _ (lt_of_le_of_lt ih hb)
      nlinarith
  have hlt : ∀ n, olgRes b k Φ (n + 1) < b := by
    intro n
    simp only [olgRes]
    have := hpos _ (lt_of_le_of_lt (hle n) hb)
    nlinarith
  refine ⟨strictAnti_nat_of_succ_lt fun n ↦ ?_, hlt⟩
  induction n with
  | zero => simpa [olgRes] using hlt 0
  | succ n ih =>
    have h1 := hanti _ _ ih ((hle n).trans hb.le)
    change b - k * Φ (olgRes b k Φ (n + 1)) < olgRes b k Φ (n + 1)
    have e : olgRes b k Φ (n + 1) = b - k * Φ (olgRes b k Φ n) := rfl
    rw [e] at h1 ⊢
    nlinarith

/-- LS, (30.4.14), p. 1295: in the market economy (`β > 0`, `θqφ < 1`, `z < 1`), `R_T = z`, the
reservation productivity is strictly increasing in age, and `R_i < z` for every `i < T`. -/
theorem eq_30_4_14 {G : ℝ → ℝ} {z β f φ : ℝ} (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1)
    (hβ : 0 < β) (hfφ : f * φ < 1) (hz : z < 1) :
    olgRes z (β * (1 - f * φ)) (olgPhi G) 0 = z ∧
    StrictAnti (olgRes z (β * (1 - f * φ)) (olgPhi G)) ∧
    ∀ n, olgRes z (β * (1 - f * φ)) (olgPhi G) (n + 1) < z := by
  obtain ⟨hp, ha, -⟩ := olg_phi_props hGc hG1
  have hk : 0 < β * (1 - f * φ) := mul_pos hβ (by linarith)
  exact ⟨rfl, olg_res_strictAnti hk hz hp ha⟩

/-- LS, p. 1295: the match surplus `S_i(ε) = max{ε − R_i, 0}` is decreasing in age, and its
integral `Φ(R_i)` strictly decreasing in age. -/
theorem olg_surplus_anti {G : ℝ → ℝ} {z β f φ : ℝ} (hGc : Continuous G)
    (hG1 : ∀ x < 1, G x < 1) (hβ : 0 < β) (hfφ : f * φ < 1) (hz : z < 1) (n : ℕ) (ε : ℝ) :
    max (ε - olgRes z (β * (1 - f * φ)) (olgPhi G) n) 0 ≤
      max (ε - olgRes z (β * (1 - f * φ)) (olgPhi G) (n + 1)) 0 ∧
    olgPhi G (olgRes z (β * (1 - f * φ)) (olgPhi G) n) <
      olgPhi G (olgRes z (β * (1 - f * φ)) (olgPhi G) (n + 1)) := by
  obtain ⟨-, hanti, hlt⟩ := eq_30_4_14 hGc hG1 hβ hfφ hz
  have h := hanti (Nat.lt_succ_self n)
  have hle : olgRes z (β * (1 - f * φ)) (olgPhi G) n ≤ 1 := by
    cases n with
    | zero => exact hz.le
    | succ m => exact ((hlt m).trans hz).le
  refine ⟨max_le_max (by linarith) le_rfl, (olg_phi_props hGc hG1).2.1 _ _ h hle⟩

/-- LS, footnote 15, p. 1294: with `φ = 1` and a job-finding probability `0 ≤ θq ≤ 1`, the
reservation productivity before the last period is below `z` iff `θq < 1`. -/
theorem olg_fn15 {G : ℝ → ℝ} {z β f : ℝ} (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1)
    (hβ : 0 < β) (hf1 : f ≤ 1) (hz : z < 1) (n : ℕ) :
    olgRes z (β * (1 - f * 1)) (olgPhi G) (n + 1) < z ↔ f < 1 := by
  constructor
  · intro h
    by_contra hf
    have hf' : f = 1 := le_antisymm hf1 (not_lt.1 hf)
    simp [olgRes, hf'] at h
  · intro hf
    exact (eq_30_4_14 hGc hG1 hβ (by linarith) hz).2.2 n

/-- LS, (30.4.15)-(30.4.16), p. 1296: substituting the Nash outcome `∫(E′ − U′) = φI′` into
(30.4.5) and free entry `q = c/(β(1 − φ)W)` (30.4.6 with `J = (1 − φ)S`), with
`κ_{i+1} = I′/W`, gives `U_i = z + βU_{i+1} + φθcκ_{i+1}/(1 − φ)`. -/
theorem eq_30_4_15 {z β θ q φ c I' W U U' : ℝ} (hβ : 0 < β) (hφ1 : φ < 1) (hW : 0 < W)
    (hU : U = z + β * U' + β * (θ * q) * (φ * I')) (hq : q = c / (β * (1 - φ) * W)) :
    U = z + β * U' + φ / (1 - φ) * θ * c * (I' / W) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  rw [hU, hq]; field_simp

/-- LS, p. 1296: since the surplus integrals `I_i = Φ(R_i)` are strictly decreasing in age,
so are `κ_i = I_i/W` (indexed by time to retirement, `κ` is strictly increasing). -/
theorem olg_kappa_anti {I : ℕ → ℝ} {W : ℝ} (hW : 0 < W) (hI : StrictMono I) :
    StrictMono (fun n ↦ I n / W) :=
  fun _ _ h ↦ div_lt_div_of_pos_right (hI h) hW

/-- The value of unemployment indexed by `m = T + 1 − i`: `U(0) = U_{T+1} = 0`,
`U(m + 1) = z + βU(m) + aκ(m)` with `a = φθc/(1 − φ)` (LS, (30.4.15)). -/
noncomputable def olgUval (z β a : ℝ) (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => z + β * olgUval z β a κ m + a * κ m

/-- LS, p. 1296: starting from `U_{T+1} = 0` and working backwards, `U_i` is strictly decreasing
in age when `z > 0`, `β > 0`, `a ≥ 0` and `κ` decreases with age (`κ_{T+1} = 0`). -/
theorem olg_U_strictMono {z β a : ℝ} {κ : ℕ → ℝ} (hz : 0 < z) (hβ : 0 < β) (ha : 0 ≤ a)
    (hκ : Monotone κ) (hκ0 : 0 ≤ κ 0) : StrictMono (olgUval z β a κ) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  induction m with
  | zero => simp only [olgUval]; nlinarith
  | succ m ih =>
    have e1 : olgUval z β a κ (m + 2) = z + β * olgUval z β a κ (m + 1) + a * κ (m + 1) := rfl
    have e2 : olgUval z β a κ (m + 1) = z + β * olgUval z β a κ m + a * κ m := rfl
    rw [e1]
    have hk := hκ (Nat.le_succ m)
    have : 0 < β * (olgUval z β a κ (m + 1) - olgUval z β a κ m) := mul_pos hβ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hk ha]

/-- LS, (30.4.17)-(30.4.18), pp. 1296-1297: from (30.4.2) and (30.4.4) (with `V = 0`), the Nash
split (30.4.17) at age `i`, its integrated form at age `i + 1`,
`∫[E′ − φ(J′ + E′)] = (1 − φ)(1 − G(R′))U′`, and (30.4.15), the wage is
`w_i(ε) = φε + (1 − φ)[U_i − βU_{i+1}] = z + φ[ε − z + θcκ_{i+1}]`. -/
theorem eq_30_4_18 {ε w z β φ θ c κ' JI EI GR U' U J E : ℝ} (hφ1 : φ < 1)
    (hJ : J = ε - w + β * (JI + GR * 0)) (hE : E = w + β * (EI + GR * U'))
    (hN : E - U = φ * (J + E - U)) (hNI : EI - φ * (JI + EI) = (1 - φ) * ((1 - GR) * U'))
    (h15 : U = z + β * U' + φ / (1 - φ) * θ * c * κ') :
    w = φ * ε + (1 - φ) * (U - β * U') ∧ w = z + φ * (ε - z + θ * c * κ') := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have key : w = φ * ε + (1 - φ) * (U - β * U') := by
    rw [hJ, hE] at hN; linear_combination hN - β * hNI
  refine ⟨key, ?_⟩
  rw [key, h15]; field_simp; ring

/-- LS, p. 1297: at a fixed productivity, wages are strictly decreasing in age,
`w_i(ε) − w_{i+1}(ε) = φθc(κ_{i+1} − κ_{i+2}) > 0`, and in the last period `κ_{T+1} = 0` gives
`w_T(ε) = z + φ(ε − z)`; with `φ = 0` the wage is `z` (footnote 15). -/
theorem olg_wage_decreasing {z φ θ c ε κ1 κ2 : ℝ} (hφ : 0 < φ) (hθ : 0 < θ) (hc : 0 < c)
    (hκ : κ2 < κ1) :
    z + φ * (ε - z + θ * c * κ2) < z + φ * (ε - z + θ * c * κ1) ∧
    z + φ * (ε - z + θ * c * 0) = z + φ * (ε - z) ∧
    z + 0 * (ε - z + θ * c * κ1) = z := by
  refine ⟨?_, by ring, by ring⟩
  have : θ * c * κ2 < θ * c * κ1 := mul_lt_mul_of_pos_left hκ (by positivity)
  nlinarith

/-- LS, p. 1292: the uniform distribution on `[0, 1]`, `G(ε) = max{0, min{ε, 1}}`, is continuous,
`G(ε) < 1` for `ε < 1`, `G(1) = 1`, `0 ≤ G ≤ 1`, it has the density `1` on every `[R, 1]` with
`0 ≤ R`, and `Φ(R) = (1 − R)²/2` there. -/
theorem olg_uniform :
    let G : ℝ → ℝ := fun e ↦ max 0 (min e 1)
    Continuous G ∧ (∀ x < 1, G x < 1) ∧ G 1 = 1 ∧ (∀ x, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∀ R, 0 ≤ R → R ≤ 1 →
      (∀ x ∈ Set.uIcc R 1, HasDerivWithinAt G 1 (Set.uIcc R 1) x) ∧
      olgPhi G R = (1 - R) ^ 2 / 2) := by
  intro G
  refine ⟨by fun_prop, fun x hx ↦ ?_, by simp [G], fun x ↦ ⟨le_max_left _ _, ?_⟩,
    fun R hR0 hR1 ↦ ?_⟩
  · simp only [G, min_eq_left hx.le]
    exact max_lt (by norm_num) hx
  · exact max_le (by norm_num) (min_le_right _ _)
  · have hEq : Set.EqOn G id (Set.uIcc R 1) := by
      intro y hy
      rw [Set.uIcc_of_le hR1] at hy
      simp [G, min_eq_left hy.2, max_eq_right (hR0.trans hy.1)]
    refine ⟨fun x hx ↦ (hasDerivWithinAt_id x _).congr hEq (hEq hx), ?_⟩
    simp only [olgPhi]
    rw [integral_congr (g := fun e ↦ 1 - e) (fun y hy ↦ by simp only [hEq hy, id]),
      integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp
    ring

/-- The continuity of `θ ↦ R(n)` when the coefficient `k(θ)` is continuous. -/
theorem olg_res_continuousOn {b : ℝ} {Φ : ℝ → ℝ} {k : ℝ → ℝ} {s : Set ℝ} (hΦ : Continuous Φ)
    (hk : ContinuousOn k s) (n : ℕ) : ContinuousOn (fun θ ↦ olgRes b (k θ) Φ n) s := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact continuousOn_const.sub (hk.mul (hΦ.comp_continuousOn ih))

/-- The continuity of `θ ↦ u_{n+1}` when `θq(θ)` and the `G(R_i(θ))` are continuous. -/
theorem olg_unemp_continuousOn {f : ℝ → ℝ} {gr : ℝ → ℕ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ∀ m, ContinuousOn (fun θ ↦ gr θ m) s) (n : ℕ) :
    ContinuousOn (fun θ ↦ olgUnemp (f θ) (gr θ) n) s := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact (ih.mul (continuousOn_const.sub (hf.mul (continuousOn_const.sub (hg _))))).add
      ((continuousOn_const.sub ih).mul (hg _))

/-- The job-finding probability `θq(θ) = Aθ^{1−α}` (written `θ·Aθ^{−α}`) of Cobb–Douglas
matching. -/
noncomputable def olgF (A α θ : ℝ) : ℝ := θ * cdq A α θ

/-- The weighted surplus `W(θ) = ∑_{i=2}^T (u_{i−1}/u)Φ(R_i)` of the market economy as a function
of `θ` (LS, (30.4.6) with `J = (1 − φ)S`), where `R_i` solves (30.4.14) and `u_i` (30.4.1). -/
noncomputable def olgW (G : ℝ → ℝ) (A α β φ z : ℝ) (T : ℕ) (θ : ℝ) : ℝ :=
  let R : ℕ → ℝ := olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G)
  let u : ℕ → ℝ := olgUnemp (olgF A α θ) (fun m ↦ G (R (T - (m + 1))))
  ∑ n ∈ Finset.range (T - 1), u n / (∑ j ∈ Finset.range T, u j) * olgPhi G (R (T - (n + 2)))

/-- LS, (30.4.6), pp. 1293, 1296: **existence of the market equilibrium tightness.** With
Cobb–Douglas matching, `0 < α`, `0 ≤ φ < 1`, `c > 0`, `z < 1`, `T ≥ 2`, a continuous `G` with
`0 ≤ G ≤ 1` and `G < 1` below one, and any `θ̄ > 0` with `θ̄q(θ̄) ≤ 1` and
`β(1 − φ)q(θ̄)W(θ̄) ≤ c` (the vacancy cost is not too small), there is `θ ∈ (0, θ̄]` solving the
free-entry condition `q(θ) = c/(β(1 − φ)W(θ))`, where the reservation productivities and the
unemployment rates in `W` are themselves those generated by `θ`. -/
theorem olg_market_exists {G : ℝ → ℝ} {A α β φ c z θhi : ℝ} {T : ℕ} (hA : 0 < A)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c)
    (hz : z < 1) (hT : 2 ≤ T) (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1)
    (hG01 : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hθhi : 0 < θhi) (hfhi : olgF A α θhi ≤ 1)
    (hhi : β * (1 - φ) * cdq A α θhi * olgW G A α β φ z T θhi ≤ c) :
    ∃ θ, 0 < θ ∧ θ ≤ θhi ∧ cdq A α θ = c / (β * (1 - φ) * olgW G A α β φ z T θ) := by
  obtain ⟨hΦpos, hΦanti, hΦc⟩ := olg_phi_props hGc hG1
  have h1φ : 0 < 1 - φ := by linarith
  -- the job-finding probability is `Aθ^{1−α}`, increasing and continuous on `θ > 0`
  have hfpow : ∀ θ, 0 < θ → olgF A α θ = A * θ ^ (1 - α) := by
    intro θ hθ
    simp only [olgF, cdq]
    rw [Real.rpow_sub hθ, Real.rpow_one, Real.rpow_neg hθ.le]
    field_simp
  have hf0 : ∀ θ, 0 < θ → 0 ≤ olgF A α θ := fun θ hθ ↦ by
    rw [hfpow θ hθ]; positivity
  have hf1 : ∀ θ, 0 < θ → θ ≤ θhi → olgF A α θ ≤ 1 := by
    intro θ hθ hle
    rw [hfpow θ hθ]
    rw [hfpow θhi hθhi] at hfhi
    have := Real.rpow_le_rpow hθ.le hle (by linarith : 0 ≤ 1 - α)
    nlinarith
  -- lower bound for `W` on `(0, θ̄]`
  have hWlow : ∀ θ, 0 < θ → θ ≤ θhi →
      olgPhi G z / T ≤ olgW G A α β φ z T θ := by
    intro θ hθ hle
    set k := β * (1 - olgF A α θ * φ) with hkdef
    have hk : 0 < k := mul_pos hβ (by nlinarith [hf1 θ hθ hle, hf0 θ hθ])
    set R := olgRes z k (olgPhi G) with hRdef
    have hRle : ∀ n, R n ≤ z := by
      intro n; cases n with
      | zero => exact le_rfl
      | succ n => exact ((olg_res_strictAnti hk hz hΦpos hΦanti).2 n).le
    set u := olgUnemp (olgF A α θ) (fun m ↦ G (R (T - (m + 1)))) with hudef
    have hu01 : ∀ n, 0 ≤ u n ∧ u n ≤ 1 :=
      eq_30_4_1 (hf0 θ hθ) (hf1 θ hθ hle) (fun m ↦ hG01 _)
    have hutot0 : 1 ≤ ∑ j ∈ Finset.range T, u j := by
      have h0 : u 0 = 1 := rfl
      have := Finset.single_le_sum (f := u) (fun j _ ↦ (hu01 j).1)
        (Finset.mem_range.2 (by omega : 0 < T))
      linarith
    have hutotT : ∑ j ∈ Finset.range T, u j ≤ T := by
      have := Finset.sum_le_sum (s := Finset.range T) (fun j _ ↦ (hu01 j).2)
      simpa using this
    have hPhiz : ∀ n, olgPhi G z ≤ olgPhi G (R n) := by
      intro n
      rcases (hRle n).lt_or_eq with h | h
      · exact (hΦanti _ _ h hz.le).le
      · rw [h]
    have hterm : ∀ n ∈ Finset.range (T - 1),
        0 ≤ u n / (∑ j ∈ Finset.range T, u j) * olgPhi G (R (T - (n + 2))) := by
      intro n _
      exact mul_nonneg (div_nonneg (hu01 n).1 (by linarith))
        (hΦpos _ (lt_of_le_of_lt (hRle _) hz)).le
    have hsingle := Finset.single_le_sum hterm (Finset.mem_range.2 (by omega : 0 < T - 1))
    have hW : olgW G A α β φ z T θ =
        ∑ n ∈ Finset.range (T - 1),
          u n / (∑ j ∈ Finset.range T, u j) * olgPhi G (R (T - (n + 2))) := rfl
    rw [hW]
    refine le_trans ?_ hsingle
    have h0 : u 0 = 1 := rfl
    rw [h0]
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hz0 : 0 < olgPhi G z := hΦpos z hz
    have hutp : 0 < ∑ j ∈ Finset.range T, u j := by linarith
    calc olgPhi G z / T ≤ olgPhi G z / (∑ j ∈ Finset.range T, u j) :=
          div_le_div_of_nonneg_left hz0.le hutp hutotT
      _ ≤ 1 / (∑ j ∈ Finset.range T, u j) * olgPhi G (R (T - (0 + 2))) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (hPhiz _) hutp.le
  -- continuity of `W` on `(0, ∞)`
  have hfc : ContinuousOn (olgF A α) (Set.Ioi 0) := by
    intro θ hθ
    have : ContinuousAt (fun t : ℝ ↦ t * (A * t ^ (-α))) θ :=
      continuousAt_id.mul (continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hθ))))
    exact this.continuousWithinAt
  have hkc : ContinuousOn (fun θ ↦ β * (1 - olgF A α θ * φ)) (Set.Ioi 0) :=
    continuousOn_const.mul (continuousOn_const.sub (hfc.mul continuousOn_const))
  have hRc := fun n ↦ olg_res_continuousOn (b := z) hΦc hkc n
  have huc := olg_unemp_continuousOn hfc
    (gr := fun θ m ↦ G (olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G) (T - (m + 1))))
    (fun m ↦ hGc.comp_continuousOn (hRc _))
  have hWc : ContinuousOn (olgW G A α β φ z T) (Set.Icc 0 θhi ∩ Set.Ioi 0) := by
    have hsub : Set.Icc 0 θhi ∩ Set.Ioi 0 ⊆ Set.Ioi 0 := Set.inter_subset_right
    refine continuousOn_finsetSum _ fun n _ ↦ ?_
    refine ((huc n).mono hsub).div (continuousOn_finsetSum _ fun j _ ↦ (huc j).mono hsub)
      (fun θ hθ ↦ ?_) |>.mul ((hΦc.comp_continuousOn (hRc _)).mono hsub)
    have hu01 := eq_30_4_1 (hf0 θ hθ.2) (hf1 θ hθ.2 hθ.1.2)
      (gr := fun m ↦ G (olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G) (T - (m + 1))))
      (fun m ↦ hG01 _)
    have := Finset.single_le_sum (f := fun j ↦ olgUnemp (olgF A α θ)
      (fun m ↦ G (olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G) (T - (m + 1)))) j)
      (fun j _ ↦ (hu01 j).1) (Finset.mem_range.2 (by omega : 0 < T))
    have h0 : olgUnemp (olgF A α θ)
      (fun m ↦ G (olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G) (T - (m + 1)))) 0 = 1 := rfl
    simp only [h0] at this
    exact ne_of_gt (by linarith)
  -- choose the lower end `θ₀`
  have hΦz := hΦpos z hz
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  obtain ⟨θs, ⟨hθs, hqs⟩, -⟩ := fs_cdq_existsUnique hA hα0
    (div_pos (mul_pos hc hTpos) (mul_pos (mul_pos hβ h1φ) hΦz) :
      0 < c * T / (β * (1 - φ) * olgPhi G z))
  set θ0 := min θhi θs with hθ0
  have hθ0pos : 0 < θ0 := lt_min hθhi hθs
  have hθ0le : θ0 ≤ θhi := min_le_left _ _
  have hq0 : cdq A α θs ≤ cdq A α θ0 := by
    simp only [cdq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hθ0pos (min_le_right _ _) (by linarith)) hA.le
  set F : ℝ → ℝ := fun θ ↦ β * (1 - φ) * cdq A α θ * olgW G A α β φ z T θ with hF
  have hF0 : c ≤ F θ0 := by
    have hW0 := hWlow θ0 hθ0pos hθ0le
    have hcq0 : 0 ≤ cdq A α θ0 := (le_of_lt (fs_cdq_strict (α := α) hA hθ0pos).2.2)
    have hb : 0 < β * (1 - φ) := mul_pos hβ h1φ
    calc c = β * (1 - φ) * cdq A α θs * (olgPhi G z / T) := by
            rw [hqs]; field_simp
      _ ≤ β * (1 - φ) * cdq A α θ0 * (olgPhi G z / T) := by
            have : 0 ≤ olgPhi G z / T := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq0 hb.le) this
      _ ≤ F θ0 := by
            simp only [hF]
            exact mul_le_mul_of_nonneg_left hW0 (mul_nonneg hb.le hcq0)
  have hFc : ContinuousOn F (Set.Icc θ0 θhi) := by
    have hsub : Set.Icc θ0 θhi ⊆ Set.Icc 0 θhi ∩ Set.Ioi 0 := fun θ hθ ↦
      ⟨⟨hθ0pos.le.trans hθ.1, hθ.2⟩, lt_of_lt_of_le hθ0pos hθ.1⟩
    have hcq : ContinuousOn (cdq A α) (Set.Icc θ0 θhi) := fun θ hθ ↦
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
        (Or.inl (ne_of_gt (lt_of_lt_of_le hθ0pos hθ.1))))).continuousWithinAt
    exact (continuousOn_const.mul hcq).mul (hWc.mono hsub)
  obtain ⟨θ, hθI, hθF⟩ := intermediate_value_Icc' hθ0le hFc ⟨hhi, hF0⟩
  have hθpos : 0 < θ := lt_of_lt_of_le hθ0pos hθI.1
  have hWθ : 0 < olgW G A α β φ z T θ :=
    lt_of_lt_of_le (div_pos hΦz hTpos) (hWlow θ hθpos hθI.2)
  refine ⟨θ, hθpos, hθI.2, ?_⟩
  rw [eq_div_iff (by positivity)]
  simp only [hF] at hθF
  linarith

end LS.MatchingMechanics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Overlapping generations in one matching function: welfare and the optimal policy

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.4.4-30.4.5,
pp. 1298-1302.

The planner (equal Pareto weights, `β = 1`) chooses `θ`, the `R_i` and the `u_i`. Write
`a_i = u_{i−1}`, `X_i = ∫_{R_i}^1 ε dG`, `G_i = G(R_i)` and `λ_i` for the multipliers.

* The derivatives of the Lagrangian in `θ`, `R_i` and `u_i` are the printed first-order
  conditions (`olgp_foc_theta`, `olgp_foc_R`, `olgp_foc_u`, `olgp_foc_uT`), and they rearrange to
  (30.4.19)-(30.4.21) (`eq_30_4_19`, `eq_30_4_20`, `eq_30_4_21`).
* With `λ_i = R_i` and footnote 16 they become (30.4.22)-(30.4.23) (`eq_30_4_22`,
  `eq_30_4_23a`); the planner's `R_i` is increasing in age and `R_T = z − cθ < z`
  (`olgp_res`). (30.4.24)-(30.4.26) (`eq_30_4_24_26`).
* §30.4.5: with subsidies `δ_i`, (30.4.27)-(30.4.33) (`eq_30_4_27`, `eq_30_4_29`, `eq_30_4_30`,
  `eq_30_4_33`, `olgp_subsidy_consistent`). Under Hosios `φ = α` and `β = 1`, the subsidies
  `δ_T = cθ`, `δ_i = cθ(1 − κ̂_{i+1})` make the market reservation productivities equal the
  planner's at the planner's `θ`, and the free-entry condition (30.4.31) is then the planner's
  (30.4.22) (`olgp_implements`). Signs: `δ_T > 0`, `δ_i < 0` iff `κ̂_{i+1} > 1`, `δ` increasing in
  age (`olgp_subsidy_signs`); the `κ̂` average to one with weights summing to `1 − u_T/u < 1`, so
  `κ̂₂ > 1` (`olgp_kappa_weights`, `olgp_kappa_young`).
-/

namespace LS.MatchingMechanics

open Filter Topology MeasureTheory intervalIntegral

/-- LS, p. 1298: the derivative in `θ` of the planner's Lagrangian
`∑ᵢ[(aᵢθq(θ) + 1 − aᵢ)Xᵢ + zuᵢ] − cθu + ∑ᵢ λᵢ[aᵢ(1 − θq(θ)(1 − Gᵢ)) + (1 − aᵢ)Gᵢ − uᵢ]` is the
printed `θ` first-order condition
`∑ aᵢ[q + θq′]Xᵢ − cu − ∑ λᵢ[q + θq′](1 − Gᵢ)aᵢ`. -/
theorem olgp_foc_theta {q : ℝ → ℝ} {q' θ z c utot : ℝ} {T : ℕ} {a X Gi lam uu : ℕ → ℝ}
    (hq : HasDerivAt q q' θ) :
    HasDerivAt (fun t ↦ ∑ i ∈ Finset.Icc 2 T, ((a i * (t * q t) + 1 - a i) * X i + z * uu i)
        - c * t * utot
        + ∑ i ∈ Finset.Icc 2 T, lam i * (a i * (1 - t * q t * (1 - Gi i)) + (1 - a i) * Gi i
          - uu i))
      (∑ i ∈ Finset.Icc 2 T, a i * (q θ + θ * q') * X i - c * utot
        - ∑ i ∈ Finset.Icc 2 T, lam i * (q θ + θ * q') * (1 - Gi i) * a i) θ := by
  have hf : HasDerivAt (fun t ↦ t * q t) (q θ + θ * q') θ := by
    have := (hasDerivAt_id' θ).mul hq
    exact this.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t ↦ ∑ i ∈ Finset.Icc 2 T, ((a i * (t * q t) + 1 - a i) * X i
      + z * uu i)) (∑ i ∈ Finset.Icc 2 T, a i * (q θ + θ * q') * X i) θ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have := ((((hf.const_mul (a i)).add_const 1).sub_const (a i)).mul_const (X i)).add_const
      (z * uu i)
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ ∑ i ∈ Finset.Icc 2 T, lam i * (a i * (1 - t * q t * (1 - Gi i))
      + (1 - a i) * Gi i - uu i))
      (∑ i ∈ Finset.Icc 2 T, -(lam i * (q θ + θ * q') * (1 - Gi i) * a i)) θ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have := (((((hf.mul_const (1 - Gi i)).const_sub 1).const_mul (a i)).add_const
      ((1 - a i) * Gi i)).sub_const (uu i)).const_mul (lam i)
    exact this.congr_deriv (by ring)
  have h3 : HasDerivAt (fun t ↦ c * t * utot) (c * utot) θ := by
    exact (((hasDerivAt_id' θ).const_mul c).mul_const utot).congr_deriv (by ring)
  convert (h1.sub h3).add h2 using 1
  rw [Finset.sum_neg_distrib]; ring

/-- LS, (30.4.19), p. 1299: with `q + θq′ = (1 − α)q` (constant elasticity), the `θ` condition
is `cu = q(θ)(1 − α)∑ aᵢ[Xᵢ − λᵢ(1 − Gᵢ)]`. -/
theorem eq_30_4_19 {qθ q' θ α c utot : ℝ} {T : ℕ} {a X Gi lam : ℕ → ℝ}
    (hel : qθ + θ * q' = (1 - α) * qθ)
    (hfoc : ∑ i ∈ Finset.Icc 2 T, a i * (qθ + θ * q') * X i - c * utot
        - ∑ i ∈ Finset.Icc 2 T, lam i * (qθ + θ * q') * (1 - Gi i) * a i = 0) :
    c * utot = qθ * (1 - α) * ∑ i ∈ Finset.Icc 2 T, a i * (X i - lam i * (1 - Gi i)) := by
  rw [hel] at hfoc
  have e : qθ * (1 - α) * ∑ i ∈ Finset.Icc 2 T, a i * (X i - lam i * (1 - Gi i)) =
      ∑ i ∈ Finset.Icc 2 T, a i * ((1 - α) * qθ) * X i
        - ∑ i ∈ Finset.Icc 2 T, lam i * ((1 - α) * qθ) * (1 - Gi i) * a i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]; linarith

/-- LS, p. 1298: the derivative in `R_i` of the terms of the Lagrangian involving `R_i`,
`(aᵢθq + 1 − aᵢ)∫_{R}^1 εg(ε)dε + λᵢ[aᵢ(1 − θq(1 − G(R))) + (1 − aᵢ)G(R)]`, is the printed
`(aᵢθq + 1 − aᵢ)(−Rg(R)) + λᵢ[aᵢθqg(R) + (1 − aᵢ)g(R)]` (for a continuous density `g` of
`G`). -/
theorem olgp_foc_R {G g : ℝ → ℝ} {f ai lam R : ℝ} (hG : HasDerivAt G (g R) R)
    (hg : Continuous g) :
    HasDerivAt (fun x ↦ (ai * f + 1 - ai) * (∫ e in x..1, e * g e)
        + lam * (ai * (1 - f * (1 - G x)) + (1 - ai) * G x))
      ((ai * f + 1 - ai) * (-(R * g R)) + lam * (ai * f * g R + (1 - ai) * g R)) R := by
  have hc : Continuous (fun e ↦ e * g e) := continuous_id.mul hg
  have hI : HasDerivAt (fun x ↦ ∫ e in x..1, e * g e) (-(R * g R)) R := by
    have h := (hc.integral_hasStrictDerivAt 1 R).hasDerivAt.neg
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    change ∫ e in x..1, e * g e = -∫ y in (1 : ℝ)..x, y * g y
    exact integral_symm 1 x
  have hA := hI.const_mul (ai * f + 1 - ai)
  have hB := ((((hG.const_sub 1).const_mul f).const_sub 1).const_mul ai).add (hG.const_mul (1 - ai))
  have hC := hB.const_mul lam
  exact (hA.add hC).congr_deriv (by ring)

/-- LS, (30.4.20), p. 1299: when the density and the employment weight are nonzero, the `R_i`
condition gives `λᵢ = Rᵢ`. -/
theorem eq_30_4_20 {f ai lam R gR : ℝ} (hw : ai * f + 1 - ai ≠ 0) (hg : gR ≠ 0)
    (hfoc : (ai * f + 1 - ai) * (-(R * gR)) + lam * (ai * f * gR + (1 - ai) * gR) = 0) :
    lam = R := by
  have : (ai * f + 1 - ai) * gR * (lam - R) = 0 := by linear_combination hfoc
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hw hg)
  · linarith

/-- LS, p. 1298: the derivative in `u_i` (`i < T`) of the terms of the Lagrangian involving `u_i`
is the printed `z − cθ − λᵢ + [θq − 1]X_{i+1} + λ_{i+1}{1 − θq[1 − G_{i+1}] − G_{i+1}}`. -/
theorem olgp_foc_u {z c θ f lam lam' X' G' : ℝ} (x : ℝ) :
    HasDerivAt (fun u ↦ z * u - c * θ * u + (u * f + 1 - u) * X' - lam * u
        + lam' * (u * (1 - f * (1 - G')) + (1 - u) * G'))
      (z - c * θ - lam + (f - 1) * X' + lam' * (1 - f * (1 - G') - G')) x := by
  have h := (hasDerivAt_id x)
  have := ((((h.const_mul z).sub (h.const_mul (c * θ))).add
    (((h.mul_const f).add_const 1).sub h |>.mul_const X')).sub (h.const_mul lam)).add
    (((h.mul_const (1 - f * (1 - G'))).add ((h.const_sub 1).mul_const G')).const_mul lam')
  convert this using 1
  · funext u; simp
  · ring

/-- LS, (30.4.21), p. 1299: the `u_i` condition rearranges to
`λᵢ = z − cθ − [1 − θq]{X_{i+1} − λ_{i+1}[1 − G_{i+1}]}`. -/
theorem eq_30_4_21 {z c θ f lam lam' X' G' : ℝ}
    (hfoc : z - c * θ - lam + (f - 1) * X' + lam' * (1 - f * (1 - G') - G') = 0) :
    lam = z - c * θ - (1 - f) * (X' - lam' * (1 - G')) := by
  linear_combination (-1 : ℝ) * hfoc

/-- LS, p. 1298: in the last period the terms involving `u_T` are `zu_T − cθu_T − λ_Tu_T`, with
derivative `z − cθ − λ_T`, so `λ_T = z − cθ`. -/
theorem olgp_foc_uT {z c θ lam : ℝ} (x : ℝ) :
    HasDerivAt (fun u ↦ z * u - c * θ * u - lam * u) (z - c * θ - lam) x ∧
    (z - c * θ - lam = 0 → lam = z - c * θ) := by
  refine ⟨?_, fun h ↦ by linarith⟩
  have h := hasDerivAt_id x
  convert ((h.const_mul z).sub (h.const_mul (c * θ))).sub (h.const_mul lam) using 1
  · funext u; simp
  · ring

/-- LS, (30.4.22), p. 1299: substituting `λᵢ = Rᵢ` into (30.4.19) and footnote 16,
`Xᵢ = Rᵢ(1 − Gᵢ) + Φ(Rᵢ)`, gives `q(θ) = c/((1 − α)∑ (aᵢ/u)Φ(Rᵢ))`. -/
theorem eq_30_4_22 {qθ α c utot : ℝ} {T : ℕ} {a X Gi R Φ : ℕ → ℝ} (hα : α < 1)
    (hu : 0 < utot) (hW : 0 < ∑ i ∈ Finset.Icc 2 T, a i / utot * Φ i)
    (hX : ∀ i, X i = R i * (1 - Gi i) + Φ i)
    (h19 : c * utot = qθ * (1 - α) * ∑ i ∈ Finset.Icc 2 T, a i * (X i - R i * (1 - Gi i))) :
    qθ = c / ((1 - α) * ∑ i ∈ Finset.Icc 2 T, a i / utot * Φ i) := by
  have e : ∑ i ∈ Finset.Icc 2 T, a i * (X i - R i * (1 - Gi i)) =
      utot * ∑ i ∈ Finset.Icc 2 T, a i / utot * Φ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hX]; field_simp; ring
  rw [e] at h19
  have h1 : 0 < 1 - α := by linarith
  rw [eq_div_iff (by positivity)]
  have : utot * (c - qθ * ((1 - α) * ∑ i ∈ Finset.Icc 2 T, a i / utot * Φ i)) = 0 := by
    linear_combination h19
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- LS, (30.4.23), p. 1299: with `λᵢ = Rᵢ`, `λ_{i+1} = R_{i+1}` and footnote 16, (30.4.21)
is `Rᵢ = z − cθ − [1 − θq]Φ(R_{i+1})` (30.4.23a); the last period gives `R_T = z − cθ`
(30.4.23b). -/
theorem eq_30_4_23a {z c θ f R R' G' Φ' X' : ℝ} (hX : X' = R' * (1 - G') + Φ')
    (h21 : R = z - c * θ - (1 - f) * (X' - R' * (1 - G'))) :
    R = z - c * θ - (1 - f) * Φ' := by
  rw [h21, hX]; ring

/-- LS, p. 1299: given `θ`, the planner's reservation productivity (30.4.23) is strictly
increasing in age (when `0 ≤ θq < 1`, `z − cθ < 1`), and in the last period it is
`z − cθ < z`, below the market's `R_T = z` (30.4.14b). -/
theorem olgp_res {G : ℝ → ℝ} {z c θ f : ℝ} (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1)
    (hf : f < 1) (hb : z - c * θ < 1) (hc : 0 < c) (hθ : 0 < θ) :
    StrictAnti (olgRes (z - c * θ) (1 - f) (olgPhi G)) ∧
    olgRes (z - c * θ) (1 - f) (olgPhi G) 0 < olgRes z (1 - f) (olgPhi G) 0 := by
  obtain ⟨hp, ha, -⟩ := olg_phi_props hGc hG1
  refine ⟨(olg_res_strictAnti (by linarith) hb hp ha).1, ?_⟩
  change z - c * θ < z
  have : 0 < c * θ := mul_pos hc hθ
  linarith

/-- LS, (30.4.24)-(30.4.26), p. 1300: substituting (30.4.22), `q = c/((1 − α)W)`, into
(30.4.23a), with `κ̂_{i+1} = Φ(R_{i+1})/W`,
`Rᵢ + Φ(R_{i+1}) = z − cθ + θcκ̂_{i+1}/(1 − α) = z − cθ(1 − κ̂_{i+1}) + αθcκ̂_{i+1}/(1 − α)`. -/
theorem eq_30_4_24_26 {z c θ q α R Φ' W : ℝ} (hα : α < 1) (hW : 0 < W)
    (h22 : q = c / ((1 - α) * W)) (h23 : R = z - c * θ - (1 - θ * q) * Φ') :
    R + Φ' = z - c * θ + θ * c / (1 - α) * (Φ' / W) ∧
    R + Φ' = z - c * θ * (1 - Φ' / W) + α / (1 - α) * θ * c * (Φ' / W) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  have key : R + Φ' = z - c * θ + θ * c / (1 - α) * (Φ' / W) := by
    rw [h23, h22]; field_simp; ring
  refine ⟨key, ?_⟩
  rw [key]; field_simp; ring

/-- LS, (30.4.27), p. 1300: with an employment subsidy `δᵢ`, the surplus is
`max{ε + δᵢ − z + β[1 − θqφ]I, 0} = max{ε − Rᵢ, 0}` with `Rᵢ = z − δᵢ − β[1 − θqφ]I`. -/
theorem eq_30_4_27 {ε δ z k I R : ℝ} (h : R = z - δ - k * I) :
    max (ε + δ - z + k * I) 0 = max (ε - R) 0 := by
  rw [h]; ring_nf

/-- LS, (30.4.28)-(30.4.29), pp. 1300-1301: with the subsidy in the firm's value (30.4.28), the
same steps as for (30.4.18) give `wᵢ(ε) = z + φ[ε + δᵢ − z + θcκ_{i+1}]`. -/
theorem eq_30_4_29 {ε δ w z β φ θ c κ' JI EI GR U' U J E : ℝ} (hφ1 : φ < 1)
    (hJ : J = ε + δ - w + β * (JI + GR * 0)) (hE : E = w + β * (EI + GR * U'))
    (hN : E - U = φ * (J + E - U)) (hNI : EI - φ * (JI + EI) = (1 - φ) * ((1 - GR) * U'))
    (h15 : U = z + β * U' + φ / (1 - φ) * θ * c * κ') :
    w = z + φ * (ε + δ - z + θ * c * κ') :=
  (eq_30_4_18 (ε := ε + δ) hφ1 (by rw [hJ]) hE hN hNI h15).2

/-- LS, (30.4.30), p. 1301: the reservation productivity makes the firm's value zero,
`J(R) = 0`; with `J′ = (1 − φ)S′` and (30.4.13), `0 = R + δ − w(R) + β(1 − φ)Φ(R′)`. -/
theorem eq_30_4_30 {R δ w β φ SI Φ' : ℝ} (hJ : (0 : ℝ) = R + δ - w + β * ((1 - φ) * SI))
    (h13 : SI = Φ') : 0 = R + δ - w + β * (1 - φ) * Φ' := by
  rw [hJ, h13]; ring

/-- LS, (30.4.33), p. 1301: substituting the wage (30.4.29) at `ε = R` into (30.4.30), with
`κ_{i+1} = κ̂_{i+1}` (30.4.32), gives `R + βΦ(R′) = z − δ + φθcκ̂_{i+1}/(1 − φ)`. -/
theorem eq_30_4_33 {R δ z β φ θ c κ Φ' : ℝ} (hφ1 : φ < 1)
    (h30 : 0 = R + δ - (z + φ * (R + δ - z + θ * c * κ)) + β * (1 - φ) * Φ') :
    R + β * Φ' = z - δ + φ / (1 - φ) * θ * c * κ := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  field_simp
  linear_combination (-1 : ℝ) * h30

/-- LS, (30.4.27), (30.4.31) and (30.4.33), p. 1301: given the free-entry condition
`q = c/(β(1 − φ)W)` (30.4.31) and `κ̂ = Φ(R′)/W`, the reservation productivity from (30.4.27),
`R = z − δ − β[1 − θqφ]Φ(R′)`, satisfies (30.4.33), and conversely. -/
theorem olgp_subsidy_consistent {R δ z β φ θ c q W Φ' : ℝ} (hβ : 0 < β) (hφ1 : φ < 1)
    (hW : 0 < W) (h31 : q = c / (β * (1 - φ) * W)) :
    R = z - δ - β * (1 - θ * q * φ) * Φ' ↔
      R + β * Φ' = z - δ + φ / (1 - φ) * θ * c * (Φ' / W) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  rw [h31]
  constructor <;> intro h
  · rw [h]; field_simp; ring
  · field_simp at h ⊢; linear_combination h

/-- LS, pp. 1301-1302: **the optimal policy.** Under Hosios `φ = α` and `β = 1`, let the
planner's `(θ, R^p)` satisfy (30.4.22)-(30.4.23), `q = c/((1 − α)W)`. With the subsidies
`δ_T = cθ`, `δ_{i} = cθ(1 − κ̂_{i+1})`, `κ̂_{i+1} = Φ(R^p_{i+1})/W`, every market reservation
productivity solving (30.4.33) (and `R_T = z − δ_T`) equals the planner's; and the market's
free-entry condition (30.4.31) at `β = 1`, `φ = α` is the planner's (30.4.22). Indices are times
to retirement. -/
theorem olgp_implements {Φ : ℝ → ℝ} {z c θ q α W : ℝ} {Rm δ : ℕ → ℝ} (hα : α < 1) (hW : 0 < W)
    (h22 : q = c / ((1 - α) * W))
    (hδ0 : δ 0 = c * θ)
    (hδ : ∀ n, δ (n + 1) = c * θ * (1 - Φ (olgRes (z - c * θ) (1 - θ * q) Φ n) / W))
    (hm0 : Rm 0 = z - δ 0)
    (hm : ∀ n, Rm (n + 1) + 1 * Φ (Rm n) = z - δ (n + 1) + α / (1 - α) * θ * c * (Φ (Rm n) / W)) :
    (∀ n, Rm n = olgRes (z - c * θ) (1 - θ * q) Φ n) ∧
    (q = c / (1 * (1 - α) * W) ↔ q = c / ((1 - α) * W)) := by
  refine ⟨fun n ↦ ?_, by rw [one_mul]⟩
  induction n with
  | zero => rw [hm0, hδ0]; rfl
  | succ n ih =>
    have hp := (eq_30_4_24_26 (R := olgRes (z - c * θ) (1 - θ * q) Φ (n + 1))
      (Φ' := Φ (olgRes (z - c * θ) (1 - θ * q) Φ n)) hα hW h22 rfl).2
    have := hm n
    rw [ih, hδ n] at this
    linarith

/-- LS, pp. 1301-1302: the subsidy in the last period is `δ_T = cθ > 0`; at earlier ages
`δᵢ = cθ(1 − κ̂_{i+1}) < 0` (a tax) iff `κ̂_{i+1} > 1`; and since `κ̂` decreases with age, the
subsidy increases with age. -/
theorem olgp_subsidy_signs {c θ κ κ' : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    0 < c * θ ∧ (c * θ * (1 - κ) < 0 ↔ 1 < κ) ∧
    (κ' < κ → c * θ * (1 - κ) < c * θ * (1 - κ')) := by
  have h : 0 < c * θ := mul_pos hc hθ
  refine ⟨h, ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩, fun h1 ↦ ?_⟩
  · by_contra hk; nlinarith [not_lt.1 hk]
  · nlinarith
  · nlinarith

/-- LS, p. 1302: with weights `uᵢ/u` (`i = 1, …, T − 1`) and `W = ∑ (uᵢ/u)Φ(R_{i+1})`, the
`κ̂_{i+1} = Φ(R_{i+1})/W` average to one, `∑ (uᵢ/u)κ̂_{i+1} = 1`, while the weights sum to
`1 − u_T/u`, which is less than one when `u_T > 0`. (The missing weight is that of the oldest
cohort, `u_T`.) -/
theorem olgp_kappa_weights {T : ℕ} {u Φ : ℕ → ℝ} {utot W : ℝ} (hu : 0 < utot) (hW : 0 < W)
    (hWdef : W = ∑ i ∈ Finset.range T, u i / utot * Φ i)
    (htot : utot = ∑ i ∈ Finset.range T, u i + u T) :
    ∑ i ∈ Finset.range T, u i / utot * (Φ i / W) = 1 ∧
    ∑ i ∈ Finset.range T, u i / utot = 1 - u T / utot := by
  refine ⟨?_, ?_⟩
  · have : ∑ i ∈ Finset.range T, u i / utot * (Φ i / W) =
        (∑ i ∈ Finset.range T, u i / utot * Φ i) / W := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ← hWdef, div_self hW.ne']
  · rw [← Finset.sum_div, eq_sub_iff_add_eq, ← add_div, ← htot, div_self hu.ne']

/-- LS, p. 1302: if nonnegative weights summing to less than one give the values `v` (the `κ̂`,
indexed by age from the youngest) the weighted sum one, and `v` decreases with age, then the
youngest value exceeds one: `κ̂₂ > 1`. -/
theorem olgp_kappa_young {T : ℕ} {w v : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i ∈ Finset.range T, w i < 1) (hone : ∑ i ∈ Finset.range T, w i * v i = 1)
    (hv : Antitone v) : 1 < v 0 := by
  by_contra h'
  have h := not_lt.1 h'
  have : ∑ i ∈ Finset.range T, w i * v i ≤ ∑ i ∈ Finset.range T, w i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (hv (Nat.zero_le i)).trans h
    nlinarith [hw i]
  linarith

end LS.MatchingMechanics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Directed search: age-specific matching functions

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.5.1-30.5.3,
pp. 1303-1309 (after Menzio, Telyukova and Visschers).

Each age has its own matching function. Indices are times to retirement `n = T − i`
(`n = 0` is age `T`); `β̃ = β(1 − s)`, `β(1 + r) = 1`, Cobb–Douglas `q(θ) = Aθ^{−α}`.

* (30.5.5), (30.5.8), (30.5.9): free entry, the unemployed value, and the surplus recursion
  `Sᵢ = y − z − φcθᵢ/(1 − φ) + β̃S_{i+1}` with its forward solution (`eq_30_5_5`, `eq_30_5_8`,
  `eq_30_5_9`, `ds_forward`, `eq_30_5_9_sum`).
* (30.5.10)-(30.5.14): the two wage expressions and the tightness equation (`eq_30_5_10`,
  `eq_30_5_11`, `eq_30_5_12`, `eq_30_5_13`, `eq_30_5_14`). The middle term printed after
  (30.5.11), `1 − r − (1 − s)`, should be `1 + r − (1 − s)` (`ds_slip_30_5_11`).
* The backward recursion `θ_T = 0`, `q(θᵢ) = c/(β(1 − φ)S_{i+1})` (`dsTheta`, `dsS`, `dsTight`)
  solves (30.5.14) at every age, uniquely (`ds_eqm_30_5_14`, `ds_eqm_unique`), and with the
  values it defines every Bellman equation (30.5.1)-(30.5.7) holds: a block-recursive equilibrium
  (`ds_equilibrium`). (30.5.15) (`eq_30_5_15`); footnote 18 (`ds_fn18`).
* §30.5.2, **corrected**: if the infinitely-lived tightness `θ^∞` satisfies
  `φθ^∞q(θ^∞) < α(1 − s)`, then `0 < Sᵢ < S^∞`, surpluses and tightnesses strictly decrease with
  age, `θᵢ < θ^∞`, the job-finding rate decreases with age (`ds_monotone`), and young workers'
  tightness converges to `θ^∞` (`ds_tendsto`); an instance (`ds_instance`). Without such a
  condition the claims fail (`ds_counterexample`).
* (30.5.16): the steady-state unemployment rates stay in `[0, 1]` (`eq_30_5_16`).
-/

namespace LS.MatchingMechanics

open Filter Topology LS.SearchMatchingLotteries

/-- LS, (30.5.5), p. 1303: `V_i = −c + βq(θᵢ)J_{i+1} = 0` iff `q(θᵢ) = c/(βJ_{i+1})`. -/
theorem eq_30_5_5 {β c q J' : ℝ} (hβ : 0 < β) (hJ : 0 < J') :
    (0 : ℝ) = -c + β * q * J' ↔ q = c / (β * J') := by
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- LS, (30.5.8), p. 1304: substituting (30.5.5) and the Nash split (30.5.7) at age `i + 1` into
(30.5.4) gives `Uᵢ = z + βU_{i+1} + φcθᵢ/(1 − φ)`. -/
theorem eq_30_5_8 {z β θ q c φ U U' E' J' : ℝ} (hβ : 0 < β) (hJ : 0 < J') (hφ1 : φ < 1)
    (h4 : U = z + β * θ * q * E' + β * (1 - θ * q) * U') (h5 : q = c / (β * J'))
    (h7 : E' - U' = φ / (1 - φ) * J') :
    U = z + β * U' + φ / (1 - φ) * c * θ := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have : U = z + β * U' + β * θ * q * (E' - U') := by rw [h4]; ring
  rw [this, h7, h5]; field_simp

/-- LS, (30.5.9), p. 1304: from (30.5.1), (30.5.3), (30.5.8) and `S_{i+1} = J_{i+1} + E_{i+1} −
U_{i+1}`, the surplus satisfies `Sᵢ = y − z − φcθᵢ/(1 − φ) + β(1 − s)S_{i+1}`. -/
theorem eq_30_5_9 {y z w β s c θ φ J J' E E' U U' : ℝ} (h1 : J = y - w + β * (1 - s) * J')
    (h3 : E = w + β * ((1 - s) * E' + s * U')) (h8 : U = z + β * U' + φ / (1 - φ) * c * θ) :
    J + E - U = y - z - φ / (1 - φ) * c * θ + β * (1 - s) * (J' + E' - U') := by
  rw [h1, h3, h8]; ring

/-- Solving a recursion forward (LS, (30.5.9), (30.5.10), (30.5.12)): if `S(0) = a(0)` and
`S(n + 1) = a(n + 1) + β̃S(n)`, then `S(n) = ∑_{j=0}^{n} β̃^j a(n − j)`. -/
theorem ds_forward {S a : ℕ → ℝ} {bt : ℝ} (h0 : S 0 = a 0)
    (h : ∀ n, S (n + 1) = a (n + 1) + bt * S n)
    (n : ℕ) : S n = ∑ j ∈ Finset.range (n + 1), bt ^ j * a (n - j) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih, Finset.sum_range_succ' _ (n + 1), Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, Nat.add_sub_add_right]; ring

/-- LS, (30.5.9), p. 1304, last line: with `S_{T+1} = 0`, the surplus at time to retirement `n` is
`∑_{j=0}^{n} β̃^j[y − z − φcθ_{n−j}/(1 − φ)]`. -/
theorem eq_30_5_9_sum {S θ : ℕ → ℝ} {y z c φ bt : ℝ}
    (h0 : S 0 = y - z - φ / (1 - φ) * c * θ 0)
    (h : ∀ n, S (n + 1) = y - z - φ / (1 - φ) * c * θ (n + 1) + bt * S n) (n : ℕ) :
    S n = ∑ j ∈ Finset.range (n + 1), bt ^ j * (y - z - φ / (1 - φ) * c * θ (n - j)) :=
  ds_forward (a := fun m ↦ y - z - φ / (1 - φ) * c * θ m) h0 h n

/-- LS, (30.5.10), p. 1304: solving (30.5.1) forward,
`J_{i+1} = (1 − β̃^{T−i})/(1 − β̃)·y − ∑ β̃^j w_{i+1+j}` (here `n + 1 = T − i`). -/
theorem eq_30_5_10 {J w : ℕ → ℝ} {y bt : ℝ} (hb : bt ≠ 1) (h0 : J 0 = y - w 0)
    (h : ∀ n, J (n + 1) = y - w (n + 1) + bt * J n) (n : ℕ) :
    J n = (1 - bt ^ (n + 1)) / (1 - bt) * y -
      ∑ j ∈ Finset.range (n + 1), bt ^ j * w (n - j) := by
  rw [ds_forward (a := fun m ↦ y - w m) h0 h n]
  have hb' : (1 - bt) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have hg := geom_sum_mul_neg bt (n + 1)
  have : ∑ j ∈ Finset.range (n + 1), bt ^ j * (y - w (n - j)) =
      (∑ j ∈ Finset.range (n + 1), bt ^ j) * y -
        ∑ j ∈ Finset.range (n + 1), bt ^ j * w (n - j) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, ← hg]; field_simp

/-- LS, (30.5.11), pp. 1304-1305: with `q(θᵢ) = c/(βJ_{i+1})`, `β(1 + r) = 1` and
`β⁻¹[1 − β(1 − s)] = r + s`,
`[1 − β̃]∑ β̃^j w_{i+1+j} = (1 − β̃^{T−i})y − (r + s)c/q(θᵢ)`. -/
theorem eq_30_5_11 {β r s y c q J Wsum B : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1)
    (hb : β * (1 - s) ≠ 1) (hq : 0 < q) (hc : 0 < c)
    (hJ : J = (1 - B) / (1 - β * (1 - s)) * y - Wsum)
    (h5 : q = c / (β * J)) :
    (1 - β * (1 - s)) * Wsum = (1 - B) * y - (r + s) * c / q := by
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  have hb' : (1 - β * (1 - s)) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have hJ0 : J ≠ 0 := by
    rintro h; rw [h, mul_zero, div_zero] at h5; exact hq.ne' h5
  have : (r + s) * c / q = (1 - β * (1 - s)) * J := by
    rw [h5, hk]; field_simp
  rw [this, hJ]; field_simp; ring

/-- LS, p. 1305 (printed slip after (30.5.11)): `β⁻¹[1 − β(1 − s)] = 1 + r − (1 − s) = r + s`;
the printed middle term `1 − r − (1 − s) = s − r` equals `r + s` only when `r = 0`. -/
theorem ds_slip_30_5_11 {β r s : ℝ} (hβ : β * (1 + r) = 1) :
    β⁻¹ * (1 - β * (1 - s)) = 1 + r - (1 - s) ∧ 1 + r - (1 - s) = r + s ∧
    (1 - r - (1 - s) = r + s ↔ r = 0) := by
  have h1 : β⁻¹ = 1 + r := by rw [inv_eq_of_mul_eq_one_right hβ]
  refine ⟨by rw [h1]; linear_combination (-(1 - s)) * hβ, by ring, ?_⟩
  constructor <;> intro h <;> linarith

/-- LS, (30.5.12), p. 1305: from (30.5.3) and (30.5.8), `Eᵢ − Uᵢ = wᵢ − z − φcθᵢ/(1 − φ) +
β̃(E_{i+1} − U_{i+1})`; solving forward,
`E − U = ∑ β̃^j w − (1 − β̃^{n+1})/(1 − β̃)·z − φc/(1 − φ)·∑ β̃^j θ`. -/
theorem eq_30_5_12 {D w θ : ℕ → ℝ} {z c φ bt : ℝ} (hb : bt ≠ 1)
    (h0 : D 0 = w 0 - z - φ / (1 - φ) * c * θ 0)
    (h : ∀ n, D (n + 1) = w (n + 1) - z - φ / (1 - φ) * c * θ (n + 1) + bt * D n) (n : ℕ) :
    D n = ∑ j ∈ Finset.range (n + 1), bt ^ j * w (n - j) - (1 - bt ^ (n + 1)) / (1 - bt) * z
      - φ / (1 - φ) * c * ∑ j ∈ Finset.range (n + 1), bt ^ j * θ (n - j) := by
  rw [ds_forward (a := fun m ↦ w m - z - φ / (1 - φ) * c * θ m) h0 h n]
  have hb' : (1 - bt) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have hg := geom_sum_mul_neg bt (n + 1)
  have hgs : ∑ j ∈ Finset.range (n + 1), bt ^ j = (1 - bt ^ (n + 1)) / (1 - bt) := by
    rw [eq_div_iff hb', hg]
  rw [← hgs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- LS, p. 1305: the one-step form of (30.5.12), from (30.5.3) and (30.5.8). -/
theorem ds_EU_step {w z β s c θ φ E E' U U' : ℝ} (h3 : E = w + β * ((1 - s) * E' + s * U'))
    (h8 : U = z + β * U' + φ / (1 - φ) * c * θ) :
    E - U = w - z - φ / (1 - φ) * c * θ + β * (1 - s) * (E' - U') := by
  rw [h3, h8]; ring

/-- LS, (30.5.13), p. 1305: substituting (30.5.10) and (30.5.12) into
`(1 − φ)(E_{i+1} − U_{i+1}) = φJ_{i+1}` gives
`[1 − β̃]∑ β̃^j w = (1 − β̃^{T−i})[φy + (1 − φ)z] + [1 − β̃]φc∑ β̃^j θ`. -/
theorem eq_30_5_13 {y z c φ bt B Wsum Θsum J D : ℝ} (hφ1 : φ < 1) (hb : bt ≠ 1)
    (hJ : J = (1 - B) / (1 - bt) * y - Wsum)
    (hD : D = Wsum - (1 - B) / (1 - bt) * z - φ / (1 - φ) * c * Θsum)
    (h7 : (1 - φ) * D = φ * J) :
    (1 - bt) * Wsum = (1 - B) * (φ * y + (1 - φ) * z) + (1 - bt) * φ * c * Θsum := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hb' : (1 - bt) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  rw [hJ, hD] at h7
  field_simp at h7
  linear_combination h7

/-- LS, (30.5.14), p. 1305: equating (30.5.11) and (30.5.13),
`[1 − β̃]φc/(1 − φ)·∑ β̃^j θ_{i+1+j} = (1 − β̃^{T−i})[y − z] − (r + s)c/((1 − φ)q(θᵢ))`. -/
theorem eq_30_5_14 {y z c φ bt B Wsum Θsum r s q : ℝ} (hφ1 : φ < 1) (hq : 0 < q)
    (h11 : (1 - bt) * Wsum = (1 - B) * y - (r + s) * c / q)
    (h13 : (1 - bt) * Wsum = (1 - B) * (φ * y + (1 - φ) * z) + (1 - bt) * φ * c * Θsum) :
    (1 - bt) * (φ / (1 - φ)) * c * Θsum = (1 - B) * (y - z) - (r + s) * c / ((1 - φ) * q) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have : (1 - B) * y - (r + s) * c / q =
      (1 - B) * (φ * y + (1 - φ) * z) + (1 - bt) * φ * c * Θsum := by rw [← h11, h13]
  have key : (1 - bt) * φ * c * Θsum = (1 - B) * (1 - φ) * (y - z) - (r + s) * c / q := by
    linarith
  have e1 : (1 - bt) * (φ / (1 - φ)) * c * Θsum = ((1 - bt) * φ * c * Θsum) / (1 - φ) := by ring
  have e2 : (1 - B) * (y - z) - (r + s) * c / ((1 - φ) * q) =
      ((1 - B) * (1 - φ) * (y - z) - (r + s) * c / q) / (1 - φ) := by field_simp
  rw [e1, e2, key]

/-- The tightness solving `q(θ) = c/(β(1 − φ)S)` with Cobb–Douglas matching:
`θ = (Aβ(1 − φ)S/c)^{1/α}`. -/
noncomputable def dsTheta (A α β φ c S : ℝ) : ℝ := (A * β * (1 - φ) * S / c) ^ α⁻¹

/-- The equilibrium surplus by time to retirement: `S(0) = S_T = y − z` (as `θ_T = 0`),
`S(n + 1) = y − z − φcθ(n + 1)/(1 − φ) + β(1 − s)S(n)` with `θ(n + 1) = dsTheta(S(n))`
(LS, (30.5.5), (30.5.7), (30.5.9)). -/
noncomputable def dsS (A α β s φ c y z : ℝ) : ℕ → ℝ
  | 0 => y - z
  | n + 1 => y - z - φ / (1 - φ) * c * dsTheta A α β φ c (dsS A α β s φ c y z n)
      + β * (1 - s) * dsS A α β s φ c y z n

/-- The equilibrium tightness by time to retirement: `θ(0) = θ_T = 0`,
`θ(n + 1) = dsTheta(S(n))` (LS, p. 1306). -/
noncomputable def dsTight (A α β s φ c y z : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => dsTheta A α β φ c (dsS A α β s φ c y z n)

/-- For `S > 0`, `dsTheta(S) > 0` solves `q(θ) = c/(β(1 − φ)S)`, and it is the only positive
solution. -/
theorem ds_theta_q {A α β φ c S : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hφ1 : φ < 1)
    (hc : 0 < c) (hS : 0 < S) :
    0 < dsTheta A α β φ c S ∧ cdq A α (dsTheta A α β φ c S) = c / (β * (1 - φ) * S) ∧
    ∀ θ, 0 < θ → cdq A α θ = c / (β * (1 - φ) * S) → θ = dsTheta A α β φ c S := by
  have h1 : 0 < 1 - φ := by linarith
  have hK : 0 < A * β * (1 - φ) * S / c := by positivity
  have hpos : 0 < dsTheta A α β φ c S := Real.rpow_pos_of_pos hK _
  have hq : cdq A α (dsTheta A α β φ c S) = c / (β * (1 - φ) * S) := by
    simp only [cdq, dsTheta]
    rw [Real.rpow_neg (Real.rpow_pos_of_pos hK _).le, Real.rpow_inv_rpow hK.le hα.ne']
    field_simp
  refine ⟨hpos, hq, fun θ hθ h ↦ ?_⟩
  obtain ⟨t, -, ht⟩ := fs_cdq_existsUnique hA hα (by positivity : 0 < c / (β * (1 - φ) * S))
  exact (ht θ ⟨hθ, h⟩).trans (ht _ ⟨hpos, hq⟩).symm

/-- `dsTheta` is strictly increasing in the surplus on `S ≥ 0`. -/
theorem ds_theta_strictMono {A α β φ c : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hφ1 : φ < 1) (hc : 0 < c) : StrictMonoOn (dsTheta A α β φ c) (Set.Ici 0) := by
  intro x hx y _ hxy
  have h1 : 0 < 1 - φ := by linarith
  have hk : 0 < A * β * (1 - φ) / c := by positivity
  simp only [dsTheta]
  refine Real.rpow_lt_rpow (by have := Set.mem_Ici.1 hx; positivity) ?_ (inv_pos.2 hα)
  have := mul_lt_mul_of_pos_left hxy hk
  calc A * β * (1 - φ) * x / c = A * β * (1 - φ) / c * x := by ring
    _ < A * β * (1 - φ) / c * y := this
    _ = A * β * (1 - φ) * y / c := by ring

/-- The convexity bound `x^p − y^p ≤ p x^p (x − y)/x` for `0 ≤ y ≤ x`, `x > 0`, `p ≥ 1`. -/
theorem ds_rpow_convex {x y p : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : 0 < x) (hp : 1 ≤ p) :
    x ^ p - y ^ p ≤ p * x ^ p * (x - y) / x := by
  have hs : -1 ≤ y / x - 1 := by have := div_nonneg hy hx.le; linarith
  have h := one_add_mul_self_le_rpow_one_add hs hp
  rw [add_sub_cancel, Real.div_rpow hy hx.le] at h
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  rw [le_div_iff₀ hxp] at h
  rw [le_div_iff₀ hx]
  have : (1 + p * (y / x - 1)) * x ^ p * x = x ^ p * x + p * x ^ p * (y - x) := by
    field_simp
  nlinarith [this]

/-- LS, (30.5.14), p. 1305, **the equilibrium solves it**: if `S(n) > 0`, then `θ(n + 1)` satisfies
`q(θ(n + 1)) = c/(β(1 − φ)S(n))` and
`[1 − β̃]φc/(1 − φ)·∑_{j=0}^{n} β̃^j θ(n − j) =
(1 − β̃^{n+1})(y − z) − (r + s)c/((1 − φ)q(θ(n+1)))`.
-/
theorem ds_eqm_30_5_14 {A α β r s φ c y z : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β * (1 + r) = 1) (hφ1 : φ < 1) (hc : 0 < c) (n : ℕ)
    (hS : 0 < dsS A α β s φ c y z n) :
    cdq A α (dsTight A α β s φ c y z (n + 1)) = c / (β * (1 - φ) * dsS A α β s φ c y z n) ∧
    (1 - β * (1 - s)) * (φ / (1 - φ)) * c *
        ∑ j ∈ Finset.range (n + 1), (β * (1 - s)) ^ j * dsTight A α β s φ c y z (n - j) =
      (1 - (β * (1 - s)) ^ (n + 1)) * (y - z) -
        (r + s) * c / ((1 - φ) * cdq A α (dsTight A α β s φ c y z (n + 1))) := by
  obtain ⟨-, hq, -⟩ := ds_theta_q hA hα hβ0 hφ1 hc hS
  have hq' : cdq A α (dsTight A α β s φ c y z (n + 1)) =
      c / (β * (1 - φ) * dsS A α β s φ c y z n) := hq
  refine ⟨hq', ?_⟩
  set bt := β * (1 - s) with hbt
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hk : 1 - bt = β * (r + s) := by rw [hbt]; linear_combination (-1 : ℝ) * hβ
  have hsum := eq_30_5_9_sum (S := dsS A α β s φ c y z) (θ := dsTight A α β s φ c y z)
    (bt := bt) (by simp [dsS, dsTight]) (fun m ↦ rfl) n
  have hg := geom_sum_mul_neg bt (n + 1)
  have e1 : (r + s) * c / ((1 - φ) * cdq A α (dsTight A α β s φ c y z (n + 1))) =
      (1 - bt) * dsS A α β s φ c y z n := by
    rw [hq', hk]; field_simp
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      bt ^ j * (y - z - φ / (1 - φ) * c * dsTight A α β s φ c y z (n - j)) =
      (∑ j ∈ Finset.range (n + 1), bt ^ j) * (y - z) -
        φ / (1 - φ) * c * ∑ j ∈ Finset.range (n + 1), bt ^ j * dsTight A α β s φ c y z (n - j) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e1, hsum, hsplit, ← mul_neg_geom_sum bt (n + 1)]
  ring

/-- LS, p. 1306: given the future tightnesses, (30.5.14) determines `θᵢ > 0` uniquely: any
positive solution equals the recursion's `θ(n + 1)`. -/
theorem ds_eqm_unique {A α β r s φ c y z θ : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β * (1 + r) = 1) (hφ1 : φ < 1) (hc : 0 < c) (hrs : 0 < r + s) (n : ℕ)
    (hS : 0 < dsS A α β s φ c y z n) (hθ : 0 < θ)
    (h14 : (1 - β * (1 - s)) * (φ / (1 - φ)) * c *
        ∑ j ∈ Finset.range (n + 1), (β * (1 - s)) ^ j * dsTight A α β s φ c y z (n - j) =
      (1 - (β * (1 - s)) ^ (n + 1)) * (y - z) - (r + s) * c / ((1 - φ) * cdq A α θ)) :
    θ = dsTight A α β s φ c y z (n + 1) := by
  obtain ⟨-, h2⟩ := ds_eqm_30_5_14 (r := r) hA hα hβ0 hβ hφ1 hc n hS
  have e : (r + s) * c / ((1 - φ) * cdq A α θ) =
      (r + s) * c / ((1 - φ) * cdq A α (dsTight A α β s φ c y z (n + 1))) := by linarith
  have h1 : 0 < 1 - φ := by linarith
  have hq1 := (fs_cdq_strict (α := α) hA hθ).2.2
  obtain ⟨hpos, hq, huniq⟩ := ds_theta_q hA hα hβ0 hφ1 hc hS
  have hq2 : 0 < cdq A α (dsTight A α β s φ c y z (n + 1)) := by
    change 0 < cdq A α (dsTheta A α β φ c (dsS A α β s φ c y z n))
    rw [hq]; positivity
  have hK : 0 < (r + s) * c := by positivity
  have hqe : cdq A α θ = cdq A α (dsTight A α β s φ c y z (n + 1)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    have := mul_left_cancel₀ hK.ne' e
    nlinarith
  exact huniq θ hθ (hqe.trans hq)

/-- LS, (30.5.15), p. 1306: with `q(θᵢ) = c/(β(1 − φ)S_{i+1})` and the recursion (30.5.9),
`Sᵢ − S_{i+1} = y − z − (r + s + φθᵢq(θᵢ))c/((1 − φ)q(θᵢ))`. -/
theorem eq_30_5_15 {β r s φ y z c θ q S S' : ℝ} (hβ : β * (1 + r) = 1) (hφ1 : φ < 1)
    (hq : 0 < q) (hS' : 0 < S') (h9 : S = y - z - φ / (1 - φ) * c * θ + β * (1 - s) * S')
    (h5 : q = c / (β * (1 - φ) * S')) :
    S - S' = y - z - (r + s + φ * θ * q) * c / ((1 - φ) * q) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hc : c = q * (β * (1 - φ) * S') := by
    rw [h5]; field_simp
  have e : (r + s + φ * θ * q) * c / ((1 - φ) * q) = (r + s) * β * S' + φ / (1 - φ) * c * θ := by
    rw [hc]; field_simp
  rw [h9, e]; linear_combination S' * hβ

/-- LS, footnote 18, p. 1305: with an infinite lifespan and constant tightness,
`∑ β̃^j θ = θ/(1 − β̃)` and `β̃^{T−i} → 0`, so (30.5.14) becomes
`[1 − β̃]φc/(1 − φ)·θ/(1 − β̃) = y − z − (r + s)c/((1 − φ)q)`, i.e. (29.3.14). -/
theorem ds_fn18 {bt θ y z r s c φ q : ℝ} (hb0 : 0 ≤ bt) (hb1 : bt < 1) (hφ1 : φ < 1)
    (hq : 0 < q) :
    HasSum (fun j : ℕ ↦ bt ^ j * θ) (θ / (1 - bt)) ∧
    Tendsto (fun n : ℕ ↦ bt ^ n) atTop (𝓝 0) ∧
    ((1 - bt) * (φ / (1 - φ)) * c * (θ / (1 - bt)) = (1 - 0) * (y - z) -
        (r + s) * c / ((1 - φ) * q) ↔
      y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q)) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hb : (1 - bt) ≠ 0 := by linarith
  refine ⟨?_, tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1, ?_⟩
  · have := (hasSum_geometric_of_lt_one hb0 hb1).mul_right θ
    convert this using 1; field_simp
  · constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- The value of unemployment by time to retirement: `U(0) = U_T = z`,
`U(n + 1) = z + βU(n) + φcθ(n + 1)/(1 − φ)` (LS, (30.5.8)). -/
noncomputable def dsU (A α β s φ c y z : ℝ) : ℕ → ℝ
  | 0 => z
  | n + 1 => z + β * dsU A α β s φ c y z n + φ / (1 - φ) * c * dsTight A α β s φ c y z (n + 1)

/-- The wage by time to retirement, read off (30.5.1) with `J = (1 − φ)S`:
`w(0) = y − J(0)`, `w(n + 1) = y − J(n + 1) + β(1 − s)J(n)`. -/
noncomputable def dsWage (A α β s φ c y z : ℝ) : ℕ → ℝ
  | 0 => y - (1 - φ) * dsS A α β s φ c y z 0
  | n + 1 => y - (1 - φ) * dsS A α β s φ c y z (n + 1) +
      β * (1 - s) * ((1 - φ) * dsS A α β s φ c y z n)

/-- LS, pp. 1303-1306, **a block-recursive equilibrium exists.** If the surpluses `S(n)` of the
recursion are positive, then `J = (1 − φ)S`, `U` (`dsU`), `E = U + φS`, the wages `dsWage` and
the tightnesses `θ(n)` satisfy (30.5.1), (30.5.3), (30.5.4), (30.5.5) and (30.5.7) at every age
(at age `T`, with `θ_T = 0` and zero continuation values). All of them are functions of the
parameters only, not of the distribution of workers. -/
theorem ds_equilibrium {A α β s φ c y z : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ0 : 0 < β)
    (hφ1 : φ < 1) (hc : 0 < c) (hS : ∀ n, 0 < dsS A α β s φ c y z n) (n : ℕ) :
    (1 - φ) * dsS A α β s φ c y z 0 = y - dsWage A α β s φ c y z 0 ∧
    dsU A α β s φ c y z 0 + φ * dsS A α β s φ c y z 0 = dsWage A α β s φ c y z 0 ∧
    dsU A α β s φ c y z 0 = z + β * dsTight A α β s φ c y z 0 * 0 ∧
    (1 - φ) * dsS A α β s φ c y z (n + 1) =
      y - dsWage A α β s φ c y z (n + 1) + β * (1 - s) * ((1 - φ) * dsS A α β s φ c y z n) ∧
    dsU A α β s φ c y z (n + 1) + φ * dsS A α β s φ c y z (n + 1) =
      dsWage A α β s φ c y z (n + 1) + β * ((1 - s) *
        (dsU A α β s φ c y z n + φ * dsS A α β s φ c y z n) + s * dsU A α β s φ c y z n) ∧
    dsU A α β s φ c y z (n + 1) = z +
      β * dsTight A α β s φ c y z (n + 1) * cdq A α (dsTight A α β s φ c y z (n + 1)) *
        (dsU A α β s φ c y z n + φ * dsS A α β s φ c y z n) +
      β * (1 - dsTight A α β s φ c y z (n + 1) * cdq A α (dsTight A α β s φ c y z (n + 1))) *
        dsU A α β s φ c y z n ∧
    cdq A α (dsTight A α β s φ c y z (n + 1)) =
      c / (β * ((1 - φ) * dsS A α β s φ c y z n)) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hq : cdq A α (dsTight A α β s φ c y z (n + 1)) =
      c / (β * (1 - φ) * dsS A α β s φ c y z n) :=
    (ds_theta_q hA hα hβ0 hφ1 hc (hS n)).2.1
  have hSn := hS n
  have hSrec : dsS A α β s φ c y z (n + 1) = y - z - φ / (1 - φ) * c *
      dsTight A α β s φ c y z (n + 1) + β * (1 - s) * dsS A α β s φ c y z n := rfl
  have hUrec : dsU A α β s φ c y z (n + 1) = z + β * dsU A α β s φ c y z n +
      φ / (1 - φ) * c * dsTight A α β s φ c y z (n + 1) := rfl
  have hwrec : dsWage A α β s φ c y z (n + 1) = y - (1 - φ) * dsS A α β s φ c y z (n + 1) +
      β * (1 - s) * ((1 - φ) * dsS A α β s φ c y z n) := rfl
  have hS0 : dsS A α β s φ c y z 0 = y - z := rfl
  have hw0 : dsWage A α β s φ c y z 0 = y - (1 - φ) * dsS A α β s φ c y z 0 := rfl
  have hU0 : dsU A α β s φ c y z 0 = z := rfl
  have hθ0 : dsTight A α β s φ c y z 0 = 0 := rfl
  refine ⟨by rw [hw0]; ring, by rw [hw0, hU0, hS0]; ring, by rw [hU0, hθ0]; ring,
    by rw [hwrec]; ring, ?_, ?_, by rw [hq]; ring_nf⟩
  · rw [hwrec, hUrec, hSrec]; field_simp; ring
  · rw [hq, hUrec]; field_simp; ring

/-- LS, §30.5.2, pp. 1306-1307, **corrected.** Let `θ^∞ > 0` be the infinitely-lived tightness,
`y − z = (r + s + φθ^∞q(θ^∞))c/((1 − φ)q(θ^∞))` (29.3.14), and suppose
`φθ^∞q(θ^∞) < α(1 − s)`. Then, with `S^∞ = c/(β(1 − φ)q(θ^∞))`, every `0 < S(n) < S^∞`; the
surplus is strictly decreasing in age (increasing in `n`); every `θᵢ < θ^∞` for `i < T`; and the
tightness and the job-finding rate `θq(θ)` are strictly decreasing in age. -/
theorem ds_monotone {A α β r s φ c y z θinf : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ : β * (1 + r) = 1) (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s < 1) (hφ0 : 0 ≤ φ)
    (hφ1 : φ < 1) (hc : 0 < c) (hyz : z < y) (hθinf : 0 < θinf)
    (heq : y - z = (r + s + φ * θinf * cdq A α θinf) * c / ((1 - φ) * cdq A α θinf))
    (hcond : φ * (θinf * cdq A α θinf) < α * (1 - s)) :
    (∀ n, 0 < dsS A α β s φ c y z n ∧
      dsS A α β s φ c y z n < c / (β * (1 - φ) * cdq A α θinf)) ∧
    StrictMono (dsS A α β s φ c y z) ∧
    (∀ n, dsTight A α β s φ c y z (n + 1) < θinf) ∧
    StrictMono (dsTight A α β s φ c y z) ∧
    StrictMono (fun n ↦ olgF A α (dsTight A α β s φ c y z n)) := by
  set S := dsS A α β s φ c y z with hSdef
  set Θ := dsTheta A α β φ c with hΘdef
  have h1φ : 0 < 1 - φ := by linarith
  have hqinf := (fs_cdq_strict (α := α) hA hθinf).2.2
  set Sinf := c / (β * (1 - φ) * cdq A α θinf) with hSinf
  have hSinf0 : 0 < Sinf := by positivity
  have hrs : 0 < r + s := by linarith
  set bt := β * (1 - s) with hbt
  have hk : 1 - bt = β * (r + s) := by rw [hbt]; linear_combination (-1 : ℝ) * hβ
  have hbt0 : 0 < bt := mul_pos hβ0 (by linarith)
  set finf := θinf * cdq A α θinf with hfinf
  -- θ^∞ = Θ(S^∞), and the key identities
  have hθΘ : θinf = Θ Sinf := (ds_theta_q hA hα0 hβ0 hφ1 hc hSinf0).2.2 θinf hθinf (by
    rw [hSinf]; field_simp)
  have hcθ : φ / (1 - φ) * c * θinf = φ * β * finf * Sinf := by
    rw [hSinf, hfinf]; field_simp
  have hyzS : y - z = (1 - bt) * Sinf + φ / (1 - φ) * c * θinf := by
    rw [heq, hk, hSinf]; field_simp
  have hΘmono := ds_theta_strictMono hA hα0 hβ0 hφ1 hc
  have hrec : ∀ n, S (n + 1) = y - z - φ / (1 - φ) * c * Θ (S n) + bt * S n := fun n ↦ rfl
  have hk0 : 0 ≤ φ / (1 - φ) * c := by positivity
  -- one step of the induction
  have step : ∀ x, 0 < x → x < Sinf →
      x < y - z - φ / (1 - φ) * c * Θ x + bt * x ∧
      y - z - φ / (1 - φ) * c * Θ x + bt * x < Sinf := by
    intro x hx hxs
    have hΘlt : Θ x < θinf := by
      rw [hθΘ]; exact hΘmono (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 hSinf0.le) hxs
    constructor
    · have : 0 < (1 - bt) * (Sinf - x) := mul_pos (by rw [hk]; positivity) (by linarith)
      have : 0 ≤ φ / (1 - φ) * c * (θinf - Θ x) := mul_nonneg hk0 (by linarith)
      nlinarith
    · -- convexity of `Θ`
      have hconv : θinf - Θ x ≤ α⁻¹ * θinf * (Sinf - x) / Sinf := by
        set κ := A * β * (1 - φ) / c with hκ
        have hκ0 : 0 < κ := by positivity
        have e1 : Θ x = (κ * x) ^ α⁻¹ := by simp only [hΘdef, dsTheta, hκ]; ring_nf
        have e2 : θinf = (κ * Sinf) ^ α⁻¹ := by rw [hθΘ]; simp only [hΘdef, dsTheta, hκ]; ring_nf
        have hp : 1 ≤ α⁻¹ := by rw [le_inv_comm₀ one_pos hα0]; simpa using hα1.le
        have := ds_rpow_convex (mul_nonneg hκ0.le hx.le)
          (mul_le_mul_of_nonneg_left hxs.le hκ0.le) (mul_pos hκ0 hSinf0) hp
        rw [e1, e2]
        calc (κ * Sinf) ^ α⁻¹ - (κ * x) ^ α⁻¹ ≤
            α⁻¹ * (κ * Sinf) ^ α⁻¹ * (κ * Sinf - κ * x) / (κ * Sinf) := this
          _ = α⁻¹ * (κ * Sinf) ^ α⁻¹ * (Sinf - x) / Sinf := by field_simp
      have hbound : φ / (1 - φ) * c * (θinf - Θ x) ≤
          φ * β * finf / α * (Sinf - x) := by
        calc φ / (1 - φ) * c * (θinf - Θ x) ≤
            φ / (1 - φ) * c * (α⁻¹ * θinf * (Sinf - x) / Sinf) :=
              mul_le_mul_of_nonneg_left hconv hk0
          _ = (φ / (1 - φ) * c * θinf) / Sinf * α⁻¹ * (Sinf - x) := by
              field_simp
          _ = φ * β * finf / α * (Sinf - x) := by
              rw [hcθ]; field_simp
      have hlt : φ * β * finf / α < bt := by
        rw [div_lt_iff₀ hα0, hbt]
        have := mul_lt_mul_of_pos_left hcond hβ0
        nlinarith
      have hpos : 0 < Sinf - x := by linarith
      have := mul_lt_mul_of_pos_right hlt hpos
      have e3 : Sinf - (y - z - φ / (1 - φ) * c * Θ x + bt * x) =
          bt * (Sinf - x) - φ / (1 - φ) * c * (θinf - Θ x) := by
        rw [hyzS]; ring
      linarith
  -- the base case
  have hbase : 0 < S 0 ∧ S 0 < Sinf := by
    have e : S 0 = y - z := rfl
    refine ⟨by rw [e]; linarith, ?_⟩
    rw [e, hyzS, hcθ]
    have : φ * finf < 1 - s := lt_of_lt_of_le hcond (by nlinarith)
    have : φ * β * finf * Sinf < bt * Sinf := by
      rw [hbt]; nlinarith [mul_lt_mul_of_pos_left this (mul_pos hβ0 hSinf0)]
    nlinarith
  have hbd : ∀ n, 0 < S n ∧ S n < Sinf := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
      obtain ⟨a, b⟩ := step (S n) ih.1 ih.2
      rw [hrec n]
      exact ⟨by linarith [ih.1], b⟩
  have hSmono : StrictMono S := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hrec n]; exact (step (S n) (hbd n).1 (hbd n).2).1
  have hθlt : ∀ n, dsTight A α β s φ c y z (n + 1) < θinf := by
    intro n
    change Θ (S n) < θinf
    rw [hθΘ]
    exact hΘmono (Set.mem_Ici.2 (hbd n).1.le) (Set.mem_Ici.2 hSinf0.le) (hbd n).2
  have hθmono : StrictMono (dsTight A α β s φ c y z) := strictMono_nat_of_lt_succ fun n ↦ by
    cases n with
    | zero => exact (ds_theta_q hA hα0 hβ0 hφ1 hc (hbd 0).1).1
    | succ m =>
      change Θ (S m) < Θ (S (m + 1))
      exact hΘmono (Set.mem_Ici.2 (hbd m).1.le) (Set.mem_Ici.2 (hbd (m + 1)).1.le)
        (hSmono (Nat.lt_succ_self m))
  refine ⟨hbd, hSmono, hθlt, hθmono, ?_⟩
  have hθnn : ∀ n, 0 ≤ dsTight A α β s φ c y z n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ m => exact (ds_theta_q hA hα0 hβ0 hφ1 hc (hbd m).1).1.le
  have hF : ∀ t, 0 ≤ t → olgF A α t = A * t ^ (1 - α) := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · simp only [olgF, cdq]
      rw [Real.rpow_sub h, Real.rpow_one, Real.rpow_neg h.le]
      field_simp
    · subst h
      simp [olgF, Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
  intro m n hmn
  dsimp only
  rw [hF _ (hθnn m), hF _ (hθnn n)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hθnn m) (hθmono hmn) (by linarith)) hA

/-- The infinitely-lived benchmark: if `θ^∞ > 0` solves (29.3.14) and `S^∞ = c/(β(1 − φ)q(θ^∞))`,
then `θ^∞ = dsTheta(S^∞)` and `y − z = (1 − β̃)S^∞ + φcθ^∞/(1 − φ)`, i.e. `S^∞` is a fixed point
of the surplus recursion. -/
theorem ds_inf {A α β r s φ c y z θinf : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ : β * (1 + r) = 1) (hφ1 : φ < 1) (hc : 0 < c) (hθinf : 0 < θinf)
    (heq : y - z = (r + s + φ * θinf * cdq A α θinf) * c / ((1 - φ) * cdq A α θinf)) :
    θinf = dsTheta A α β φ c (c / (β * (1 - φ) * cdq A α θinf)) ∧
    y - z = (1 - β * (1 - s)) * (c / (β * (1 - φ) * cdq A α θinf)) +
      φ / (1 - φ) * c * θinf := by
  have h1φ : 0 < 1 - φ := by linarith
  have hqinf := (fs_cdq_strict (α := α) hA hθinf).2.2
  have hS0 : 0 < c / (β * (1 - φ) * cdq A α θinf) := by positivity
  refine ⟨(ds_theta_q hA hα0 hβ0 hφ1 hc hS0).2.2 θinf hθinf (by field_simp), ?_⟩
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  rw [heq, hk]; field_simp

/-- LS, pp. 1306-1307: under the hypotheses of `ds_monotone`, young workers' experiences
resemble those of infinitely-lived workers: as the time to retirement grows, the surplus tends
to `S^∞` and the tightness to the infinitely-lived `θ^∞`. -/
theorem ds_tendsto {A α β r s φ c y z θinf : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ : β * (1 + r) = 1) (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hyz : z < y) (hθinf : 0 < θinf)
    (heq : y - z = (r + s + φ * θinf * cdq A α θinf) * c / ((1 - φ) * cdq A α θinf))
    (hcond : φ * (θinf * cdq A α θinf) < α * (1 - s)) :
    Tendsto (dsS A α β s φ c y z) atTop (𝓝 (c / (β * (1 - φ) * cdq A α θinf))) ∧
    Tendsto (dsTight A α β s φ c y z) atTop (𝓝 θinf) := by
  obtain ⟨hbd, hmono, -, -, -⟩ :=
    ds_monotone hA hα0 hα1 hβ0 hβ hr hs0 hs1 hφ0 hφ1 hc hyz hθinf heq hcond
  obtain ⟨hθΘ, hyzS⟩ := ds_inf (s := s) hA hα0 hβ0 hβ hφ1 hc hθinf heq
  set S := dsS A α β s φ c y z with hSdef
  set Θ := dsTheta A α β φ c with hΘdef
  set Sinf := c / (β * (1 - φ) * cdq A α θinf) with hSinf
  set bt := β * (1 - s) with hbt
  have h1φ : 0 < 1 - φ := by linarith
  have hk : 1 - bt = β * (r + s) := by rw [hbt]; linear_combination (-1 : ℝ) * hβ
  have hrs : 0 < r + s := by linarith
  have hbdd : BddAbove (Set.range S) := ⟨Sinf, by rintro _ ⟨n, rfl⟩; exact (hbd n).2.le⟩
  have hL := tendsto_atTop_ciSup hmono.monotone hbdd
  set L := ⨆ n, S n with hLdef
  have hLle : L ≤ Sinf := ciSup_le fun n ↦ (hbd n).2.le
  have hL0 : 0 < L := lt_of_lt_of_le (hbd 0).1 (le_ciSup hbdd 0)
  have hΘc : ContinuousAt Θ L := by
    have e : Θ = fun x ↦ (A * β * (1 - φ) * x / c) ^ α⁻¹ := rfl
    rw [e]
    exact (Real.continuousAt_rpow_const _ _ (Or.inr (inv_pos.2 hα0).le)).comp
      (f := fun x ↦ A * β * (1 - φ) * x / c) (by fun_prop)
  have hF : Tendsto (fun n ↦ y - z - φ / (1 - φ) * c * Θ (S n) + bt * S n) atTop
      (𝓝 (y - z - φ / (1 - φ) * c * Θ L + bt * L)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hΘc.tendsto.comp hL))).add
      (tendsto_const_nhds.mul hL))
  have hshift : Tendsto (fun n ↦ S (n + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 hL
  have hfix : y - z - φ / (1 - φ) * c * Θ L + bt * L = L :=
    tendsto_nhds_unique (hF.congr fun n ↦ rfl) hshift
  have hΘmono := ds_theta_strictMono hA hα0 hβ0 hφ1 hc
  have hLeq : L = Sinf := by
    by_contra hne
    have hlt : L < Sinf := lt_of_le_of_ne hLle hne
    have hΘlt : Θ L < θinf := by
      rw [hθΘ]; exact hΘmono (Set.mem_Ici.2 hL0.le) (Set.mem_Ici.2 (hL0.trans hlt).le) hlt
    have : 0 < (1 - bt) * (Sinf - L) := mul_pos (by rw [hk]; positivity) (by linarith)
    have : 0 ≤ φ / (1 - φ) * c * (θinf - Θ L) :=
      mul_nonneg (by positivity) (by linarith)
    have e : y - z - φ / (1 - φ) * c * Θ L + bt * L - L =
        (1 - bt) * (Sinf - L) + φ / (1 - φ) * c * (θinf - Θ L) := by rw [hyzS]; ring
    linarith
  rw [hLeq] at hL hΘc
  refine ⟨hL, ?_⟩
  have h2 : Tendsto (fun n ↦ dsTight A α β s φ c y z (n + 1)) atTop (𝓝 θinf) := by
    rw [hθΘ]; exact (hΘc.tendsto.comp hL).congr fun n ↦ rfl
  exact (tendsto_add_atTop_iff_nat 1).1 h2

/-- LS, §30.5.2: an instance of the hypotheses of `ds_monotone`: `α = φ = 1/2`, `A = 1`,
`r = 1` (`β = 1/2`), `s = 1/4`, `c = 1`, `y = 3/2`, `z = 0`; the infinitely-lived tightness is
`θ^∞ = 1/4` (`q = 2`, job-finding rate `1/2`) and `φθ^∞q = 1/4 < α(1 − s) = 3/8`. -/
theorem ds_instance :
    cdq 1 (1 / 2) (1 / 4) = 2 ∧
    (3 / 2 : ℝ) - 0 = (1 + 1 / 4 + 1 / 2 * (1 / 4) * cdq 1 (1 / 2) (1 / 4)) * 1 /
      ((1 - 1 / 2) * cdq 1 (1 / 2) (1 / 4)) ∧
    (1 / 2 : ℝ) * (1 / 4 * cdq 1 (1 / 2) (1 / 4)) < 1 / 2 * (1 - 1 / 4) ∧
    StrictMono (dsTight 1 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 (3 / 2) 0) := by
  have hq : cdq 1 (1 / 2) (1 / 4) = 2 := by
    simp only [cdq, one_mul]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨hq, by rw [hq]; norm_num, by rw [hq]; norm_num, ?_⟩
  exact (ds_monotone (r := 1) (θinf := 1 / 4) one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) (by rw [hq]; norm_num) (by rw [hq]; norm_num)).2.2.2.1

/-- LS, pp. 1306-1307, **counterexample to the unqualified claims.** With `α = 1/2`, `A = 1`,
`β = 1/2` (`r = 1`), `s = 1/2`, `φ = 3/4`, `c = 1/8`, `y = 1`, `z = 0`, the recursion gives
`S_T = 1`, `θ_{T−1} = 1` (job-finding probability `1`), `S_{T−1} = 7/8` and
`θ_{T−2} = 49/64`: the surplus *rises* from age `T − 1` to `T`, and tightness and the job-finding
rate *rise* from age `T − 2` to `T − 1`. -/
theorem ds_counterexample :
    dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 0 = 1 ∧
    dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 1 ∧
    olgF 1 (1 / 2) (dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1) = 1 ∧
    dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 7 / 8 ∧
    dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 2 = 49 / 64 ∧
    dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 <
      dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 0 ∧
    dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 2 <
      dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 ∧
    olgF 1 (1 / 2) (dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 2) <
      olgF 1 (1 / 2) (dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1) := by
  have e2 : ((1 : ℝ) / 2)⁻¹ = ((2 : ℕ) : ℝ) := by norm_num
  have hS0 : dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 0 = 1 := by
    simp only [dsS]; norm_num
  have hT1 : dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 1 := by
    simp only [dsTight, dsTheta, hS0]
    rw [e2, Real.rpow_natCast]; norm_num
  have hS1 : dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 7 / 8 := by
    have : dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 1 - 0 -
        3 / 4 / (1 - 3 / 4) * (1 / 8) * dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 +
        1 / 2 * (1 - 1 / 2) * dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 0 := rfl
    rw [this, hT1, hS0]; norm_num
  have hT2 : dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 2 = 49 / 64 := by
    simp only [dsTight, dsTheta, hS1]
    rw [e2, Real.rpow_natCast]; norm_num
  have hF : ∀ t : ℝ, 0 < t → olgF 1 (1 / 2) t = t ^ (1 / 2 : ℝ) := by
    intro t ht
    simp only [olgF, cdq, one_mul]
    have hp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    rw [Real.rpow_neg ht.le, eq_comm, eq_mul_inv_iff_mul_eq₀ hp.ne', ← Real.rpow_add ht]
    norm_num
  refine ⟨hS0, hT1, ?_, hS1, hT2, by rw [hS0, hS1]; norm_num, by rw [hT1, hT2]; norm_num, ?_⟩
  · rw [hT1]; simp [olgF, cdq]
  · rw [hT1, hT2, hF _ (by norm_num), hF _ one_pos, Real.one_rpow]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- The steady-state unemployment rates (30.5.16) by age: `u(0) = u₁ = 1` and
`u(n + 1) = [1 − f(n)]u(n) + s[1 − u(n)]`, with `f(n)` the job-finding probability at age
`n + 1`. -/
noncomputable def dsUnemp (s : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - f n) * dsUnemp s f n + s * (1 - dsUnemp s f n)

/-- LS, (30.5.16), p. 1309: with job-finding probabilities and `s` in `[0, 1]`, every
steady-state unemployment rate is in `[0, 1]`; the rates are computed after, and independently
of, the block-recursive values. -/
theorem eq_30_5_16 {s : ℝ} {f : ℕ → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (n : ℕ) : 0 ≤ dsUnemp s f n ∧ dsUnemp s f n ≤ 1 := by
  induction n with
  | zero => simp [dsUnemp]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨f0, f1⟩ := hf n
    simp only [dsUnemp]
    constructor
    · have := mul_nonneg (by linarith : 0 ≤ 1 - f n) h0
      have := mul_nonneg hs0 (by linarith : 0 ≤ 1 - dsUnemp s f n)
      linarith
    · nlinarith

end LS.MatchingMechanics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Directed search: the planner and Hosios efficiency

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.5.4, pp. 1310-1311.

The planner of one generation maximises
`zu₁ − θ₁u₁c + ∑_{i≥2} β^{i−1}{y[(1 − s)(1 − u_{i−1}) + θ_{i−1}q(θ_{i−1})u_{i−1}] + zuᵢ − θᵢuᵢc}`
subject to `uᵢ = [1 − θ_{i−1}q(θ_{i−1})]u_{i−1} + s(1 − u_{i−1})`, with multipliers
`β^{i−1}λᵢ`.

* The `θᵢ` and `uᵢ` derivatives of the Lagrangian (`dsp_foc_theta`, `dsp_foc_u`). The `uᵢ`
  derivative has `+β^iλ_{i+1}[1 − θᵢq(θᵢ) − s]`; the book prints a minus sign, which does not give
  (30.5.18): the printed condition gives (30.5.18) iff `β(1 − θq − s)λ_{i+1} = 0`
  (`dsp_printed_sign`).
* (30.5.17)-(30.5.19) (`eq_30_5_17`, `eq_30_5_18`, `eq_30_5_19`); with `D = y − λ` they give the
  equilibrium recursion with `φ = α` (`dsp_recursion`), so the planner's tightnesses are the
  equilibrium ones at `φ = α` (`dsp_planner_eq_eqm`), and (30.5.20) holds (`eq_30_5_20`).
* **Hosios**: the equilibrium tightnesses equal the planner's iff `φ = α` (`dsp_hosios`).
-/

namespace LS.MatchingMechanics

open Filter Topology LS.SearchMatchingLotteries

/-- LS, p. 1310: the derivative in `θᵢ` of the terms of the Lagrangian involving `θᵢ`,
`−β^{i−1}uᵢθc + β^i yθq(θ)uᵢ + β^iλ_{i+1}[(1 − θq(θ))uᵢ + s(1 − uᵢ) − u_{i+1}]`, is the printed
`−β^{i−1}uᵢc + β^i y[q + θq′]uᵢ − β^iλ_{i+1}[q + θq′]uᵢ`. -/
theorem dsp_foc_theta {q : ℝ → ℝ} {q' θ β c y u u' s lam' : ℝ} (i : ℕ) (hq : HasDerivAt q q' θ) :
    HasDerivAt (fun t ↦ -(β ^ (i - 1) * u * t * c) + β ^ i * y * (t * q t) * u
        + β ^ i * lam' * ((1 - t * q t) * u + s * (1 - u) - u'))
      (-(β ^ (i - 1) * u * c) + β ^ i * y * (q θ + θ * q') * u
        - β ^ i * lam' * (q θ + θ * q') * u) θ := by
  have hf : HasDerivAt (fun t ↦ t * q t) (q θ + θ * q') θ := by
    have := (hasDerivAt_id' θ).mul hq
    exact this.congr_deriv (by ring)
  have h1 := (((hasDerivAt_id' θ).const_mul (β ^ (i - 1) * u)).mul_const c).neg
  have h2 := (hf.const_mul (β ^ i * y)).mul_const u
  have h3 := ((((hf.const_sub 1).mul_const u).add_const (s * (1 - u))).sub_const u').const_mul
    (β ^ i * lam')
  exact ((h1.add h2).add h3).congr_deriv (by ring)

/-- LS, p. 1311: the derivative in `uᵢ` (`2 ≤ i ≤ T − 1`) of the terms of the Lagrangian
involving `uᵢ` is `β^{i−1}[z − θᵢc] − β^{i−1}λᵢ + β^i y[−(1 − s) + θᵢq(θᵢ)] +
β^iλ_{i+1}[1 − θᵢq(θᵢ) − s]`, with a **plus** sign on the last term. -/
theorem dsp_foc_u {β z θ c y s f lam lam' a' u' : ℝ} (i : ℕ) (x : ℝ) :
    HasDerivAt (fun u ↦ β ^ (i - 1) * (z * u - θ * u * c) + β ^ i * y * ((1 - s) * (1 - u) + f * u)
        + β ^ (i - 1) * lam * (a' - u) + β ^ i * lam' * ((1 - f) * u + s * (1 - u) - u'))
      (β ^ (i - 1) * (z - θ * c) - β ^ (i - 1) * lam + β ^ i * y * (-(1 - s) + f)
        + β ^ i * lam' * (1 - f - s)) x := by
  have h := hasDerivAt_id' x
  have h1 := ((h.const_mul z).sub ((h.const_mul θ).mul_const c)).const_mul (β ^ (i - 1))
  have h2 := ((((h.const_sub 1).const_mul (1 - s)).add (h.const_mul f))).const_mul (β ^ i * y)
  have h3 := (h.const_sub a').const_mul (β ^ (i - 1) * lam)
  have h4 := ((((h.const_mul (1 - f)).add ((h.const_sub 1).const_mul s)).sub_const u')).const_mul
    (β ^ i * lam')
  exact (((h1.add h2).add h3).add h4).congr_deriv (by ring)

/-- LS, (30.5.18), p. 1311 (printed sign): the `uᵢ` condition with the printed term
`−β^iλ_{i+1}[1 − θq − s]` solves to `λᵢ = z − θc − β(1 − θq − s)(y + λ_{i+1})`, while the correct
condition (`dsp_foc_u`) solves to (30.5.18), `λᵢ = z − θc − β(1 − θq − s)(y − λ_{i+1})`. The two
agree iff `β(1 − θq − s)λ_{i+1} = 0`. -/
theorem dsp_printed_sign {β z θ c y s f lam lam' : ℝ} (i : ℕ) (hi : 1 ≤ i) (hβ : 0 < β) :
    (β ^ (i - 1) * (z - θ * c) - β ^ (i - 1) * lam + β ^ i * y * (-(1 - s) + f)
        - β ^ i * lam' * (1 - f - s) = 0 ↔
      lam = z - θ * c - β * (1 - f - s) * (y + lam')) ∧
    (β ^ (i - 1) * (z - θ * c) - β ^ (i - 1) * lam + β ^ i * y * (-(1 - s) + f)
        + β ^ i * lam' * (1 - f - s) = 0 ↔
      lam = z - θ * c - β * (1 - f - s) * (y - lam')) ∧
    (z - θ * c - β * (1 - f - s) * (y + lam') = z - θ * c - β * (1 - f - s) * (y - lam') ↔
      β * (1 - f - s) * lam' = 0) := by
  have hp : 0 < β ^ (i - 1) := pow_pos hβ _
  have hb : β ^ i = β ^ (i - 1) * β := by rw [← pow_succ, Nat.sub_add_cancel hi]
  rw [hb]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have : β ^ (i - 1) * (lam - (z - θ * c - β * (1 - f - s) * (y + lam'))) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hp.ne'
    · linarith
  · rw [h]; ring
  · have : β ^ (i - 1) * (lam - (z - θ * c - β * (1 - f - s) * (y - lam'))) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hp.ne'
    · linarith
  · rw [h]; ring
  · linarith
  · linarith

/-- LS, (30.5.17), p. 1311: with `q + θq′ = (1 − α)q`, `uᵢ ≠ 0` and `β > 0`, the `θᵢ` condition
is `c = βq(θᵢ)(1 − α)(y − λ_{i+1})`. -/
theorem eq_30_5_17 {β c y u qθ q' θ α lam' : ℝ} (i : ℕ) (hi : 1 ≤ i) (hβ : 0 < β) (hu : u ≠ 0)
    (hel : qθ + θ * q' = (1 - α) * qθ)
    (hfoc : -(β ^ (i - 1) * u * c) + β ^ i * y * (qθ + θ * q') * u
        - β ^ i * lam' * (qθ + θ * q') * u = 0) :
    c = β * qθ * (1 - α) * (y - lam') := by
  have hp : 0 < β ^ (i - 1) := pow_pos hβ _
  have hb : β ^ i = β ^ (i - 1) * β := by rw [← pow_succ, Nat.sub_add_cancel hi]
  rw [hb, hel] at hfoc
  have : β ^ (i - 1) * u * (β * qθ * (1 - α) * (y - lam') - c) = 0 := by
    linear_combination hfoc
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hp.ne' hu)
  · linarith

/-- LS, (30.5.18), p. 1311: the (correctly signed) `uᵢ` condition is
`λᵢ = z − θᵢc − β[1 − θᵢq(θᵢ) − s](y − λ_{i+1})`. -/
theorem eq_30_5_18 {β z θ c y s f lam lam' : ℝ} (i : ℕ) (hi : 1 ≤ i) (hβ : 0 < β)
    (hfoc : β ^ (i - 1) * (z - θ * c) - β ^ (i - 1) * lam + β ^ i * y * (-(1 - s) + f)
        + β ^ i * lam' * (1 - f - s) = 0) :
    lam = z - θ * c - β * (1 - f - s) * (y - lam') :=
  ((dsp_printed_sign i hi hβ).2.1).1 hfoc

/-- LS, (30.5.19), p. 1311: the `u_T` condition `β^{T−1}[z − θ_Tc] − β^{T−1}λ_T = 0` with
`θ_T = 0` gives `λ_T = z`. -/
theorem eq_30_5_19 {β z c lam : ℝ} (T : ℕ) (hβ : 0 < β)
    (hfoc : β ^ (T - 1) * (z - 0 * c) - β ^ (T - 1) * lam = 0) : lam = z := by
  have hp : 0 < β ^ (T - 1) := pow_pos hβ _
  have : β ^ (T - 1) * (z - lam) = 0 := by linear_combination hfoc
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp.ne'
  · linarith

/-- LS, p. 1311: with `D = y − λ`, (30.5.17)-(30.5.18) give `q(θᵢ) = c/(β(1 − α)D_{i+1})` and
`Dᵢ = y − z − αcθᵢ/(1 − α) + β(1 − s)D_{i+1}`: the equilibrium surplus recursion (30.5.9) with
`φ = α`. -/
theorem dsp_recursion {β z θ c y s qθ α lam lam' : ℝ} (hβ : 0 < β) (hα : α < 1)
    (hD : 0 < y - lam') (h17 : c = β * qθ * (1 - α) * (y - lam'))
    (h18 : lam = z - θ * c - β * (1 - θ * qθ - s) * (y - lam')) :
    qθ = c / (β * (1 - α) * (y - lam')) ∧
    y - lam = y - z - α / (1 - α) * c * θ + β * (1 - s) * (y - lam') := by
  have h1 : 0 < 1 - α := by linarith
  refine ⟨by rw [h17]; field_simp, ?_⟩
  rw [h18, h17]; field_simp; ring

/-- LS, p. 1311: **the planner solves the equilibrium recursion at `φ = α`.** If the planner's
multipliers `λ(n)` and tightnesses `θ(n)` (time to retirement) satisfy `λ(0) = z`, `θ(0) = 0`,
(30.5.17) with `θ(n + 1) > 0` and (30.5.18), and `y − λ(n) > 0`, then `y − λ(n) = S(n)` and
`θ(n) = θ(n)` of the equilibrium recursion with bargaining weight `φ = α`. -/
theorem dsp_planner_eq_eqm {A α β s c y z : ℝ} {lam θ : ℕ → ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hl0 : lam 0 = z) (hθ0 : θ 0 = 0)
    (hθpos : ∀ n, 0 < θ (n + 1)) (hD : ∀ n, 0 < y - lam n)
    (h17 : ∀ n, c = β * cdq A α (θ (n + 1)) * (1 - α) * (y - lam n))
    (h18 : ∀ n, lam (n + 1) = z - θ (n + 1) * c -
      β * (1 - θ (n + 1) * cdq A α (θ (n + 1)) - s) * (y - lam n)) (n : ℕ) :
    y - lam n = dsS A α β s α c y z n ∧ θ n = dsTight A α β s α c y z n := by
  induction n with
  | zero => exact ⟨by rw [hl0]; rfl, hθ0⟩
  | succ n ih =>
    obtain ⟨hq, hrec⟩ := dsp_recursion hβ hα1 (hD n) (h17 n) (h18 n)
    have hSn : 0 < dsS A α β s α c y z n := ih.1 ▸ hD n
    have hθe : θ (n + 1) = dsTight A α β s α c y z (n + 1) :=
      (ds_theta_q hA hα0 hβ hα1 hc hSn).2.2 _ (hθpos n) (by rw [hq, ih.1])
    refine ⟨?_, hθe⟩
    rw [hrec, ih.1, hθe]
    rfl

/-- LS, (30.5.20), p. 1311: the optimal tightness satisfies
`(1 − β̃^{T−i})[y − z] = [(r + s)/((1 − α)q(θᵢ)) + (1 − β̃)α/(1 − α)·∑ β̃^jθ_{i+1+j}]c`
(the equilibrium recursion at `φ = α`, by `dsp_planner_eq_eqm`). -/
theorem eq_30_5_20 {A α β r s c y z : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ : β * (1 + r) = 1) (hα1 : α < 1) (hc : 0 < c) (n : ℕ)
    (hS : 0 < dsS A α β s α c y z n) :
    (1 - (β * (1 - s)) ^ (n + 1)) * (y - z) =
      ((r + s) / ((1 - α) * cdq A α (dsTight A α β s α c y z (n + 1))) +
        (1 - β * (1 - s)) * (α / (1 - α)) *
          ∑ j ∈ Finset.range (n + 1), (β * (1 - s)) ^ j * dsTight A α β s α c y z (n - j)) * c := by
  have h := (ds_eqm_30_5_14 (r := r) hA hα0 hβ0 hβ hα1 hc n hS).2
  have e : (r + s) / ((1 - α) * cdq A α (dsTight A α β s α c y z (n + 1))) * c =
      (r + s) * c / ((1 - α) * cdq A α (dsTight A α β s α c y z (n + 1))) := by ring
  rw [add_mul, e]
  linarith

/-- LS, p. 1311, **Hosios**: with `y > z`, the equilibrium tightnesses (bargaining weight `φ`)
coincide with the planner's (the recursion at `φ = α`) at every age iff `φ = α`. -/
theorem dsp_hosios {A α β s φ c y z : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hβ : 0 < β)
    (hφ1 : φ < 1) (hα1 : α < 1) (hc : 0 < c) (hyz : z < y) :
    (∀ n, dsTight A α β s φ c y z n = dsTight A α β s α c y z n) ↔ φ = α := by
  constructor
  · intro h
    have h1 := h 1
    change (A * β * (1 - φ) * (y - z) / c) ^ α⁻¹ = (A * β * (1 - α) * (y - z) / c) ^ α⁻¹ at h1
    have p1 : 0 < A * β * (1 - φ) * (y - z) / c := by
      have : 0 < 1 - φ := by linarith
      have : 0 < y - z := by linarith
      positivity
    have p2 : 0 < A * β * (1 - α) * (y - z) / c := by
      have : 0 < 1 - α := by linarith
      have : 0 < y - z := by linarith
      positivity
    have h2 := congrArg (fun x ↦ x ^ α) h1
    simp only [Real.rpow_inv_rpow p1.le hα0.ne', Real.rpow_inv_rpow p2.le hα0.ne'] at h2
    have hK : 0 < A * β * (y - z) / c := by
      have : 0 < y - z := by linarith
      positivity
    have : A * β * (y - z) / c * (1 - φ) = A * β * (y - z) / c * (1 - α) := by
      calc A * β * (y - z) / c * (1 - φ) = A * β * (1 - φ) * (y - z) / c := by ring
        _ = A * β * (1 - α) * (y - z) / c := h2
        _ = A * β * (y - z) / c * (1 - α) := by ring
    have := mul_left_cancel₀ hK.ne' this
    linarith
  · rintro rfl n; rfl

end LS.MatchingMechanics

set_option linter.style.longLine false
#print axioms LS.MatchingMechanics.fs_cdq_existsUnique
#print axioms LS.MatchingMechanics.fs_cdq_strict
#print axioms LS.MatchingMechanics.eq_30_2_1
#print axioms LS.MatchingMechanics.fs_implicit_unique
#print axioms LS.MatchingMechanics.fs_du_dtheta
#print axioms LS.MatchingMechanics.fs_nash_H
#print axioms LS.MatchingMechanics.eq_30_2_4
#print axioms LS.MatchingMechanics.eq_30_2_4_cd
#print axioms LS.MatchingMechanics.fs_upsilon_bounds
#print axioms LS.MatchingMechanics.fs_upsilon_shimer
#print axioms LS.MatchingMechanics.eq_30_2_5
#print axioms LS.MatchingMechanics.fs_fn4_annuity
#print axioms LS.MatchingMechanics.fs_fn4_unique
#print axioms LS.MatchingMechanics.eq_30_2_7
#print axioms LS.MatchingMechanics.fs_fn5
#print axioms LS.MatchingMechanics.fs_match_surplus_fraction
#print axioms LS.MatchingMechanics.fs_match_surplus_not_conversely
#print axioms LS.MatchingMechanics.eq_30_2_8
#print axioms LS.MatchingMechanics.eq_30_2_10
#print axioms LS.MatchingMechanics.eq_30_2_11
#print axioms LS.MatchingMechanics.eq_30_2_12
#print axioms LS.MatchingMechanics.eq_30_2_13
#print axioms LS.MatchingMechanics.rc_annuity
#print axioms LS.MatchingMechanics.eq_30_2_14
#print axioms LS.MatchingMechanics.eq_30_2_15
#print axioms LS.MatchingMechanics.rc_sticky_exists_iff
#print axioms LS.MatchingMechanics.rc_sticky_unique
#print axioms LS.MatchingMechanics.rc_inv_q
#print axioms LS.MatchingMechanics.eq_30_2_16
#print axioms LS.MatchingMechanics.rc_sticky_nash
#print axioms LS.MatchingMechanics.eq_30_2_17_18
#print axioms LS.MatchingMechanics.eq_30_2_21
#print axioms LS.MatchingMechanics.rc_hm_U_dropout
#print axioms LS.MatchingMechanics.eq_30_2_22_23
#print axioms LS.MatchingMechanics.eq_30_2_24
#print axioms LS.MatchingMechanics.rc_hm_fn8
#print axioms LS.MatchingMechanics.eq_30_2_25
#print axioms LS.MatchingMechanics.rc_hm_existsUnique
#print axioms LS.MatchingMechanics.eq_30_2_26
#print axioms LS.MatchingMechanics.simOff
#print axioms LS.MatchingMechanics.simPi
#print axioms LS.MatchingMechanics.simX
#print axioms LS.MatchingMechanics.sim_symm
#print axioms LS.MatchingMechanics.sim_stochastic_iff
#print axioms LS.MatchingMechanics.sim_uniform_stationary
#print axioms LS.MatchingMechanics.sim_eigen
#print axioms LS.MatchingMechanics.sim_autocorr
#print axioms LS.MatchingMechanics.sim_grid_slip
#print axioms LS.MatchingMechanics.olgPhi
#print axioms LS.MatchingMechanics.olgRes
#print axioms LS.MatchingMechanics.olgUnemp
#print axioms LS.MatchingMechanics.eq_30_4_1
#print axioms LS.MatchingMechanics.eq_30_4_5
#print axioms LS.MatchingMechanics.eq_30_4_6
#print axioms LS.MatchingMechanics.eq_30_4_9
#print axioms LS.MatchingMechanics.eq_30_4_12
#print axioms LS.MatchingMechanics.eq_30_4_13
#print axioms LS.MatchingMechanics.olg_surplus_integral
#print axioms LS.MatchingMechanics.eq_30_4_14a
#print axioms LS.MatchingMechanics.olg_fn16
#print axioms LS.MatchingMechanics.olg_phi_props
#print axioms LS.MatchingMechanics.olg_res_strictAnti
#print axioms LS.MatchingMechanics.eq_30_4_14
#print axioms LS.MatchingMechanics.olg_surplus_anti
#print axioms LS.MatchingMechanics.olg_fn15
#print axioms LS.MatchingMechanics.eq_30_4_15
#print axioms LS.MatchingMechanics.olg_kappa_anti
#print axioms LS.MatchingMechanics.olgUval
#print axioms LS.MatchingMechanics.olg_U_strictMono
#print axioms LS.MatchingMechanics.eq_30_4_18
#print axioms LS.MatchingMechanics.olg_wage_decreasing
#print axioms LS.MatchingMechanics.olg_uniform
#print axioms LS.MatchingMechanics.olg_res_continuousOn
#print axioms LS.MatchingMechanics.olg_unemp_continuousOn
#print axioms LS.MatchingMechanics.olgF
#print axioms LS.MatchingMechanics.olgW
#print axioms LS.MatchingMechanics.olg_market_exists
#print axioms LS.MatchingMechanics.olgp_foc_theta
#print axioms LS.MatchingMechanics.eq_30_4_19
#print axioms LS.MatchingMechanics.olgp_foc_R
#print axioms LS.MatchingMechanics.eq_30_4_20
#print axioms LS.MatchingMechanics.olgp_foc_u
#print axioms LS.MatchingMechanics.eq_30_4_21
#print axioms LS.MatchingMechanics.olgp_foc_uT
#print axioms LS.MatchingMechanics.eq_30_4_22
#print axioms LS.MatchingMechanics.eq_30_4_23a
#print axioms LS.MatchingMechanics.olgp_res
#print axioms LS.MatchingMechanics.eq_30_4_24_26
#print axioms LS.MatchingMechanics.eq_30_4_27
#print axioms LS.MatchingMechanics.eq_30_4_29
#print axioms LS.MatchingMechanics.eq_30_4_30
#print axioms LS.MatchingMechanics.eq_30_4_33
#print axioms LS.MatchingMechanics.olgp_subsidy_consistent
#print axioms LS.MatchingMechanics.olgp_implements
#print axioms LS.MatchingMechanics.olgp_subsidy_signs
#print axioms LS.MatchingMechanics.olgp_kappa_weights
#print axioms LS.MatchingMechanics.olgp_kappa_young
#print axioms LS.MatchingMechanics.eq_30_5_5
#print axioms LS.MatchingMechanics.eq_30_5_8
#print axioms LS.MatchingMechanics.eq_30_5_9
#print axioms LS.MatchingMechanics.ds_forward
#print axioms LS.MatchingMechanics.eq_30_5_9_sum
#print axioms LS.MatchingMechanics.eq_30_5_10
#print axioms LS.MatchingMechanics.eq_30_5_11
#print axioms LS.MatchingMechanics.ds_slip_30_5_11
#print axioms LS.MatchingMechanics.eq_30_5_12
#print axioms LS.MatchingMechanics.ds_EU_step
#print axioms LS.MatchingMechanics.eq_30_5_13
#print axioms LS.MatchingMechanics.eq_30_5_14
#print axioms LS.MatchingMechanics.dsTheta
#print axioms LS.MatchingMechanics.dsS
#print axioms LS.MatchingMechanics.dsTight
#print axioms LS.MatchingMechanics.ds_theta_q
#print axioms LS.MatchingMechanics.ds_theta_strictMono
#print axioms LS.MatchingMechanics.ds_rpow_convex
#print axioms LS.MatchingMechanics.ds_eqm_30_5_14
#print axioms LS.MatchingMechanics.ds_eqm_unique
#print axioms LS.MatchingMechanics.eq_30_5_15
#print axioms LS.MatchingMechanics.ds_fn18
#print axioms LS.MatchingMechanics.dsU
#print axioms LS.MatchingMechanics.dsWage
#print axioms LS.MatchingMechanics.ds_equilibrium
#print axioms LS.MatchingMechanics.ds_monotone
#print axioms LS.MatchingMechanics.ds_inf
#print axioms LS.MatchingMechanics.ds_tendsto
#print axioms LS.MatchingMechanics.ds_instance
#print axioms LS.MatchingMechanics.ds_counterexample
#print axioms LS.MatchingMechanics.dsUnemp
#print axioms LS.MatchingMechanics.eq_30_5_16
#print axioms LS.MatchingMechanics.dsp_foc_theta
#print axioms LS.MatchingMechanics.dsp_foc_u
#print axioms LS.MatchingMechanics.dsp_printed_sign
#print axioms LS.MatchingMechanics.eq_30_5_17
#print axioms LS.MatchingMechanics.eq_30_5_18
#print axioms LS.MatchingMechanics.eq_30_5_19
#print axioms LS.MatchingMechanics.dsp_recursion
#print axioms LS.MatchingMechanics.dsp_planner_eq_eqm
#print axioms LS.MatchingMechanics.eq_30_5_20
#print axioms LS.MatchingMechanics.dsp_hosios
