/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.Matching
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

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
