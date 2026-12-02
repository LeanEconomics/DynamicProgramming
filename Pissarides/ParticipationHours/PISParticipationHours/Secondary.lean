/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISParticipationHours.Workers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# §7.2: participation of secondary workers, (7.12)–(7.16)

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §7.2, pp. 172–174. Households with
`A = 0` whose primary worker always participates: a secondary worker with an unemployed primary
member has `l_r = 1`, one with an employed primary member has `l_r = U/W = θq/(r + θq)` (7.11).
With unemployment `u = λ/(λ + θq(θ))` (Chapter 1, `matching_ssUnemp`) the secondary participation
rate is (7.12) `P₀ = uH(1) + (1 − u)H(U/W)` (`secondary_P0`, `eq_7_12`). `q` is differentiable at
`θ` with `θq′(θ) = −ηq(θ)` (`η` the elasticity of (1.2)).

* `secondary_f_hasDerivAt`: `(θq(θ))′ = q(θ)(1 − η)`; (7.15) (`eq_7_15`): `∂u/∂θ`;
  `secondary_UW_hasDerivAt`: `∂(U/W)/∂θ = rq(1 − η)/(r + θq)²`.
* (7.13) (`eq_7_13`): the exact derivative of `P₀`; `secondary_signs`: the added-worker term is
  `≤ 0` and the discouraged-worker term `≥ 0`.
* (7.14) is printed with `=` but is a first-order approximation. Proved instead: the first-order
  statement (`secondary_eq_7_14_firstOrder`, the Taylor remainder is `o(1 − U/W)`), the exact
  mean-value form `H(1) − H(U/W) = H′(ξ)(1 − U/W)` (`secondary_eq_7_14_mvt`), and that (7.14) is
  exact when `H` is affine on `[U/W, 1]`, e.g. a uniform distribution (`secondary_eq_7_14_affine`).
* (7.16): `eq_7_16_exact` — the exact derivative, with `H′(ξ)` in the added-worker term;
  `eq_7_16` — the printed formula, valid whenever (7.14) holds exactly.
* The bracket `−λ/(λ + θq) + θq/(r + θq)` (`secondary_bracket`): positive iff `(θq)² > λr`,
  equal to `1 − 2u` when `r = λ`; the second term falls to `u` iff `r = (θq)²/λ = λ((1 − u)/u)²`,
  which exceeds `λ` iff `u < 1/2`. `secondary_addedWorker_dominates`: under exact (7.14), `P₀`
  falls with `θ` iff `r > (θq)²/λ` (sharp; the text says only that `r` "needs to be much higher
  than `λ`"); `secondary_sign_exact`: without (7.14), the sign conclusions survive one-sidedly
  when the density `H′` is monotone on `[U/W, 1]`.
-/

namespace Pissarides.ParticipationHours

open Set Filter Topology Asymptotics

/-- Pissarides, (7.12), p. 173: the participation rate of secondary workers
`P₀(θ) = uH(1) + (1 − u)H(U/W)` with `u = λ/(λ + θq(θ))` and `U/W = θq(θ)/(r + θq(θ))`. -/
noncomputable def secondary_P0 (H q : ℝ → ℝ) (r lam θ : ℝ) : ℝ :=
  LaborMarket.matching_ssUnemp q lam θ * H 1 +
    (1 - LaborMarket.matching_ssUnemp q lam θ) * H (θ * q θ / (r + θ * q θ))

/-- Pissarides, (7.12), p. 173: in households with `A = 0`, a fraction `u` of primary workers is
unemployed, with `l_r = U/(0 + U) = 1`, and a fraction `1 − u` employed, with
`l_r = U/(0 + W) = θq/(r + θq)` (7.11); so the participation rate of secondary workers is
`uH(U/(0 + U)) + (1 − u)H(U/(0 + W)) = P₀`. -/
theorem eq_7_12 {H q : ℝ → ℝ} {r lam θ U W : ℝ} (hr : 0 < r) (hf : 0 < θ * q θ) (hU : 0 < U)
    (hW : 0 < W) (h10 : r * U = 0 + θ * q θ * (W - U)) :
    LaborMarket.matching_ssUnemp q lam θ * H (U / (0 + U)) +
        (1 - LaborMarket.matching_ssUnemp q lam θ) * H (U / (0 + W)) =
      secondary_P0 H q r lam θ := by
  rw [workers_A0 hU, (eq_7_11 hr hf hW h10).1, secondary_P0]

/-- Pissarides, p. 173: with `θq′(θ) = −ηq(θ)`, the job-finding rate has derivative
`(θq(θ))′ = q(θ)(1 − η)`. -/
theorem secondary_f_hasDerivAt {q : ℝ → ℝ} {θ dq η : ℝ} (hqd : HasDerivAt q dq θ)
    (hη : θ * dq = -η * q θ) : HasDerivAt (fun t => t * q t) (q θ * (1 - η)) θ :=
  ((hasDerivAt_id' θ).mul hqd).congr_deriv (by linarith)

/-- Pissarides, (7.15), p. 174: `∂u/∂θ = −λq(θ)(1 − η)/(λ + θq(θ))²
= −(1 − u)λ(1 − η)/(θ(λ + θq(θ)))` for `u = λ/(λ + θq(θ))`. -/
theorem eq_7_15 {q : ℝ → ℝ} {lam θ dq η : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hq : 0 < q θ)
    (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ) :
    HasDerivAt (LaborMarket.matching_ssUnemp q lam)
        (-(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2) θ ∧
      -(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2 =
        -(1 - LaborMarket.matching_ssUnemp q lam θ) *
          (lam * (1 - η) / (θ * (lam + θ * q θ))) := by
  have hs : 0 < lam + θ * q θ := by positivity
  have hf := (secondary_f_hasDerivAt hqd hη).const_add lam
  refine ⟨((hasDerivAt_const θ lam).div hf hs.ne').congr_deriv ?_, ?_⟩
  · field_simp
    ring
  · simp only [LaborMarket.matching_ssUnemp]
    field_simp
    ring

/-- Pissarides, (7.13), p. 173: `U/W = θq/(r + θq)` has derivative
`rq(θ)(1 − η)/(r + θq(θ))²` in `θ`. -/
theorem secondary_UW_hasDerivAt {q : ℝ → ℝ} {r θ dq η : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ) :
    HasDerivAt (fun t => t * q t / (r + t * q t)) (r * q θ * (1 - η) / (r + θ * q θ) ^ 2) θ := by
  have hs : 0 < r + θ * q θ := by positivity
  have hf := secondary_f_hasDerivAt hqd hη
  refine (hf.div (hf.const_add r) hs.ne').congr_deriv ?_
  field_simp
  ring

/-- Pissarides, (7.13), p. 173: if `H` is differentiable at `U/W` with derivative `H′`, then
`∂P₀/∂θ = [H(1) − H(U/W)]∂u/∂θ + (1 − u)H′(U/W)·rq(θ)(1 − η)/(r + θq(θ))²`. -/
theorem eq_7_13 {H q : ℝ → ℝ} {r lam θ dq η dH : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hθ : 0 < θ)
    (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ)
    (hH : HasDerivAt H dH (θ * q θ / (r + θ * q θ))) :
    HasDerivAt (secondary_P0 H q r lam)
      ((H 1 - H (θ * q θ / (r + θ * q θ))) * (-(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2) +
        (1 - LaborMarket.matching_ssUnemp q lam θ) * dH *
          (r * q θ * (1 - η) / (r + θ * q θ) ^ 2)) θ := by
  have hu := (eq_7_15 hlam hθ hq hqd hη).1
  have hg := secondary_UW_hasDerivAt hr hθ hq hqd hη
  have hHg : HasDerivAt (fun t => H (t * q t / (r + t * q t)))
      (dH * (r * q θ * (1 - η) / (r + θ * q θ) ^ 2)) θ := hH.comp θ hg
  have hP := (hu.mul_const (H 1)).add ((hu.const_sub 1).mul hHg)
  refine hP.congr_deriv ?_
  ring

/-- Pissarides, p. 173: "The first term on the right-hand side of (7.13) shows the added-worker
effect of the change in `θ`, and it is negative because `∂u/∂θ < 0`. The second term shows the
discouraged-worker effect, and it is positive." For monotone `H` with `H′ ≥ 0`, `η < 1`: the first
term is `≤ 0` (strictly negative if `H(U/W) < H(1)`), the second `≥ 0`, and `∂u/∂θ < 0`. -/
theorem secondary_signs {H q : ℝ → ℝ} {r lam θ η dH : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hθ : 0 < θ) (hq : 0 < q θ) (hη1 : η < 1) (hH : Monotone H) (hdH : 0 ≤ dH) :
    -(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2 < 0 ∧
      (H 1 - H (θ * q θ / (r + θ * q θ))) * (-(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2) ≤ 0 ∧
      (H (θ * q θ / (r + θ * q θ)) < H 1 →
        (H 1 - H (θ * q θ / (r + θ * q θ))) *
          (-(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2) < 0) ∧
      0 ≤ (1 - LaborMarket.matching_ssUnemp q lam θ) * dH *
          (r * q θ * (1 - η) / (r + θ * q θ) ^ 2) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have h1η : 0 < 1 - η := by linarith
  have hdu : -(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by have := mul_pos (mul_pos hlam hq) h1η; linarith) (by positivity)
  have hx : θ * q θ / (r + θ * q θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hH1 : 0 ≤ H 1 - H (θ * q θ / (r + θ * q θ)) := sub_nonneg.mpr (hH hx)
  have hu1 : 0 ≤ 1 - LaborMarket.matching_ssUnemp q lam θ := by
    simp only [LaborMarket.matching_ssUnemp]
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine ⟨hdu, mul_nonpos_of_nonneg_of_nonpos hH1 hdu.le,
    fun h => mul_neg_of_pos_of_neg (by linarith) hdu, ?_⟩
  have : 0 ≤ r * q θ * (1 - η) / (r + θ * q θ) ^ 2 := by positivity
  exact mul_nonneg (mul_nonneg hu1 hdH) this

/-- Pissarides, (7.14), p. 173, as a first-order statement: if `H` is differentiable at `x` with
derivative `H′(x)`, then `H(y) − H(x) = H′(x)(y − x) + o(y − x)` as `y → x`; (7.14) is this
expansion at `x = U/W`, evaluated at `y = 1`, with the remainder dropped. -/
theorem secondary_eq_7_14_firstOrder {H : ℝ → ℝ} {x dH : ℝ} (hH : HasDerivAt H dH x) :
    (fun y => H y - H x - dH * (y - x)) =o[𝓝 x] fun y => y - x := by
  have := hasDerivAt_iff_isLittleO.mp hH
  simp only [smul_eq_mul] at this
  refine this.congr_left fun y => ?_
  ring

/-- Pissarides, (7.14), p. 173, made exact: if `H` is differentiable on `[x, 1]` (`x < 1`), then
by the mean value theorem `H(1) − H(x) = H′(ξ)(1 − x)` for some `ξ ∈ (x, 1)`; (7.14) replaces
`H′(ξ)` by `H′(x)`. -/
theorem secondary_eq_7_14_mvt {H dH : ℝ → ℝ} {x : ℝ} (hx : x < 1)
    (hH : ∀ y ∈ Icc x 1, HasDerivAt H (dH y) y) :
    ∃ ξ ∈ Ioo x 1, H 1 - H x = dH ξ * (1 - x) := by
  have hc : ContinuousOn H (Icc x 1) := fun y hy => (hH y hy).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope H dH hx hc
    (fun y hy => hH y (Ioo_subset_Icc_self hy))
  refine ⟨ξ, hξ, ?_⟩
  rw [h]
  field_simp [(sub_pos.mpr hx).ne']

/-- Pissarides, (7.14), p. 173: the approximation is exact when `H` is affine on `[x, 1]`, as
for a uniform distribution of `l` (density `b`): `H(1) − H(x) = H′(x)(1 − x)` with `H′ = b`. -/
theorem secondary_eq_7_14_affine {a b x : ℝ} :
    HasDerivAt (fun y => a + b * y) b x ∧
      (a + b * 1) - (a + b * x) = b * (1 - x) := by
  refine ⟨?_, by ring⟩
  simpa using ((hasDerivAt_id' x).const_mul b).const_add a

/-- Pissarides, (7.16), p. 174, exact form: if `H` is differentiable on `[U/W, 1]`, there is
`ξ ∈ (U/W, 1)` with
`∂P₀/∂θ = (1 − u)·r(1 − η)/(θ(r + θq))·[−H′(ξ)λ/(λ + θq) + H′(U/W)θq/(r + θq)]`. -/
theorem eq_7_16_exact {H dH q : ℝ → ℝ} {r lam θ dq η : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hθ : 0 < θ) (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ)
    (hH : ∀ y ∈ Icc (θ * q θ / (r + θ * q θ)) 1, HasDerivAt H (dH y) y) :
    ∃ ξ ∈ Ioo (θ * q θ / (r + θ * q θ)) 1,
      HasDerivAt (secondary_P0 H q r lam)
        ((1 - LaborMarket.matching_ssUnemp q lam θ) * (r * (1 - η) / (θ * (r + θ * q θ))) *
          (-(dH ξ) * (lam / (lam + θ * q θ)) +
            dH (θ * q θ / (r + θ * q θ)) * (θ * q θ / (r + θ * q θ)))) θ := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hx : θ * q θ / (r + θ * q θ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨ξ, hξ, h14⟩ := secondary_eq_7_14_mvt hx hH
  refine ⟨ξ, hξ, ?_⟩
  have h13 := eq_7_13 hr hlam hθ hq hqd hη (hH _ ⟨le_rfl, hx.le⟩)
  refine h13.congr_deriv ?_
  rw [h14]
  simp only [LaborMarket.matching_ssUnemp]
  field_simp
  ring

/-- Pissarides, (7.16), p. 174: whenever the approximation (7.14) holds exactly,
`H(1) − H(U/W) = H′(U/W)(1 − U/W)` (e.g. `secondary_eq_7_14_affine`),
`∂P₀/∂θ = (1 − u)H′(U/W)·r(1 − η)/(θ(r + θq))·[−λ/(λ + θq) + θq/(r + θq)]`. -/
theorem eq_7_16 {H q : ℝ → ℝ} {r lam θ dq η dH : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hθ : 0 < θ)
    (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ)
    (hH : HasDerivAt H dH (θ * q θ / (r + θ * q θ)))
    (h14 : H 1 - H (θ * q θ / (r + θ * q θ)) = dH * (1 - θ * q θ / (r + θ * q θ))) :
    HasDerivAt (secondary_P0 H q r lam)
      ((1 - LaborMarket.matching_ssUnemp q lam θ) * dH * (r * (1 - η) / (θ * (r + θ * q θ))) *
        (-(lam / (lam + θ * q θ)) + θ * q θ / (r + θ * q θ))) θ := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  refine (eq_7_13 hr hlam hθ hq hqd hη hH).congr_deriv ?_
  rw [h14]
  simp only [LaborMarket.matching_ssUnemp]
  field_simp
  ring

/-- Pissarides, p. 174, the bracket of (7.16), `B = −λ/(λ + f) + f/(r + f)` with `f = θq(θ)`
and `u = λ/(λ + f)`: `B > 0` iff `f² > λr` and `B < 0` iff `f² < λr` (so the added-worker effect
dominates iff `r > f²/λ`); for `r = λ` the second term is the employment rate `1 − u` and
`B = 1 − 2u`; the second term falls to the level `u` of unemployment iff `r = f²/λ`, and
`f²/λ = λ((1 − u)/u)²`, which exceeds `λ` iff `u < 1/2`: "`r` needs to be much higher than `λ`". -/
theorem secondary_bracket {r lam f : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hf : 0 < f) :
    (0 < -(lam / (lam + f)) + f / (r + f) ↔ lam * r < f ^ 2) ∧
      (-(lam / (lam + f)) + f / (r + f) < 0 ↔ f ^ 2 < lam * r) ∧
      f / (lam + f) = 1 - lam / (lam + f) ∧
      -(lam / (lam + f)) + f / (lam + f) = 1 - 2 * (lam / (lam + f)) ∧
      (f / (r + f) = lam / (lam + f) ↔ r = f ^ 2 / lam) ∧
      f ^ 2 / lam = lam * ((1 - lam / (lam + f)) / (lam / (lam + f))) ^ 2 ∧
      (lam < f ^ 2 / lam ↔ lam / (lam + f) < 1 / 2) := by
  have hs : 0 < lam + f := by linarith
  have hrf : 0 < r + f := by linarith
  have e : -(lam / (lam + f)) + f / (r + f) = (f ^ 2 - lam * r) / ((lam + f) * (r + f)) := by
    field_simp; ring
  have hd : 0 < (lam + f) * (r + f) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, div_pos_iff_of_pos_right hd, sub_pos]
  · rw [e, div_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · linarith
    · intro h; exact Or.inr ⟨by linarith, hd⟩
  · field_simp; ring
  · field_simp; ring
  · rw [div_eq_div_iff hrf.ne' hs.ne', eq_div_iff hlam.ne']
    constructor <;> intro h <;> linarith
  · field_simp; ring
  · rw [lt_div_iff₀ hlam, div_lt_iff₀ hs]
    constructor <;> intro h <;> nlinarith

/-- Pissarides, p. 174: "`r` needs to be much higher than `λ` in (7.16) for the added-worker
effect to dominate the discouraged-worker effect", made sharp. When (7.14) holds exactly and
`H′(U/W) > 0`, `η < 1`: the participation rate of secondary workers falls with `θ` (the
added-worker effect dominates) iff `r > (θq)²/λ`, and rises iff `r < (θq)²/λ`. -/
theorem secondary_addedWorker_dominates {H q : ℝ → ℝ} {r lam θ dq η dH : ℝ} (hr : 0 < r)
    (hlam : 0 < lam) (hθ : 0 < θ) (hq : 0 < q θ) (hqd : HasDerivAt q dq θ)
    (hη : θ * dq = -η * q θ) (hη1 : η < 1) (hdH : 0 < dH)
    (hH : HasDerivAt H dH (θ * q θ / (r + θ * q θ)))
    (h14 : H 1 - H (θ * q θ / (r + θ * q θ)) = dH * (1 - θ * q θ / (r + θ * q θ))) :
    (deriv (secondary_P0 H q r lam) θ < 0 ↔ (θ * q θ) ^ 2 / lam < r) ∧
      (0 < deriv (secondary_P0 H q r lam) θ ↔ r < (θ * q θ) ^ 2 / lam) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  rw [(eq_7_16 hr hlam hθ hq hqd hη hH h14).deriv]
  have hu : 0 < 1 - LaborMarket.matching_ssUnemp q lam θ := by
    simp only [LaborMarket.matching_ssUnemp]
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hK : 0 < (1 - LaborMarket.matching_ssUnemp q lam θ) * dH *
      (r * (1 - η) / (θ * (r + θ * q θ))) := by
    have : 0 < r * (1 - η) / (θ * (r + θ * q θ)) :=
      div_pos (mul_pos hr (by linarith)) (by positivity)
    positivity
  obtain ⟨hpos, hneg, -⟩ := secondary_bracket hr hlam hf
  constructor
  · rw [mul_neg_iff, div_lt_iff₀ hlam]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith [hneg.mp h]
      · linarith
    · intro h; exact Or.inl ⟨hK, hneg.mpr (by linarith)⟩
  · rw [mul_pos_iff_of_pos_left hK, lt_div_iff₀ hlam, hpos]
    constructor <;> intro h <;> linarith

/-- Pissarides, (7.16), p. 174, without the approximation (7.14): from `eq_7_16_exact`, if the
density `H′` is nonincreasing on `[U/W, 1]` (`H′ ≤ H′(U/W)` there), `H′(U/W) > 0` and `η < 1`,
then `(θq)² > λr` still implies that `P₀` rises with `θ`; if `H′` is nondecreasing there
(`H′ ≥ H′(U/W)`), `(θq)² < λr` still implies that `P₀` falls. -/
theorem secondary_sign_exact {H dH q : ℝ → ℝ} {r lam θ dq η : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hθ : 0 < θ) (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ)
    (hη1 : η < 1) (hdH : 0 < dH (θ * q θ / (r + θ * q θ)))
    (hH : ∀ y ∈ Icc (θ * q θ / (r + θ * q θ)) 1, HasDerivAt H (dH y) y) :
    ((∀ y ∈ Icc (θ * q θ / (r + θ * q θ)) 1, dH y ≤ dH (θ * q θ / (r + θ * q θ))) →
        lam * r < (θ * q θ) ^ 2 → 0 < deriv (secondary_P0 H q r lam) θ) ∧
      ((∀ y ∈ Icc (θ * q θ / (r + θ * q θ)) 1, dH (θ * q θ / (r + θ * q θ)) ≤ dH y) →
        (θ * q θ) ^ 2 < lam * r → deriv (secondary_P0 H q r lam) θ < 0) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  obtain ⟨ξ, hξ, hD⟩ := eq_7_16_exact hr hlam hθ hq hqd hη hH
  rw [hD.deriv]
  set x := θ * q θ / (r + θ * q θ) with hxdef
  have hξI : ξ ∈ Icc x 1 := Ioo_subset_Icc_self hξ
  have hu : 0 < 1 - LaborMarket.matching_ssUnemp q lam θ := by
    simp only [LaborMarket.matching_ssUnemp]
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hK : 0 < (1 - LaborMarket.matching_ssUnemp q lam θ) *
      (r * (1 - η) / (θ * (r + θ * q θ))) :=
    mul_pos hu (div_pos (mul_pos hr (by linarith)) (by positivity))
  have hl : 0 < lam / (lam + θ * q θ) := by positivity
  obtain ⟨hpos, hneg, -⟩ := secondary_bracket hr hlam hf
  refine ⟨fun hmon h => mul_pos hK ?_, fun hmon h => mul_neg_of_pos_of_neg hK ?_⟩
  · have hB := hpos.mpr h
    have h1 : -(dH ξ) * (lam / (lam + θ * q θ)) ≥ -(dH x) * (lam / (lam + θ * q θ)) := by
      have := hmon ξ hξI
      nlinarith
    have h2 : 0 < dH x * (-(lam / (lam + θ * q θ)) + θ * q θ / (r + θ * q θ)) := mul_pos hdH hB
    rw [hxdef] at h2 ⊢
    nlinarith
  · have hB := hneg.mpr h
    have h1 : -(dH ξ) * (lam / (lam + θ * q θ)) ≤ -(dH x) * (lam / (lam + θ * q θ)) := by
      have := hmon ξ hξI
      nlinarith
    have h2 : dH x * (-(lam / (lam + θ * q θ)) + θ * q θ / (r + θ * q θ)) < 0 :=
      mul_neg_of_pos_of_neg hdH hB
    rw [hxdef] at h2 ⊢
    nlinarith

end Pissarides.ParticipationHours
