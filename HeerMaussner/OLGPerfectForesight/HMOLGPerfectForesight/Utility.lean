/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Utility functions of the OLG chapter

Heer and Maußner (HM), Chapter 10, pp. 546–547, 563–565, 592 and 597. The chapter uses three
instantaneous utility functions:

* (10.2), p. 546: `u(c, 1 − l) = ((c(1 − l)^γ)^{1−η} − 1)/(1 − η)`; its partial derivatives
  (`akUtil_hasDerivAt_c`, `akUtil_hasDerivAt_l`), the labour first-order condition (10.7a)
  `u_{1−l}/u_c = γc/(1 − l)` (`eq_10_7a_ratio`), and its coefficient of relative risk aversion
  `R = η − γ(1 − η)` computed from Swanson's formula (1.51) (`akUtil_rra`), together with
  Swanson's condition `λ = (1 − l)/c` for the IES to be `1/R` (`akUtil_swanson_lambda`);
* (10.20), p. 563: the Trabandt–Uhlig utility, whose derivatives are the right-hand sides of
  (10.23a) and (10.23b) (`tuUtil_hasDerivAt_c`, `tuUtil_hasDerivAt_l`, `tuUtilLog_*`);
* (10.44), p. 592: `u = (c^γ(1 − l)^{1−γ})^{1−η}/(1 − η)`; its derivatives, the labour condition
  (10.53a) (`eq_10_53a_ratio`) and the Frisch elasticity of footnote 41,
  `(1 − γ(1 − η))/η · (1 − l)/l` (`fn41_frisch`); at the calibration it is `35/24 ≈ 1.46`, not
  the printed `1.48` (`fn41_value`).

The Frisch elasticity is the elasticity of `l` with respect to `w` holding the marginal utility of
consumption `λ` fixed; differentiating `u_c = λ`, `u_l = −λw` gives a linear system in
`(dc/dw, dl/dw)` whose solution is `frischElasticity` (`frisch_linear_system`).
-/

namespace HM.OLGPerfectForesight

open Real

/-- HM, (10.2), p. 546: instantaneous utility `u(c, 1 − l) = ((c(1 − l)^γ)^{1−η} − 1)/(1 − η)`
of the 60-period model (labour `l`). -/
noncomputable def akUtil (γ η c l : ℝ) : ℝ := ((c * (1 - l) ^ γ) ^ (1 - η) - 1) / (1 - η)

/-- (10.2) in product form: `(c(1 − l)^γ)^{1−η} = c^{1−η}(1 − l)^{γ(1−η)}`. -/
theorem akUtil_eq {γ η c l : ℝ} (hc : 0 ≤ c) (hl : l ≤ 1) :
    akUtil γ η c l = (c ^ (1 - η) * (1 - l) ^ (γ * (1 - η)) - 1) / (1 - η) := by
  unfold akUtil
  rw [Real.mul_rpow hc (Real.rpow_nonneg (sub_nonneg.2 hl) _),
    ← Real.rpow_mul (sub_nonneg.2 hl)]

/-- HM, (10.6a)/(10.7b), p. 547: the marginal utility of consumption of (10.2),
`u_c = c^{−η}(1 − l)^{γ(1−η)}`. -/
theorem akUtil_hasDerivAt_c {γ η c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hl : l < 1) :
    HasDerivAt (fun c' => akUtil γ η c' l) (c ^ (-η) * (1 - l) ^ (γ * (1 - η))) c := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h := (((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).mul_const
    ((1 - l) ^ (γ * (1 - η)))).sub_const 1).div_const (1 - η)
  have he : (1 - η) - 1 = -η := by ring
  rw [he] at h
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hc] with c' hc'
    exact akUtil_eq (le_of_lt hc') hl.le
  · field_simp

/-- HM, (10.6b), p. 547: the marginal disutility of labour of (10.2):
`∂u/∂l = −γ c^{1−η}(1 − l)^{γ(1−η)−1}`, i.e. `u_{1−l} = γc^{1−η}(1 − l)^{γ(1−η)−1}`. -/
theorem akUtil_hasDerivAt_l {γ η c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hl : l < 1) :
    HasDerivAt (fun l' => akUtil γ η c l')
      (-(γ * (c ^ (1 - η) * (1 - l) ^ (γ * (1 - η) - 1)))) l := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hx : (1 - l) ≠ 0 := (sub_pos.2 hl).ne'
  have h := ((((hasDerivAt_id l).const_sub 1).rpow_const (p := γ * (1 - η))
    (Or.inl hx)).const_mul (c ^ (1 - η))).sub_const 1 |>.div_const (1 - η)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iio_mem_nhds hl] with l' hl'
    exact akUtil_eq hc.le hl'.le
  · simp only [id]
    field_simp

/-- HM, (10.7a), p. 547: for (10.2), `u_{1−l}/u_c = γc/(1 − l)`, so (10.6a)–(10.6b) give
`γc/(1 − l) = (1 − τ)w`. -/
theorem eq_10_7a_ratio {γ η c l : ℝ} (hc : 0 < c) (hl : l < 1) :
    γ * (c ^ (1 - η) * (1 - l) ^ (γ * (1 - η) - 1)) / (c ^ (-η) * (1 - l) ^ (γ * (1 - η)))
      = γ * c / (1 - l) := by
  have hx : 0 < 1 - l := sub_pos.2 hl
  rw [Real.rpow_sub_one hx.ne', show (1 - η) = -η + 1 by ring, Real.rpow_add_one hc.ne']
  have h1 : 0 < c ^ (-η) := Real.rpow_pos_of_pos hc _
  have h2 : 0 < (1 - l) ^ (γ * (-η + 1)) := Real.rpow_pos_of_pos hx _
  field_simp

/-- HM, (10.6a)–(10.6c) ⇒ (10.7a), p. 547: if `u_c = λ` and `u_{1−l} = λ(1 − τ)w` then
`u_{1−l}/u_c = (1 − τ)w`. -/
theorem eq_10_7a {uc ul lam τ w : ℝ} (hlam : lam ≠ 0) (h6a : uc - lam = 0)
    (h6b : -ul + lam * (1 - τ) * w = 0) : ul / uc = (1 - τ) * w := by
  have : uc = lam := by linarith
  rw [this, show ul = lam * (1 - τ) * w by linarith]
  field_simp

/-- HM, (10.6a) and (10.6c) ⇒ (10.7b), p. 547: eliminating the multipliers,
`1/β = (u_c^{s+1}/u_c^s)(1 + r)`. -/
theorem eq_10_7b {β uc uc' lam lam' r : ℝ} (hβ : β ≠ 0) (huc : uc ≠ 0) (h6a : uc - lam = 0)
    (h6a' : uc' - lam' = 0) (h6c : -lam + β * lam' * (1 + r) = 0) :
    1 / β = uc' / uc * (1 + r) := by
  have h1 : lam = uc := by linarith
  have h2 : lam' = uc' := by linarith
  subst h1 h2
  field_simp
  linarith

/-- Swanson's coefficient of relative risk aversion, HM (1.51), p. 43, from the partial
derivatives `u₁ = u_c`, `u₂ = u_l` (labour), `u₁₁`, `u₁₂`, `u₂₂` at `(c, l)` with unit time. -/
noncomputable def swansonRRA (c l u1 u2 u11 u12 u22 : ℝ) : ℝ :=
  let w := -u2 / u1
  let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
  (-u11 + lam * u12) / u1 * ((c + w * (1 - l)) / (1 + w * lam))

/-- The partial derivatives of (10.2) in labour `l`, written with `E = c^{1−η}(1 − l)^{γ(1−η)}`:
`u₁ = E/c`, `u₂ = −γE/(1 − l)`, `u₁₁ = −ηE/c²`, `u₁₂ = −γ(1 − η)E/(c(1 − l))`,
`u₂₂ = γ(γ(1 − η) − 1)E/(1 − l)²`. -/
theorem akUtil_partials_c {γ η c l : ℝ} (hc : 0 < c) (hl : l < 1) :
    c ^ (-η) * (1 - l) ^ (γ * (1 - η)) = c ^ (1 - η) * (1 - l) ^ (γ * (1 - η)) / c ∧
    γ * (c ^ (1 - η) * (1 - l) ^ (γ * (1 - η) - 1))
      = γ * (c ^ (1 - η) * (1 - l) ^ (γ * (1 - η))) / (1 - l) := by
  have hx : 0 < 1 - l := sub_pos.2 hl
  refine ⟨?_, ?_⟩
  · rw [show (1 - η) = -η + 1 by ring, Real.rpow_add_one hc.ne']
    field_simp
  · rw [Real.rpow_sub_one hx.ne']
    field_simp

/-- HM, p. 546 and (1.52a): for (10.2) Swanson's formula (1.51) gives the coefficient of relative
risk aversion `R(c, l) = η − γ(1 − η)`, at every `c > 0`, `l < 1` (with `γ ≠ 0, −1`, `η ≠ 1`).
The partial derivatives are those of `akUtil_partials_c`, with `E > 0`. -/
theorem akUtil_rra {γ η c l E : ℝ} (hc : 0 < c) (hl : l < 1) (hE : 0 < E) (hγ : γ ≠ 0)
    (hγ1 : 1 + γ ≠ 0) (hη : η ≠ 1) :
    swansonRRA c l (E / c) (-(γ * E) / (1 - l)) (-(η * E) / c ^ 2)
      (-(γ * (1 - η) * E) / (c * (1 - l))) (γ * (γ * (1 - η) - 1) * E / (1 - l) ^ 2)
      = η - γ * (1 - η) := by
  have hx : 0 < 1 - l := sub_pos.2 hl
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  unfold swansonRRA
  simp only
  have hden : E / c * (γ * (γ * (1 - η) - 1) * E / (1 - l) ^ 2)
      - -(γ * E) / (1 - l) * (-(γ * (1 - η) * E) / (c * (1 - l)))
      = -(γ * E ^ 2 / (c * (1 - l) ^ 2)) := by
    field_simp
    ring
  have hnum : E / c * (-(γ * (1 - η) * E) / (c * (1 - l)))
      - -(γ * E) / (1 - l) * (-(η * E) / c ^ 2) = -(γ * E ^ 2 / (c ^ 2 * (1 - l))) := by
    field_simp
    ring
  rw [hden, hnum]
  have hlam : -(γ * E ^ 2 / (c ^ 2 * (1 - l))) / -(γ * E ^ 2 / (c * (1 - l) ^ 2))
      = (1 - l) / c := by
    field_simp
  rw [hlam]
  have hw : -(-(γ * E) / (1 - l)) / (E / c) = γ * c / (1 - l) := by
    field_simp
  rw [hw]
  have h1 : 1 + γ * c / (1 - l) * ((1 - l) / c) = 1 + γ := by
    field_simp
  rw [h1]
  field_simp
  ring

/-- HM, p. 43 (after (1.52)), for (10.2): Swanson's multiplier `λ` equals `(1 − l)/c`, the
condition under which the IES is the reciprocal of the risk aversion. -/
theorem akUtil_swanson_lambda {γ η c l E : ℝ} (hc : 0 < c) (hl : l < 1) (hE : 0 < E)
    (hγ : γ ≠ 0) :
    (E / c * (-(γ * (1 - η) * E) / (c * (1 - l))) - -(γ * E) / (1 - l) * (-(η * E) / c ^ 2)) /
      (E / c * (γ * (γ * (1 - η) - 1) * E / (1 - l) ^ 2)
        - -(γ * E) / (1 - l) * (-(γ * (1 - η) * E) / (c * (1 - l)))) = (1 - l) / c := by
  have hx : 0 < 1 - l := sub_pos.2 hl
  field_simp
  ring

/-- The second partial derivatives of (10.2) are those used in `akUtil_rra`: the derivative of
`u_c = c^{−η}(1 − l)^{γ(1−η)}` in `c` is `−ηc^{−η−1}(1 − l)^{γ(1−η)}`. -/
theorem akUtil_hasDerivAt_cc {γ η c l : ℝ} (hc : 0 < c) :
    HasDerivAt (fun c' => c' ^ (-η) * (1 - l) ^ (γ * (1 - η)))
      (-η * c ^ (-η - 1) * (1 - l) ^ (γ * (1 - η))) c :=
  (Real.hasDerivAt_rpow_const (Or.inl hc.ne')).mul_const _

/-- The cross partial of (10.2): the derivative of `u_c` in labour is
`−γ(1 − η)c^{−η}(1 − l)^{γ(1−η)−1}`. -/
theorem akUtil_hasDerivAt_cl {γ η c l : ℝ} (hl : l < 1) :
    HasDerivAt (fun l' => c ^ (-η) * (1 - l') ^ (γ * (1 - η)))
      (-(γ * (1 - η) * (c ^ (-η) * (1 - l) ^ (γ * (1 - η) - 1)))) l := by
  have hx : (1 - l) ≠ 0 := (sub_pos.2 hl).ne'
  have h := (((hasDerivAt_id l).const_sub 1).rpow_const (p := γ * (1 - η))
    (Or.inl hx)).const_mul (c ^ (-η))
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- HM, (10.44), p. 592: Cobb–Douglas utility `u(c, 1 − l) = (c^γ(1 − l)^{1−γ})^{1−η}/(1 − η)` of
the demographic-transition model. -/
noncomputable def cdUtil (γ η c l : ℝ) : ℝ := (c ^ γ * (1 - l) ^ (1 - γ)) ^ (1 - η) / (1 - η)

/-- (10.44) in product form: `c^{γ(1−η)}(1 − l)^{(1−γ)(1−η)}/(1 − η)`. -/
theorem cdUtil_eq {γ η c l : ℝ} (hc : 0 ≤ c) (hl : l ≤ 1) :
    cdUtil γ η c l = c ^ (γ * (1 - η)) * (1 - l) ^ ((1 - γ) * (1 - η)) / (1 - η) := by
  unfold cdUtil
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (Real.rpow_nonneg (sub_nonneg.2 hl) _),
    ← Real.rpow_mul hc, ← Real.rpow_mul (sub_nonneg.2 hl)]

/-- HM, (10.53b), p. 596: the marginal utility of consumption of (10.44),
`u_c = γc^{γ(1−η)−1}(1 − l)^{(1−γ)(1−η)}`. -/
theorem cdUtil_hasDerivAt_c {γ η c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hl : l < 1) :
    HasDerivAt (fun c' => cdUtil γ η c' l)
      (γ * (c ^ (γ * (1 - η) - 1) * (1 - l) ^ ((1 - γ) * (1 - η)))) c := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h := ((Real.hasDerivAt_rpow_const (p := γ * (1 - η)) (Or.inl hc.ne')).mul_const
    ((1 - l) ^ ((1 - γ) * (1 - η)))).div_const (1 - η)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hc] with c' hc'
    exact cdUtil_eq hc'.le hl.le
  · field_simp

/-- HM, (10.53a), p. 596: the marginal disutility of labour of (10.44),
`∂u/∂l = −(1 − γ)c^{γ(1−η)}(1 − l)^{(1−γ)(1−η)−1}`. -/
theorem cdUtil_hasDerivAt_l {γ η c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hl : l < 1) :
    HasDerivAt (fun l' => cdUtil γ η c l')
      (-((1 - γ) * (c ^ (γ * (1 - η)) * (1 - l) ^ ((1 - γ) * (1 - η) - 1)))) l := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hx : (1 - l) ≠ 0 := (sub_pos.2 hl).ne'
  have h := ((((hasDerivAt_id l).const_sub 1).rpow_const (p := (1 - γ) * (1 - η))
    (Or.inl hx)).const_mul (c ^ (γ * (1 - η)))).div_const (1 - η)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iio_mem_nhds hl] with l' hl'
    exact cdUtil_eq hc.le hl'.le
  · simp only [id]
    field_simp

/-- HM, (10.53a), p. 596: for (10.44) the marginal rate of substitution is
`−u_l/u_c = ((1 − γ)/γ)·c/(1 − l)`; equating it to the net wage gives (10.53a). -/
theorem eq_10_53a_ratio {γ η c l : ℝ} (hγ : γ ≠ 0) (hc : 0 < c) (hl : l < 1) :
    (1 - γ) * (c ^ (γ * (1 - η)) * (1 - l) ^ ((1 - γ) * (1 - η) - 1)) /
      (γ * (c ^ (γ * (1 - η) - 1) * (1 - l) ^ ((1 - γ) * (1 - η))))
      = (1 - γ) / γ * (c / (1 - l)) := by
  have hx : 0 < 1 - l := sub_pos.2 hl
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hc.ne']
  have h1 : 0 < c ^ (γ * (1 - η)) := Real.rpow_pos_of_pos hc _
  have h2 : 0 < (1 - l) ^ ((1 - γ) * (1 - η)) := Real.rpow_pos_of_pos hx _
  field_simp

/-- The Frisch elasticity `(∂l/∂w)(w/l)` at constant marginal utility of wealth, written with the
partial derivatives (`u_l < 0`, `λw = −u_l`): `u_l u_cc / (l(u_cc u_ll − u_cl²))`. -/
noncomputable def frischElasticity (l ul ucc ucl ull : ℝ) : ℝ :=
  ul * ucc / (l * (ucc * ull - ucl ^ 2))

/-- The Frisch elasticity as the solution of the differentiated first-order conditions: if
`u_c = λ` and `u_l = −λw` are differentiated in `w` at fixed `λ`, the derivatives `(c', l')`
solve `u_cc c' + u_cl l' = 0`, `u_cl c' + u_ll l' = −λ`, and then `l'w/l = frischElasticity`. -/
theorem frisch_linear_system {l ul ucc ucl ull lam w c' l' : ℝ} (hl : l ≠ 0) (hucc : ucc ≠ 0)
    (hD : ucc * ull - ucl ^ 2 ≠ 0) (hw : lam * w = -ul) (h1 : ucc * c' + ucl * l' = 0)
    (h2 : ucl * c' + ull * l' = -lam) :
    l' * w / l = frischElasticity l ul ucc ucl ull := by
  unfold frischElasticity
  have hc' : c' = -(ucl * l') / ucc := by field_simp; linarith
  rw [hc'] at h2
  have hl' : l' = -(lam * ucc) / (ucc * ull - ucl ^ 2) := by
    field_simp
    field_simp at h2
    linarith
  rw [hl', ← neg_neg ul, ← hw]
  field_simp

/-- HM, footnote 41, p. 597 (and (1.50b)): for (10.44) the Frisch elasticity of labour supply is
`(1 − γ(1 − η))/η · (1 − l)/l`. The partial derivatives are written with
`E = c^{γ(1−η)}(1 − l)^{(1−γ)(1−η)}`: `u_l = −(1 − γ)E/(1 − l)`, `u_cc = γ(γ(1 − η) − 1)E/c²`,
`u_cl = −γ(1 − γ)(1 − η)E/(c(1 − l))`, `u_ll = (1 − γ)((1 − γ)(1 − η) − 1)E/(1 − l)²`. -/
theorem fn41_frisch {γ η c l E : ℝ} (hc : 0 < c) (hl0 : 0 < l) (hl : l < 1) (hE : 0 < E)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) (hη : η ≠ 0) (hp : γ * (1 - η) - 1 ≠ 0) :
    frischElasticity l (-((1 - γ) * E / (1 - l))) (γ * (γ * (1 - η) - 1) * E / c ^ 2)
      (-(γ * (1 - γ) * (1 - η) * E / (c * (1 - l))))
      ((1 - γ) * ((1 - γ) * (1 - η) - 1) * E / (1 - l) ^ 2)
      = (1 - γ * (1 - η)) / η * ((1 - l) / l) := by
  have hx : 0 < 1 - l := sub_pos.2 hl
  have hγ1' : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ1)
  unfold frischElasticity
  have hD : γ * (γ * (1 - η) - 1) * E / c ^ 2
        * ((1 - γ) * ((1 - γ) * (1 - η) - 1) * E / (1 - l) ^ 2)
      - (-(γ * (1 - γ) * (1 - η) * E / (c * (1 - l)))) ^ 2
      = γ * (1 - γ) * η * E ^ 2 / (c ^ 2 * (1 - l) ^ 2) := by
    field_simp
    ring
  rw [hD]
  have hp' : 1 - γ * (1 - η) ≠ 0 := by
    intro h; apply hp; linarith
  field_simp
  ring

/-- HM, footnote 41, p. 597 (corrected value): at `γ = 0.25`, `η = 2`, `l = 0.30` the Frisch
elasticity `(1 − γ(1 − η))/η · (1 − l)/l` is `35/24 ≈ 1.458 < 1.47`, not the printed `1.48`. -/
theorem fn41_value :
    (1 - 0.25 * (1 - 2 : ℝ)) / 2 * ((1 - 0.3) / 0.3) = 35 / 24 ∧ (35 : ℝ) / 24 < 1.47 := by
  norm_num

/-- HM, (10.20), p. 563: the Trabandt–Uhlig utility for `η ≠ 1`,
`u(c, l) = (c^{1−η}(1 − κ(1 − η)l^{1+1/φ})^η − 1)/(1 − η)` (the Frisch elasticity `φ` is `ϕ`). -/
noncomputable def tuUtil (κ η ϕ c l : ℝ) : ℝ :=
  (c ^ (1 - η) * (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) ^ η - 1) / (1 - η)

/-- HM, (10.20), p. 563: the Trabandt–Uhlig utility for `η = 1`, `ln c − κl^{1+1/φ}`. -/
noncomputable def tuUtilLog (κ ϕ c l : ℝ) : ℝ := Real.log c - κ * l ^ (1 + 1 / ϕ)

/-- HM, (10.23a), p. 565: the marginal utility of consumption of (10.20),
`u_c = c^{−η}(1 − κ(1 − η)l^{1+1/φ})^η`. -/
theorem tuUtil_hasDerivAt_c {κ η ϕ c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun c' => tuUtil κ η ϕ c' l)
      (c ^ (-η) * (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) ^ η) c := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h := (((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).mul_const
    ((1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) ^ η)).sub_const 1).div_const (1 - η)
  have he : (1 - η) - 1 = -η := by ring
  rw [he] at h
  refine h.congr_deriv ?_
  field_simp

/-- HM, (10.23b), p. 565: the marginal disutility of labour of (10.20),
`−u_l = κη(1 + 1/φ)c^{1−η}(1 − κ(1 − η)l^{1+1/φ})^{η−1}l^{1/φ}` (for `l > 0` and a positive
bracket). -/
theorem tuUtil_hasDerivAt_l {κ η ϕ c l : ℝ} (hη : η ≠ 1) (hl : 0 < l)
    (hX : 0 < 1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) :
    HasDerivAt (fun l' => tuUtil κ η ϕ c l')
      (-(κ * η * (1 + 1 / ϕ) * c ^ (1 - η) * (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) ^ (η - 1)
        * l ^ (1 / ϕ))) l := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hpow := (Real.hasDerivAt_rpow_const (p := 1 + 1 / ϕ) (Or.inl hl.ne'))
  have hin := (hpow.const_mul (κ * (1 - η))).const_sub 1
  have h := (((hin.rpow_const (p := η) (Or.inl hX.ne')).const_mul (c ^ (1 - η))).sub_const
    1).div_const (1 - η)
  refine h.congr_deriv ?_
  have he : (1 + 1 / ϕ) - 1 = 1 / ϕ := by ring
  rw [he]
  field_simp

/-- HM, (10.23a)–(10.23b) for `η = 1`, p. 565: `u_c = 1/c`. -/
theorem tuUtilLog_hasDerivAt_c {κ ϕ c l : ℝ} (hc : 0 < c) :
    HasDerivAt (fun c' => tuUtilLog κ ϕ c' l) (1 / c) c := by
  have h := (Real.hasDerivAt_log hc.ne').sub_const (κ * l ^ (1 + 1 / ϕ))
  exact h.congr_deriv (one_div c).symm

/-- HM, (10.23b) for `η = 1`, p. 565: `−u_l = κ(1 + 1/φ)l^{1/φ}`, the `η = 1` value of the
general formula. -/
theorem tuUtilLog_hasDerivAt_l {κ ϕ c l : ℝ} (hl : 0 < l) :
    HasDerivAt (fun l' => tuUtilLog κ ϕ c l') (-(κ * (1 + 1 / ϕ) * l ^ (1 / ϕ))) l := by
  have h := ((Real.hasDerivAt_rpow_const (p := 1 + 1 / ϕ) (Or.inl hl.ne')).const_mul κ).const_sub
    (Real.log c)
  refine h.congr_deriv ?_
  rw [show (1 + 1 / ϕ) - 1 = 1 / ϕ by ring]
  ring

end HM.OLGPerfectForesight
