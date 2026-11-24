import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.Field.Basic
import HMFunctionApproximation.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import HMNonlinearEquations.NewtonSystems
import HMNonlinearEquations.Broyden
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The elementary 60-period OLG model

Heer and Maußner (HM), §10.2.1–10.2.2, pp. 545–551, and Example 10.4.1, pp. 580–581.

* Factor prices (10.9a)–(10.9b) are the marginal products of `Y = K^α L^{1−α}`
  (`eq_10_9a`, `eq_10_9b`), and Euler's theorem `Y = wL + (r + δ)K` holds (`elem_euler_theorem`);
  footnote 52: `r` and `w` are strictly monotone in `k = K/L` (`fn52_rate_strictAnti`,
  `fn52_wage_strictMono`).
* Government (10.10) with the replacement rate `repl = pen/((1 − τ)w l̄)` and `L = (T^W/T) l̄`
  gives the closed form `τ = T^R·repl/(T^W + T^R·repl)`, independent of prices
  (`eq_10_10_tax_closed_form`); hence `τ = 3/23 ≈ 13.04%` for `repl = 0.3` in both the
  60-period and the 6-period model and `τ = 1/11 ≈ 9.09%` for `repl = 0.2`, as printed on
  pp. 555 and 582 (`elem_tax_benchmark`, `elem_tax_six_period_new`).
* Walras' law: the household budgets (10.3)–(10.4), aggregation (10.12), the balanced budget
  (10.10) and the factor prices (10.9) imply goods-market clearing (10.13)
  (`eq_10_13_walras`), in every period, hence also along a transition.
* p. 551: with two employment states per year there are `2⁴⁰ ≈ 1.1·10¹²` employment histories at
  age 40 (`elem_history_count`).
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.8), p. 547: Cobb–Douglas output `Y = K^α L^{1−α}`. -/
noncomputable def cdOutput (α K L : ℝ) : ℝ := K ^ α * L ^ (1 - α)

/-- HM, (10.9a), p. 548: the wage `w = (1 − α)K^α L^{−α}`. -/
noncomputable def cdWage (α K L : ℝ) : ℝ := (1 - α) * K ^ α * L ^ (-α)

/-- HM, (10.9b), p. 548: the interest rate `r = αK^{α−1}L^{1−α} − δ`. -/
noncomputable def cdRate (α δ K L : ℝ) : ℝ := α * K ^ (α - 1) * L ^ (1 - α) - δ

/-- HM, (10.9a), p. 548: the wage is the marginal product of labour. -/
theorem eq_10_9a {α K L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun L' => cdOutput α K L') (cdWage α K L) L := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul (K ^ α)
  refine h.congr_deriv ?_
  unfold cdWage
  rw [show 1 - α - 1 = -α by ring]
  ring

/-- HM, (10.9b), p. 548: the rental rate `r + δ` is the marginal product of capital. -/
theorem eq_10_9b {α δ K L : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K' => cdOutput α K' L) (cdRate α δ K L + δ) K := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).mul_const (L ^ (1 - α))
  refine h.congr_deriv ?_
  unfold cdRate
  ring

/-- HM, p. 618 (Euler's theorem, used in Appendix A.10) for (10.8)–(10.9):
`Y = wL + (r + δ)K`. -/
theorem elem_euler_theorem {α δ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    cdOutput α K L = cdWage α K L * L + (cdRate α δ K L + δ) * K := by
  unfold cdOutput cdWage cdRate
  have h1 : L ^ (-α) * L = L ^ (1 - α) := by
    rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one hL.ne']
  have h2 : K ^ (α - 1) * K = K ^ α := by
    rw [← Real.rpow_add_one hK.ne']
    ring_nf
  linear_combination -(1 - α) * K ^ α * h1 - α * L ^ (1 - α) * h2

/-- HM, footnote 52, p. 612: with `k = K/L`, `r = αk^{α−1} − δ` (prices depend on the ratio). -/
theorem fn52_rate_ratio {α δ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    cdRate α δ K L = α * (K / L) ^ (α - 1) - δ := by
  unfold cdRate
  rw [Real.div_rpow hK.le hL.le, show 1 - α = -(α - 1) by ring, Real.rpow_neg hL.le]
  field_simp

/-- HM, footnote 52, p. 612: `w = (1 − α)k^α` with `k = K/L`. -/
theorem fn52_wage_ratio {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    cdWage α K L = (1 - α) * (K / L) ^ α := by
  unfold cdWage
  rw [Real.div_rpow hK.le hL.le, Real.rpow_neg hL.le]
  field_simp

/-- HM, footnote 52, p. 612: for `0 < α < 1`, `r = αk^{α−1} − δ` is strictly decreasing in
`k > 0`. -/
theorem fn52_rate_strictAnti {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun k : ℝ => α * k ^ (α - 1) - δ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only
  have := Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.1 hx) hxy (by linarith : α - 1 < 0)
  nlinarith

/-- HM, footnote 52, p. 612: for `0 < α < 1`, `w = (1 − α)k^α` is strictly increasing in `k ≥ 0`. -/
theorem fn52_wage_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (fun k : ℝ => (1 - α) * k ^ α) (Set.Ici 0) := by
  intro x hx y _ hxy
  simp only
  have := Real.rpow_lt_rpow (Set.mem_Ici.1 hx) hxy hα0
  nlinarith

/-- HM, (10.10), p. 548, with the replacement rate of p. 549: if `τwL = (T^R/T)pen`,
`pen = repl·(1 − τ)w l̄` and `L = (T^W/T) l̄` (workers supply `l̄` on average), then
`τ = T^R·repl/(T^W + T^R·repl)`, whatever the wage. -/
theorem eq_10_10_tax_closed_form {T TW TR repl τ w lbar L pen : ℝ} (hT : 0 < T) (hw : 0 < w)
    (hl : 0 < lbar) (hTW : 0 < TW) (hTR : 0 ≤ TR) (hrepl : 0 ≤ repl)
    (hgov : τ * w * L = TR / T * pen) (hpen : pen = repl * (1 - τ) * w * lbar)
    (hL : L = TW / T * lbar) : τ = TR * repl / (TW + TR * repl) := by
  have hd : 0 < TW + TR * repl := by positivity
  rw [eq_div_iff hd.ne']
  rw [hpen, hL] at hgov
  have key : (τ * (TW + TR * repl) - TR * repl) * (w * lbar)
      = T * (τ * w * (TW / T * lbar) - TR / T * (repl * (1 - τ) * w * lbar)) := by
    field_simp
    ring
  rw [hgov, sub_self, mul_zero] at key
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · exfalso
    have : 0 < w * lbar := by positivity
    linarith

/-- HM, pp. 555 and 582: the closed form gives `τ = 3/23 ∈ (13.04%, 13.05%)` for `repl = 0.3`
with `T^W = 40, T^R = 20` (60 periods) and with `T^W = 4, T^R = 2` (Example 10.4.1). -/
theorem elem_tax_benchmark :
    (20 : ℝ) * 0.3 / (40 + 20 * 0.3) = 3 / 23 ∧ (2 : ℝ) * 0.3 / (4 + 2 * 0.3) = 3 / 23 ∧
      (0.1304 : ℝ) < 3 / 23 ∧ (3 : ℝ) / 23 < 0.1305 := by
  norm_num

/-- HM, p. 582: in Example 10.4.1 the new replacement rate `0.2` gives `τ = 1/11 ≈ 9.09%`. -/
theorem elem_tax_six_period_new :
    (2 : ℝ) * 0.2 / (4 + 2 * 0.2) = 1 / 11 ∧ (0.0909 : ℝ) < 1 / 11 ∧ (1 : ℝ) / 11 < 0.0910 := by
  norm_num

/-- The household budget (10.3)–(10.4), p. 546: income `y^s` of (10.5) is the net wage
`(1 − τ)wl^s` for workers `s ≤ T^W` and the pension for retirees; `k^{s+1} = (1 + r)k^s + y − c`. -/
noncomputable def elemIncome (TW : ℕ) (τ w pen : ℝ) (l : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s ≤ TW then (1 - τ) * w * l s else pen

/-- Sum of the non-capital incomes of (10.5): `Σ_{s=1}^T y^s = (1 − τ)wΣ_{s ≤ T^W} l^s +
(T − T^W)pen`. -/
theorem elem_income_sum {T TW : ℕ} (h : TW ≤ T) (τ w pen : ℝ) (l : ℕ → ℝ) :
    ∑ s ∈ range T, elemIncome TW τ w pen l (s + 1)
      = (1 - τ) * w * ∑ s ∈ range TW, l (s + 1) + ((T : ℝ) - TW) * pen := by
  rw [← Finset.sum_range_add_sum_Ico _ h, Finset.mul_sum]
  have h1 : ∑ s ∈ range TW, elemIncome TW τ w pen l (s + 1)
      = ∑ s ∈ range TW, (1 - τ) * w * l (s + 1) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have : s + 1 ≤ TW := Finset.mem_range.1 hs
    simp [elemIncome, this]
  have h2 : ∑ s ∈ Ico TW T, elemIncome TW τ w pen l (s + 1) = ∑ _s ∈ Ico TW T, pen := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have : ¬ s + 1 ≤ TW := by
      have := (Finset.mem_Ico.1 hs).1
      omega
    simp [elemIncome, this]
  rw [h1, h2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h]

/-- HM, (10.13), p. 549 (Walras' law): if every cohort `s = 1, …, T` of mass `1/T` satisfies its
budget (10.3)–(10.4), `k^{s+1}_{t+1} = (1 + r)k^s + y^s − c^s` (`kn s = k^{s+1}_{t+1}`, with
`kn T = k^{T+1} = 0` and `k^1_{t+1} = 0` folded into the aggregate `K'`), aggregates are (10.12),
the pension budget (10.10) balances and prices are (10.9), then the goods market clears:
`K^α L^{1−α} = Σ c^s/T + K_{t+1} − (1 − δ)K_t`. Nothing here uses a steady state, so the same holds
in every period of a transition. -/
theorem eq_10_13_walras {T TW : ℕ} (hTW : TW ≤ T) (hT : 0 < T) {α δ τ pen K L K' : ℝ}
    {k kn l c : ℕ → ℝ} (hK0 : 0 < K) (hL0 : 0 < L)
    (hbud : ∀ s ∈ range T, kn (s + 1) =
      (1 + cdRate α δ K L) * k (s + 1) + elemIncome TW τ (cdWage α K L) pen l (s + 1) - c (s + 1))
    (hL : L = ∑ s ∈ range TW, l (s + 1) / T) (hK : K = ∑ s ∈ range T, k (s + 1) / T)
    (hK' : K' = ∑ s ∈ range T, kn (s + 1) / T)
    (hgov : τ * cdWage α K L * L = ((T : ℝ) - TW) / T * pen) :
    cdOutput α K L = ∑ s ∈ range T, c (s + 1) / T + K' - (1 - δ) * K := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : ∑ s ∈ range T, kn (s + 1) = (1 + cdRate α δ K L) * ∑ s ∈ range T, k (s + 1)
      + ∑ s ∈ range T, elemIncome TW τ (cdWage α K L) pen l (s + 1)
      - ∑ s ∈ range T, c (s + 1) := by
    rw [Finset.sum_congr rfl hbud, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [elem_income_sum hTW] at hsum
  rw [← Finset.sum_div] at hL hK hK'
  rw [← Finset.sum_div, elem_euler_theorem (δ := δ) hK0 hL0]
  have hLs : ∑ s ∈ range TW, l (s + 1) = L * T := by rw [hL]; field_simp
  have hKs : ∑ s ∈ range T, k (s + 1) = K * T := by rw [hK]; field_simp
  rw [hLs, hKs] at hsum
  rw [hK', hsum]
  have hpen : ((T : ℝ) - TW) * pen = τ * cdWage α K L * L * T := by
    rw [hgov]; field_simp
  rw [hpen]
  field_simp
  ring

/-- HM, p. 551: with employment or unemployment in each of the first 40 years there are `2⁴⁰`
employment histories, `2⁴⁰ = 1 099 511 627 776 ≈ 1.1·10¹²`. -/
theorem elem_history_count :
    Fintype.card (Fin 40 → Bool) = 2 ^ 40 ∧ (2 : ℕ) ^ 40 = 1099511627776 := by
  refine ⟨?_, by norm_num⟩
  simp

end HM.OLGPerfectForesight

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Direct computation of the steady state: backward shooting

Heer and Maußner (HM), §10.2.3, pp. 552–554.

In the steady state prices are constant, `R = 1 + r`, the net wage is `W = (1 − τ)w`. The labour
condition (10.14a) gives `1 − l^s = γc^s/W`, so the worker's non-capital income is
`Wl^s = W − γc^s` (`eq_10_14a_income`), and the Euler equations become power equations in
consumption: (10.16) for retirees `(c^s)^{−η} = βR(c^{s+1})^{−η}`, (10.14b) for workers
`(c^s)^{e} = βR(c^{s+1})^{e}` with `e = γ(1 − η) − η` (`eq_10_14b_power`), and (10.15) at the
retirement age `(c^{T^W})^{e}(γ/W)^{γ(1−η)} = βR(c^{T^W+1})^{−η}` (`eq_10_15_power`). Solved
backward, `c^s = (βR)^{1/e}c^{s+1}` (`euler_power_iff`).

The book's procedure is a map: guess `k^T`, set `c^T = Rk^T + pen` (since `k^{T+1} = 0`), solve
each Euler equation backward for `c^s` and each budget for `k^s`; the steady state is a root of
`k^T ↦ k^1`. Proved: every profile satisfying the budgets, Euler equations and `k^{T+1} = 0` is
the backward-shooting profile from its own `k^T` (`shooting_backward_unique`), the shooting profile
satisfies all equations (`shooting_backward_spec`), so the steady-state profiles with `k^1 = 0`
are exactly the shooting profiles of the roots of `k^T ↦ k^1` (`shooting_steady_state_iff`); the
map is continuous when the backward Euler and income maps are (`shooting_continuous`), so a sign
change gives a root (`shooting_root_exists`).

Departure (p. 553). The book says that with endogenous labour one "cannot start with a guess of
`k²` given `k¹ = 0` and iterate forwards". In exact arithmetic one can: the budget and (10.14a)
determine `c^s` from `(k^s, k^{s+1})` (`(1 + γ)c^s = Rk^s + W − k^{s+1}`), and every Euler
equation determines a positive `c^{s+1}` from `c^s`; hence a profile with positive consumption
is determined by `(k¹, k²)` (`shooting_forward_determined`, `shooting_forward_endogenous`). The
claim can only concern the numerical behaviour of forward iteration.
-/

namespace HM.OLGPerfectForesight

/-- HM, (10.14a), p. 552: with `γc^s/(1 − l^s) = W` the worker's labour income is
`Wl^s = W − γc^s`. -/
theorem eq_10_14a_income {γ W c l : ℝ} (hl : l ≠ 1)
    (h : W = γ * c / (1 - l)) : W * l = W - γ * c := by
  have hx : (1 - l) ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  rw [h]
  field_simp
  ring

/-- Solving a power Euler equation: for `c, c' > 0`, `x = βR > 0` and `e ≠ 0`,
`c^e = x·c'^e ⟺ c = x^{1/e}c'`. -/
theorem euler_power_iff {e x c c' : ℝ} (he : e ≠ 0) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < c') :
    c ^ e = x * c' ^ e ↔ c = x ^ (1 / e) * c' := by
  constructor
  · intro h
    have := congrArg (fun y => y ^ (1 / e)) h
    rw [Real.mul_rpow hx.le (Real.rpow_nonneg hc'.le _), one_div, Real.rpow_rpow_inv hc.le he,
      Real.rpow_rpow_inv hc'.le he] at this
    rw [this, one_div]
  · intro h
    rw [h, Real.mul_rpow (Real.rpow_nonneg hx.le _) hc'.le, ← Real.rpow_mul hx.le, one_div,
      inv_mul_cancel₀ he, Real.rpow_one]

/-- HM, (10.16), p. 553: the retiree's Euler equation `1/β = ((c^{s+1})^{−η}/(c^s)^{−η})(1 + r)`
is `(c^s)^{−η} = β(1 + r)(c^{s+1})^{−η}`. -/
theorem eq_10_16_power {β η r c c' : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    1 / β = c' ^ (-η) / c ^ (-η) * (1 + r) ↔ c ^ (-η) = β * (1 + r) * c' ^ (-η) := by
  have h1 : 0 < c ^ (-η) := Real.rpow_pos_of_pos hc _
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    have hne : β * (1 + r) * c' ^ (-η) ≠ 0 := h ▸ h1.ne'
    have h2 : 1 + r ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have h3 : c' ^ (-η) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    rw [h]
    field_simp

/-- HM, (10.14b), p. 552: with `1 − l = γc/W` the worker's Euler equation (10.7b),
`(c^s)^{−η}(1 − l^s)^{γ(1−η)} = β(1 + r)(c^{s+1})^{−η}(1 − l^{s+1})^{γ(1−η)}`, is the power equation
`(c^s)^{e} = β(1 + r)(c^{s+1})^{e}` with `e = γ(1 − η) − η`. -/
theorem eq_10_14b_power {β η γ W r c c' : ℝ} (hγ : 0 < γ) (hW : 0 < W) (hc : 0 < c)
    (hc' : 0 < c') :
    c ^ (-η) * (γ * c / W) ^ (γ * (1 - η))
        = β * (1 + r) * (c' ^ (-η) * (γ * c' / W) ^ (γ * (1 - η)))
      ↔ c ^ (γ * (1 - η) - η) = β * (1 + r) * c' ^ (γ * (1 - η) - η) := by
  have hq : 0 < (γ / W) ^ (γ * (1 - η)) := Real.rpow_pos_of_pos (div_pos hγ hW) _
  have key : ∀ x : ℝ, 0 < x → x ^ (-η) * (γ * x / W) ^ (γ * (1 - η))
      = (γ / W) ^ (γ * (1 - η)) * x ^ (γ * (1 - η) - η) := by
    intro x hx
    rw [show γ * x / W = γ / W * x by ring, Real.mul_rpow (div_pos hγ hW).le hx.le,
      show γ * (1 - η) - η = -η + γ * (1 - η) by ring, Real.rpow_add hx]
    ring
  rw [key c hc, key c' hc']
  constructor
  · intro h
    have : (γ / W) ^ (γ * (1 - η)) * (c ^ (γ * (1 - η) - η) - β * (1 + r) * c' ^ (γ * (1 - η) - η))
        = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hq.ne'
    · linarith
  · intro h
    rw [h]
    ring

/-- HM, (10.15), p. 553: at the last working age, with `1 − l^{T^W} = γc/W` and `l^{T^W+1} = 0`,
the Euler equation is `(c^{T^W})^{e}(γ/W)^{γ(1−η)} = β(1 + r)(c^{T^W+1})^{−η}`. -/
theorem eq_10_15_power {β η γ W r c c' : ℝ} (hγ : 0 < γ) (hW : 0 < W) (hc : 0 < c) :
    c ^ (-η) * (γ * c / W) ^ (γ * (1 - η)) = β * (1 + r) * c' ^ (-η)
      ↔ (γ / W) ^ (γ * (1 - η)) * c ^ (γ * (1 - η) - η) = β * (1 + r) * c' ^ (-η) := by
  rw [show γ * c / W = γ / W * c by ring, Real.mul_rpow (div_pos hγ hW).le hc.le,
    show γ * (1 - η) - η = -η + γ * (1 - η) by ring, Real.rpow_add hc]
  constructor <;> intro h <;> linarith

/-- A positive solution of a power equation is unique: `y^f = y'^f`, `y, y' > 0`, `f ≠ 0` imply
`y = y'`. Each Euler equation (10.14b)–(10.16) therefore determines `c^{s+1} > 0` from `c^s`. -/
theorem euler_forward_unique {f y y' : ℝ} (hf : f ≠ 0) (hy : 0 < y) (hy' : 0 < y')
    (h : y ^ f = y' ^ f) : y = y' := by
  have := congrArg (fun z => z ^ f⁻¹) h
  rwa [Real.rpow_rpow_inv hy.le hf, Real.rpow_rpow_inv hy'.le hf] at this

/-- HM, p. 553: backward consumption. `shootC B T R pen kT m` is `c^{T−m}`: `c^T = Rk^T + pen`
(the budget at age `T` with `k^{T+1} = 0`), and `c^s = B_s(c^{s+1})`, the Euler equation at age
`s` solved backward. -/
noncomputable def shootC (B : ℕ → ℝ → ℝ) (T : ℕ) (R pen kT : ℝ) : ℕ → ℝ
  | 0 => R * kT + pen
  | m + 1 => B (T - (m + 1)) (shootC B T R pen kT m)

/-- HM, p. 553: backward wealth. `shootK B Y T R pen kT m` is `k^{T−m}`, from the budget
`k^{s+1} = Rk^s + Y_s(c^s) − c^s` solved for `k^s` (`Y_s` is non-capital income as a function
of consumption: `W − γc` for workers by (10.14a), `pen` for retirees). -/
noncomputable def shootK (B Y : ℕ → ℝ → ℝ) (T : ℕ) (R pen kT : ℝ) : ℕ → ℝ
  | 0 => kT
  | m + 1 => (shootC B T R pen kT (m + 1) + shootK B Y T R pen kT m
      - Y (T - (m + 1)) (shootC B T R pen kT (m + 1))) / R

/-- HM, §10.2.3, p. 553: a profile satisfying the terminal budget `c^T = Rk^T + pen`, the budgets
`k^{s+1} = Rk^s + Y_s(c^s) − c^s` and the backward-solved Euler equations `c^s = B_s(c^{s+1})`
(`1 ≤ s < T`) is the backward-shooting profile from its own `k^T`. -/
theorem shooting_backward_unique {B Y : ℕ → ℝ → ℝ} {T : ℕ} {R pen : ℝ} {k c : ℕ → ℝ}
    (hR : R ≠ 0) (hT : c T = R * k T + pen)
    (hbud : ∀ s, 1 ≤ s → s < T → k (s + 1) = R * k s + Y s (c s) - c s)
    (heul : ∀ s, 1 ≤ s → s < T → c s = B s (c (s + 1))) :
    ∀ m, m < T → c (T - m) = shootC B T R pen (k T) m ∧ k (T - m) = shootK B Y T R pen (k T) m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨by simp [shootC, hT], by simp [shootK]⟩
  | succ m ih =>
    intro hm
    obtain ⟨hc, hk⟩ := ih (by omega)
    have hs : T - (m + 1) + 1 = T - m := by omega
    have hc' : c (T - (m + 1)) = shootC B T R pen (k T) (m + 1) := by
      rw [heul _ (by omega) (by omega), hs, hc]
      rfl
    refine ⟨hc', ?_⟩
    have hb := hbud (T - (m + 1)) (by omega) (by omega)
    rw [hs] at hb
    simp only [shootK]
    rw [← hc', ← hk, hb]
    field_simp
    ring

/-- HM, §10.2.3, p. 553: the shooting profile satisfies the terminal budget, every budget and
every Euler equation: with `s = T − (m + 1)`, `k^{s+1} = Rk^s + Y_s(c^s) − c^s` and
`c^s = B_s(c^{s+1})`. -/
theorem shooting_backward_spec (B Y : ℕ → ℝ → ℝ) (T : ℕ) {R : ℝ} (pen kT : ℝ) (hR : R ≠ 0)
    (m : ℕ) :
    shootC B T R pen kT 0 = R * shootK B Y T R pen kT 0 + pen ∧
    shootK B Y T R pen kT m = R * shootK B Y T R pen kT (m + 1)
      + Y (T - (m + 1)) (shootC B T R pen kT (m + 1)) - shootC B T R pen kT (m + 1) ∧
    shootC B T R pen kT (m + 1) = B (T - (m + 1)) (shootC B T R pen kT m) := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [shootK]
  field_simp
  ring

/-- HM, §10.2.3, p. 553 (the steady state as the root of `k^T ↦ k^1`): a profile satisfying all
the steady-state equations has `k^1 = 0` iff its `k^T` is a root of the shooting map. -/
theorem shooting_steady_state_iff {B Y : ℕ → ℝ → ℝ} {T : ℕ} {R pen : ℝ} {k c : ℕ → ℝ}
    (hT1 : 1 ≤ T) (hR : R ≠ 0) (hT : c T = R * k T + pen)
    (hbud : ∀ s, 1 ≤ s → s < T → k (s + 1) = R * k s + Y s (c s) - c s)
    (heul : ∀ s, 1 ≤ s → s < T → c s = B s (c (s + 1))) :
    k 1 = 0 ↔ shootK B Y T R pen (k T) (T - 1) = 0 := by
  have := (shooting_backward_unique hR hT hbud heul (T - 1) (by omega)).2
  rw [show T - (T - 1) = 1 by omega] at this
  rw [this]

/-- HM, p. 554: the shooting map `k^T ↦ (c^{T−m}, k^{T−m})` is continuous when every backward
Euler map `B_s` and income map `Y_s` is continuous. -/
theorem shooting_continuous {B Y : ℕ → ℝ → ℝ} (T : ℕ) (R pen : ℝ) (hB : ∀ s, Continuous (B s))
    (hY : ∀ s, Continuous (Y s)) (m : ℕ) :
    Continuous (fun kT => shootC B T R pen kT m) ∧
      Continuous (fun kT => shootK B Y T R pen kT m) := by
  induction m with
  | zero => exact ⟨(continuous_const.mul continuous_id).add continuous_const, continuous_id⟩
  | succ m ih =>
    have hc : Continuous (fun kT => shootC B T R pen kT (m + 1)) := (hB _).comp ih.1
    refine ⟨hc, ?_⟩
    exact ((hc.add ih.2).sub ((hY _).comp hc)).div_const R

/-- HM, p. 554: a sign change of `k^1(k^T)` on `[a, b]` gives a steady-state guess `k^T ∈ [a, b]`
whose shooting profile has `k^1 = 0` (the root that the secant iteration of p. 554 seeks). -/
theorem shooting_root_exists {B Y : ℕ → ℝ → ℝ} (T : ℕ) (R pen : ℝ) (hB : ∀ s, Continuous (B s))
    (hY : ∀ s, Continuous (Y s)) {a b : ℝ} (hab : a ≤ b)
    (ha : shootK B Y T R pen a (T - 1) ≤ 0) (hb : 0 ≤ shootK B Y T R pen b (T - 1)) :
    ∃ kT ∈ Set.Icc a b, shootK B Y T R pen kT (T - 1) = 0 := by
  have hcont := (shooting_continuous T R pen hB hY (T - 1)).2
  exact intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩

/-- HM, p. 553 (corrected): forward determination. Two profiles with positive consumption that
satisfy the same budgets `k^{s+1} = Rk^s + Y_s(c^s) − c^s` (with `c ↦ c − Y_s(c)` injective) and
the same Euler relations `E_s(c^s, c^{s+1})` (which determine a positive `c^{s+1}` from `c^s`), and
that agree on `k¹, k²`, agree on all of `k¹, …, k^T`. -/
theorem shooting_forward_determined {Y : ℕ → ℝ → ℝ} {E : ℕ → ℝ → ℝ → Prop} {T : ℕ} {R : ℝ}
    {k c k' c' : ℕ → ℝ}
    (hY : ∀ s x x', x - Y s x = x' - Y s x' → x = x')
    (hE : ∀ s x y y', 0 < y → 0 < y' → E s x y → E s x y' → y = y')
    (hc : ∀ s, 1 ≤ s → s ≤ T → 0 < c s) (hc' : ∀ s, 1 ≤ s → s ≤ T → 0 < c' s)
    (hbud : ∀ s, 1 ≤ s → s < T → k (s + 1) = R * k s + Y s (c s) - c s)
    (hbud' : ∀ s, 1 ≤ s → s < T → k' (s + 1) = R * k' s + Y s (c' s) - c' s)
    (heul : ∀ s, 1 ≤ s → s < T → E s (c s) (c (s + 1)))
    (heul' : ∀ s, 1 ≤ s → s < T → E s (c' s) (c' (s + 1)))
    (h1 : k 1 = k' 1) (h2 : k 2 = k' 2) :
    ∀ s, 1 ≤ s → s ≤ T → k s = k' s := by
  have hcs : ∀ s, 1 ≤ s → s < T → k s = k' s → k (s + 1) = k' (s + 1) → c s = c' s := by
    intro s hs1 hsT hks hks1
    apply hY s
    have e1 := hbud s hs1 hsT
    have e2 := hbud' s hs1 hsT
    rw [hks, hks1] at e1
    linarith
  have key : ∀ n, n + 2 ≤ T → k (n + 1) = k' (n + 1) ∧ k (n + 2) = k' (n + 2) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨h1, h2⟩
    | succ n ih =>
      intro hn
      obtain ⟨ha, hb⟩ := ih (by omega)
      refine ⟨hb, ?_⟩
      have hc1 : c (n + 1) = c' (n + 1) := hcs (n + 1) (by omega) (by omega) ha hb
      have hc2 : c (n + 2) = c' (n + 2) := by
        have e1 := heul (n + 1) (by omega) (by omega)
        have e2 := heul' (n + 1) (by omega) (by omega)
        rw [hc1] at e1
        exact hE _ _ _ _ (hc _ (by omega) (by omega)) (hc' _ (by omega) (by omega)) e1 e2
      have b1 := hbud (n + 2) (by omega) (by omega)
      have b2 := hbud' (n + 2) (by omega) (by omega)
      rw [show n + 1 + 2 = n + 2 + 1 by ring, b1, b2, hb, hc2]
  intro s hs1 hsT
  rcases Nat.lt_or_ge s 2 with h | h
  · rw [show s = 1 by omega]; exact h1
  · have := (key (s - 2) (by omega)).2
    rwa [show s - 2 + 2 = s by omega] at this

/-- HM, p. 553 (corrected), for the model of §10.2: the income maps `Y(c) = W − γc` (workers,
from (10.14a)) and `Y(c) = pen` (retirees) make `c ↦ c − Y(c)` injective, and the Euler relations
`x^{e} κ = βR y^{f}` with `f ≠ 0` (the forms of (10.14b), (10.15), (10.16)) determine `y > 0`;
so the steady-state profile is determined forward by `(k¹, k²)`, labour being endogenous. -/
theorem shooting_forward_endogenous {T TW : ℕ} {R W γ pen : ℝ} {e κ f : ℕ → ℝ}
    {k c k' c' : ℕ → ℝ} (hγ : 0 < γ) (hf : ∀ s, f s ≠ 0) (hβR : 0 < R)
    (hc : ∀ s, 1 ≤ s → s ≤ T → 0 < c s) (hc' : ∀ s, 1 ≤ s → s ≤ T → 0 < c' s)
    (hbud : ∀ s, 1 ≤ s → s < T →
      k (s + 1) = R * k s + (if s ≤ TW then W - γ * c s else pen) - c s)
    (hbud' : ∀ s, 1 ≤ s → s < T →
      k' (s + 1) = R * k' s + (if s ≤ TW then W - γ * c' s else pen) - c' s)
    (heul : ∀ s, 1 ≤ s → s < T → c s ^ e s * κ s = R * c (s + 1) ^ f s)
    (heul' : ∀ s, 1 ≤ s → s < T → c' s ^ e s * κ s = R * c' (s + 1) ^ f s)
    (h1 : k 1 = k' 1) (h2 : k 2 = k' 2) :
    ∀ s, 1 ≤ s → s ≤ T → k s = k' s := by
  refine shooting_forward_determined (Y := fun s x => if s ≤ TW then W - γ * x else pen)
    (E := fun s x y => x ^ e s * κ s = R * y ^ f s) ?_ ?_ hc hc' hbud hbud' heul heul' h1 h2
  · intro s x x' h
    split_ifs at h with hs
    · nlinarith
    · linarith
  · intro s x y y' hy hy' e1 e2
    rw [e1] at e2
    have : y ^ f s = y' ^ f s := by
      have := mul_left_cancel₀ hβR.ne' e2
      exact this
    exact euler_forward_unique (hf s) hy hy' this

end HM.OLGPerfectForesight

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Computation of the policy functions

Heer and Maußner (HM), §10.2.4, pp. 556–560.

* p. 557: for the utility (10.2) the labour condition (10.7a) and the budget (10.3) can be solved
  in closed form for `(c, l)` given `(k^s, k^{s+1})`: `c = (Rk + W − k′)/(1 + γ)` and
  `l = (W − γ(Rk − k′))/((1 + γ)W)` (`policy_closed_form`).
* p. 557 (value function iteration with a finite horizon): starting from the known last-period
  value `v^T`, one backward sweep `v^s(k) = max_{k′}[u_s(k, k′) + βv^{s+1}(k′)]` gives the exact
  maximal lifetime value on a finite grid, with no initial guess for the value function: the
  backward-induction value bounds the value of every feasible path (`backward_induction_upper`) and
  is attained by a path (`backward_induction_attained`).
* p. 559: the map `ξ^{−1}(k) = (2k − k_min − k_max)/(k_max − k_min)` is (13.28b) and maps
  `[k_min, k_max]` onto `[−1, 1]` (`policy_xi_inv`, from `HM.FunctionApproximation.eq_13_28`).

Departures (numerical slips, exact arithmetic on the printed inputs): the storage count on p. 558,
`2·T·n_k + T^W·n_k` with `T = 60`, `T^W = 40`, `n_k = 50`, is `8000`, not `800`
(`policy_storage_count`); the projection method (5 s) is `6.2` and `14` times faster than value
function iteration (31 s, 70 s, Table 10.1), not "60 times" (p. 560, `policy_speed_ratio`).
-/

namespace HM.OLGPerfectForesight

/-- HM, p. 557: given `(k^s, k^{s+1}) = (k, k′)`, (10.7a) `γc/(1 − l) = W` and (10.3)
`c = Rk + Wl − k′` (`W = (1 − τ)w > 0`, `R = 1 + r`) hold iff `c = (Rk + W − k′)/(1 + γ)` and
`l = (W − γ(Rk − k′))/((1 + γ)W)`, provided `l ≠ 1`. -/
theorem policy_closed_form {γ W R k k' c l : ℝ} (hγ : 0 < γ) (hW : 0 < W) (hl : l ≠ 1) :
    (γ * c / (1 - l) = W ∧ c = R * k + W * l - k') ↔
      (c = (R * k + W - k') / (1 + γ) ∧ l = (W - γ * (R * k - k')) / ((1 + γ) * W)) := by
  have hx : (1 - l) ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  have h1 : (1 + γ) ≠ 0 := by positivity
  constructor
  · rintro ⟨hf, hb⟩
    have hf' : γ * c = W * (1 - l) := by field_simp at hf; linarith
    refine ⟨?_, ?_⟩
    · field_simp
      nlinarith
    · field_simp
      nlinarith
  · rintro ⟨hc, hl'⟩
    have hWl : W * l = (W - γ * (R * k - k')) / (1 + γ) := by
      rw [hl']; field_simp
    refine ⟨?_, ?_⟩
    · rw [div_eq_iff hx, hc]
      have : W * (1 - l) = W - W * l := by ring
      rw [this, hWl]
      field_simp
      ring
    · rw [hWl, hc]
      field_simp
      ring

/-- HM, p. 556: backward-induction values on a finite grid `X`. `bwdValue u uT β T n x` is the
value with `n` periods of life left at state `x`: `v^T = uT` and
`v^s(x) = max_{x′} [u_s(x, x′) + βv^{s+1}(x′)]`, `s = T − n`. -/
noncomputable def bwdValue {X : Type*} [Fintype X] [Nonempty X] (u : ℕ → X → X → ℝ)
    (uT : X → ℝ) (β : ℝ) (T : ℕ) : ℕ → X → ℝ
  | 0 => uT
  | n + 1 => fun x => Finset.univ.sup' Finset.univ_nonempty
      (fun x' => u (T - (n + 1)) x x' + β * bwdValue u uT β T n x')

/-- The lifetime value of a path `p` (`p 0` is next period's state) with `n` periods left. -/
noncomputable def pathValue {X : Type*} (u : ℕ → X → X → ℝ) (uT : X → ℝ) (β : ℝ) (T : ℕ) :
    ℕ → X → (ℕ → X) → ℝ
  | 0 => fun x _ => uT x
  | n + 1 => fun x p =>
      u (T - (n + 1)) x (p 0) + β * pathValue u uT β T n (p 0) (fun i => p (i + 1))

/-- HM, p. 557: the backward-induction value is an upper bound for the lifetime value of every
path (`β ≥ 0`). -/
theorem backward_induction_upper {X : Type*} [Fintype X] [Nonempty X] (u : ℕ → X → X → ℝ)
    (uT : X → ℝ) {β : ℝ} (hβ : 0 ≤ β) (T n : ℕ) (x : X) (p : ℕ → X) :
    pathValue u uT β T n x p ≤ bwdValue u uT β T n x := by
  induction n generalizing x p with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [pathValue, bwdValue]
    calc u (T - (n + 1)) x (p 0) + β * pathValue u uT β T n (p 0) (fun i => p (i + 1))
        ≤ u (T - (n + 1)) x (p 0) + β * bwdValue u uT β T n (p 0) := by
          gcongr
          exact ih _ _
      _ ≤ _ := Finset.le_sup' (fun x' => u (T - (n + 1)) x x' + β * bwdValue u uT β T n x')
          (Finset.mem_univ (p 0))

/-- HM, p. 557: the backward-induction value is attained by a path; together with
`backward_induction_upper`, one backward sweep from the known `v^T` gives the exact maximal
lifetime value (no initial guess, no iteration to convergence). -/
theorem backward_induction_attained {X : Type*} [Fintype X] [Nonempty X] (u : ℕ → X → X → ℝ)
    (uT : X → ℝ) (β : ℝ) (T n : ℕ) (x : X) :
    ∃ p : ℕ → X, pathValue u uT β T n x p = bwdValue u uT β T n x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x, rfl⟩
  | succ n ih =>
    obtain ⟨x', -, hx'⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X))
      (fun x' => u (T - (n + 1)) x x' + β * bwdValue u uT β T n x')
    obtain ⟨q, hq⟩ := ih x'
    refine ⟨fun i => Nat.casesOn i x' q, ?_⟩
    simp only [pathValue, bwdValue]
    rw [hx']
    exact congrArg (fun z => u (T - (n + 1)) x x' + β * z) hq

/-- HM, p. 559: the book's `ξ^{−1}(k) = (2k − k_min − k_max)/(k_max − k_min)` is (13.28b) and
maps `[k_min, k_max]` into `[−1, 1]`. -/
theorem policy_xi_inv {kmin kmax : ℝ} (h : kmin < kmax) :
    (∀ k, (2 * k - kmin - kmax) / (kmax - kmin) = HM.FunctionApproximation.chebXiInv kmin kmax k) ∧
      Set.MapsTo (fun k => (2 * k - kmin - kmax) / (kmax - kmin)) (Set.Icc kmin kmax)
        (Set.Icc (-1) 1) := by
  have heq : ∀ k, (2 * k - kmin - kmax) / (kmax - kmin)
      = HM.FunctionApproximation.chebXiInv kmin kmax k := by
    intro k
    have : kmax - kmin ≠ 0 := (sub_pos.2 h).ne'
    unfold HM.FunctionApproximation.chebXiInv
    field_simp
    ring
  refine ⟨heq, ?_⟩
  intro k hk
  beta_reduce
  rw [heq]
  exact (HM.FunctionApproximation.eq_13_28 h).2.1 hk

/-- HM, p. 558 (corrected): the storage `2·T·n_k + T^W·n_k` for `T = 60`, `T^W = 40`, `n_k = 50` is
`8000` numbers, not the printed `800`. -/
theorem policy_storage_count : 2 * 60 * 50 + 40 * 50 = 8000 ∧ 2 * 60 * 50 + 40 * 50 ≠ 800 := by
  norm_num

/-- HM, p. 560 (corrected): with the runtimes of Table 10.1 (5 s for projection, 31 s and 70 s for
value function iteration) the projection method is `6.2` and `14` times faster, not 60 times. -/
theorem policy_speed_ratio : (31 : ℝ) / 5 = 6.2 ∧ (70 : ℝ) / 5 = 14 ∧ (70 : ℝ) / 5 < 60 := by
  norm_num

end HM.OLGPerfectForesight

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Demographics

Heer and Maußner (HM), §10.3, pp. 561–563, and §10.5, pp. 590–602.

* (10.18), p. 563: with constant survival `φ^s` and population growth `n`, the age shares
  `μ^s = N^s/N` satisfy `μ^s = φ^{s−1}μ^{s−1}/(1 + n)` (`eq_10_18`); the book's normalisation
  `μ^s = w^s/Σ w`, `w¹ = 1`, `w^{s+1} = φ^s w^s/(1 + n)` gives shares summing to one that satisfy
  (10.18) (`ageShare_sum`, `ageShare_recursion`), with closed form
  `w^{s+1} = Π_{i ≤ s} φ^i/(1 + n)^s` (`ageWeight_closed_form`), and (10.17) `N = Σ N μ^s`
  (`eq_10_17`).
* Footnote 22, p. 562, for every lifetime `T` (the book proves `T = 2` and says the general case is
  "straightforward"): if newborns grow at `n` and survival is constant, every cohort and the total
  population grow at `n` (`fn22_cohort_growth`, `fn22_population_growth`).
* (10.54), p. 599: with time-varying fertility and survival, once `n_t = n` and `φ_t = φ` from
  `t₀` on, the population grows at `n` exactly from `t₀ + T − 1` on, one lifetime later
  (`eq_10_54_growth_after_lifetime`); the two-generation example of pp. 600–602:
  `g₀ = g₁ = n`, `1 + g₂ = (2 + 2n)/(2 + n)`, `g₃ = 0` (`demog_two_generation_example`).
* Item 9 of the equilibrium of §10.5.1, p. 596, corrected: the distribution law
  `F_{t+1}(s + 1, j, ·) = φ^s (N_t/N_{t+1}) (a′_s)_# F_t(s, j, ·)` for `s = 1, …, T − 1` (not
  `74`), with newborns `F_{t+1}(1, j, 0) = Γ(ε_j)N¹_{t+1}/N_{t+1}`, keeps total mass one
  (`item9_mass_one`); when the policy is invertible it is the printed inverse form
  (`item9_inverse_form`).
* p. 602: a long-run old-age dependency ratio of 44% means `1/0.44 ∈ (2.27, 2.28)`, about 2.3
  workers per retiree (`demog_workers_per_retiree`).
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.18), p. 563: if `N^s_t = φ^{s−1}N^{s−1}_{t−1}` and `N_t = (1 + n)N_{t−1}`, the age
shares `μ^s_t = N^s_t/N_t` satisfy `μ^s_t = φ^{s−1}μ^{s−1}_{t−1}/(1 + n)`. -/
theorem eq_10_18 {Ns Ns1 N N1 φ n : ℝ} (hN1 : N1 ≠ 0) (hn : 1 + n ≠ 0)
    (hcoh : Ns = φ * Ns1) (hpop : N = (1 + n) * N1) : Ns / N = φ * (Ns1 / N1) / (1 + n) := by
  rw [hcoh, hpop]
  field_simp

/-- HM, p. 563: the unnormalised age weights `w¹ = 1`, `w^{s+1} = φ^s w^s/(1 + n)`. -/
noncomputable def ageWeight (φ : ℕ → ℝ) (n : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => φ (s + 1) * ageWeight φ n s / (1 + n)

/-- HM, p. 563: the age shares `μ^{s+1} = w^{s+1}/Σ_{i<T} w^{i+1}` (age `s + 1`, `s < T`). -/
noncomputable def ageShare (φ : ℕ → ℝ) (n : ℝ) (T : ℕ) (s : ℕ) : ℝ :=
  ageWeight φ n s / ∑ i ∈ range T, ageWeight φ n i

/-- The age weights in closed form: `w^{s+1} = Π_{i=1}^{s} φ^i/(1 + n)^s`. -/
theorem ageWeight_closed_form (φ : ℕ → ℝ) {n : ℝ} (hn : 1 + n ≠ 0) (s : ℕ) :
    ageWeight φ n s = (∏ i ∈ range s, φ (i + 1)) / (1 + n) ^ s := by
  induction s with
  | zero => simp [ageWeight]
  | succ s ih =>
    simp only [ageWeight, ih, Finset.prod_range_succ, pow_succ]
    field_simp

/-- The age weights are positive when survival probabilities are positive and `n > −1`. -/
theorem ageWeight_pos {φ : ℕ → ℝ} {n : ℝ} (hφ : ∀ s, 0 < φ s) (hn : 0 < 1 + n) (s : ℕ) :
    0 < ageWeight φ n s := by
  induction s with
  | zero => simp [ageWeight]
  | succ s ih => simp only [ageWeight]; exact div_pos (mul_pos (hφ _) ih) hn

/-- HM, p. 563: the normalised shares sum to one. -/
theorem ageShare_sum {φ : ℕ → ℝ} {n : ℝ} {T : ℕ} (hφ : ∀ s, 0 < φ s) (hn : 0 < 1 + n)
    (hT : 0 < T) : ∑ s ∈ range T, ageShare φ n T s = 1 := by
  have hpos : 0 < ∑ i ∈ range T, ageWeight φ n i :=
    Finset.sum_pos (fun i _ => ageWeight_pos hφ hn i) (Finset.nonempty_range_iff.2 hT.ne')
  unfold ageShare
  rw [← Finset.sum_div, div_self hpos.ne']

/-- HM, (10.18), p. 563: the normalised shares satisfy `μ^{s+1} = φ^s μ^s/(1 + n)`. -/
theorem ageShare_recursion (φ : ℕ → ℝ) (n : ℝ) (T s : ℕ) :
    ageShare φ n T (s + 1) = φ (s + 1) * ageShare φ n T s / (1 + n) := by
  unfold ageShare
  simp only [ageWeight]
  ring

/-- HM, (10.17), p. 562: with shares summing to one, `N_t = Σ_s N_t μ^s = Σ_s N^s_t`. -/
theorem eq_10_17 {T : ℕ} {N : ℝ} {μ : ℕ → ℝ} (hμ : ∑ s ∈ range T, μ s = 1) :
    N = ∑ s ∈ range T, N * μ s := by
  rw [← Finset.mul_sum, hμ, mul_one]

/-- HM, footnote 22, p. 562, for any lifetime: if newborns grow at `n`,
`N¹_{t+1} = (1 + n)N¹_t`, and `N^{s+1}_{t+1} = φ^s N^s_t` for all `t ∈ ℤ`, then every cohort
grows at `n`. -/
theorem fn22_cohort_growth {N : ℕ → ℤ → ℝ} {φ : ℕ → ℝ} {n : ℝ}
    (hbirth : ∀ t, N 1 (t + 1) = (1 + n) * N 1 t)
    (hsurv : ∀ s t, N (s + 1) (t + 1) = φ s * N s t) :
    ∀ s, 1 ≤ s → ∀ t, N s (t + 1) = (1 + n) * N s t := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro t
    rcases Nat.lt_or_ge s 1 with h | h
    · rw [show s = 0 by omega]; exact hbirth t
    · have e1 : N (s + 1) t = φ s * N s (t - 1) := by
        have := hsurv s (t - 1); rwa [sub_add_cancel] at this
      have e2 : N s t = (1 + n) * N s (t - 1) := by
        have := ih h (t - 1); rwa [sub_add_cancel] at this
      rw [hsurv, e1, e2]
      ring

/-- HM, footnote 22, p. 562 ("straightforward to generalize … to a longer lifetime"): the total
population `N_t = Σ_{s=1}^T N^s_t` grows at `n`. -/
theorem fn22_population_growth {N : ℕ → ℤ → ℝ} {φ : ℕ → ℝ} {n : ℝ} (T : ℕ)
    (hbirth : ∀ t, N 1 (t + 1) = (1 + n) * N 1 t)
    (hsurv : ∀ s t, N (s + 1) (t + 1) = φ s * N s t) (t : ℤ) :
    ∑ s ∈ range T, N (s + 1) (t + 1) = (1 + n) * ∑ s ∈ range T, N (s + 1) t := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ =>
    fn22_cohort_growth hbirth hsurv (s + 1) (by omega) t

/-- HM, (10.54), p. 599: with `N¹_t = (1 + n_t)N¹_{t−1}` and `N^{s+1}_t = φ^s_{t−1}N^s_{t−1}`,
if `n_t = n` for `t > t₀` and `φ^s_t = φ^s` for `t ≥ t₀`, then cohort `s` grows at `n` from
`t₀ + s − 1` on. -/
theorem eq_10_54_cohort {N : ℕ → ℤ → ℝ} {φt : ℕ → ℤ → ℝ} {nt : ℤ → ℝ} {φ : ℕ → ℝ} {n : ℝ}
    {t0 : ℤ} (hbirth : ∀ t, N 1 t = (1 + nt t) * N 1 (t - 1))
    (hsurv : ∀ s t, N (s + 1) t = φt s (t - 1) * N s (t - 1))
    (hn : ∀ t, t0 < t → nt t = n) (hφ : ∀ s t, t0 ≤ t → φt s t = φ s) :
    ∀ s : ℕ, 1 ≤ s → ∀ t : ℤ, t0 + (s : ℤ) - 1 ≤ t → N s (t + 1) = (1 + n) * N s t := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro t ht
    push_cast at ht
    rcases Nat.lt_or_ge s 1 with h | h
    · have hs0 : s = 0 := by omega
      subst hs0
      have e := hbirth (t + 1)
      rw [add_sub_cancel_right, hn (t + 1) (by push_cast at ht; omega)] at e
      exact e
    · have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast h
      have e1 : N (s + 1) (t + 1) = φ s * N s t := by
        have := hsurv s (t + 1)
        rwa [add_sub_cancel_right, hφ s t (by omega)] at this
      have e2 : N (s + 1) t = φ s * N s (t - 1) := by
        rw [hsurv s t, hφ s (t - 1) (by omega)]
      have e3 : N s t = (1 + n) * N s (t - 1) := by
        have := ih h (t - 1) (by omega)
        rwa [sub_add_cancel] at this
      rw [e1, e2, e3]
      ring

/-- HM, (10.54) and pp. 600–602: after fertility and survival become constant at `t₀`, the
population growth rate equals `n` exactly from `t₀ + T − 1` on (one lifetime later); before,
`g^N_t` and `n_t` differ for a non-stationary population. -/
theorem eq_10_54_growth_after_lifetime {N : ℕ → ℤ → ℝ} {φt : ℕ → ℤ → ℝ} {nt : ℤ → ℝ}
    {φ : ℕ → ℝ} {n : ℝ} {t0 : ℤ} (T : ℕ) (hbirth : ∀ t, N 1 t = (1 + nt t) * N 1 (t - 1))
    (hsurv : ∀ s t, N (s + 1) t = φt s (t - 1) * N s (t - 1))
    (hn : ∀ t, t0 < t → nt t = n) (hφ : ∀ s t, t0 ≤ t → φt s t = φ s) {t : ℤ}
    (ht : t0 + T - 1 ≤ t) :
    ∑ s ∈ range T, N (s + 1) (t + 1) = (1 + n) * ∑ s ∈ range T, N (s + 1) t := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsT : s < T := Finset.mem_range.1 hs
  have : (s : ℤ) + 1 ≤ T := by exact_mod_cast hsT
  exact eq_10_54_cohort hbirth hsurv hn hφ (s + 1) (by omega) t (by push_cast; omega)

/-- HM, pp. 600–602 (two generations, survival one): newborns grow at `n` up to period 1 and not
after (`N¹_t = (1 + n)N¹_{t−1}` for `t ≤ 1`, `N¹_t = N¹_{t−1}` for `t ≥ 2`), and
`N_t = N¹_t + N¹_{t−1}`. Then `1 + g₀ = 1 + g₁ = 1 + n`, `1 + g₂ = (2 + 2n)/(2 + n)`, `g₃ = 0`. -/
theorem demog_two_generation_example {N1 : ℤ → ℝ} {n : ℝ} (hn : 0 < 1 + n)
    (hpos : 0 < N1 (-2)) (hgrow : ∀ t, t ≤ 1 → N1 t = (1 + n) * N1 (t - 1))
    (hstop : ∀ t, 2 ≤ t → N1 t = N1 (t - 1)) :
    let N : ℤ → ℝ := fun t => N1 t + N1 (t - 1)
    N 0 / N (-1) = 1 + n ∧ N 1 / N 0 = 1 + n ∧ N 2 / N 1 = (2 + 2 * n) / (2 + n) ∧
      N 3 / N 2 = 1 := by
  intro N
  have e1 : N1 (-1) = (1 + n) * N1 (-2) := hgrow (-1) (by norm_num)
  have e0 : N1 0 = (1 + n) * N1 (-1) := hgrow 0 (by norm_num)
  have e11 : N1 1 = (1 + n) * N1 0 := hgrow 1 (by norm_num)
  have e2 : N1 2 = N1 1 := hstop 2 (by norm_num)
  have e3 : N1 3 = N1 2 := hstop 3 (by norm_num)
  have h2n : 0 < 2 + n := by linarith
  simp only [N]
  norm_num
  rw [e3, e2, e11, e0, e1]
  set a := N1 (-2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  ring

/-- HM, §10.5.1, item 9, p. 596 (corrected): the law of motion of the distribution over age
`s ∈ {1, …, T}`, type `j` and a finite asset grid `A`: for `s = 1, …, T − 1`,
`F_{t+1}(s + 1, j, a′) = φ^s (N_t/N_{t+1}) Σ_{a : a′_s(j, a) = a′} F_t(s, j, a)`, and newborns
`F_{t+1}(1, j, a) = Γ_j N¹_{t+1}/N_{t+1}` at `a = a₀` (zero wealth). -/
noncomputable def item9Next {J A : Type*} [Fintype A] [DecidableEq A] (T : ℕ) (φ : ℕ → ℝ)
    (Nt Nt1 Nb : ℝ) (Γ : J → ℝ) (a0 : A) (pol : ℕ → J → A → A) (F : ℕ → J → A → ℝ) :
    ℕ → J → A → ℝ := fun s j a' =>
  if s = 1 then (if a' = a0 then Γ j * Nb / Nt1 else 0)
  else if s ≤ T then φ (s - 1) * (Nt / Nt1) *
    ∑ a ∈ Finset.univ.filter (fun a => pol (s - 1) j a = a'), F (s - 1) j a
  else 0

/-- HM, §10.5.1, item 9, p. 596 (corrected): the law of motion keeps total mass one. With
`m_s = Σ_{j,a} F_t(s, j, a)` the age-`s` mass, the cohort law (10.54) in shares,
`N_{t+1} = N¹_{t+1} + N_t Σ_{s=1}^{T−1} φ^s m_s`, and `Σ_j Γ_j = 1`, the next distribution has
mass `Σ_{s=1}^T Σ_{j,a} F_{t+1}(s, j, a) = 1`. -/
theorem item9_mass_one {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A] {T : ℕ} (hT : 1 ≤ T)
    (φ : ℕ → ℝ) {Nt Nt1 Nb : ℝ} (hN : Nt1 ≠ 0) (Γ : J → ℝ) (hΓ : ∑ j, Γ j = 1) (a0 : A)
    (pol : ℕ → J → A → A) (F : ℕ → J → A → ℝ)
    (hcoh : Nt1 = Nb + Nt * ∑ s ∈ range (T - 1), φ (s + 1) * ∑ j, ∑ a, F (s + 1) j a) :
    ∑ s ∈ range T, ∑ j, ∑ a, item9Next T φ Nt Nt1 Nb Γ a0 pol F (s + 1) j a = 1 := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hbirth : ∑ j, ∑ a, item9Next (T' + 1) φ Nt Nt1 Nb Γ a0 pol F (0 + 1) j a = Nb / Nt1 := by
    simp only [item9Next, zero_add, ite_true]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_div, ← Finset.sum_mul, hΓ, one_mul]
  have hrest : ∀ s ∈ range T', ∑ j, ∑ a, item9Next (T' + 1) φ Nt Nt1 Nb Γ a0 pol F (s + 1 + 1) j a
      = φ (s + 1) * (Nt / Nt1) * ∑ j, ∑ a, F (s + 1) j a := by
    intro s hs
    have hsT : s < T' := Finset.mem_range.1 hs
    have h1 : s + 1 + 1 ≠ 1 := by omega
    have h2 : s + 1 + 1 ≤ T' + 1 := by omega
    simp only [item9Next, h1, h2, ite_false, ite_true, Nat.add_sub_cancel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_fiberwise (Finset.univ) (pol (s + 1) j) (F (s + 1) j)
  rw [Finset.sum_congr rfl hrest, hbirth]
  simp only [Nat.add_sub_cancel] at hcoh
  have : ∑ s ∈ range T', φ (s + 1) * (Nt / Nt1) * ∑ j, ∑ a, F (s + 1) j a
      = Nt / Nt1 * ∑ s ∈ range T', φ (s + 1) * ∑ j, ∑ a, F (s + 1) j a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hN]
  linarith

/-- HM, §10.5.1, item 9, p. 596: when the policy `a′_s(j, ·)` is a bijection of the grid (the book
assumes invertibility, footnote 40), the law is the printed one,
`F_{t+1}(s + 1, j, a′) = φ^s(N_t/N_{t+1})F_t(s, j, a′^{−1}(a′))`. -/
theorem item9_inverse_form {J A : Type*} [Fintype A] [DecidableEq A] {T : ℕ} (φ : ℕ → ℝ)
    (Nt Nt1 Nb : ℝ) (Γ : J → ℝ) (a0 : A) (pol : ℕ → J → A → A) (F : ℕ → J → A → ℝ)
    (e : ℕ → J → A ≃ A) (he : ∀ s j a, pol s j a = e s j a) {s : ℕ} (hs1 : 1 ≤ s) (hsT : s < T)
    (j : J) (a' : A) :
    item9Next T φ Nt Nt1 Nb Γ a0 pol F (s + 1) j a'
      = φ s * (Nt / Nt1) * F s j ((e s j).symm a') := by
  have h1 : s + 1 ≠ 1 := by omega
  have h2 : s + 1 ≤ T := by omega
  simp only [item9Next, h1, h2, ite_false, ite_true, Nat.add_sub_cancel]
  congr 1
  have : Finset.univ.filter (fun a => pol s j a = a') = {(e s j).symm a'} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, he]
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  rw [this, Finset.sum_singleton]

/-- HM, p. 602: a dependency ratio of 44% means `1/0.44 ∈ (2.27, 2.28)`, i.e. about 2.3 workers
per retiree. -/
theorem demog_workers_per_retiree : (2.27 : ℝ) < 1 / 0.44 ∧ (1 : ℝ) / 0.44 < 2.28 := by
  norm_num

end HM.OLGPerfectForesight

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Laffer-curve OLG model

Heer and Maußner (HM), §10.3, pp. 561–578.

* No arbitrage, p. 565: (10.23c) and (10.23d) give `R^b_{t+1} = 1 + (1 − τ^k)(r_{t+1} − δ)`
  (`eq_10_23_no_arbitrage`), so next period's resources depend on the portfolio only through
  `k + b` (`eq_10_23_portfolio_indeterminate`).
* Stationarisation, pp. 567–569: dividing individual variables by `A_t` and aggregates by `A_tN_t`
  with `A_{t+1} = (1 + g_A)A_t`, `N_{t+1} = (1 + n)N_t` maps the factor prices (10.27) to (10.34)
  (`eq_10_34a`, `eq_10_34b`), the budget (10.22) to (10.36) (`eq_10_36`), the first-order
  conditions (10.23) to (10.37) with `λ̃ = λA^η` (`eq_10_37a`, `eq_10_37b`, `eq_10_37cd`), the
  government budget (10.28) to (10.38) (`eq_10_38`), the pension budget (10.32) to (10.39)
  (`eq_10_39`) and the resource constraint (10.33) to (10.40) (`eq_10_40`).
* The steady-state system (10.41), p. 571: (10.41c) from capital-market clearing (`eq_10_41c`),
  (10.41e) from (10.39) (`eq_10_41e`), and (10.41d) CORRECTED from (10.38):
  `T̃r = T̃ + B̃eq − (R^b − (1 + g_A)(1 + n))B̃ − G̃` (`eq_10_41d`); the printed `(R^b − 1)B̃`
  agrees
  only when `B̃ = 0` or `(1 + g_A)(1 + n) = 1` (`eq_10_41d_printed_iff`), and fails at the
  calibration `g_A = 2%`, `n = 0.95%`, `B/Y = 63%` (`eq_10_41d_printed_counterexample`).
* The s-Laffer curve, p. 576: with `B̃`, `G̃` fixed, transfers absorb revenue one for one
  (`laffer_s_transfers`).
* p. 575 (CORRECTED): for a retiree (`l = 0`), (10.37a) and (10.37d) give falling consumption iff
  `βφ^sR^b < (1 + g_A)^η` (`laffer_retiree_consumption_falls_iff`); the printed criterion
  "`βφ^s` drops below `R^b`" holds at every age, since `βφ^s ≤ 1.0372 < 1.04 = R^b`
  (`laffer_printed_criterion_vacuous`).
* p. 572 (CORRECTED): `K̃ = 0.0499` does not solve `αK̃^{α−1}L̃^{1−α} − δ = 0.04` with `L̃ = 0.3`,
  `α = 0.35`, `δ = 0.083`: there the net return exceeds `0.267` (`laffer_initial_K_counterexample`).
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.23c)–(10.23d), p. 565: if `λ^s = βφ^sλ^{s+1}(1 + (1 − τ^k)(r − δ))` and
`λ^s = βφ^sλ^{s+1}R^b` with `βφ^sλ^{s+1} ≠ 0`, the after-tax returns are equal,
`R^b = 1 + (1 − τ^k)(r − δ)`. -/
theorem eq_10_23_no_arbitrage {lam lam' β φ τk r δ Rb : ℝ} (h : β * φ * lam' ≠ 0)
    (hc : 0 = lam - β * φ * lam' * (1 + (1 - τk) * (r - δ)))
    (hd : 0 = lam - β * φ * lam' * Rb) : Rb = 1 + (1 - τk) * (r - δ) := by
  have : β * φ * lam' * (Rb - (1 + (1 - τk) * (r - δ))) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 h
  · linarith

/-- HM, p. 565 (portfolio indeterminacy): with equal returns, next period's resources
`(1 + (1 − τ^k)(r − δ))k + R^b b` from (10.22) depend only on total assets `k + b`. -/
theorem eq_10_23_portfolio_indeterminate {τk r δ Rb k b k' b' : ℝ}
    (hR : Rb = 1 + (1 - τk) * (r - δ)) (hsum : k + b = k' + b') :
    (1 + (1 - τk) * (r - δ)) * k + Rb * b = (1 + (1 - τk) * (r - δ)) * k' + Rb * b' := by
  rw [hR]
  linear_combination (1 + (1 - τk) * (r - δ)) * hsum

/-- HM, (10.34a), p. 568: `αK^{α−1}(AL)^{1−α} = αK̃^{α−1}L̃^{1−α}` with `K = K̃AN`, `L = L̃N`. -/
theorem eq_10_34a {α Kt Lt A N : ℝ} (hK : 0 < Kt) (hL : 0 < Lt) (hA : 0 < A) (hN : 0 < N) :
    α * (Kt * A * N) ^ (α - 1) * (A * (Lt * N)) ^ (1 - α) = α * Kt ^ (α - 1) * Lt ^ (1 - α) := by
  have hAN : 0 < A * N := mul_pos hA hN
  rw [show Kt * A * N = Kt * (A * N) by ring, show A * (Lt * N) = Lt * (A * N) by ring,
    Real.mul_rpow hK.le hAN.le, Real.mul_rpow hL.le hAN.le]
  have : (A * N) ^ (α - 1) * (A * N) ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hAN, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  linear_combination α * Kt ^ (α - 1) * Lt ^ (1 - α) * this

/-- HM, (10.34b), p. 568: `(1 − α)K^α(AL)^{−α} = (1 − α)K̃^αL̃^{−α}`. -/
theorem eq_10_34b {α Kt Lt A N : ℝ} (hK : 0 < Kt) (hL : 0 < Lt) (hA : 0 < A) (hN : 0 < N) :
    (1 - α) * (Kt * A * N) ^ α * (A * (Lt * N)) ^ (-α) = (1 - α) * Kt ^ α * Lt ^ (-α) := by
  have hAN : 0 < A * N := mul_pos hA hN
  rw [show Kt * A * N = Kt * (A * N) by ring, show A * (Lt * N) = Lt * (A * N) by ring,
    Real.mul_rpow hK.le hAN.le, Real.mul_rpow hL.le hAN.le]
  have : (A * N) ^ α * (A * N) ^ (-α) = 1 := by
    rw [← Real.rpow_add hAN, add_neg_cancel, Real.rpow_zero]
  linear_combination (1 - α) * Kt ^ α * Lt ^ (-α) * this

/-- HM, (10.22) ⇒ (10.36), p. 568: dividing the budget at `t` by `A_t`, with `A_{t+1} =
(1 + g_A)A_t` and stationary variables `ṽ_t = v_t/A_t`, `ṽ_{t+1} = v_{t+1}/A_{t+1}`. -/
theorem eq_10_36 {τc x RK Rb tr c k b k' b' A g : ℝ} (hA : A ≠ 0) (hg : 1 + g ≠ 0)
    (h : (1 + τc) * c = x + RK * k + Rb * b + tr - k' - b') :
    (1 + τc) * (c / A) = x / A + RK * (k / A) + Rb * (b / A) + tr / A
      - (1 + g) * (k' / ((1 + g) * A) + b' / ((1 + g) * A)) := by
  field_simp
  linarith [h]

/-- HM, (10.23a) ⇒ (10.37a), p. 568: with `λ̃ = λA^η` and `c̃ = c/A`,
`λ(1 + τ^c) = c^{−η}X^η` becomes `λ̃(1 + τ^c) = c̃^{−η}X^η` (`X = 1 − κ(1 − η)l^{1+1/φ}`). -/
theorem eq_10_37a {lam τc c X η A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (h : lam * (1 + τc) = c ^ (-η) * X ^ η) :
    lam * A ^ η * (1 + τc) = (c / A) ^ (-η) * X ^ η := by
  rw [Real.div_rpow hc.le hA.le, Real.rpow_neg hA.le, div_inv_eq_mul]
  linear_combination A ^ η * h

/-- HM, (10.23b) ⇒ (10.37b), p. 568: with `λ̃ = λA^η`, `c̃ = c/A`,
`λ(1 − τ)Aȳw = M c^{1−η}` becomes `λ̃(1 − τ)ȳw = M c̃^{1−η}` (`M = κη(1 + 1/φ)X^{η−1}l^{1/φ}`). -/
theorem eq_10_37b {lam τ y w M c η A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (h : lam * (1 - τ) * A * y * w = M * c ^ (1 - η)) :
    lam * A ^ η * (1 - τ) * y * w = M * (c / A) ^ (1 - η) := by
  rw [Real.div_rpow hc.le hA.le, Real.rpow_sub hA, Real.rpow_one, div_div_eq_mul_div]
  have hAη : 0 < A ^ η := Real.rpow_pos_of_pos hA _
  have e : M * (c ^ (1 - η) * A ^ η / A) = M * c ^ (1 - η) * A ^ η / A := by ring
  rw [e, ← h]
  field_simp

/-- HM, (10.23c)–(10.23d) ⇒ (10.37c)–(10.37d), p. 568: with `λ̃_t = λ_tA_t^η` and
`A_{t+1} = (1 + g_A)A_t`, `λ_t = βφλ_{t+1}R` becomes `(1 + g_A)^ηλ̃_t = βφλ̃_{t+1}R` (for `R` the
after-tax return on capital or `R^b`). -/
theorem eq_10_37cd {lam lam' β φ R η A g : ℝ} (hA : 0 < A) (hg : 0 < 1 + g)
    (h : lam = β * φ * lam' * R) :
    (1 + g) ^ η * (lam * A ^ η) = β * φ * (lam' * ((1 + g) * A) ^ η) * R := by
  rw [Real.mul_rpow hg.le hA.le, h]
  ring

/-- HM, (10.28) ⇒ (10.38), p. 568: dividing the government budget
`G + Tr + R^bB = B′ + T + Beq` by `A_tN_t`, with `A_{t+1}N_{t+1} = (1 + g_A)(1 + n)A_tN_t`. -/
theorem eq_10_38 {G Tr Rb B B' Tx Beq A N g n : ℝ} (hA : A ≠ 0) (hN : N ≠ 0) (hg : 1 + g ≠ 0)
    (hn : 1 + n ≠ 0) (h : G + Tr + Rb * B = B' + Tx + Beq) :
    G / (A * N) + Tr / (A * N) + Rb * (B / (A * N))
      = (1 + g) * (1 + n) * (B' / ((1 + g) * A * ((1 + n) * N))) + Tx / (A * N)
        + Beq / (A * N) := by
  field_simp
  linarith [h]

/-- HM, (10.33) ⇒ (10.40), p. 569: dividing goods-market clearing `Y = C + G + K′ − (1 − δ)K` by
`A_tN_t`. -/
theorem eq_10_40 {Y C G K K' δ A N g n : ℝ} (hA : A ≠ 0) (hN : N ≠ 0) (hg : 1 + g ≠ 0)
    (hn : 1 + n ≠ 0) (h : Y = C + G + K' - (1 - δ) * K) :
    Y / (A * N) = C / (A * N) + G / (A * N)
      + (1 + g) * (1 + n) * (K' / ((1 + g) * A * ((1 + n) * N))) - (1 - δ) * (K / (A * N)) := by
  field_simp
  linarith [h]

/-- HM, (10.32) ⇒ (10.39), p. 569: dividing `τ^p wAL = Σ_{s>T^W} N^s pen` by `AN` gives
`τ^p wL̃ = Σ_{s>T^W} μ^s p̃en` with `L̃ = L/N`, `μ^s = N^s/N`, `p̃en = pen/A`. -/
theorem eq_10_39 {T TW : ℕ} {τp w A L N pen : ℝ} {Ns : ℕ → ℝ} (hA : A ≠ 0) (hN : N ≠ 0)
    (h : τp * w * A * L = ∑ s ∈ Ico TW T, Ns (s + 1) * pen) :
    τp * w * (L / N) = ∑ s ∈ Ico TW T, Ns (s + 1) / N * (pen / A) := by
  have : ∑ s ∈ Ico TW T, Ns (s + 1) / N * (pen / A)
      = (∑ s ∈ Ico TW T, Ns (s + 1) * pen) / (A * N) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by field_simp
  rw [this, ← h]
  field_simp

/-- HM, (10.41a) and (10.41c), p. 571: with `ã^s = k̃^s + b̃^s` and aggregation
`K̃ = Σμ^s k̃^s`, `B̃ = Σμ^s b̃^s`, aggregate assets are `Ω̃ = Σμ^s ã^s = K̃ + B̃`, so
`K̃ = Ω̃ − B̃`. -/
theorem eq_10_41c {T : ℕ} {μ kt bt : ℕ → ℝ} :
    ∑ s ∈ range T, μ (s + 1) * kt (s + 1)
      = ∑ s ∈ range T, μ (s + 1) * (kt (s + 1) + bt (s + 1))
        - ∑ s ∈ range T, μ (s + 1) * bt (s + 1) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- HM, (10.41e), p. 571: from (10.39), `τ^p = Σ_{s>T^W} μ^s p̃en/(wL̃)`. -/
theorem eq_10_41e {τp w Lt P : ℝ} (hwL : w * Lt ≠ 0) (h : τp * w * Lt = P) : τp = P / (w * Lt) := by
  rw [eq_div_iff hwL, ← h]
  ring

/-- HM, (10.41d), p. 571 (CORRECTED): in a steady state, the stationary government budget (10.38)
gives `T̃r = T̃ + B̃eq − (R^b − (1 + g_A)(1 + n))B̃ − G̃`. -/
theorem eq_10_41d {G Tr Rb B Tx Beq g n : ℝ}
    (h : G + Tr + Rb * B = (1 + g) * (1 + n) * B + Tx + Beq) :
    Tr = Tx + Beq - (Rb - (1 + g) * (1 + n)) * B - G := by
  linarith

/-- HM, (10.41d), p. 571: the printed `T̃r = T̃ + B̃eq − (R^b − 1)B̃ − G̃` agrees with the corrected
form iff `B̃ = 0` or `(1 + g_A)(1 + n) = 1`. -/
theorem eq_10_41d_printed_iff {Tx Beq Rb B G g n : ℝ} :
    Tx + Beq - (Rb - 1) * B - G = Tx + Beq - (Rb - (1 + g) * (1 + n)) * B - G ↔
      B = 0 ∨ (1 + g) * (1 + n) = 1 := by
  constructor
  · intro h
    have : B * ((1 + g) * (1 + n) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]

/-- HM, (10.41d), p. 571: at the calibration `g_A = 0.02`, `n = 0.0095` with debt `B̃ ≠ 0`
(`B/Y = 63%`), the printed (10.41d) violates the government budget. -/
theorem eq_10_41d_printed_counterexample {B : ℝ} (hB : B ≠ 0) (Tx Beq Rb G : ℝ) :
    Tx + Beq - (Rb - 1) * B - G ≠ Tx + Beq - (Rb - (1 + 0.02) * (1 + 0.0095)) * B - G := by
  intro h
  rcases eq_10_41d_printed_iff.1 h with h1 | h1
  · exact hB h1
  · norm_num at h1

/-- HM, p. 576 (the s-Laffer curve): with debt `B̃` and government consumption `G̃` held fixed, two
steady states with tax revenues `T̃₁`, `T̃₂` differ in transfers by exactly the change in revenue
plus bequests. -/
theorem laffer_s_transfers {G Rb B Tx₁ Tx₂ Beq₁ Beq₂ Tr₁ Tr₂ g n : ℝ}
    (h₁ : G + Tr₁ + Rb * B = (1 + g) * (1 + n) * B + Tx₁ + Beq₁)
    (h₂ : G + Tr₂ + Rb * B = (1 + g) * (1 + n) * B + Tx₂ + Beq₂) :
    Tr₁ - Tr₂ = (Tx₁ + Beq₁) - (Tx₂ + Beq₂) := by
  linarith

/-- HM, p. 575 (CORRECTED): for a retiree (`l = 0`, so `X = 1`), (10.37a) gives
`λ̃^s(1 + τ^c) = (c̃^s)^{−η}` and (10.37d) `(1 + g_A)^ηλ̃^s = βφ^sλ̃^{s+1}R^b`; consumption falls,
`c̃^{s+1} < c̃^s`, iff `βφ^sR^b < (1 + g_A)^η` (for `η > 0`). -/
theorem laffer_retiree_consumption_falls_iff {c c' η τc G x : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hη : 0 < η) (hτ : 0 < 1 + τc) (hx : 0 < x)
    (h : G * (c ^ (-η) / (1 + τc)) = x * (c' ^ (-η) / (1 + τc))) :
    c' < c ↔ x < G := by
  have h' : G * c ^ (-η) = x * c' ^ (-η) := by
    field_simp at h
    linarith
  have hp : 0 < c ^ (-η) := Real.rpow_pos_of_pos hc _
  have hp' : 0 < c' ^ (-η) := Real.rpow_pos_of_pos hc' _
  constructor
  · intro hlt
    have : c ^ (-η) < c' ^ (-η) := Real.rpow_lt_rpow_of_neg hc' hlt (by linarith)
    nlinarith
  · intro hlt
    by_contra hge
    replace hge := not_lt.1 hge
    have : c' ^ (-η) ≤ c ^ (-η) := Real.rpow_le_rpow_of_nonpos hc hge (by linarith)
    nlinarith

/-- HM, p. 575 (CORRECTED): with `β = 1.0372` (p. 570) and `R^b = 1.04`, `βφ^s < R^b` for every
survival probability `φ^s ∈ [0, 1]`; so "`βφ^s` drops below `R^b` at age 78" cannot mark the turn
in consumption, which is governed by `βφ^sR^b` against `(1 + g_A)^η`. -/
theorem laffer_printed_criterion_vacuous {φ : ℝ} (h1 : φ ≤ 1) :
    (1.0372 : ℝ) * φ < 1.04 := by
  nlinarith

/-- HM, p. 572 (CORRECTED): with `α = 0.35`, `δ = 0.083`, `L̃ = 0.3`, the printed initial value
`K̃ = 0.0499` gives a net return `αK̃^{α−1}L̃^{1−α} − δ > 0.267`, far from the targeted `0.04`. -/
theorem laffer_initial_K_counterexample :
    (0.267 : ℝ) < cdRate 0.35 0.083 0.0499 0.3 := by
  rw [fn52_rate_ratio (by norm_num) (by norm_num)]
  have : (1 : ℝ) < (0.0499 / 0.3 : ℝ) ^ ((0.35 : ℝ) - 1) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) (by norm_num)
  linarith

end HM.OLGPerfectForesight

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Accidental bequests (Appendix A.10)

Heer and Maußner (HM), Appendix A.10, pp. 618–619, and (10.29), p. 567.

Stationary variables at `t` (ages `s = 1, …, T`, shares `μ^s`): each household's stationary budget
(10.36),
`(1 + τ^c)c̃^s = x̃^s + (1 + (1 − τ^k)(r − δ))k̃^s + R^b b̃^s + t̃r − (1 + g_A)(k̃′^s + b̃′^s)`
with `k̃′^s = k̃^{s+1}_{t+1}`, the pension budget (10.39), Euler's theorem `Ỹ = wL̃ + rK̃`,
goods-market
clearing (10.40) and the government budget (10.38) imply
`(1 + g_A)(1 + n)(K̃_{t+1} + B̃_{t+1}) + B̃eq = (1 + g_A)Σ_s μ^s(k̃′^s + b̃′^s)`
(`appendix_10_aggregate_identity`). With `μ^{s+1}_{t+1} = φ^sμ^s_t/(1 + n)` and newborns holding no
assets, `(1 + n)(K̃_{t+1} + B̃_{t+1}) = Σ_s φ^sμ^s(k̃′^s + b̃′^s)` (`appendix_10_next_assets`), so

  `B̃eq = (1 + g_A) Σ_{s<T} μ^s(1 − φ^s)(k̃^{s+1}_{t+1} + b̃^{s+1}_{t+1})` (`appendix_10_bequests`),

the stationary form of (10.29) (`eq_10_29_stationary`). The book's derivation is correct.
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.21) and (10.31b), p. 563: weighted non-capital income. With
`x̃^s = (1 − τ^l − τ^p)wȳ^s l^s` for `s ≤ T^W` and `p̃en` after,
`Σ_s μ^s x̃^s = (1 − τ^l − τ^p)wL̃ +
Σ_{s>T^W} μ^s p̃en` where `L̃ = Σ_{s≤T^W} μ^s ȳ^s l^s`. -/
theorem appendix_10_income_sum {T TW : ℕ} (h : TW ≤ T) (τ w pen : ℝ) (μ yl : ℕ → ℝ) :
    ∑ s ∈ range T, μ (s + 1) * (if s + 1 ≤ TW then τ * w * yl (s + 1) else pen)
      = τ * w * ∑ s ∈ range TW, μ (s + 1) * yl (s + 1) + ∑ s ∈ Ico TW T, μ (s + 1) * pen := by
  rw [← Finset.sum_range_add_sum_Ico _ h, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have : s + 1 ≤ TW := Finset.mem_range.1 hs
    simp only [this, ite_true]
    ring
  · refine Finset.sum_congr rfl fun s hs => ?_
    have : ¬ s + 1 ≤ TW := by
      have := (Finset.mem_Ico.1 hs).1
      omega
    simp only [this, ite_false]

/-- HM, Appendix A.10, pp. 618–619: summing the stationary budgets (10.36) weighted by `μ^s`, and
using the pension budget (10.39), Euler's theorem, goods-market clearing (10.40) and the
government budget (10.38) with taxes (10.30),
`(1 + g_A)(1 + n)(K̃′ + B̃′) + B̃eq = (1 + g_A)Σ_s μ^s(k̃′^s + b̃′^s)`. -/
theorem appendix_10_aggregate_identity {T TW : ℕ} (hTW : TW ≤ T)
    {τc τl τp τk w r δ Rb tr g n pen Ct Lt Kt Bt Kt' Bt' Yt Gt Tt Beq : ℝ}
    {μ c k b kn bn yl : ℕ → ℝ} (hμ : ∑ s ∈ range T, μ (s + 1) = 1)
    (hbud : ∀ s ∈ range T, (1 + τc) * c (s + 1) =
      (if s + 1 ≤ TW then (1 - τl - τp) * w * yl (s + 1) else pen)
      + (1 + (1 - τk) * (r - δ)) * k (s + 1) + Rb * b (s + 1) + tr
      - (1 + g) * (kn (s + 1) + bn (s + 1)))
    (hC : Ct = ∑ s ∈ range T, μ (s + 1) * c (s + 1))
    (hL : Lt = ∑ s ∈ range TW, μ (s + 1) * yl (s + 1))
    (hK : Kt = ∑ s ∈ range T, μ (s + 1) * k (s + 1))
    (hB : Bt = ∑ s ∈ range T, μ (s + 1) * b (s + 1))
    (hss : τp * w * Lt = ∑ s ∈ Ico TW T, μ (s + 1) * pen)
    (heuler : Yt = w * Lt + r * Kt)
    (hgoods : Yt = Ct + Gt + (1 + g) * (1 + n) * Kt' - (1 - δ) * Kt)
    (htax : Tt = τc * Ct + τl * w * Lt + τk * (r - δ) * Kt)
    (hgov : Gt + tr + Rb * Bt = (1 + g) * (1 + n) * Bt' + Tt + Beq) :
    (1 + g) * (1 + n) * (Kt' + Bt') + Beq
      = (1 + g) * ∑ s ∈ range T, μ (s + 1) * (kn (s + 1) + bn (s + 1)) := by
  have hsum : (1 + τc) * Ct = (1 - τl - τp) * w * Lt + ∑ s ∈ Ico TW T, μ (s + 1) * pen
      + (1 + (1 - τk) * (r - δ)) * Kt + Rb * Bt + tr
      - (1 + g) * ∑ s ∈ range T, μ (s + 1) * (kn (s + 1) + bn (s + 1)) := by
    have e : ∀ s ∈ range T, μ (s + 1) * ((1 + τc) * c (s + 1)) =
        μ (s + 1) * (if s + 1 ≤ TW then (1 - τl - τp) * w * yl (s + 1) else pen)
        + (1 + (1 - τk) * (r - δ)) * (μ (s + 1) * k (s + 1)) + Rb * (μ (s + 1) * b (s + 1))
        + tr * μ (s + 1) - (1 + g) * (μ (s + 1) * (kn (s + 1) + bn (s + 1))) := by
      intro s hs
      rw [hbud s hs]
      ring
    have := Finset.sum_congr rfl e
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    rw [appendix_10_income_sum hTW, hμ, ← hL, ← hK, ← hB] at this
    rw [mul_one] at this
    rw [hC, Finset.mul_sum, ← this]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [← hss] at hsum
  linear_combination (-1 : ℝ) * hsum + heuler - hgoods - htax - hgov

/-- HM, Appendix A.10, p. 619: if `μ^{s+1}_{t+1} = φ^sμ^s_t/(1 + n)`, newborns hold nothing
(`k̃^1_{t+1} = b̃^1_{t+1} = 0`), the age-`(s + 1)` holdings at `t + 1` are those chosen at age `s`
(`k̃^{s+1}_{t+1} = k̃′^s`), and the oldest leave nothing (`k̃′^T = b̃′^T = 0`), then
`(1 + n)(K̃_{t+1} + B̃_{t+1}) = Σ_{s≤T} φ^sμ^s(k̃′^s + b̃′^s)`. -/
theorem appendix_10_next_assets {T : ℕ} (hT : 1 ≤ T) {n : ℝ} (hn : 1 + n ≠ 0)
    {μ μ' φ k' b' kn bn : ℕ → ℝ}
    (hshare : ∀ s, μ' (s + 1 + 1) = φ (s + 1) * μ (s + 1) / (1 + n))
    (hk1 : k' 1 = 0) (hb1 : b' 1 = 0) (hk : ∀ s, k' (s + 1 + 1) = kn (s + 1))
    (hb : ∀ s, b' (s + 1 + 1) = bn (s + 1)) (hkT : kn T = 0) (hbT : bn T = 0) :
    (1 + n) * (∑ s ∈ range T, μ' (s + 1) * k' (s + 1) + ∑ s ∈ range T, μ' (s + 1) * b' (s + 1))
      = ∑ s ∈ range T, φ (s + 1) * μ (s + 1) * (kn (s + 1) + bn (s + 1)) := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [zero_add, hk1, hb1, mul_zero, add_zero, hk, hb, hshare]
  rw [hkT, hbT, add_zero, mul_zero, add_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp

/-- **HM, Appendix A.10**, pp. 618–619: accidental bequests in stationary variables,
`B̃eq = (1 + g_A)Σ_{s=1}^{T} μ^s(1 − φ^s)(k̃^{s+1}_{t+1} + b̃^{s+1}_{t+1})`. -/
theorem appendix_10_bequests {T TW : ℕ} (hTW : TW ≤ T) (hT : 1 ≤ T)
    {τc τl τp τk w r δ Rb tr g n pen Ct Lt Kt Bt Yt Gt Tt Beq : ℝ}
    {μ μ' φ c k b k' b' kn bn yl : ℕ → ℝ} (hn : 1 + n ≠ 0)
    (hμ : ∑ s ∈ range T, μ (s + 1) = 1)
    (hbud : ∀ s ∈ range T, (1 + τc) * c (s + 1) =
      (if s + 1 ≤ TW then (1 - τl - τp) * w * yl (s + 1) else pen)
      + (1 + (1 - τk) * (r - δ)) * k (s + 1) + Rb * b (s + 1) + tr
      - (1 + g) * (kn (s + 1) + bn (s + 1)))
    (hC : Ct = ∑ s ∈ range T, μ (s + 1) * c (s + 1))
    (hL : Lt = ∑ s ∈ range TW, μ (s + 1) * yl (s + 1))
    (hK : Kt = ∑ s ∈ range T, μ (s + 1) * k (s + 1))
    (hB : Bt = ∑ s ∈ range T, μ (s + 1) * b (s + 1))
    (hss : τp * w * Lt = ∑ s ∈ Ico TW T, μ (s + 1) * pen)
    (heuler : Yt = w * Lt + r * Kt)
    (hgoods : Yt = Ct + Gt + (1 + g) * (1 + n) * (∑ s ∈ range T, μ' (s + 1) * k' (s + 1))
      - (1 - δ) * Kt)
    (htax : Tt = τc * Ct + τl * w * Lt + τk * (r - δ) * Kt)
    (hgov : Gt + tr + Rb * Bt
      = (1 + g) * (1 + n) * (∑ s ∈ range T, μ' (s + 1) * b' (s + 1)) + Tt + Beq)
    (hshare : ∀ s, μ' (s + 1 + 1) = φ (s + 1) * μ (s + 1) / (1 + n))
    (hk1 : k' 1 = 0) (hb1 : b' 1 = 0) (hk : ∀ s, k' (s + 1 + 1) = kn (s + 1))
    (hb : ∀ s, b' (s + 1 + 1) = bn (s + 1)) (hkT : kn T = 0) (hbT : bn T = 0) :
    Beq = (1 + g) * ∑ s ∈ range T, μ (s + 1) * (1 - φ (s + 1)) * (kn (s + 1) + bn (s + 1)) := by
  have h1 := appendix_10_aggregate_identity hTW hμ hbud hC hL hK hB hss heuler hgoods htax hgov
  have h2 := appendix_10_next_assets hT hn hshare hk1 hb1 hk hb hkT hbT
  have h3 : ∑ s ∈ range T, μ (s + 1) * (1 - φ (s + 1)) * (kn (s + 1) + bn (s + 1))
      = ∑ s ∈ range T, μ (s + 1) * (kn (s + 1) + bn (s + 1))
        - ∑ s ∈ range T, φ (s + 1) * μ (s + 1) * (kn (s + 1) + bn (s + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h3]
  linear_combination h1 - (1 + g) * h2

/-- HM, (10.29), p. 567, and the last line of A.10: dividing `Beq_t = Σ_s (1 − φ^s)N^s_t
(k^{s+1}_{t+1} + b^{s+1}_{t+1})` by `A_tN_t`, with `k^{s+1}_{t+1} = A_{t+1}k̃^{s+1}_{t+1}` and
`A_{t+1} = (1 + g_A)A_t`, gives `(1 + g_A)Σ_s μ^s(1 − φ^s)(k̃^{s+1}_{t+1} + b̃^{s+1}_{t+1})`. -/
theorem eq_10_29_stationary {T : ℕ} {A N g : ℝ} (hA : A ≠ 0) (hN : N ≠ 0) {Ns φ kt bt : ℕ → ℝ} :
    (∑ s ∈ range T, (1 - φ (s + 1)) * Ns (s + 1)
        * ((1 + g) * A * kt (s + 1) + (1 + g) * A * bt (s + 1))) / (A * N)
      = (1 + g) * ∑ s ∈ range T, Ns (s + 1) / N * (1 - φ (s + 1)) * (kt (s + 1) + bt (s + 1)) := by
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp

end HM.OLGPerfectForesight

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The exogenous-labour steady state as a linear system

Heer and Maußner (HM), §10.5.3, pp. 602–604.

With labour fixed, the stationary Euler equation (10.53b) of the Cobb–Douglas utility (10.44),
`(c̃^s)^{e}Λ_s = β(1 + g_A)^{e}φ^sR(c̃^{s+1})^{e}Λ_{s+1}` with `e = γ(1 − η) − 1` and leisure
factor `Λ_s = (1 − l^s)^{(1−γ)(1−η)}`, is linear: `c̃^s = κ_s c̃^{s+1}` with
`κ_s = (1 + g_A)[βφ^sRΛ_{s+1}/Λ_s]^{1/e}`, the printed
`κ = (1 + g_A)[βφ¹(1 + (1 − τ^k)r)]^{1/(γ(1−η)−1)}` when `l^s = l^{s+1}` (`eq_10_53b_linear`).
Substituting the budgets `c̃^s = y^s + Rã^s − (1 + g_A)ã^{s+1}` gives a linear system in
`ã², …, ã^T` (`ã¹ = ã^{T+1} = 0`).

Proved: the lifetime budget (telescoping, `exog_lifetime_budget`), and that for `R > 0`,
`1 + g_A > 0` and `κ_s > 0` the linear system has a unique solution (`exog_linear_system_unique`,
`exog_linear_system_exists`): consumption is `c̃^{s+1} = θ_s c̃¹` with `θ_s > 0`, and `c̃¹` is the
present value of income divided by `Σθ_sρ^s`, `ρ = (1 + g_A)/R`.

Departures: the system for `T = 70` has the `T − 1 = 69` Euler equations of ages `1, …, 69` in the
69 unknowns `ã², …, ã⁷⁰`, not "another 73" after the first (p. 603, `exog_equation_count`); the
flat-consumption guess `1/β = φ^s(1 + (1 − τ^k)r)` (p. 603) omits the growth factor: a flat
stationary profile requires `1 = β(1 + g_A)^{e}φ^sR` (`exog_flat_consumption`), which is the
printed condition only for `g_A = 0`.
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.53b) with exogenous labour, p. 603: for positive consumption and leisure factors,
`c^eΛ = β(1 + g)^eφRc′^eΛ′` iff `c = (1 + g)(βφRΛ′/Λ)^{1/e}c′`. -/
theorem eq_10_53b_linear {e β φ R g Λ Λ' c c' : ℝ} (he : e ≠ 0) (hβφR : 0 < β * φ * R)
    (hg : 0 < 1 + g) (hΛ : 0 < Λ) (hΛ' : 0 < Λ') (hc : 0 < c) (hc' : 0 < c') :
    c ^ e * Λ = β * (1 + g) ^ e * φ * R * c' ^ e * Λ'
      ↔ c = (1 + g) * (β * φ * R * Λ' / Λ) ^ (1 / e) * c' := by
  have hx : 0 < β * φ * R * Λ' / Λ := div_pos (mul_pos hβφR hΛ') hΛ
  have hgc : 0 < (1 + g) * c' := mul_pos hg hc'
  have key : c ^ e * Λ = β * (1 + g) ^ e * φ * R * c' ^ e * Λ'
      ↔ c ^ e = β * φ * R * Λ' / Λ * ((1 + g) * c') ^ e := by
    rw [Real.mul_rpow hg.le hc'.le]
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp
  rw [key, euler_power_iff he hx hc hgc]
  constructor <;> intro h <;> rw [h] <;> ring

/-- HM, p. 603: a flat stationary consumption profile `c̃^s = c̃^{s+1}` with equal labour at `s` and
`s + 1` satisfies (10.53b) iff `1 = β(1 + g_A)^{e}φ^sR`; the printed guess
`1/β = φ^s(1 + (1 − τ^k)r)` is the case `g_A = 0`. -/
theorem exog_flat_consumption {e β φ R g Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) :
    c ^ e * Λ = β * (1 + g) ^ e * φ * R * c ^ e * Λ ↔ 1 = β * (1 + g) ^ e * φ * R := by
  have h1 : 0 < c ^ e * Λ := mul_pos (Real.rpow_pos_of_pos hc _) hΛ
  constructor
  · intro h
    have : c ^ e * Λ * (1 - β * (1 + g) ^ e * φ * R) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 h1.ne'
    · linarith
  · intro h
    rw [← h]
    ring

/-- HM, p. 603: the printed flat-consumption guess at `g_A = 0`. -/
theorem exog_flat_consumption_no_growth {e β φ R : ℝ} (hβ : β ≠ 0) :
    1 = β * (1 + 0) ^ e * φ * R ↔ 1 / β = φ * R := by
  rw [add_zero, Real.one_rpow, mul_one]
  constructor
  · intro h; field_simp; linarith
  · intro h; field_simp at h; linarith

/-- HM, p. 603 (lifetime budget): with `c̃^s = y^s + Rã^s − Gã^{s+1}` for `s = 1, …, T` and
`ρ = G/R`, `Σ_{s=1}^{T}(y^s − c̃^s)ρ^{s−1} = R(ρ^Tã^{T+1} − ã¹)`. -/
theorem exog_lifetime_budget {T : ℕ} {R G : ℝ} (hR : R ≠ 0) {a c y : ℕ → ℝ}
    (hbud : ∀ s ∈ range T, c (s + 1) = y (s + 1) + R * a (s + 1) - G * a (s + 1 + 1)) :
    ∑ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s
      = R * ((G / R) ^ T * a (T + 1) - a 1) := by
  have e : ∀ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s
      = R * ((G / R) ^ (s + 1) * a (s + 1 + 1) - (G / R) ^ s * a (s + 1)) := by
    intro s hs
    rw [hbud s hs, pow_succ]
    field_simp
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum,
    Finset.sum_range_sub (fun s => (G / R) ^ s * a (s + 1)) T]
  simp

/-- The consumption profile implied by `c̃^s = κ_s c̃^{s+1}`: `c̃^{s+1} = θ_s c̃¹`, `θ₀ = 1`,
`θ_{s+1} = θ_s/κ_{s+1}`. -/
noncomputable def exogTheta (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => exogTheta κ s / κ (s + 1)

/-- The consumption weights `θ_s` are positive when every `κ_s > 0`. -/
theorem exogTheta_pos {κ : ℕ → ℝ} (hκ : ∀ s, 0 < κ s) (s : ℕ) : 0 < exogTheta κ s := by
  induction s with
  | zero => simp [exogTheta]
  | succ s ih => exact div_pos ih (hκ _)

/-- HM, p. 603: under the linear Euler equations, `c̃^{s+1} = θ_s c̃¹` for `s + 1 ≤ T`. -/
theorem exog_consumption_profile {T : ℕ} {κ c : ℕ → ℝ} (hκ : ∀ s, 0 < κ s)
    (heul : ∀ s ∈ range (T - 1), c (s + 1) = κ (s + 1) * c (s + 1 + 1)) :
    ∀ s ∈ range T, c (s + 1) = exogTheta κ s * c 1 := by
  intro s hs
  induction s with
  | zero => simp [exogTheta]
  | succ s ih =>
    have hsT : s + 1 < T := Finset.mem_range.1 hs
    have h := heul s (Finset.mem_range.2 (by omega))
    rw [ih (Finset.mem_range.2 (by omega))] at h
    simp only [exogTheta]
    have := (hκ (s + 1)).ne'
    field_simp
    linarith

/-- HM, §10.5.3, p. 603: the exogenous-labour linear system has at most one solution. If
`(ã, c̃)` and `(ã′, c̃′)` both satisfy the budgets for `s = 1, …, T`, the Euler equations
`c̃^s = κ_s c̃^{s+1}` (`κ_s > 0`) for `s = 1, …, T − 1`, `ã¹ = 0` and `ã^{T+1} = 0`, with `R > 0`,
`G = 1 + g_A > 0`, then they coincide. -/
theorem exog_linear_system_unique {T : ℕ} (hT : 1 ≤ T) {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    {κ a c a' c' y : ℕ → ℝ} (hκ : ∀ s, 0 < κ s)
    (hbud : ∀ s ∈ range T, c (s + 1) = y (s + 1) + R * a (s + 1) - G * a (s + 1 + 1))
    (hbud' : ∀ s ∈ range T, c' (s + 1) = y (s + 1) + R * a' (s + 1) - G * a' (s + 1 + 1))
    (heul : ∀ s ∈ range (T - 1), c (s + 1) = κ (s + 1) * c (s + 1 + 1))
    (heul' : ∀ s ∈ range (T - 1), c' (s + 1) = κ (s + 1) * c' (s + 1 + 1))
    (ha1 : a 1 = 0) (ha1' : a' 1 = 0) (haT : a (T + 1) = 0) (haT' : a' (T + 1) = 0) :
    (∀ s ∈ range T, c (s + 1) = c' (s + 1)) ∧ ∀ s, s ≤ T → a (s + 1) = a' (s + 1) := by
  have hρ : 0 < G / R := div_pos hG hR
  have hc1 : c 1 = c' 1 := by
    have l1 := exog_lifetime_budget hR.ne' hbud
    have l2 := exog_lifetime_budget hR.ne' hbud'
    rw [ha1, haT] at l1
    rw [ha1', haT'] at l2
    have p1 := exog_consumption_profile hκ heul
    have p2 := exog_consumption_profile hκ heul'
    have hS : 0 < ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s :=
      Finset.sum_pos (fun s _ => mul_pos (exogTheta_pos hκ s) (pow_pos hρ s))
        (Finset.nonempty_range_iff.2 (by omega))
    have e1 : ∑ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s
        = ∑ s ∈ range T, y (s + 1) * (G / R) ^ s
          - c 1 * ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s hs => by rw [p1 s hs]; ring
    have e2 : ∑ s ∈ range T, (y (s + 1) - c' (s + 1)) * (G / R) ^ s
        = ∑ s ∈ range T, y (s + 1) * (G / R) ^ s
          - c' 1 * ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s hs => by rw [p2 s hs]; ring
    have : (c 1 - c' 1) * ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s = 0 := by
      have z1 : R * ((G / R) ^ T * 0 - 0) = 0 := by ring
      rw [z1] at l1 l2
      linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hS.ne'
  have hc : ∀ s ∈ range T, c (s + 1) = c' (s + 1) := by
    intro s hs
    rw [exog_consumption_profile hκ heul s hs, exog_consumption_profile hκ heul' s hs, hc1]
  refine ⟨hc, ?_⟩
  intro s hs
  induction s with
  | zero => simp [ha1, ha1']
  | succ s ih =>
    have h1 := hbud s (Finset.mem_range.2 (by omega))
    have h2 := hbud' s (Finset.mem_range.2 (by omega))
    have h3 := hc s (Finset.mem_range.2 (by omega))
    have h4 := ih (by omega)
    have : G * (a (s + 1 + 1) - a' (s + 1 + 1)) = 0 := by
      rw [h4] at h1
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hG.ne'
    · linarith

/-- HM, §10.5.3, p. 603: the exogenous-labour linear system has a solution: with
`c̃¹ = Σ_s y^{s+1}ρ^s / Σ_s θ_sρ^s`, `c̃^{s+1} = θ_s c̃¹`, `ã¹ = 0` and the budgets solved forward,
all budgets and Euler equations hold and `ã^{T+1} = 0`. -/
theorem exog_linear_system_exists {T : ℕ} (hT : 1 ≤ T) {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    {κ y : ℕ → ℝ} (hκ : ∀ s, 0 < κ s) :
    ∃ a c : ℕ → ℝ, a 1 = 0 ∧ a (T + 1) = 0 ∧
      (∀ s ∈ range T, c (s + 1) = y (s + 1) + R * a (s + 1) - G * a (s + 1 + 1)) ∧
      ∀ s ∈ range (T - 1), c (s + 1) = κ (s + 1) * c (s + 1 + 1) := by
  have hρ : 0 < G / R := div_pos hG hR
  set S := ∑ s ∈ range T, exogTheta κ s * (G / R) ^ s with hSdef
  have hS : 0 < S := Finset.sum_pos (fun s _ => mul_pos (exogTheta_pos hκ s) (pow_pos hρ s))
    (Finset.nonempty_range_iff.2 (by omega))
  set x := (∑ s ∈ range T, y (s + 1) * (G / R) ^ s) / S with hx
  let c : ℕ → ℝ := fun s => exogTheta κ (s - 1) * x
  let a : ℕ → ℝ := fun s => Nat.rec (motive := fun _ => ℝ) 0
    (fun m am => (y (m + 1) + R * am - c (m + 1)) / G) (s - 1)
  have ha1 : a 1 = 0 := rfl
  have hstep : ∀ s, a (s + 1 + 1) = (y (s + 1) + R * a (s + 1) - c (s + 1)) / G := fun s => rfl
  have hbud : ∀ s ∈ range T, c (s + 1) = y (s + 1) + R * a (s + 1) - G * a (s + 1 + 1) := by
    intro s _
    rw [hstep]
    field_simp
    ring
  refine ⟨a, c, ha1, ?_, hbud, ?_⟩
  · have l := exog_lifetime_budget hR.ne' hbud
    have e : ∑ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s = 0 := by
      have : ∑ s ∈ range T, (y (s + 1) - c (s + 1)) * (G / R) ^ s
          = ∑ s ∈ range T, y (s + 1) * (G / R) ^ s - x * S := by
        rw [hSdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by simp only [c, Nat.add_sub_cancel]; ring
      rw [this, hx]
      field_simp
      ring
    rw [e, ha1] at l
    have hpow : 0 < (G / R) ^ T := pow_pos hρ T
    have : (G / R) ^ T * a (T + 1) = 0 := by
      have := l.symm
      rw [sub_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hR.ne'
      · exact h
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpow.ne'
    · exact h
  · intro s _
    simp only [c, Nat.add_sub_cancel, exogTheta]
    have := (hκ (s + 1)).ne'
    field_simp

/-- HM, p. 603 (corrected): for `T = 70` the Euler equations of ages `s = 1, …, 69` number
`69`, matching the `69` unknowns `ã², …, ã⁷⁰`; the printed `1 + 73 = 74` equations do not. -/
theorem exog_equation_count :
    (Finset.Icc 1 69).card = 69 ∧ (Finset.Icc 2 70).card = 69 ∧ 1 + 73 ≠ 69 := by
  simp

end HM.OLGPerfectForesight

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# End-of-chapter Problems 10.1–10.8

Heer and Maußner (HM), Chapter 10 Problems, pp. 620–625: the analytic parts.

* Problem 10.1: Newton–Raphson on the shooting map `k¹(k⁶⁰) = 0`; a Newton step fixes `k⁶⁰` iff
  it is a root (`problem_10_1_newton_fixed_iff`).
* Problem 10.2: with earnings-related pensions `pen = εΣ_s l^s w/T^W + pen_min`,
  `∂pen/∂l^s = εw/T^W` (`problem_10_2_pension_deriv`), and the derivative of the worker's objective
  in `l^s` is `(1 − τ)wu_c − u_{1−l} + β^{T^W+1−s}(∂v^{T^W+1}/∂pen)εw/T^W`
  (`problem_10_2_objective_deriv`); it vanishes iff the printed first-order condition holds
  (`problem_10_2_foc`).
* Problem 10.4: constant real balances with money growth `μ` force inflation `π = μ`
  (`problem_10_4_inflation`), and for `u = (c^γm^{1−γ})^{1−η}/(1 − η)` the money demand condition
  is `u_m/u_c = ((1 − γ)/γ)(c/m)` (`problem_10_4_money_deriv`, `problem_10_4_mrs`).
* Problem 10.8 (Boppart–Krusell): for `u = ln c + ξ ln(1 − lc^{ψ/(1−ψ)})`, the partial derivatives
  (`problem_10_8_uc`, `problem_10_8_ul`, `problem_10_8_ull`, `problem_10_8_ulc`,
  `problem_10_8_ucc`);
  the intratemporal condition makes `c/(wl)` a function of `z = lc^{ψ/(1−ψ)}` alone
  (`problem_10_8_intratemporal`); on a balanced growth path with constant `z` and `c/(wl)`,
  gross growth satisfies `G_c = G_w^{1−ψ}`, `G_l = G_w^{−ψ}` (`problem_10_8_bgp`), so log growth
  rates are `g_c = (1 − ψ)g_w = 1.6%` and `g_l = −ψg_w = −0.4%` (`problem_10_8_rates`); and the
  Frisch elasticity is `((1 − z)² + ξaz(z + a − 1))/(z(1 − z − ξa(z + a)))`, `a = ψ/(1 − ψ)`,
  constant on the balanced growth path (`problem_10_8_frisch`).

Problems 10.3, 10.5, 10.6 and 10.7 are computational (see the source map).
-/

namespace HM.OLGPerfectForesight

open Real

/-- HM, Problem 10.1, p. 620: for the root problem `F(k⁶⁰) = k¹(k⁶⁰) = 0` with `F′(k) ≠ 0`, the
Newton–Raphson step `k − F(k)/F′(k)` fixes `k` iff `F(k) = 0`. -/
theorem problem_10_1_newton_fixed_iff {F : ℝ → ℝ} {d k : ℝ} (hd : d ≠ 0) :
    k - F k / d = k ↔ F k = 0 := by
  constructor
  · intro h
    have : F k / d = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hd
  · intro h
    rw [h, zero_div, sub_zero]

/-- HM, Problem 10.2, p. 620: with `pen = εΣ_{s=1}^{T^W} l^s w/T^W + pen_min`, the pension rises
with `l^s` at the rate `εw/T^W`. -/
theorem problem_10_2_pension_deriv {ε w TW pmin rest l : ℝ} :
    HasDerivAt (fun l' => ε * ((rest + l' * w) / TW) + pmin) (ε * w / TW) l := by
  have h := ((((hasDerivAt_id l).mul_const w).const_add rest).div_const TW).const_mul ε
    |>.add_const pmin
  refine h.congr_deriv ?_
  ring

/-- HM, Problem 10.2, p. 620: the worker's objective as a function of `l^s`, with consumption
`c = c₀ + Wl` from the budget (`W = (1 − τ)w`), the utility (10.2), and the discounted retirement
value `Bv(pen)` (`B = β^{T^W+1−s}`) of the pension `pen = p₀ + εwl/T^W`. Its derivative is
`Wu_c − u_{1−l} + Bv′(pen)εw/T^W`. -/
theorem problem_10_2_objective_deriv {γ η c0 W B ε w TW p0 l v' : ℝ} {v : ℝ → ℝ} (hη : η ≠ 1)
    (hc : 0 < c0 + W * l) (hl : l < 1) (hv : HasDerivAt v v' (p0 + ε * w * l / TW)) :
    HasDerivAt (fun l' => akUtil γ η (c0 + W * l') l' + B * v (p0 + ε * w * l' / TW))
      (W * ((c0 + W * l) ^ (-η) * (1 - l) ^ (γ * (1 - η)))
        - γ * ((c0 + W * l) ^ (1 - η) * (1 - l) ^ (γ * (1 - η) - 1))
        + B * (v' * (ε * w / TW))) l := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hx : (1 - l) ≠ 0 := (sub_pos.2 hl).ne'
  have hcl : HasDerivAt (fun l' => c0 + W * l') W l := by
    simpa using ((hasDerivAt_id l).const_mul W).const_add c0
  have h1 := hcl.rpow_const (p := 1 - η) (Or.inl hc.ne')
  have h2 := ((hasDerivAt_id l).const_sub 1).rpow_const (p := γ * (1 - η)) (Or.inl hx)
  have hu := ((h1.mul h2).sub_const 1).div_const (1 - η)
  have hp : HasDerivAt (fun l' => p0 + ε * w * l' / TW) (ε * w / TW) l := by
    have := (((hasDerivAt_id l).const_mul (ε * w)).div_const TW).const_add p0
    refine this.congr_deriv ?_
    ring
  have hvv := (hv.comp l hp).const_mul B
  have hsum := hu.add hvv
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hcl.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hc), Iio_mem_nhds hl]
      with l' hl1 hl2
    have h0 : 0 < c0 + W * l' := hl1
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id]
    rw [akUtil_eq h0.le (le_of_lt hl2)]
  · simp only [id]
    have he : (1 - η) - 1 = -η := by ring
    rw [he]
    field_simp
    ring

/-- HM, Problem 10.2, p. 620: the objective's derivative vanishes iff the printed first-order
condition `u_{1−l} = (1 − τ)wu_c + β^{T^W+1−s}(∂v^{T^W+1}/∂pen)εw/T^W` holds. -/
theorem problem_10_2_foc {W uc ul B vp ε w TW : ℝ} :
    W * uc - ul + B * (vp * (ε * w / TW)) = 0 ↔ ul = W * uc + B * vp * (ε * w / TW) := by
  constructor <;> intro h <;> linarith

/-- HM, Problem 10.4, p. 622: in a stationary equilibrium real balances `m = M/P` are constant;
with `M_{t+1} = (1 + μ)M_t` and `P_{t+1} = (1 + π)P_t` this forces `π = μ`. -/
theorem problem_10_4_inflation {M P μ infl : ℝ} (hM : M ≠ 0) (hP : P ≠ 0) (hπ : 1 + infl ≠ 0)
    (h : (1 + μ) * M / ((1 + infl) * P) = M / P) : infl = μ := by
  field_simp at h
  linarith

/-- HM, Problem 10.4, p. 621: for `u(c, m) = (c^γm^{1−γ})^{1−η}/(1 − η)` (the utility (10.44) with
`m` in place of `1 − l`), `u_m = (1 − γ)c^{γ(1−η)}m^{(1−γ)(1−η)−1}`. -/
theorem problem_10_4_money_deriv {γ η c m : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hm : 0 < m) :
    HasDerivAt (fun m' => cdUtil γ η c (1 - m'))
      ((1 - γ) * (c ^ (γ * (1 - η)) * m ^ ((1 - γ) * (1 - η) - 1))) m := by
  have hl : 1 - m < 1 := by linarith
  have h := (cdUtil_hasDerivAt_l (γ := γ) hη hc hl).comp m ((hasDerivAt_id m).const_sub 1)
  refine h.congr_deriv ?_
  simp only [sub_sub_cancel]
  ring_nf

/-- HM, Problem 10.4, p. 621: the money demand condition `u_m/u_c = ((1 − γ)/γ)(c/m)`. -/
theorem problem_10_4_mrs {γ η c m : ℝ} (hγ : γ ≠ 0) (hc : 0 < c) (hm : 0 < m) :
    (1 - γ) * (c ^ (γ * (1 - η)) * m ^ ((1 - γ) * (1 - η) - 1)) /
      (γ * (c ^ (γ * (1 - η) - 1) * m ^ ((1 - γ) * (1 - η)))) = (1 - γ) / γ * (c / m) := by
  have := eq_10_53a_ratio (η := η) hγ hc (by linarith : 1 - m < 1)
  rwa [sub_sub_cancel] at this

/-- HM, Problem 10.8, p. 625: the Boppart–Krusell utility `u(c, l) = ln c + ξ ln(1 − lc^a)` with
`a = ψ/(1 − ψ)`. -/
noncomputable def bkUtil (ξ a c l : ℝ) : ℝ := Real.log c + ξ * Real.log (1 - l * c ^ a)

/-- HM, Problem 10.8: `u_c = 1/c − ξlac^{a−1}/(1 − lc^a)`. -/
theorem problem_10_8_uc {ξ a c l : ℝ} (hc : 0 < c) (hX : 0 < 1 - l * c ^ a) :
    HasDerivAt (fun c' => bkUtil ξ a c' l)
      (1 / c + ξ * (-(l * (a * c ^ (a - 1))) / (1 - l * c ^ a))) c := by
  have hin := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hc.ne')).const_mul l).const_sub 1
  have h := (Real.hasDerivAt_log hc.ne').add ((hin.log hX.ne').const_mul ξ)
  refine h.congr_deriv ?_
  rw [one_div]

/-- HM, Problem 10.8: `u_l = −ξc^a/(1 − lc^a)`. -/
theorem problem_10_8_ul {ξ a c l : ℝ} (hX : 0 < 1 - l * c ^ a) :
    HasDerivAt (fun l' => bkUtil ξ a c l') (ξ * (-(c ^ a) / (1 - l * c ^ a))) l := by
  have hin := ((hasDerivAt_id l).mul_const (c ^ a)).const_sub 1
  have h := ((hin.log hX.ne').const_mul ξ).const_add (Real.log c)
  refine h.congr_deriv ?_
  simp only [id, one_mul]

/-- HM, Problem 10.8: `u_ll = −ξc^{2a}/(1 − lc^a)²`, the derivative of `u_l` in `l`. -/
theorem problem_10_8_ull {ξ a c l : ℝ} (hX : 0 < 1 - l * c ^ a) :
    HasDerivAt (fun l' => ξ * (-(c ^ a) / (1 - l' * c ^ a)))
      (-(ξ * (c ^ a) ^ 2 / (1 - l * c ^ a) ^ 2)) l := by
  have hin := ((hasDerivAt_id l).mul_const (c ^ a)).const_sub 1
  have h := ((hasDerivAt_const l (-(c ^ a))).div hin hX.ne').const_mul ξ
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- HM, Problem 10.8: the cross partial `u_lc = −ξac^{a−1}/(1 − lc^a)²`, the derivative of `u_l`
in `c`. -/
theorem problem_10_8_ulc {ξ a c l : ℝ} (hc : 0 < c) (hX : 0 < 1 - l * c ^ a) :
    HasDerivAt (fun c' => ξ * (-(c' ^ a) / (1 - l * c' ^ a)))
      (-(ξ * (a * c ^ (a - 1)) / (1 - l * c ^ a) ^ 2)) c := by
  have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl hc.ne')
  have hin := (hp.const_mul l).const_sub 1
  have h := (hp.neg.div hin hX.ne').const_mul ξ
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- HM, Problem 10.8: `u_cc`, the derivative of `u_c` in `c`:
`−1/c² − ξla((a − 1)c^{a−2}(1 − lc^a) + lac^{2(a−1)})/(1 − lc^a)²`. -/
theorem problem_10_8_ucc {ξ a c l : ℝ} (hc : 0 < c) (hX : 0 < 1 - l * c ^ a) :
    HasDerivAt (fun c' => 1 / c' + ξ * (-(l * (a * c' ^ (a - 1))) / (1 - l * c' ^ a)))
      (-1 / c ^ 2 - ξ * l * a * ((a - 1) * c ^ (a - 1 - 1) * (1 - l * c ^ a)
        + l * a * (c ^ (a - 1)) ^ 2) / (1 - l * c ^ a) ^ 2) c := by
  have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl hc.ne')
  have hp1 := Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hc.ne')
  have hin := (hp.const_mul l).const_sub 1
  have hnum := (hp1.const_mul a).const_mul l |>.neg
  have h := (hasDerivAt_inv hc.ne').add ((hnum.div hin hX.ne').const_mul ξ)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with c'
    simp only [Pi.add_apply, Pi.neg_apply, Pi.div_apply, one_div]
  · simp only [Pi.neg_apply]
    field_simp
    ring

/-- HM, Problem 10.8: the intratemporal condition `−u_l/u_c = w`, written with `P = c^a`,
`c^{a−1} = P/c` and `z = lP`, gives `c/(wl) = (1 − (1 + ξa)z)/(ξz)`; on a balanced growth path
with constant `z` the ratio `c/(wl)` is therefore constant. -/
theorem problem_10_8_intratemporal {ξ a c l w P : ℝ} (hc : 0 < c) (hl : 0 < l) (hP : 0 < P)
    (hξ : ξ ≠ 0) (hX : 0 < 1 - l * P) (hw : w ≠ 0)
    (h : -(ξ * (-P / (1 - l * P))) = w * (1 / c + ξ * (-(l * (a * (P / c))) / (1 - l * P)))) :
    c / (w * l) = (1 - (1 + ξ * a) * (l * P)) / (ξ * (l * P)) := by
  have hX' : (1 - l * P) ≠ 0 := hX.ne'
  have hX'' : (1 - P * l) ≠ 0 := by rw [mul_comm]; exact hX'
  have key : ξ * P * c = w * (1 - l * P - ξ * a * (l * P)) := by
    rw [show ξ * P * c = (-(ξ * (-P / (1 - l * P)))) * (c * (1 - l * P)) by field_simp, h]
    field_simp
    ring
  rw [div_eq_div_iff (mul_ne_zero hw hl.ne') (mul_ne_zero hξ (mul_pos hl hP).ne')]
  linear_combination l * key

/-- HM, Problem 10.8, p. 625: on a balanced growth path `z = lc^a` and `c/(wl)` are constant, so
the gross growth factors satisfy `G_l G_c^a = 1` and `G_c = G_w G_l`; then
`G_c^{1+a} = G_w`, i.e. with `a = ψ/(1 − ψ)`, `G_c = G_w^{1−ψ}` and `G_l = G_w^{−ψ}`. -/
theorem problem_10_8_bgp {ψ Gc Gl Gw : ℝ} (hψ : ψ < 1) (hc : 0 < Gc) (hl : 0 < Gl) (hw : 0 < Gw)
    (hz : Gl * Gc ^ (ψ / (1 - ψ)) = 1) (hr : Gc = Gw * Gl) :
    Gc = Gw ^ (1 - ψ) ∧ Gl = Gw ^ (-ψ) := by
  have h1 : (1 - ψ) ≠ 0 := (sub_pos.2 hψ).ne'
  have hGl : Gl = (Gc ^ (ψ / (1 - ψ)))⁻¹ := by
    exact eq_inv_of_mul_eq_one_left hz
  have hGw : Gw = Gc ^ (1 / (1 - ψ)) := by
    have : Gw = Gc / Gl := by rw [hr]; field_simp
    have e : 1 + ψ / (1 - ψ) = 1 / (1 - ψ) := by rw [one_add_div h1, sub_add_cancel]
    rw [this, hGl, div_inv_eq_mul, ← e, Real.rpow_add hc, Real.rpow_one]
  have hc' : Gc = Gw ^ (1 - ψ) := by
    rw [hGw, ← Real.rpow_mul hc.le, one_div, inv_mul_cancel₀ h1, Real.rpow_one]
  refine ⟨hc', ?_⟩
  rw [hGl, hc', ← Real.rpow_mul hw.le, ← Real.rpow_neg hw.le]
  congr 1
  field_simp

/-- HM, Problem 10.8, p. 625: in log growth rates the balanced growth path has
`g_l + ag_c = 0` and `g_c = g_w + g_l`, hence `g_c = (1 − ψ)g_w` and `g_l = −ψg_w`; with
`ψ = 0.2` and `g_w = 2%`, `g_c = 1.6%` and `g_l = −0.4%`. -/
theorem problem_10_8_rates {ψ gc gl gw : ℝ} (hψ : ψ < 1) (hz : gl + ψ / (1 - ψ) * gc = 0)
    (hr : gc = gw + gl) : gc = (1 - ψ) * gw ∧ gl = -ψ * gw ∧
      (ψ = 0.2 → gw = 0.02 → gc = 0.016 ∧ gl = -0.004) := by
  have h1 : (1 - ψ) ≠ 0 := (sub_pos.2 hψ).ne'
  have hgc : gc = (1 - ψ) * gw := by
    field_simp at hz
    nlinarith
  have hgl : gl = -ψ * gw := by rw [hgc] at hr; linarith
  refine ⟨hgc, hgl, ?_⟩
  intro hp hg
  rw [hgc, hgl, hp, hg]
  norm_num

/-- HM, Problem 10.8, p. 625 ("What is the value of the Frisch labor supply elasticity?"): with
the partial derivatives of `problem_10_8_ul`–`problem_10_8_ucc` written with `P = c^a`
(`c^{a−1} = P/c`, `c^{a−2} = P/c²`) and `z = lP`, the Frisch elasticity is
`((1 − z)² + ξaz(z + a − 1))/(z(1 − z − ξa(z + a)))`; it depends on `z` only, so it is constant
on a balanced growth path. For `ψ = 0` (`a = 0`) it is `(1 − l)/l`. -/
theorem problem_10_8_frisch {ξ a c l P : ℝ} (hc : 0 < c) (hl : 0 < l) (hP : 0 < P)
    (hX : 0 < 1 - l * P) (hξ : 0 < ξ)
    (hD1 : 1 - l * P - ξ * a * (l * P + a) ≠ 0) :
    frischElasticity l (ξ * (-P / (1 - l * P)))
      (-1 / c ^ 2 - ξ * l * a * ((a - 1) * (P / c ^ 2) * (1 - l * P) + l * a * (P / c) ^ 2)
        / (1 - l * P) ^ 2)
      (-(ξ * (a * (P / c)) / (1 - l * P) ^ 2)) (-(ξ * P ^ 2 / (1 - l * P) ^ 2))
      = ((1 - l * P) ^ 2 + ξ * a * (l * P) * (l * P + a - 1))
        / (l * P * (1 - l * P - ξ * a * (l * P + a))) := by
  unfold frischElasticity
  have hX' := hX.ne'
  have hucc : -1 / c ^ 2 - ξ * l * a * ((a - 1) * (P / c ^ 2) * (1 - l * P) + l * a * (P / c) ^ 2)
      / (1 - l * P) ^ 2 = -((1 - l * P) ^ 2 + ξ * a * (l * P) * (l * P + a - 1))
        / (c ^ 2 * (1 - l * P) ^ 2) := by
    field_simp
    ring
  have hden : (-((1 - l * P) ^ 2 + ξ * a * (l * P) * (l * P + a - 1)) / (c ^ 2 * (1 - l * P) ^ 2))
      * (-(ξ * P ^ 2 / (1 - l * P) ^ 2)) - (-(ξ * (a * (P / c)) / (1 - l * P) ^ 2)) ^ 2
      = ξ * P ^ 2 * (1 - l * P) * (1 - l * P - ξ * a * (l * P + a))
        / (c ^ 2 * (1 - l * P) ^ 4) := by
    field_simp
    ring
  rw [hucc, hden]
  generalize 1 - l * P = X at *
  generalize X ^ 2 + ξ * a * (l * P) * (l * P + a - 1) = N
  generalize X - ξ * a * (l * P + a) = D at *
  have hξ' := hξ.ne'
  have hP' := hP.ne'
  have hl' := hl.ne'
  have hc' := hc.ne'
  field_simp

/-- The bridging identities used in `problem_10_8_frisch`: `c^{a−1} = c^a/c` and
`c^{a−1−1} = c^a/c²`. -/
theorem problem_10_8_powers {a c : ℝ} (hc : 0 < c) :
    c ^ (a - 1) = c ^ a / c ∧ c ^ (a - 1 - 1) = c ^ a / c ^ 2 := by
  refine ⟨Real.rpow_sub_one hc.ne' a, ?_⟩
  rw [Real.rpow_sub_one hc.ne', Real.rpow_sub_one hc.ne']
  field_simp

end HM.OLGPerfectForesight

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Transition paths

Heer and Maußner (HM), §10.4, pp. 579–589, and §10.5.3, pp. 598–609.

Algorithms 10.4.1 and 10.5.1 guess a path `x = {(K_t, L_t, …)}_{t=1}^{t_c}`, compute the households'
responses and aggregate them to `Φ(x) = x*`, and solve `g(x) = Φ(x) − x = 0` (p. 587, p. 608).
Proved, for any response map `Φ`:

* the equilibrium paths are exactly the roots of `g` (`transition_root_iff_fixed`);
* the linear update `x ↦ φx + (1 − φ)Φ(x)` (`φ = 0.8` on p. 586, `ψ = 0.9` on p. 609) has the
  same fixed points for `φ ≠ 1` (`transition_linear_update_fixed_iff`);
* the Newton update (15.13) on `g` has exactly the roots of `g` as fixed points where the Jacobian
  is invertible (`transition_newton_fixed_iff`, using `HM.NonlinearEquations.newtonMap`);
* Broyden's update satisfies the secant condition along the step (`transition_broyden_secant`,
  from `HM.NonlinearEquations.eq_15_14`);
* the initial Jacobian `I_{300} ⊗ J_ss` of p. 608 (and Ludwig's diagonal initialisation of p. 588)
  is block diagonal across periods (`transition_kronecker_block_diagonal`) and inverts blockwise,
  `(I ⊗ J_ss)^{−1} = I ⊗ J_ss^{−1}` (`transition_kronecker_inverse`);
* an unexpected policy change at `t = 1` leaves `K_1 = K_0`: every cohort's `k^s_1` was chosen at
  `t = 0` under the old steady-state policy (p. 587, `transition_unexpected_K1`).

Departure (p. 584): the first guess `(K⁰₂₀, K⁰₂₁, …) = (0.663, 0.667, …)` should read
`(0.0663, 0.0667, …)`; the linear interpolation between `K₀ = 0.0590` and `K₂₁ = 0.0667` gives
`K₂₀ ∈ (0.0663, 0.0664)` (`transition_initial_guess`).
-/

namespace HM.OLGPerfectForesight

open Matrix
open scoped Kronecker

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- HM, Algorithm 10.4.1, Step 5, and p. 587: the transition residual `g(x) = Φ(x) − x`, where
`Φ(x)` aggregates the household responses to the guessed path `x`. -/
def transGap {X : Type*} [AddCommGroup X] (Φ : X → X) (x : X) : X := Φ x - x

/-- HM, p. 587: a path is an equilibrium (`Φ(x) = x`) iff it solves `g(x) = 0`. -/
theorem transition_root_iff_fixed {X : Type*} [AddCommGroup X] (Φ : X → X) (x : X) :
    transGap Φ x = 0 ↔ Φ x = x := sub_eq_zero

/-- HM, p. 586: the linear update `x ↦ φx + (1 − φ)Φ(x)`. -/
def transLinearUpdate (φ : ℝ) (Φ : E → E) (x : E) : E := φ • x + (1 - φ) • Φ x

/-- HM, p. 586 and p. 609: for `φ ≠ 1` the fixed points of the linear update are the
equilibrium paths. -/
theorem transition_linear_update_fixed_iff {φ : ℝ} (hφ : φ ≠ 1) (Φ : E → E) (x : E) :
    transLinearUpdate φ Φ x = x ↔ Φ x = x := by
  unfold transLinearUpdate
  have h1 : (1 - φ) ≠ 0 := sub_ne_zero.2 (Ne.symm hφ)
  constructor
  · intro h
    have : (1 - φ) • (Φ x - x) = 0 := by
      rw [smul_sub]
      have e : x = φ • x + (1 - φ) • x := by rw [← add_smul]; simp
      calc (1 - φ) • Φ x - (1 - φ) • x
          = (φ • x + (1 - φ) • Φ x) - (φ • x + (1 - φ) • x) := by abel
        _ = 0 := by rw [h, ← e, sub_self]
    rcases smul_eq_zero.1 this with h2 | h2
    · exact absurd h2 h1
    · exact sub_eq_zero.1 h2
  · intro h
    rw [h, ← add_smul]
    simp

/-- HM, p. 587 and (15.13): where the Jacobian `J(x)` of `g` is invertible, the Newton update
`x − J(x)^{−1}g(x)` fixes `x` iff `g(x) = 0`. -/
theorem transition_newton_fixed_iff {g : E → E} {J : E → E →L[ℝ] E} {x : E}
    (hJ : (J x).IsInvertible) : HM.NonlinearEquations.newtonMap g J x = x ↔ g x = 0 := by
  unfold HM.NonlinearEquations.newtonMap
  obtain ⟨e, he⟩ := hJ
  rw [← he, ContinuousLinearMap.inverse_equiv]
  constructor
  · intro h
    have h0 : e.symm (g x) = 0 := sub_eq_self.1 h
    have : g x = e (e.symm (g x)) := (e.apply_symm_apply _).symm
    rw [this, h0, map_zero]
  · intro h
    rw [h, map_zero, sub_zero]

/-- HM, pp. 588 and 608 (Broyden's update, §15.3.2): the updated Jacobian approximation maps the
step `w = x^{i+1} − x^i` to the observed change `y = g(x^{i+1}) − g(x^i)`. -/
theorem transition_broyden_secant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {x x' : Fin n → ℝ}
    (hw : x' - x ≠ 0) (g : (Fin n → ℝ) → Fin n → ℝ) :
    HM.NonlinearEquations.broydenUpdate A (x' - x) (g x' - g x) *ᵥ (x' - x) = g x' - g x :=
  HM.NonlinearEquations.eq_15_14 A hw _

/-- HM, p. 608 (and p. 588): the initial Jacobian `I_m ⊗ J_ss` (periods `t` × variables) is block
diagonal: the guess for period `t′` has no effect on the residual of period `t ≠ t′`, and within a
period it is the steady-state Jacobian. -/
theorem transition_kronecker_block_diagonal {m k : ℕ} (Jss : Matrix (Fin k) (Fin k) ℝ)
    (t t' : Fin m) (i j : Fin k) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Jss) (t, i) (t', j) = if t = t' then Jss i j else 0 := by
  rw [kronecker_apply, one_apply]
  split_ifs <;> simp

/-- HM, p. 608: the Kronecker initial Jacobian inverts blockwise,
`(I_m ⊗ J_ss)^{−1} = I_m ⊗ J_ss^{−1}`, so the first Broyden step needs only the inverse of the
`5 × 5` steady-state Jacobian. -/
theorem transition_kronecker_inverse {m k : ℕ} (Jss : Matrix (Fin k) (Fin k) ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Jss)⁻¹ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Jss⁻¹ := by
  rw [inv_kronecker, inv_one]

/-- HM, p. 587: an unexpected policy change at `t = 1`. In the old steady state `k̄¹ = 0` and the
old policy maps `k̄^s ↦ k̄^{s+1}`; at `t = 1` newborns hold `k¹₁ = 0` and every other cohort holds
what it chose at `t = 0` from `k̄^s` under the old policy. Then `Σ_s k^s_1 = Σ_s k̄^s`, so
`K_1 = K_0 = K̄`. -/
theorem transition_unexpected_K1 {T : ℕ} {kbar k1 : ℕ → ℝ} {pol : ℕ → ℝ → ℝ} (hbar1 : kbar 1 = 0)
    (hpol : ∀ s, pol s (kbar s) = kbar (s + 1)) (hk11 : k1 1 = 0)
    (hk1 : ∀ s, k1 (s + 1 + 1) = pol (s + 1) (kbar (s + 1))) :
    ∑ s ∈ Finset.range T, k1 (s + 1) = ∑ s ∈ Finset.range T, kbar (s + 1) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s with _ | s
  · rw [hk11, hbar1]
  · rw [hk1, hpol]

/-- HM, p. 584 (corrected): linear interpolation `K_t = K₀ + (t/21)(K₂₁ − K₀)` between the old
steady state `K₀ = 0.0590` and the new one `K₂₁ = 0.0667` (p. 582) gives
`K₂₀ ∈ (0.0663, 0.0664)`: the printed `0.663` is off by a factor of ten. -/
theorem transition_initial_guess :
    (0.0663 : ℝ) < 0.0590 + 20 / 21 * (0.0667 - 0.0590) ∧
      (0.0590 : ℝ) + 20 / 21 * (0.0667 - 0.0590) < 0.0664 := by
  norm_num

/-- HM, pp. 579, 590 and footnote 48, p. 608: the transition unknowns number `2 × 20 = 40` in
Example 10.4.1 and `5 × 300 = 1500` in §10.5; the oldest household alive in period 1 of the
70-period model is born in `t = −68`. -/
theorem transition_dimensions :
    Fintype.card (Fin 20 × Fin 2) = 40 ∧ Fintype.card (Fin 300 × Fin 5) = 1500 ∧
      (-68 : ℤ) + 70 - 1 = 1 := by
  simp

end HM.OLGPerfectForesight

set_option linter.style.longLine false
#print axioms HM.OLGPerfectForesight.akUtil
#print axioms HM.OLGPerfectForesight.akUtil_eq
#print axioms HM.OLGPerfectForesight.akUtil_hasDerivAt_c
#print axioms HM.OLGPerfectForesight.akUtil_hasDerivAt_l
#print axioms HM.OLGPerfectForesight.eq_10_7a_ratio
#print axioms HM.OLGPerfectForesight.eq_10_7a
#print axioms HM.OLGPerfectForesight.eq_10_7b
#print axioms HM.OLGPerfectForesight.swansonRRA
#print axioms HM.OLGPerfectForesight.akUtil_partials_c
#print axioms HM.OLGPerfectForesight.akUtil_rra
#print axioms HM.OLGPerfectForesight.akUtil_swanson_lambda
#print axioms HM.OLGPerfectForesight.akUtil_hasDerivAt_cc
#print axioms HM.OLGPerfectForesight.akUtil_hasDerivAt_cl
#print axioms HM.OLGPerfectForesight.cdUtil
#print axioms HM.OLGPerfectForesight.cdUtil_eq
#print axioms HM.OLGPerfectForesight.cdUtil_hasDerivAt_c
#print axioms HM.OLGPerfectForesight.cdUtil_hasDerivAt_l
#print axioms HM.OLGPerfectForesight.eq_10_53a_ratio
#print axioms HM.OLGPerfectForesight.frischElasticity
#print axioms HM.OLGPerfectForesight.frisch_linear_system
#print axioms HM.OLGPerfectForesight.fn41_frisch
#print axioms HM.OLGPerfectForesight.fn41_value
#print axioms HM.OLGPerfectForesight.tuUtil
#print axioms HM.OLGPerfectForesight.tuUtilLog
#print axioms HM.OLGPerfectForesight.tuUtil_hasDerivAt_c
#print axioms HM.OLGPerfectForesight.tuUtil_hasDerivAt_l
#print axioms HM.OLGPerfectForesight.tuUtilLog_hasDerivAt_c
#print axioms HM.OLGPerfectForesight.tuUtilLog_hasDerivAt_l
#print axioms HM.OLGPerfectForesight.cdOutput
#print axioms HM.OLGPerfectForesight.cdWage
#print axioms HM.OLGPerfectForesight.cdRate
#print axioms HM.OLGPerfectForesight.eq_10_9a
#print axioms HM.OLGPerfectForesight.eq_10_9b
#print axioms HM.OLGPerfectForesight.elem_euler_theorem
#print axioms HM.OLGPerfectForesight.fn52_rate_ratio
#print axioms HM.OLGPerfectForesight.fn52_wage_ratio
#print axioms HM.OLGPerfectForesight.fn52_rate_strictAnti
#print axioms HM.OLGPerfectForesight.fn52_wage_strictMono
#print axioms HM.OLGPerfectForesight.eq_10_10_tax_closed_form
#print axioms HM.OLGPerfectForesight.elem_tax_benchmark
#print axioms HM.OLGPerfectForesight.elem_tax_six_period_new
#print axioms HM.OLGPerfectForesight.elemIncome
#print axioms HM.OLGPerfectForesight.elem_income_sum
#print axioms HM.OLGPerfectForesight.eq_10_13_walras
#print axioms HM.OLGPerfectForesight.elem_history_count
#print axioms HM.OLGPerfectForesight.eq_10_14a_income
#print axioms HM.OLGPerfectForesight.euler_power_iff
#print axioms HM.OLGPerfectForesight.eq_10_16_power
#print axioms HM.OLGPerfectForesight.eq_10_14b_power
#print axioms HM.OLGPerfectForesight.eq_10_15_power
#print axioms HM.OLGPerfectForesight.euler_forward_unique
#print axioms HM.OLGPerfectForesight.shootC
#print axioms HM.OLGPerfectForesight.shootK
#print axioms HM.OLGPerfectForesight.shooting_backward_unique
#print axioms HM.OLGPerfectForesight.shooting_backward_spec
#print axioms HM.OLGPerfectForesight.shooting_steady_state_iff
#print axioms HM.OLGPerfectForesight.shooting_continuous
#print axioms HM.OLGPerfectForesight.shooting_root_exists
#print axioms HM.OLGPerfectForesight.shooting_forward_determined
#print axioms HM.OLGPerfectForesight.shooting_forward_endogenous
#print axioms HM.OLGPerfectForesight.policy_closed_form
#print axioms HM.OLGPerfectForesight.bwdValue
#print axioms HM.OLGPerfectForesight.pathValue
#print axioms HM.OLGPerfectForesight.backward_induction_upper
#print axioms HM.OLGPerfectForesight.backward_induction_attained
#print axioms HM.OLGPerfectForesight.policy_xi_inv
#print axioms HM.OLGPerfectForesight.policy_storage_count
#print axioms HM.OLGPerfectForesight.policy_speed_ratio
#print axioms HM.OLGPerfectForesight.eq_10_18
#print axioms HM.OLGPerfectForesight.ageWeight
#print axioms HM.OLGPerfectForesight.ageShare
#print axioms HM.OLGPerfectForesight.ageWeight_closed_form
#print axioms HM.OLGPerfectForesight.ageWeight_pos
#print axioms HM.OLGPerfectForesight.ageShare_sum
#print axioms HM.OLGPerfectForesight.ageShare_recursion
#print axioms HM.OLGPerfectForesight.eq_10_17
#print axioms HM.OLGPerfectForesight.fn22_cohort_growth
#print axioms HM.OLGPerfectForesight.fn22_population_growth
#print axioms HM.OLGPerfectForesight.eq_10_54_cohort
#print axioms HM.OLGPerfectForesight.eq_10_54_growth_after_lifetime
#print axioms HM.OLGPerfectForesight.demog_two_generation_example
#print axioms HM.OLGPerfectForesight.item9Next
#print axioms HM.OLGPerfectForesight.item9_mass_one
#print axioms HM.OLGPerfectForesight.item9_inverse_form
#print axioms HM.OLGPerfectForesight.demog_workers_per_retiree
#print axioms HM.OLGPerfectForesight.eq_10_23_no_arbitrage
#print axioms HM.OLGPerfectForesight.eq_10_23_portfolio_indeterminate
#print axioms HM.OLGPerfectForesight.eq_10_34a
#print axioms HM.OLGPerfectForesight.eq_10_34b
#print axioms HM.OLGPerfectForesight.eq_10_36
#print axioms HM.OLGPerfectForesight.eq_10_37a
#print axioms HM.OLGPerfectForesight.eq_10_37b
#print axioms HM.OLGPerfectForesight.eq_10_37cd
#print axioms HM.OLGPerfectForesight.eq_10_38
#print axioms HM.OLGPerfectForesight.eq_10_40
#print axioms HM.OLGPerfectForesight.eq_10_39
#print axioms HM.OLGPerfectForesight.eq_10_41c
#print axioms HM.OLGPerfectForesight.eq_10_41e
#print axioms HM.OLGPerfectForesight.eq_10_41d
#print axioms HM.OLGPerfectForesight.eq_10_41d_printed_iff
#print axioms HM.OLGPerfectForesight.eq_10_41d_printed_counterexample
#print axioms HM.OLGPerfectForesight.laffer_s_transfers
#print axioms HM.OLGPerfectForesight.laffer_retiree_consumption_falls_iff
#print axioms HM.OLGPerfectForesight.laffer_printed_criterion_vacuous
#print axioms HM.OLGPerfectForesight.laffer_initial_K_counterexample
#print axioms HM.OLGPerfectForesight.appendix_10_income_sum
#print axioms HM.OLGPerfectForesight.appendix_10_aggregate_identity
#print axioms HM.OLGPerfectForesight.appendix_10_next_assets
#print axioms HM.OLGPerfectForesight.appendix_10_bequests
#print axioms HM.OLGPerfectForesight.eq_10_29_stationary
#print axioms HM.OLGPerfectForesight.eq_10_53b_linear
#print axioms HM.OLGPerfectForesight.exog_flat_consumption
#print axioms HM.OLGPerfectForesight.exog_flat_consumption_no_growth
#print axioms HM.OLGPerfectForesight.exog_lifetime_budget
#print axioms HM.OLGPerfectForesight.exogTheta
#print axioms HM.OLGPerfectForesight.exogTheta_pos
#print axioms HM.OLGPerfectForesight.exog_consumption_profile
#print axioms HM.OLGPerfectForesight.exog_linear_system_unique
#print axioms HM.OLGPerfectForesight.exog_linear_system_exists
#print axioms HM.OLGPerfectForesight.exog_equation_count
#print axioms HM.OLGPerfectForesight.problem_10_1_newton_fixed_iff
#print axioms HM.OLGPerfectForesight.problem_10_2_pension_deriv
#print axioms HM.OLGPerfectForesight.problem_10_2_objective_deriv
#print axioms HM.OLGPerfectForesight.problem_10_2_foc
#print axioms HM.OLGPerfectForesight.problem_10_4_inflation
#print axioms HM.OLGPerfectForesight.problem_10_4_money_deriv
#print axioms HM.OLGPerfectForesight.problem_10_4_mrs
#print axioms HM.OLGPerfectForesight.bkUtil
#print axioms HM.OLGPerfectForesight.problem_10_8_uc
#print axioms HM.OLGPerfectForesight.problem_10_8_ul
#print axioms HM.OLGPerfectForesight.problem_10_8_ull
#print axioms HM.OLGPerfectForesight.problem_10_8_ulc
#print axioms HM.OLGPerfectForesight.problem_10_8_ucc
#print axioms HM.OLGPerfectForesight.problem_10_8_intratemporal
#print axioms HM.OLGPerfectForesight.problem_10_8_bgp
#print axioms HM.OLGPerfectForesight.problem_10_8_rates
#print axioms HM.OLGPerfectForesight.problem_10_8_frisch
#print axioms HM.OLGPerfectForesight.problem_10_8_powers
#print axioms HM.OLGPerfectForesight.transGap
#print axioms HM.OLGPerfectForesight.transition_root_iff_fixed
#print axioms HM.OLGPerfectForesight.transLinearUpdate
#print axioms HM.OLGPerfectForesight.transition_linear_update_fixed_iff
#print axioms HM.OLGPerfectForesight.transition_newton_fixed_iff
#print axioms HM.OLGPerfectForesight.transition_broyden_secant
#print axioms HM.OLGPerfectForesight.transition_kronecker_block_diagonal
#print axioms HM.OLGPerfectForesight.transition_kronecker_inverse
#print axioms HM.OLGPerfectForesight.transition_unexpected_K1
#print axioms HM.OLGPerfectForesight.transition_initial_guess
#print axioms HM.OLGPerfectForesight.transition_dimensions
