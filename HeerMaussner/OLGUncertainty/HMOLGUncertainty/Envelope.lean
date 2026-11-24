/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMOLGUncertainty.Household
import HMOLGUncertainty.Earnings
import IncompleteMarkets.SLPEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-order conditions and the envelope theorem (Appendix A.12)

Heer and Maußner (HM), Appendix A.12, (A.12.1)–(A.12.3), pp. 718–719, with (11.36), p. 650, and
(11.38), p. 665. The stationary problem of the `s`-year-old (A.12.1a) maximises
`u(c̃, 1 − l) + β̃φ^sV(ã′, x̃′)` over `(c̃, l)` where `V(ã′, x̃′) = E_{z̃}ṽ(z̃′)` is the expected
continuation value, `ã′ = (Wl + Rã + t̃r − (1 + τ^c)c̃)/(1 + g_A)` (A.12.1b) with
`W = (1 − τ^l − τ^p)ȳ^seθw`, `R = 1 + (1 − τ^k)(r − δ)`, and
`x̃′ = ((s − 1)x̃ + El)/((1 + g_A)s)` (A.12.1d) with `E = ȳ^seθw`.

**Differentiability.** The book differentiates `ṽ` without justification (and under a
borrowing limit and the earnings-indexed pension, concavity of `ṽ` is not automatic). Here the
first-order conditions assume that `V` is (Fréchet) differentiable at the chosen `(ã′, x̃′)`, and
the envelope step assumes either differentiability of the value function at `ã`
(`appendix_12_envelope`) or its concavity, in which case differentiability follows from
Benveniste and Scheinkman (Miao's `Miao.IncompleteMarkets.theorem_4_10`,
`appendix_12_envelope_concave`). The hypotheses have proved instances:
* the last-period value `ṽ^T(ã) = u((p̃en + Rã + t̃r)/(1 + τ^c), 1)` is differentiable with the
  envelope derivative `u_cR/(1 + τ^c)` (`appendix_12_envelope_terminal`);
* for the retiree at `T − 1` with this continuation (`γ = 1/2`, `η = 3`, unit prices) the
  consumption choice `c̃ = 1` is an interior maximum and the continuation is differentiable
  (`appendix_12_instance_retiree`), so the Euler equation holds there;
* in the earnings-indexed case the continuation of a worker entering retirement,
  `(ã′, x̃′) ↦ u((p̃en(x̃′) + Rã′ + t̃r)/(1 + τ^c), 1)` with the Huggett–Ventura schedule (11.26),
  is differentiable at every `x̃′` inside a bracket (`appendix_12_instance_pension`).

Results: `appendix_12_foc_c` (A.12.2), `appendix_12_foc_l` (A.12.3), `appendix_12_envelope`
(the envelope condition), `eq_11_36` (the Euler equation and residual (11.36)), `eq_11_38`
(the labour condition with the pension term) and `appendix_12_static_labour` (the lump-sum
case, (11.34)).
-/

namespace HM.OLGUncertainty

open Filter Topology HM.OLGPerfectForesight

/-- The parameters of the stationary problem (A.12.1): utility `γ, η`, the discount factor
`β̃` (`bt`), survival `φ^s`, the gross return `R = 1 + (1 − τ^k)(r − δ)`, transfers `t̃r`, the
consumption tax `τ^c`, growth `g_A`, the net wage rate `W = (1 − τ^l − τ^p)ȳ^seθw`, the gross
wage rate `E = ȳ^seθw` and age `s`. -/
structure A12Data where
  γ : ℝ
  η : ℝ
  bt : ℝ
  φ : ℝ
  R : ℝ
  tr : ℝ
  τc : ℝ
  g : ℝ
  W : ℝ
  E : ℝ
  s : ℝ

namespace A12Data

variable (P : A12Data)

/-- HM, (A.12.1b), p. 718: next-period assets `ã′ = (Wl + Rã + t̃r − (1 + τ^c)c̃)/(1 + g_A)`. -/
noncomputable def nextA (a c l : ℝ) : ℝ := (P.W * l + P.R * a + P.tr - (1 + P.τc) * c) / (1 + P.g)

/-- HM, (A.12.1d), p. 718: next-period accumulated earnings
`x̃′ = ((s − 1)x̃ + El)/((1 + g_A)s)`. -/
noncomputable def nextX (x l : ℝ) : ℝ := ((P.s - 1) * x + P.E * l) / ((1 + P.g) * P.s)

/-- HM, (A.12.1a), p. 718: the right-hand side of the Bellman equation,
`u(c̃, 1 − l) + β̃φ^sV(ã′, x̃′)`. -/
noncomputable def rhs (V : ℝ → ℝ → ℝ) (a x c l : ℝ) : ℝ :=
  cdUtil P.γ P.η c l + P.bt * P.φ * V (P.nextA a c l) (P.nextX x l)

end A12Data

/-- A continuous linear functional on `ℝ × ℝ` in terms of its partial derivatives. -/
theorem a12_linear_apply (L : ℝ × ℝ →L[ℝ] ℝ) (v1 v2 : ℝ) :
    L (v1, v2) = v1 * L (1, 0) + v2 * L (0, 1) := by
  have : ((v1, v2) : ℝ × ℝ) = v1 • ((1 : ℝ), (0 : ℝ)) + v2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **HM, (A.12.2), p. 718.** At an interior optimum `(c̃, l)` (a local maximum in `c̃`) with
`c̃ > 0`, `l < 1`, if the continuation `V` is differentiable at `(ã′, x̃′)` with partial
derivative `V_a = L(1, 0)` in `ã′`, then `0 = u_c − β̃φ^sV_a(1 + τ^c)/(1 + g_A)`, where
`u_c = γc̃^{γ(1−η)−1}(1 − l)^{(1−γ)(1−η)}`. -/
theorem appendix_12_foc_c (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {a x c l : ℝ}
    (hη : P.η ≠ 1) (hc : 0 < c) (hl : l < 1)
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l))
    (hmax : IsLocalMax (fun c => P.rhs V a x c l) c) :
    0 = P.γ * (c ^ (P.γ * (1 - P.η) - 1) * (1 - l) ^ ((1 - P.γ) * (1 - P.η)))
      - P.bt * P.φ * L (1, 0) * (1 + P.τc) / (1 + P.g) := by
  have hcurve : HasDerivAt (fun c => (P.nextA a c l, P.nextX x l))
      (-(1 + P.τc) / (1 + P.g), 0) c := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have := (((hasDerivAt_id c).const_mul (1 + P.τc)).const_sub
      (P.W * l + P.R * a + P.tr)).div_const (1 + P.g)
    simpa [A12Data.nextA, neg_div] using this
  have hcomp := hV.comp_hasDerivAt c hcurve
  have hd : HasDerivAt (fun c => P.rhs V a x c l)
      (P.γ * (c ^ (P.γ * (1 - P.η) - 1) * (1 - l) ^ ((1 - P.γ) * (1 - P.η)))
        + P.bt * P.φ * L (-(1 + P.τc) / (1 + P.g), 0)) c :=
    (cdUtil_hasDerivAt_c hη hc hl).add (hcomp.const_mul (P.bt * P.φ))
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [a12_linear_apply] at h0
  linear_combination -h0

/-- **HM, (A.12.3), p. 718.** At an interior optimum (a local maximum in `l`), with `V`
differentiable at `(ã′, x̃′)` with partials `V_a = L(1, 0)`, `V_x = L(0, 1)`:
`0 = −u_{1−l} + β̃φ^sV_aW/(1 + g_A) + β̃φ^sV_xE/((1 + g_A)s)`, where
`u_{1−l} = (1 − γ)c̃^{γ(1−η)}(1 − l)^{(1−γ)(1−η)−1}`. -/
theorem appendix_12_foc_l (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {a x c l : ℝ}
    (hη : P.η ≠ 1) (hc : 0 < c) (hl : l < 1)
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l))
    (hmax : IsLocalMax (fun l => P.rhs V a x c l) l) :
    0 = -((1 - P.γ) * (c ^ (P.γ * (1 - P.η)) * (1 - l) ^ ((1 - P.γ) * (1 - P.η) - 1)))
      + P.bt * P.φ * L (1, 0) * P.W / (1 + P.g)
      + P.bt * P.φ * L (0, 1) * P.E / ((1 + P.g) * P.s) := by
  have hcurve : HasDerivAt (fun l => (P.nextA a c l, P.nextX x l))
      (P.W / (1 + P.g), P.E / ((1 + P.g) * P.s)) l := by
    refine HasDerivAt.prodMk ?_ ?_
    · have := ((((hasDerivAt_id l).const_mul P.W).add_const (P.R * a + P.tr)).sub_const
        ((1 + P.τc) * c)).div_const (1 + P.g)
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun l' => ?_)).congr_deriv
        (by simp)
      simp only [A12Data.nextA, id]
      ring
    · have := (((hasDerivAt_id l).const_mul P.E).const_add ((P.s - 1) * x)).div_const
        ((1 + P.g) * P.s)
      convert this using 1
      · funext l'; simp [A12Data.nextX]
      · ring
  have hcomp := hV.comp_hasDerivAt l hcurve
  have hd : HasDerivAt (fun l => P.rhs V a x c l)
      (-((1 - P.γ) * (c ^ (P.γ * (1 - P.η)) * (1 - l) ^ ((1 - P.γ) * (1 - P.η) - 1)))
        + P.bt * P.φ * L (P.W / (1 + P.g), P.E / ((1 + P.g) * P.s))) l :=
    (cdUtil_hasDerivAt_l hη hc hl).add (hcomp.const_mul (P.bt * P.φ))
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [a12_linear_apply] at h0
  linear_combination (-1 : ℝ) * h0

/-- The derivative of the right-hand side in current assets `ã` at fixed choices:
`β̃φ^sV_aR/(1 + g_A)`. -/
theorem a12_rhs_hasDerivAt_a (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {a x c l : ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l)) :
    HasDerivAt (fun a => P.rhs V a x c l) (P.bt * P.φ * L (1, 0) * P.R / (1 + P.g)) a := by
  have hcurve : HasDerivAt (fun a => (P.nextA a c l, P.nextX x l)) (P.R / (1 + P.g), 0) a := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have := ((((hasDerivAt_id a).const_mul P.R).const_add (P.W * l)).add_const P.tr).sub_const
      ((1 + P.τc) * c) |>.div_const (1 + P.g)
    simpa [A12Data.nextA] using this
  have hd := ((hV.comp_hasDerivAt a hcurve).const_mul (P.bt * P.φ)).const_add
    (cdUtil P.γ P.η c l)
  refine hd.congr_deriv ?_
  rw [a12_linear_apply]
  ring

/-- **HM, A.12, p. 718 (envelope step).** If the value function `ṽ` lies above the right-hand
side at the fixed optimal choices `(c̃, l)` near `ã` (it is the maximum) with equality at `ã`,
and `ṽ` is differentiable at `ã`, then `∂ṽ/∂ã = β̃φ^sV_aR/(1 + g_A)`. -/
theorem appendix_12_envelope (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {v : ℝ → ℝ}
    {a x c l d : ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l))
    (hge : ∀ᶠ a' in 𝓝 a, P.rhs V a' x c l ≤ v a') (heq : v a = P.rhs V a x c l)
    (hv : HasDerivAt v d a) : d = P.bt * P.φ * L (1, 0) * P.R / (1 + P.g) := by
  have hmin : IsLocalMin (fun a' => v a' - P.rhs V a' x c l) a := by
    filter_upwards [hge] with a' h
    simp only [heq, sub_self]
    linarith
  have h0 := hmin.hasDerivAt_eq_zero (hv.sub (a12_rhs_hasDerivAt_a P hV))
  linarith

/-- **HM, A.12, p. 718, via Benveniste–Scheinkman.** If `ṽ` is concave on a neighbourhood of
`ã`, lies above the right-hand side at the fixed optimal choices with equality at `ã`, then `ṽ`
is differentiable at `ã` with `∂ṽ/∂ã = β̃φ^sV_aR/(1 + g_A)` (Miao's `theorem_4_10`). -/
theorem appendix_12_envelope_concave (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {v : ℝ → ℝ} {X : Set ℝ} {a x c l : ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l))
    (hconc : ConcaveOn ℝ X v) (hX : X ∈ 𝓝 a)
    (hge : ∀ᶠ a' in 𝓝 a, P.rhs V a' x c l ≤ v a') (heq : v a = P.rhs V a x c l) :
    HasDerivAt v (P.bt * P.φ * L (1, 0) * P.R / (1 + P.g)) a := by
  have hW := (a12_rhs_hasDerivAt_a P (a := a) (x := x) (c := c) (l := l) hV).hasFDerivAt
  simpa using (Miao.IncompleteMarkets.theorem_4_10 hconc hX hW heq.symm hge).hasDerivAt

/-- **HM, A.12, p. 719: `∂ṽ/∂ã = u_cR/(1 + τ^c)`.** Combining the envelope step with (A.12.2). -/
theorem appendix_12_envelope_uc (P : A12Data) {Va uc d : ℝ} (hg : 1 + P.g ≠ 0)
    (hτ : 1 + P.τc ≠ 0) (h2 : 0 = uc - P.bt * P.φ * Va * (1 + P.τc) / (1 + P.g))
    (henv : d = P.bt * P.φ * Va * P.R / (1 + P.g)) : d = uc * P.R / (1 + P.τc) := by
  have huc : uc = P.bt * P.φ * Va * (1 + P.τc) / (1 + P.g) := by linarith
  rw [henv, huc]
  field_simp

/-- **HM, (11.36), p. 650, and A.12, p. 719: the Euler equation.** If (A.12.2) holds,
`0 = u_c − β̃φ^sV_a(1 + τ^c)/(1 + g_A)` with `β̃ = β(1 + g_A)^{γ(1−η)}`, and next period's
envelope condition gives `V_a = Σ_{θ′} Prob(θ′|θ)u′_c(θ′)R/(1 + τ^c)`, then
`u_c = β(1 + g_A)^{γ(1−η)−1}φ^sR Σ_{θ′} Prob(θ′|θ)u′_c(θ′)`: the residual (11.36) is zero. -/
theorem eq_11_36 {ι : Type*} (S : Finset ι) {β φ R τc g e uc Va : ℝ} {p uc' : ι → ℝ}
    (hg : 0 < 1 + g) (hτ : 1 + τc ≠ 0)
    (h2 : 0 = uc - β * (1 + g) ^ e * φ * Va * (1 + τc) / (1 + g))
    (hVa : Va = ∑ j ∈ S, p j * (uc' j * R / (1 + τc))) :
    uc = β * (1 + g) ^ (e - 1) * φ * R * ∑ j ∈ S, p j * uc' j := by
  subst hVa
  rw [Real.rpow_sub_one hg.ne']
  have hsum : ∑ j ∈ S, p j * (uc' j * R / (1 + τc)) = R / (1 + τc) * ∑ j ∈ S, p j * uc' j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum] at h2
  field_simp at h2 ⊢
  linear_combination -h2

/-- HM, (11.36), p. 650: the residual `R(ã) = 1 − u_c/(β(1 + g_A)^{γ(1−η)−1}(1 + r^b)φ^sE u′_c)`
vanishes exactly when the Euler equation holds (for a nonzero denominator). -/
theorem eq_11_36_residual {uc D : ℝ} (hD : D ≠ 0) : 1 - uc / D = 0 ↔ uc = D := by
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hD]

/-- **HM, (11.38), p. 665, from (A.12.2)–(A.12.3), p. 719.** Eliminating `V_a` gives
`u_{1−l} = u_cW/(1 + τ^c) + β(1 + g_A)^{γ(1−η)−1}φ^sV_xE/s` with `β̃ = β(1 + g_A)^{γ(1−η)}`. -/
theorem eq_11_38 {β φ τc g e W E s uc ul Va Vx : ℝ} (hg : 0 < 1 + g) (hτ : 1 + τc ≠ 0)
    (hs : s ≠ 0) (h2 : 0 = uc - β * (1 + g) ^ e * φ * Va * (1 + τc) / (1 + g))
    (h3 : 0 = -ul + β * (1 + g) ^ e * φ * Va * W / (1 + g)
      + β * (1 + g) ^ e * φ * Vx * E / ((1 + g) * s)) :
    ul = uc * W / (1 + τc) + β * (1 + g) ^ (e - 1) * φ * Vx * E / s := by
  rw [Real.rpow_sub_one hg.ne']
  have huc : uc = β * (1 + g) ^ e * φ * Va * (1 + τc) / (1 + g) := by linarith
  rw [huc]
  have hg' : (1 + g) ≠ 0 := hg.ne'
  field_simp at h3 ⊢
  linear_combination h3

/-- HM, A.12, p. 719: with pensions independent of earnings (`V_x = 0`) the labour condition
is static, `u_{1−l}/u_c = W/(1 + τ^c)` (11.34). -/
theorem appendix_12_static_labour {β φ τc g e W E s uc ul Va : ℝ} (hg : 0 < 1 + g)
    (hτ : 1 + τc ≠ 0) (hs : s ≠ 0) (huc : uc ≠ 0)
    (h2 : 0 = uc - β * (1 + g) ^ e * φ * Va * (1 + τc) / (1 + g))
    (h3 : 0 = -ul + β * (1 + g) ^ e * φ * Va * W / (1 + g)
      + β * (1 + g) ^ e * φ * 0 * E / ((1 + g) * s)) :
    ul / uc = W / (1 + τc) := by
  rw [eq_11_38 hg hτ hs h2 h3, mul_zero, zero_mul, zero_div, add_zero]
  field_simp

/-! ### Instances of the differentiability hypotheses -/

/-- **Instance: the last period.** `ṽ^T(ã) = u((p̃en + Rã + t̃r)/(1 + τ^c), 1)` ((11.32)–(11.33))
is differentiable at every `ã` with positive consumption, with the envelope derivative
`u_c(c̃^T, 1)R/(1 + τ^c)`. -/
theorem appendix_12_envelope_terminal {γ η R pen tr τc a : ℝ} (hη : η ≠ 1)
    (hc : 0 < (pen + R * a + tr) / (1 + τc)) :
    HasDerivAt (fun a => cdUtil γ η ((pen + R * a + tr) / (1 + τc)) 0)
      (γ * (((pen + R * a + tr) / (1 + τc)) ^ (γ * (1 - η) - 1) * (1 - 0) ^ ((1 - γ) * (1 - η)))
        * (R / (1 + τc))) a := by
  have hin : HasDerivAt (fun a => (pen + R * a + tr) / (1 + τc)) (R / (1 + τc)) a := by
    have := (((hasDerivAt_id a).const_mul R).const_add pen).add_const tr |>.div_const (1 + τc)
    simpa using this
  exact (cdUtil_hasDerivAt_c (l := 0) hη hc (by norm_num)).comp a hin

/-- The utility of the instance: for `γ = 1/2`, `η = 3`, `u(c, 1) = −1/(2c)`. -/
theorem a12_instance_util {c : ℝ} (hc : 0 < c) : cdUtil (1 / 2) 3 c 0 = -(1 / (2 * c)) := by
  rw [cdUtil_eq hc.le (by norm_num)]
  norm_num
  rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  field_simp

/-- **Instance: the retiree at `T − 1`.** With `γ = 1/2`, `η = 3`, `β̃φ = 1`, `R = 1`,
`τ^c = 0`, `g_A = 0`, `p̃en + t̃r = 0`, wealth `ã = 2` and continuation
`V(ã′, x̃′) = ṽ^T(ã′) = u(ã′, 1)`, the choice `c̃ = 1` (with `l = 0`) is a local maximum of the
right-hand side and `V` is differentiable at `(ã′, x̃′) = (1, 0)`: the hypotheses of
`appendix_12_foc_c` and of `appendix_12_envelope` are met. -/
theorem appendix_12_instance_retiree :
    let P : A12Data := ⟨1 / 2, 3, 1, 1, 1, 0, 0, 0, 0, 0, 1⟩
    let V : ℝ → ℝ → ℝ := fun a' _ => cdUtil (1 / 2) 3 a' 0
    IsLocalMax (fun c => P.rhs V 2 0 c 0) 1 ∧
      P.nextA 2 1 0 = 1 ∧ P.nextX 0 0 = 0 ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ => V p.1 p.2) (P.nextA 2 1 0, P.nextX 0 0) := by
  intro P V
  have hA : ∀ c, P.nextA 2 c 0 = 2 - c := fun c => by
    simp only [A12Data.nextA, P]; ring
  have hX : P.nextX 0 0 = 0 := by simp [A12Data.nextX, P]
  refine ⟨?_, by rw [hA]; norm_num, hX, ?_⟩
  · have hnb : Set.Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hnb] with c hc
    simp only [A12Data.rhs, hA, V, P]
    rw [a12_instance_util hc.1, a12_instance_util (by linarith [hc.2] : (0 : ℝ) < 2 - c),
      a12_instance_util (by norm_num : (0 : ℝ) < 1),
      show (2 : ℝ) - 1 = 1 by norm_num, a12_instance_util (by norm_num : (0 : ℝ) < 1)]
    have h1 : 0 < c := hc.1
    have h2 : 0 < 2 - c := by linarith [hc.2]
    rw [show -(1 / (2 * c)) + 1 * 1 * -(1 / (2 * (2 - c))) = -(1 / (c * (2 - c))) by
      field_simp; ring]
    have : c * (2 - c) ≤ 1 := by nlinarith [sq_nonneg (c - 1)]
    have hp : 0 < c * (2 - c) := mul_pos h1 h2
    have key : 1 ≤ 1 / (c * (2 - c)) := by rw [le_div_iff₀ hp]; linarith
    have hr : -(1 / (2 * 1 : ℝ)) + 1 * 1 * -(1 / (2 * 1)) = -1 := by norm_num
    rw [hr]
    linarith
  · rw [hA, hX, show (2 : ℝ) - 1 = 1 by norm_num]
    have hd := cdUtil_hasDerivAt_c (γ := (1 : ℝ) / 2) (η := (3 : ℝ)) (c := (1 : ℝ)) (l := (0 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1) ((1 : ℝ), (0 : ℝ)) :=
      differentiableAt_id.fst
    exact hd.differentiableAt.comp ((1 : ℝ), (0 : ℝ)) hfst

/-- **Instance: the earnings-indexed pension.** The continuation of a worker entering retirement,
`(ã′, x̃′) ↦ u((p̃en(x̃′) + Rã′ + t̃r)/(1 + τ^c), 1)` with the schedule (11.26), is differentiable
at every point with positive consumption and `x̃′` strictly inside the middle bracket
`(0.2x̄, 1.24x̄)`, so `V_x` in (11.38) exists there. -/
theorem appendix_12_instance_pension {γ η R tr τc pmin xbar a x : ℝ} (hη : η ≠ 1)
    (h1 : 0.2 * xbar < x) (h2 : x < 1.24 * xbar)
    (hc : 0 < (penHV pmin xbar x + R * a + tr) / (1 + τc)) :
    DifferentiableAt ℝ
      (fun p : ℝ × ℝ => cdUtil γ η ((penHV pmin xbar p.2 + R * p.1 + tr) / (1 + τc)) 0) (a, x) := by
  set f : ℝ × ℝ → ℝ := fun p => (pmin + 0.9 * (0.2 * xbar) + 0.32 * (p.2 - 0.2 * xbar)
    + R * p.1 + tr) / (1 + τc) with hf
  have hfx : f (a, x) = (penHV pmin xbar x + R * a + tr) / (1 + τc) := by
    have : penHV pmin xbar x = pmin + 0.9 * (0.2 * xbar) + 0.32 * (x - 0.2 * xbar) := by
      simp only [penHV, not_le.2 h1, h2.le, ite_true, ite_false]
    rw [this]
  have hfd : DifferentiableAt ℝ f (a, x) := by rw [hf]; fun_prop
  have hu : DifferentiableAt ℝ (fun c => cdUtil γ η c 0) (f (a, x)) := by
    rw [hfx]
    exact (cdUtil_hasDerivAt_c (l := 0) hη hc (by norm_num)).differentiableAt
  have hcomp : DifferentiableAt ℝ (fun p => cdUtil γ η (f p) 0) (a, x) := hu.comp (a, x) hfd
  refine hcomp.congr_of_eventuallyEq ?_
  have hnb : {p : ℝ × ℝ | 0.2 * xbar < p.2 ∧ p.2 < 1.24 * xbar} ∈ 𝓝 (a, x) := by
    have ho : IsOpen {p : ℝ × ℝ | 0.2 * xbar < p.2 ∧ p.2 < 1.24 * xbar} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    exact ho.mem_nhds ⟨h1, h2⟩
  filter_upwards [hnb] with p hp
  have : penHV pmin xbar p.2 = pmin + 0.9 * (0.2 * xbar) + 0.32 * (p.2 - 0.2 * xbar) := by
    simp only [penHV, not_le.2 hp.1, hp.2.le, ite_true, ite_false]
  simp only [hf, this]

end HM.OLGUncertainty
