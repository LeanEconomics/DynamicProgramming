/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import HMDifferenceEquations.Filters
import RationalExpectations.LinearSystems

/-!
# Models with trends and impulse responses

HM, §4.2.4 ("Models with trends"), pp. 172–173, and §4.3, pp. 174–176. A growing variable is
`V_t = A_t^ξ v_t` with `v_t` stationary.

* `eq_4_28_log`: with a deterministic trend `A_t = a^tA₀`,
  `ln V_t = (ξ ln A₀ + ln v) + (ξ ln a)t + ln(v_t/v)`; `eq_4_28_hp`: hence the HP cyclical
  component of `ln V_t` equals that of `ln(v_t/v)` (the HP cycle is invariant to a linear
  trend, `hp_cycle_linear_invariant`).
* `eq_4_29_log`: with a stochastic or endogenous growth factor, `V_t = (a₁⋯a_tA₀)^ξv_t` and
  `ln V_t = (ξ ln A₀ + ln v) + (ξ ln a)t + ξΣᵢln(aᵢ/a) + ln(v_t/v)`.
* `hp_cycle_eq_zero_iff`, `eq_4_30`: for `λ > 0` the HP cycle of a series vanishes iff its second
  differences vanish; hence the HP cycle of `ln V_t` equals that of `ln(v_t/v)` iff the second
  differences of the sum `ξΣᵢln(aᵢ/a)` (4.30) vanish: the moments computed from `ln(v_t/v)`
  alone ignore (4.30).
* `irf_det`, `irf_endog`: the impulse responses of the levels, `V_t/V^{trend}_t = v_t/v`, and
  `100 ln(V_t/V^{trend}_t) = 100[ξΣᵢln(aᵢ/a) + ln(v_t/v)]` (p. 176).
* `fn_12_deriv`, `fn_12_bounds`: footnote 12, `ln(v_t/v) ≈ (v_t − v)/v` (the derivative at
  `v_t = v` is `1/v`; `(v_t − v)/v_t ≤ ln(v_t/v) ≤ (v_t − v)/v`).
* `eq_4_31_linear`: impulse responses computed from the linear solution return to the
  stationary solution when the eigenvalues of `H^w_w` lie inside the unit circle (p. 175).
-/

namespace HM.PerturbationApplications

open Matrix Filter Topology

/-- **(4.28)** (HM, p. 173): with `A_t = a^tA₀` and `V_t = (a^tA₀)^ξv_t`,
`ln V_t = (ξ ln A₀ + ln v) + (ξ ln a)t + ln(v_t/v)`. -/
theorem eq_4_28_log {a A0 v vt ξ : ℝ} (ha : 0 < a) (hA : 0 < A0) (hv : 0 < v) (hvt : 0 < vt)
    (t : ℕ) :
    Real.log ((a ^ t * A0) ^ ξ * vt) =
      (ξ * Real.log A0 + Real.log v) + ξ * Real.log a * t + Real.log (vt / v) := by
  have h1 : 0 < a ^ t * A0 := mul_pos (pow_pos ha t) hA
  rw [Real.log_mul (Real.rpow_pos_of_pos h1 ξ).ne' hvt.ne', Real.log_rpow h1,
    Real.log_mul (pow_pos ha t).ne' hA.ne', Real.log_pow, Real.log_div hvt.ne' hv.ne']
  ring

/-- HM, p. 173: with a deterministic trend, passing `ln V_t` and `ln(v_t/v)` through the HP filter
delivers identical cyclical components (`c = (I − A⁻¹)y`, `A = I + λKᵀK`). -/
theorem eq_4_28_hp (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {a A0 v ξ : ℝ} (ha : 0 < a)
    (hA : 0 < A0) (hv : 0 < v) (vt : Fin T → ℝ) (hvt : ∀ t, 0 < vt t) :
    (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ
        (fun t : Fin T => Real.log ((a ^ t.val * A0) ^ ξ * vt t)) =
      (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ (fun t => Real.log (vt t / v)) := by
  have e : (fun t : Fin T => Real.log ((a ^ t.val * A0) ^ ξ * vt t)) =
      (fun t => Real.log (vt t / v)) +
        fun t : Fin T => (ξ * Real.log A0 + Real.log v) + ξ * Real.log a * t.val := by
    funext t
    rw [Pi.add_apply, eq_4_28_log ha hA hv (hvt t)]
    ring
  rw [e, HM.DifferenceEquations.hp_cycle_linear_invariant T hlam]

/-- **(4.29)** (HM, p. 173): with growth factors `aᵢ` and `V_t = (a₀a₁⋯a_{t−1}A₀)^ξv_t`,
`ln V_t = (ξ ln A₀ + ln v) + (ξ ln a)t + ξΣ_{i<t}ln(aᵢ/a) + ln(v_t/v)`. -/
theorem eq_4_29_log {a A0 v vt ξ : ℝ} (ha : 0 < a) (hA : 0 < A0) (hv : 0 < v) (hvt : 0 < vt)
    (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (t : ℕ) :
    Real.log (((∏ i ∈ Finset.range t, g i) * A0) ^ ξ * vt) =
      (ξ * Real.log A0 + Real.log v) + ξ * Real.log a * t +
        ξ * ∑ i ∈ Finset.range t, Real.log (g i / a) + Real.log (vt / v) := by
  have hP : 0 < ∏ i ∈ Finset.range t, g i := Finset.prod_pos fun i _ => hg i
  rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos hP hA) ξ).ne' hvt.ne',
    Real.log_rpow (mul_pos hP hA), Real.log_mul hP.ne' hA.ne',
    Real.log_prod fun i _ => (hg i).ne', Real.log_div hvt.ne' hv.ne']
  have : ∑ i ∈ Finset.range t, Real.log (g i / a) =
      ∑ i ∈ Finset.range t, Real.log (g i) - t * Real.log a := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div (hg i).ne' ha.ne', Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [this]
  ring

/-- HM, §16.5.2 (used on p. 173): for `λ > 0` the HP cyclical component of a series vanishes iff
its second differences `Ky` vanish (`(I − A⁻¹)y = λA⁻¹KᵀKy` and `yᵀKᵀKy = ‖Ky‖²`). -/
theorem hp_cycle_eq_zero_iff (T : ℕ) {lam : ℝ} (hlam : 0 < lam) (y : Fin T → ℝ) :
    (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ y = 0 ↔
      HM.DifferenceEquations.hmK T *ᵥ y = 0 := by
  rw [HM.DifferenceEquations.fn_13 T hlam.le]
  constructor
  · intro h
    have hd := (isUnit_iff_isUnit_det _).1 (HM.DifferenceEquations.hmA_posDef T hlam.le).isUnit
    have h1 : (HM.DifferenceEquations.hmA T lam)⁻¹ *ᵥ ((HM.DifferenceEquations.hmK T)ᵀ *ᵥ
        (HM.DifferenceEquations.hmK T *ᵥ y)) = 0 := by
      have := congrArg (fun z => lam⁻¹ • z) h
      simpa [smul_smul, inv_mul_cancel₀ hlam.ne'] using this
    have h2 : (HM.DifferenceEquations.hmK T)ᵀ *ᵥ (HM.DifferenceEquations.hmK T *ᵥ y) = 0 := by
      have := congrArg (fun z => HM.DifferenceEquations.hmA T lam *ᵥ z) h1
      rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec, mulVec_zero] at this
      exact this
    have h3 : (HM.DifferenceEquations.hmK T *ᵥ y) ⬝ᵥ (HM.DifferenceEquations.hmK T *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, h2, zero_dotProduct]
    exact dotProduct_self_eq_zero.mp h3
  · intro h
    rw [h, mulVec_zero, mulVec_zero, smul_zero]

/-- HM, (4.30), p. 173: with an endogenous or stochastic growth factor,
`ln V_t = (linear trend) + S_t + ln(v_t/v)` with `S_t = ξΣ_{i<t}ln(aᵢ/a)`; for `λ > 0` the HP cycle
of `ln V_t` equals the HP cycle of `ln(v_t/v)` iff the second differences of the sum (4.30)
vanish. Second moments built from the solution for `v_t` alone ignore (4.30). -/
theorem eq_4_30 (T : ℕ) {lam : ℝ} (hlam : 0 < lam) (u S : Fin T → ℝ) (c1 c2 : ℝ) :
    (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ (S + u + fun t => c1 + c2 * t.val) =
        (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ u ↔
      HM.DifferenceEquations.hmK T *ᵥ S = 0 := by
  rw [HM.DifferenceEquations.hp_cycle_linear_invariant T hlam.le, mulVec_add,
    add_eq_right, hp_cycle_eq_zero_iff T hlam]

/-- HM, p. 175–176, deterministic trend: the shocked path `V_t = (a^tA₀)^ξv_t` relative to the
trend path `V^{trend}_t = (a^tA₀)^ξv` is `v_t/v`. -/
theorem irf_det {a A0 v vt ξ : ℝ} (ha : 0 < a) (hA : 0 < A0) (hv : 0 < v) (t : ℕ) :
    (a ^ t * A0) ^ ξ * vt / ((a ^ t * A0) ^ ξ * v) = vt / v := by
  have h1 : 0 < (a ^ t * A0) ^ ξ := Real.rpow_pos_of_pos (mul_pos (pow_pos ha t) hA) ξ
  field_simp

/-- HM, p. 176, endogenous growth: with `V_t = (a₀⋯a_{t−1}A₀)^ξv_t` and
`V^{trend}_t = (a^tA₀)^ξv`, `100 ln(V_t/V^{trend}_t) = 100[ξΣ_{i<t}ln(aᵢ/a) + ln(v_t/v)]`. -/
theorem irf_endog {a A0 v vt ξ : ℝ} (ha : 0 < a) (hA : 0 < A0) (hv : 0 < v) (hvt : 0 < vt)
    (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (t : ℕ) :
    100 * Real.log (((∏ i ∈ Finset.range t, g i) * A0) ^ ξ * vt / ((a ^ t * A0) ^ ξ * v)) =
      100 * (ξ * ∑ i ∈ Finset.range t, Real.log (g i / a) + Real.log (vt / v)) := by
  have hP : 0 < (∏ i ∈ Finset.range t, g i) * A0 :=
    mul_pos (Finset.prod_pos fun i _ => hg i) hA
  have hT : 0 < a ^ t * A0 := mul_pos (pow_pos ha t) hA
  rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hP ξ) hvt).ne'
      (mul_pos (Real.rpow_pos_of_pos hT ξ) hv).ne',
    Real.log_mul (Real.rpow_pos_of_pos hP ξ).ne' hvt.ne',
    Real.log_mul (Real.rpow_pos_of_pos hT ξ).ne' hv.ne', Real.log_rpow hP, Real.log_rpow hT,
    Real.log_mul (Finset.prod_pos fun i _ => hg i).ne' hA.ne',
    Real.log_prod fun i _ => (hg i).ne', Real.log_mul (pow_pos ha t).ne' hA.ne', Real.log_pow,
    Real.log_div hvt.ne' hv.ne',
    Finset.sum_congr rfl fun i _ => Real.log_div (hg i).ne' ha.ne', Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- HM, footnote 12, p. 176: `ln(v_t/v)` has derivative `1/v` at `v_t = v`, so
`ln(v_t/v) ≈ (v_t − v)/v` to first order. -/
theorem fn_12_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x => Real.log (x / v)) (1 / v) v := by
  have h := ((hasDerivAt_id v).div_const v).log (by rw [id, div_self hv.ne']; exact one_ne_zero)
  convert h using 1
  · rfl
  · rw [show id v / v = 1 from div_self hv.ne', div_one]

/-- HM, footnote 12, p. 176: `(v_t − v)/v_t ≤ ln(v_t/v) ≤ (v_t − v)/v`. -/
theorem fn_12_bounds {v vt : ℝ} (hv : 0 < v) (hvt : 0 < vt) :
    (vt - v) / vt ≤ Real.log (vt / v) ∧ Real.log (vt / v) ≤ (vt - v) / v := by
  have hq : 0 < vt / v := div_pos hvt hv
  refine ⟨?_, ?_⟩
  · have := Real.one_sub_inv_le_log_of_pos hq
    rw [inv_div] at this
    calc (vt - v) / vt = 1 - v / vt := by field_simp
      _ ≤ _ := this
  · have := Real.log_le_sub_one_of_pos hq
    calc Real.log (vt / v) ≤ vt / v - 1 := this
      _ = (vt - v) / v := by field_simp

/-- HM, (4.31) and p. 175: after the one-time shock the linear solution follows
`w̄_{t+1} = H^w_w w̄_t`; if all eigenvalues of `H^w_w` lie inside the unit circle the impulse
response converges to the stationary solution (`w̄_t → 0`). -/
theorem eq_4_31_linear {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (hH : Miao.RationalExpectations.IsStableMatrix (H.map Complex.ofRealHom)) (w : ℕ → n → ℝ)
    (hw : ∀ t, w (t + 1) = H *ᵥ w t) : Tendsto w atTop (𝓝 0) := by
  have hpow : ∀ t, w t = (H ^ t) *ᵥ w 0 := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hw t, ih, mulVec_mulVec, ← pow_succ']
  have := Miao.RationalExpectations.tendsto_of_isStableMatrix H hH (w 0)
  exact this.congr fun t => (hpow t).symm

end HM.PerturbationApplications
