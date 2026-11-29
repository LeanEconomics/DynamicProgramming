/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentII.Setting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The example economy of §25.3.4

LS, §25.3.4, p. 1066, and §25.6.2, p. 1077: `u(c) = log c`, `v(m) = (1/2000)(m m̄ − 0.5 m²)^{0.5}`,
`f(x) = 180 − (0.4 x)²`, `m̄ = 30`, `β = 0.9` and `Π = [0.8, 1.3]` (`ex`).

Proved: the parameter restrictions (`ex_params`), `X = [−6, 9]` (`ex_XSet`), `f > 0` on `X`
(`ex_f_pos`) but `f(40) < 0` (`ex_f_neg`, so the book's own `f` is not positive on all of `ℝ`),
`f(x) = f(−x)` (`ex_f_symm`), the marginal utilities are the derivatives (`ex_up_deriv`,
`ex_vp_deriv`), satiation `v′(m̄) = 0` so `m_f = m̄` (`ex_vp_mf`), the closed form of `m v′(m)`
(`ex_m_vp`) and the continuity hypothesis `Regular` (`ex_regular`), which is therefore not
vacuous. The figures computed from this economy are not formalised.
-/

namespace LS.CredibleGovernmentII

open Real

/-- The economy of LS §25.3.4 (p. 1066). -/
noncomputable def ex : Economy where
  u := Real.log
  up := fun c => c⁻¹
  v := fun m => 1 / 2000 * √(m * 30 - 0.5 * m ^ 2)
  vp := fun m => 1 / 4000 * (30 - m) / (√m * √(30 - 0.5 * m))
  f := fun x => 180 - (0.4 * x) ^ 2
  β := 0.9
  mbar := 30
  plo := 0.8
  phi := 1.3

/-- LS, p. 1066: the example satisfies `0 < π̲ < 1 < 1/β ≤ π̄` and `m̄ > 0`. -/
theorem ex_params : ex.Params := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ex]

/-- LS, p. 1061 for the example: `X = [(0.8 − 1) 30, (1.3 − 1) 30] = [−6, 9]`. -/
theorem ex_XSet : ex.XSet = Set.Icc (-6) 9 := by
  unfold Economy.XSet
  norm_num [ex]

/-- The example's `f` is positive on `X`. -/
theorem ex_f_pos : ∀ x ∈ ex.XSet, 0 < ex.f x := by
  intro x hx
  rw [ex_XSet] at hx
  obtain ⟨h1, h2⟩ := hx
  simp only [ex]
  nlinarith

/-- LS, p. 1061 (correction): the example's `f` is negative at `x = 40`, so `f > 0` holds on
`X` but not on all of `ℝ`. -/
theorem ex_f_neg : ex.f 40 < 0 := by
  norm_num [ex]

/-- LS, p. 1061: `f(x) = f(−x)` for the example. -/
theorem ex_f_symm (x : ℝ) : ex.f x = ex.f (-x) := by
  simp only [ex]; ring

/-- The example's `up` is `u′` for `u = log` (`c > 0`). -/
theorem ex_up_deriv {c : ℝ} (hc : 0 < c) : HasDerivAt ex.u (ex.up c) c := by
  simp only [ex]
  exact Real.hasDerivAt_log hc.ne'

/-- The closed form `m v′(m) = (1/4000)(30 − m) √m / √(30 − 0.5 m)` for every `m`. -/
theorem ex_m_vp (m : ℝ) :
    m * ex.vp m = 1 / 4000 * (30 - m) * √m / √(30 - 0.5 * m) := by
  calc m * ex.vp m = 1 / 4000 * (30 - m) * (m / √m) / √(30 - 0.5 * m) := by
        simp only [ex]; ring
    _ = 1 / 4000 * (30 - m) * √m / √(30 - 0.5 * m) := by rw [Real.div_sqrt]

/-- The example's `vp` is `v′` on `(0, 30)`. -/
theorem ex_vp_deriv {m : ℝ} (hm0 : 0 < m) (hm1 : m < 30) : HasDerivAt ex.v (ex.vp m) m := by
  have hg : HasDerivAt (fun y : ℝ => y * 30 - 0.5 * y ^ 2) (30 - m) m := by
    have := ((hasDerivAt_id' m).mul_const (30 : ℝ)).sub
      ((hasDerivAt_pow 2 m).const_mul (0.5 : ℝ))
    exact this.congr_deriv (by norm_num; ring)
  have hpos : m * 30 - 0.5 * m ^ 2 ≠ 0 := by nlinarith
  have hs := (hg.sqrt hpos).const_mul (1 / 2000 : ℝ)
  simp only [ex]
  convert hs using 1
  have hsq : √(m * 30 - 0.5 * m ^ 2) = √m * √(30 - 0.5 * m) := by
    rw [← Real.sqrt_mul hm0.le]; ring_nf
  rw [hsq]
  have h1 : 0 < √m := Real.sqrt_pos.2 hm0
  have h2 : 0 < √(30 - 0.5 * m) := Real.sqrt_pos.2 (by linarith)
  field_simp
  ring

/-- LS, p. 1061 for the example: satiation `v′(m̄) = 0`, so `m_f = m̄ = 30`. -/
theorem ex_vp_mf : ex.vp ex.mbar = 0 := by
  simp [ex]

/-- The example satisfies the continuity hypothesis `Regular`. -/
theorem ex_regular : ex.Regular := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ex]
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    have := ex_f_pos x hx
    simp only [ex] at this
    exact this.ne'
  · have : (fun m => m * ex.vp m) = fun m => 1 / 4000 * (30 - m) * √m / √(30 - 0.5 * m) :=
      funext ex_m_vp
    rw [this]
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun m hm => ?_
    have : ex.mbar = 30 := rfl
    rw [this] at hm
    exact (Real.sqrt_pos.2 (by linarith [hm.2])).ne'
  · simp only [ex]
    refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    have := ex_f_pos x hx
    simp only [ex] at this
    exact this.ne'
  · exact Continuous.continuousOn (by simp only [ex]; fun_prop)

end LS.CredibleGovernmentII
