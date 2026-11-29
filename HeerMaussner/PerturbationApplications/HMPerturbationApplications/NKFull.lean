/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Habits, investment adjustment costs and capacity utilisation

HM, §4.6.5, pp. 206–213. Utility `(C_t − χC_{t−1})^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))/(1 − η)`,
capital accumulation `K_{t+1} = (1 − δ)K_t + (1 − (κ/2)(I_t/I_{t−1} − a)²)I_t` (4.75) and
utilisation costs `ω(u) = ω₁(u − 1) + (ω₂/2)(u − 1)²` (4.76).

* `eq_4_77a`, `eq_4_77b`: the first-order conditions for `C_t` and `L_t`. **Correction** (p. 207):
  the printed (4.77b) `ΛW/P = (C − χC_{−1})^{1−η}L^ν` omits the factor
  `exp((η − 1)L^{1+ν}/(1 + ν))`;
  `eq_4_78b` derives (4.78b) from the correct pair, `eq_4_77b_printed_false` shows the printed pair
  does not give (4.78b).
* `eq_4_77c`: `ω'(u) = ω₁ + ω₂(u − 1)`, so the utilisation condition is `r = ω₁ + ω₂(u − 1)`.
* `eq_4_77d`: the derivative of the investment terms of the Lagrangian, with an
  investment-specific shock `x_t` (Problem 4.1; `x = 1` is the book's (4.77d)).
* `eq_4_78a`, `eq_4_78p`, `eq_4_78x`: scaling: `C_t − χC_{t−1} = A_t(c_t − (χ/a)c_{t−1})`,
  `I_t/I_{t−1} = ai_t/i_{t−1}`. **Correction** (p. 209): in (4.78x) the last factor must be
  `(ai_{t+1}/i_t)²`, not `(i_{t+1}/i_t)²` (`eq_4_78x_printed_false`).
* `eq_4_78q_printed_false`, **correction** (p. 209): the printed Taylor rule (4.78q) lacks
  `R^{1−ϑ₁}`; at the stationary solution it would force `R = 1`.
* `nk_full_ss_q`, `nk_full_ss_u`, `nk_full_ss_L`, `nk_full_omega2`: the stationary solution
  `q = 1`, `ω(1) = 0`, `ω₁ = r`, hours with habit
  `L = [(y/k)/(c/k)·(1 − α)/(1 + θ_L)·1/(1 − χ/a)]^{1/(1+ν)}`,
  and the calibration `û = (r/ω₂)r̂ ≡ ((1 − Ψ)/Ψ)r̂ ⟺ ω₂ = rΨ/(1 − Ψ)`.
-/

namespace HM.PerturbationApplications

/-- The period utility with habit, `(C − χC_H)^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))/(1 − η)`. -/
noncomputable def habitU (η ν χ CH C L : ℝ) : ℝ :=
  (C - χ * CH) ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) / (1 - η)

/-- **(4.77a)** (HM, p. 207): `Λ = ∂u/∂C = (C − χC_H)^{−η}exp((η − 1)L^{1+ν}/(1 + ν))`. -/
theorem eq_4_77a {η ν χ CH C L : ℝ} (hη : η ≠ 1) (hC : 0 < C - χ * CH) :
    HasDerivAt (fun x => habitU η ν χ CH x L)
      ((C - χ * CH) ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν))) C := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have hd : HasDerivAt (fun x : ℝ => x - χ * CH) 1 C := (hasDerivAt_id C).sub_const _
  have := ((hd.rpow_const (p := 1 - η) (Or.inl hC.ne')).mul_const
    (Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))).div_const (1 - η)
  convert this using 1
  · rfl
  · rw [show 1 - η - 1 = -η by ring]; field_simp

/-- **(4.77b)** (HM, p. 207), **corrected**:
`∂u/∂L = −(C − χC_H)^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))L^ν`,
so the first-order condition is `ΛW/P = (C − χC_H)^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))L^ν`. -/
theorem eq_4_77b {η ν χ CH C L : ℝ} (hη : η ≠ 1) (hν : -1 < ν) (hL : 0 < L) :
    HasDerivAt (fun l => habitU η ν χ CH C l)
      (-((C - χ * CH) ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * L ^ ν)) L := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h2 : (1 : ℝ) + ν ≠ 0 := by linarith
  have hp := ((Real.hasDerivAt_rpow_const (p := 1 + ν) (Or.inl hL.ne')).const_mul
    (η - 1)).div_const (1 + ν)
  have := ((hp.exp).const_mul ((C - χ * CH) ^ (1 - η))).div_const (1 - η)
  convert this using 1
  · funext l; unfold habitU; ring
  · rw [show 1 + ν - 1 = ν by ring]
    field_simp
    ring

/-- **(4.78b)** (HM, p. 208): (4.77a) and the corrected (4.77b) give `W/P = (C − χC_{−1})L^ν`;
in scaled variables `w = (c − (χ/a)c_{−1})L^ν`. -/
theorem eq_4_78b {η ν D L Λ wP : ℝ} (hD : 0 < D)
    (ha : Λ = D ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))
    (hb : Λ * wP = D ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * L ^ ν) :
    wP = D * L ^ ν := by
  have hD1 : D ^ (1 - η) = D * D ^ (-η) := by
    rw [show 1 - η = 1 + -η by ring, Real.rpow_add hD, Real.rpow_one]
  have hE : 0 < D ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) := by positivity
  rw [ha, hD1] at hb
  have : D ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * (wP - D * L ^ ν) = 0 := by
    linear_combination hb
  have := (mul_eq_zero.mp this).resolve_left hE.ne'
  linarith

/-- HM, (4.77b), p. 207, **the printed condition is wrong**: with `C − χC_{−1} = 1`, `η = 2`,
`ν = 0`, `L = 1`, (4.77a) and the printed `ΛW/P = (C − χC_{−1})^{1−η}L^ν` give `W/P = e^{−1}`,
not the `W/P = (C − χC_{−1})L^ν = 1` of (4.78b). -/
theorem eq_4_77b_printed_false :
    let Λ := (1 : ℝ) ^ (-(2 : ℝ)) * Real.exp ((2 - 1) * (1 : ℝ) ^ (1 + (0 : ℝ)) / (1 + 0))
    (1 : ℝ) ^ (1 - (2 : ℝ)) * (1 : ℝ) ^ (0 : ℝ) / Λ ≠ 1 * (1 : ℝ) ^ (0 : ℝ) := by
  intro Λ
  simp only [Λ, Real.one_rpow, one_mul, add_zero, div_one]
  norm_num

/-- **(4.77c)** (HM, p. 207): `ω'(u) = ω₁ + ω₂(u − 1)`; with `∂/∂u(r uK − ω(u)K) = 0` the
utilisation condition is `r = ω₁ + ω₂(u − 1)`, and `ω(1) = 0`. -/
theorem eq_4_77c (ω1 ω2 u : ℝ) :
    HasDerivAt (fun v => ω1 * (v - 1) + ω2 / 2 * (v - 1) ^ 2) (ω1 + ω2 * (u - 1)) u ∧
      ω1 * (1 - 1) + ω2 / 2 * (1 - 1) ^ 2 = 0 := by
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun v : ℝ => v - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have := (h1.const_mul ω1).add ((h1.pow 2).const_mul (ω2 / 2))
  convert this using 1
  push_cast; ring

/-- **(4.77d)** (HM, p. 207; with the investment-specific shock `x_t` of Problem 4.1, `x ≡ 1` in the
book): the investment terms of the Lagrangian,
`q_tΛ_t(1 − (κ/2)(I/I_{−1} − a)²)x_tI − Λ_tI`
`+ βq_{t+1}Λ_{t+1}(1 − (κ/2)(I_{+1}/I − a)²)x_{t+1}I_{+1}`,
have derivative in `I`
`q_tΛ_tx_t[1 − (κ/2)(g − a)² − κ(g − a)g] − Λ_t + κβq_{t+1}Λ_{t+1}x_{t+1}(g' − a)g'²`,
`g = I/I_{−1}`, `g' = I_{+1}/I`; setting it to zero is (4.77d). -/
theorem eq_4_77d {q Λ x q' Λ' x' β κ a Im I Ip : ℝ} (hI : 0 < I) (hIm : 0 < Im) :
    HasDerivAt (fun J => q * Λ * (1 - κ / 2 * (J / Im - a) ^ 2) * x * J - Λ * J +
        β * q' * Λ' * (1 - κ / 2 * (Ip / J - a) ^ 2) * x' * Ip)
      (q * Λ * x * (1 - κ / 2 * (I / Im - a) ^ 2 - κ * (I / Im - a) * (I / Im)) - Λ +
        κ * β * q' * Λ' * x' * (Ip / I - a) * (Ip / I) ^ 2) I := by
  have hg : HasDerivAt (fun J : ℝ => J / Im - a) (1 / Im) I := by
    simpa using ((hasDerivAt_id I).div_const Im).sub_const a
  have hg' : HasDerivAt (fun J : ℝ => Ip / J - a) (-(Ip / I ^ 2)) I := by
    have := ((hasDerivAt_inv hI.ne').const_mul Ip).sub_const a
    convert this using 1
    · funext J; simp [div_eq_mul_inv]
    · field_simp
  have h1 := ((((hg.pow 2).const_mul (κ / 2)).const_sub 1).const_mul (q * Λ)).mul_const x
    |>.mul (hasDerivAt_id I)
  have h2 := (hasDerivAt_id I).const_mul Λ
  have h3 := ((((hg'.pow 2).const_mul (κ / 2)).const_sub 1).const_mul (β * q' * Λ')).mul_const x'
    |>.mul_const Ip
  have := (h1.sub h2).add h3
  convert this using 1
  · funext J
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id]
  · simp only [Pi.pow_apply, id, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    have hI' := hI.ne'
    have hIm' := hIm.ne'
    field_simp
    ring

/-- **(4.78a)** (HM, p. 208): with `C_t = A_tc_t` and `A_t = aA_{t−1}`,
`C_t − χC_{t−1} = A_t(c_t − (χ/a)c_{t−1})`. -/
theorem eq_4_78a {a Am c cm χ : ℝ} (ha : 0 < a) :
    a * Am * c - χ * (Am * cm) = (a * Am) * (c - χ / a * cm) := by
  field_simp

/-- **(4.78p)** (HM, p. 209): with `I_t = A_ti_t`, `K_t = A_tk_t` and `A_{t+1} = aA_t`,
`I_t/I_{t−1} = ai_t/i_{t−1}` and (4.75) becomes
`ak_{t+1} = (1 − δ)k_t + (1 − (κ/2)(ai_t/i_{t−1} − a)²)i_t`. -/
theorem eq_4_78p {a Am i im k k' δ κ : ℝ} (ha : 0 < a) (hAm : 0 < Am) (him : 0 < im)
    (h : a * (a * Am) * k' = (1 - δ) * (a * Am * k) +
      (1 - κ / 2 * (a * Am * i / (Am * im) - a) ^ 2) * (a * Am * i)) :
    a * k' = (1 - δ) * k + (1 - κ / 2 * (a * i / im - a) ^ 2) * i := by
  have e : a * Am * i / (Am * im) = a * i / im := by field_simp
  rw [e] at h
  have hA : 0 < a * Am := mul_pos ha hAm
  have : (a * Am) * (a * k' - ((1 - δ) * k + (1 - κ / 2 * (a * i / im - a) ^ 2) * i)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp this).resolve_left hA.ne'
  linarith

/-- **(4.78x)** (HM, p. 209), **corrected**: with `I_{t+1}/I_t = ai_{t+1}/i_t` the last factor of
(4.77d) scales to `(ai_{t+1}/i_t − a)(ai_{t+1}/i_t)²`. -/
theorem eq_4_78x {a A i i' : ℝ} (hA : 0 < A) (hi : 0 < i) :
    (a * A * i' / (A * i) - a) * (a * A * i' / (A * i)) ^ 2 =
      (a * i' / i - a) * (a * i' / i) ^ 2 := by
  have e : a * A * i' / (A * i) = a * i' / i := by field_simp
  rw [e]

/-- HM, (4.78x), p. 209, **the printed factor is wrong**: the printed `(ai'/i − a)(i'/i)²` differs
from the correct `(ai'/i − a)(ai'/i)²` whenever `a² ≠ 1` and `i' ≠ i` (e.g. `a = 2`, `i = 1`,
`i' = 2`: `8` versus `32`). -/
theorem eq_4_78x_printed_false :
    ((2 : ℝ) * 2 / 1 - 2) * (2 / 1) ^ 2 ≠ (2 * 2 / 1 - 2) * (2 * 2 / 1) ^ 2 := by
  norm_num

/-- HM, (4.78q), p. 209, **the printed Taylor rule is wrong**: without the factor `R^{1−ϑ₁}` the
stationary version of `R_{t+1} = R_t^{ϑ₁}(π_t/π)^{ϑ₂(1−ϑ₁)}(y_t/y)^{ϑ₃(1−ϑ₁)}e^{ε_R}` is
`R = R^{ϑ₁}`, which forces `R = 1` (for `ϑ₁ < 1`), contradicting the stationary bond Euler
equation `R = πa^η/β` unless `πa^η = β`. -/
theorem eq_4_78q_printed_false {R πbar ybar ϑ1 ϑ2 ϑ3 : ℝ} (hR : 0 < R) (hπ : 0 < πbar)
    (hy : 0 < ybar) (hϑ : ϑ1 < 1)
    (h : R = R ^ ϑ1 * (πbar / πbar) ^ (ϑ2 * (1 - ϑ1)) * (ybar / ybar) ^ (ϑ3 * (1 - ϑ1)) *
      Real.exp 0) : R = 1 := by
  rw [div_self hπ.ne', div_self hy.ne', Real.one_rpow, Real.one_rpow, Real.exp_zero,
    mul_one, mul_one, mul_one] at h
  have h1 : R ^ (1 - ϑ1) = 1 := by
    rw [Real.rpow_sub hR, Real.rpow_one, ← h, div_self hR.ne']
  have := congrArg (fun z => z ^ (1 / (1 - ϑ1))) h1
  simp only [Real.one_rpow] at this
  rwa [← Real.rpow_mul hR.le, mul_one_div_cancel (by linarith), Real.rpow_one] at this

/-- HM, p. 210: at `i_t = i` the stationary (4.78x), `1 = q(1 − (κ/2)(a − a)² − κ(a − a)a) +
κβa^{−η}q(a − a)a²`, gives `q = 1`. -/
theorem nk_full_ss_q {q κ β a η : ℝ}
    (h : 1 = q * (1 - κ / 2 * (a * 1 - a) ^ 2 - κ * (a * 1 - a) * (a * 1)) +
      κ * β * a ^ (-η) * q * (a * 1 - a) * (a * 1) ^ 2) : q = 1 := by
  simp only [mul_one, sub_self] at h
  linarith

/-- HM, p. 210: for `u = 1` the utilisation costs vanish, `ω(1) = 0`, and (4.78f) gives `ω₁ = r`. -/
theorem nk_full_ss_u {ω1 ω2 r : ℝ} (h : r = ω1 + ω2 * (1 - 1)) :
    ω1 * (1 - 1) + ω2 / 2 * (1 - 1) ^ 2 = 0 ∧ ω1 = r := by
  constructor <;> [ring; linarith]

/-- HM, p. 210: for `c_t = c_{t−1}`, (4.78b) `w = c(1 − χ/a)L^ν` with `(1 + θ_L)w = (1 − α)y/L`
gives `L = [(y/k)/(c/k)·(1 − α)/(1 + θ_L)·1/(1 − χ/a)]^{1/(1+ν)}`. -/
theorem nk_full_ss_L {θL α ν c y k L χ a : ℝ} (hθ : 0 < θL) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (hν : 0 ≤ ν) (hχ : χ / a < 1)
    (h : (1 + θL) * ((c - χ / a * c) * L ^ ν) = (1 - α) * y / L) :
    L = ((y / k) / (c / k) * ((1 - α) / (1 + θL)) * (1 / (1 - χ / a))) ^ (1 / (1 + ν)) := by
  have h1 : 0 < 1 - χ / a := by linarith
  have hLp : L ^ (1 + ν) = (y / k) / (c / k) * ((1 - α) / (1 + θL)) * (1 / (1 - χ / a)) := by
    rw [Real.rpow_add hL, Real.rpow_one]
    have e : c - χ / a * c = c * (1 - χ / a) := by ring
    rw [e] at h
    field_simp
    field_simp at h
    linarith
  rw [← hLp, ← Real.rpow_mul hL.le, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- HM, p. 210: linearising (4.78f) `r(u) = ω₁ + ω₂(u − 1)` at `u = 1`, `r = ω₁`: the elasticity
`d ln r/d ln u = ω₂/r`, so `û = (r/ω₂)r̂`; matching `û = ((1 − Ψ)/Ψ)r̂` gives `ω₂ = rΨ/(1 − Ψ)`. -/
theorem nk_full_omega2 {ω1 ω2 Ψ : ℝ} (hr : 0 < ω1) (hω : 0 < ω2) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1) :
    HasDerivAt (fun v => Real.log ((ω1 + ω2 * (Real.exp v - 1)) / ω1)) (ω2 / ω1) 0 ∧
      (ω1 / ω2 = (1 - Ψ) / Ψ ↔ ω2 = ω1 * Ψ / (1 - Ψ)) := by
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun v => (ω1 + ω2 * (Real.exp v - 1)) / ω1) (ω2 * Real.exp 0 / ω1) 0 :=
      (((Real.hasDerivAt_exp 0).sub_const 1).const_mul ω2 |>.const_add ω1).div_const ω1
    have := h1.log (by simp [hr.ne'])
    convert this using 1
    simp [hr.ne']
  · have h1 : (1 : ℝ) - Ψ ≠ 0 := by linarith
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

end HM.PerturbationApplications
