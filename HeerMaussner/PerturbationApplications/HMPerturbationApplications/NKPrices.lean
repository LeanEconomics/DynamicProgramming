/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Price staggering and the price Phillips curve

HM, §4.6.2, pp. 199–201, and Appendix A.8, pp. 219–222. A fraction `1 − ϕ` of intermediate
producers re-optimises its price; the others index it, `P_t(j) = π_{t−1}^ιπ^{1−ι}P_{t−1}(j)`
(`ι = ι_Y`, `π` the target). Write `ε = (1 + θ)/θ` (so `1 − ε = −1/θ`).

* `xIdx`, `appx_8_2`, `eq_4_63`: `X_{t,s} = Π_{i=1}^{s}π_{t+i−1}^ιπ^{1−ι}/π_{t+i}`, the recursion
  (A.8.2), and `P_{t+s}(j)/P_{t+s} = X_{t,s}p_t` under the indexation rule.
* `eq_4_65_term`, `eq_4_66a`: the derivative of each profit term (p. 200) and the solution of the
  first-order condition (4.65), `p_t = (1 + θ)Ψ₁/Ψ₂`.
* `psi1`, `psi2`, `eq_4_66b`, `eq_4_66c`: the two infinite sums and their recursions (for
  perfect-foresight paths, with summable sums); `psi_scaling`: the discount factor becomes
  `βa^{1−η}ϕ` in the scaled variables `ψ = A^{η−1}Ψ`.
* `eq_4_66d`, `eq_4_66e`, `eq_4_66f`: the price index, aggregate output `Ỹ = s_YY` and the
  dispersion recursion. **Correction** (A.8, pp. 220–221): the printed recursions for `P̃_t` give
  the non-optimisers the weight `1 − ϕ`; it must be `ϕ` (as in (4.66f)) — `appx_8_printed_false`.
* `nk_price_ss_p`, `nk_price_ss_s`, `eq_4_68ab`, `eq_4_68c`: the stationary solution `p = 1`,
  `s_Y = 1`, (4.68a)–(4.68c).
* `loglin_two`, `exp_monomial`, `appx_8_4b`, `appx_8_4c`, `appx_8_4d`: the log-linearisation:
  the derivative of the log of a two-term sum is the share-weighted average of the log-derivatives,
  which gives (A.8.4b)–(A.8.4d) at the stationary solution.
* `appx_8_pc`, `appx_8_nkpc`: (A.8.4a)–(A.8.4d) imply the hybrid New Keynesian Phillips curve
  `π̂_t = (1 − ϕ)(1 − β̃ϕ)/(ϕ(1 + ιβ̃))·m̂c_t + ι/(1 + ιβ̃)·π̂_{t−1} + β̃/(1 + ιβ̃)·π̂_{t+1}`,
  `β̃ = βa^{1−η}`.
-/

namespace HM.PerturbationApplications

open Finset

/-- HM, (4.63), p. 199: `X_{t,s} = Π_{i=1}^{s}π_{t+i−1}^ιπ̄^{1−ι}/π_{t+i}` (`X_{t,0} = 1`). -/
noncomputable def xIdx (ι πbar : ℝ) (π : ℕ → ℝ) (t s : ℕ) : ℝ :=
  ∏ i ∈ range s, π (t + i) ^ ι * πbar ^ (1 - ι) / π (t + i + 1)

theorem xIdx_pos {ι πbar : ℝ} {π : ℕ → ℝ} (hπ : ∀ t, 0 < π t) (hb : 0 < πbar) (t s : ℕ) :
    0 < xIdx ι πbar π t s :=
  prod_pos fun _ _ => div_pos (mul_pos (Real.rpow_pos_of_pos (hπ _) _)
    (Real.rpow_pos_of_pos hb _)) (hπ _)

/-- **(A.8.2)** (HM, p. 219): `X_{t,s+1} = (π_t^ιπ̄^{1−ι}/π_{t+1})X_{t+1,s}`, i.e.
`X_{t+1,s} = (π_{t+1}/(π_t^ιπ̄^{1−ι}))X_{t,s+1}`. -/
theorem appx_8_2 (ι πbar : ℝ) (π : ℕ → ℝ) (t s : ℕ) :
    xIdx ι πbar π t (s + 1) = π t ^ ι * πbar ^ (1 - ι) / π (t + 1) * xIdx ι πbar π (t + 1) s := by
  unfold xIdx
  rw [prod_range_succ']
  simp only [add_zero, mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [show t + (i + 1) = t + 1 + i by ring]

/-- **(4.63)** (HM, p. 199): under the indexation rule `P_{u+1}(j) = π_u^ιπ̄^{1−ι}P_u(j)` from `t`
on
and `π_{u+1} = P_{u+1}/P_u`, the relative price is `P_{t+s}(j)/P_{t+s} = X_{t,s}p_t`. -/
theorem eq_4_63 {ι πbar : ℝ} (P Pj π : ℕ → ℝ) (hP : ∀ u, 0 < P u) (t : ℕ)
    (hrule : ∀ u, Pj (t + u + 1) = π (t + u) ^ ι * πbar ^ (1 - ι) * Pj (t + u))
    (hπ : ∀ u, π (u + 1) = P (u + 1) / P u) (s : ℕ) :
    Pj (t + s) / P (t + s) = xIdx ι πbar π t s * (Pj t / P t) := by
  induction s with
  | zero => simp [xIdx]
  | succ s ih =>
    have h1 := hP (t + s)
    have h2 := hP (t + s + 1)
    have e : xIdx ι πbar π t (s + 1) * (Pj t / P t) =
        (π (t + s) ^ ι * πbar ^ (1 - ι) / π (t + s + 1)) * (xIdx ι πbar π t s * (Pj t / P t)) := by
      unfold xIdx; rw [prod_range_succ]; ring
    rw [e, ← ih, show t + (s + 1) = t + s + 1 by ring, hrule s, hπ (t + s)]
    field_simp

/-- HM, p. 200: the profit `X^{1−ε}p^{1−ε}Y − mc(X^{−ε}p^{−ε}Y + AF)` of a producer with relative
price `p` has derivative `(Y(j)/(θp))((1 + θ)mc − pX)`, `Y(j) = X^{−ε}p^{−ε}Y`; summing the
discounted terms gives (4.65). -/
theorem eq_4_65_term {θ X mc Y AF p : ℝ} (hθ : 0 < θ) (hX : 0 < X) (hp : 0 < p) :
    HasDerivAt (fun q => X ^ (1 - (1 + θ) / θ) * q ^ (1 - (1 + θ) / θ) * Y -
        mc * (X ^ (-((1 + θ) / θ)) * q ^ (-((1 + θ) / θ)) * Y + AF))
      (X ^ (-((1 + θ) / θ)) * p ^ (-((1 + θ) / θ)) * Y / (θ * p) * ((1 + θ) * mc - p * X)) p := by
  have h1 := (Real.hasDerivAt_rpow_const (p := 1 - (1 + θ) / θ) (Or.inl hp.ne')).const_mul
    (X ^ (1 - (1 + θ) / θ)) |>.mul_const Y
  have h2 := ((Real.hasDerivAt_rpow_const (p := -((1 + θ) / θ)) (Or.inl hp.ne')).const_mul
    (X ^ (-((1 + θ) / θ))) |>.mul_const Y |>.add_const AF).const_mul mc
  convert h1.sub h2 using 1
  have hX1 : X ^ (1 - (1 + θ) / θ) = X * X ^ (-((1 + θ) / θ)) := by
    rw [show 1 - (1 + θ) / θ = 1 + -((1 + θ) / θ) by ring, Real.rpow_add hX, Real.rpow_one]
  have hp1 : p ^ (1 - (1 + θ) / θ - 1) = p ^ (-((1 + θ) / θ)) := by ring_nf
  have hp2 : p ^ (-((1 + θ) / θ) - 1) = p ^ (-((1 + θ) / θ)) / p := by
    rw [Real.rpow_sub_one hp.ne']
  rw [hX1, hp1, hp2]
  field_simp
  ring

/-- **(4.66a)** (HM, p. 200): if the discounted first-order condition (4.65)
`Σₛ(βϕ)^sΛ_{t+s}((1 + θ)mc_{t+s} − pX_{t,s})Y_{t+s}(j)/θ = 0` holds (summable terms), then
`p = (1 + θ)Ψ₁/Ψ₂` with `Ψ₁ = Σ(βϕ)^sΛmcY(j)`, `Ψ₂ = Σ(βϕ)^sΛXY(j)`. -/
theorem eq_4_66a {θ p : ℝ} (hθ : 0 < θ) (d Λ mc X Yj : ℕ → ℝ)
    (h1 : Summable fun s => d s * Λ s * mc s * Yj s) (h2 : Summable fun s => d s * Λ s * X s * Yj s)
    (hΨ2 : ∑' s, d s * Λ s * X s * Yj s ≠ 0)
    (hfoc : ∑' s, d s * Λ s * ((1 + θ) * mc s - p * X s) * Yj s / θ = 0) :
    p = (1 + θ) * (∑' s, d s * Λ s * mc s * Yj s) / ∑' s, d s * Λ s * X s * Yj s := by
  have e : (fun s => d s * Λ s * ((1 + θ) * mc s - p * X s) * Yj s / θ) =
      fun s => (1 + θ) / θ * (d s * Λ s * mc s * Yj s) - p / θ * (d s * Λ s * X s * Yj s) := by
    funext s; field_simp
  rw [e, (h1.mul_left _).tsum_sub (h2.mul_left _), tsum_mul_left, tsum_mul_left] at hfoc
  rw [eq_div_iff hΨ2]
  field_simp at hfoc
  linarith

/-- HM, (4.66a), p. 200: the sum `Ψ₁_t = Σₛ(βϕ)^sΛ_{t+s}mc_{t+s}X_{t,s}^{−ε}p_t^{−ε}Y_{t+s}`. -/
noncomputable def psi1 (θ ι πbar bϕ : ℝ) (π p Λ mc Y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑' s, bϕ ^ s * Λ (t + s) * mc (t + s) *
    (xIdx ι πbar π t s * p t) ^ (-((1 + θ) / θ)) * Y (t + s)

/-- HM, (4.66a), p. 200: the sum `Ψ₂_t = Σₛ(βϕ)^sΛ_{t+s}X_{t,s}·X_{t,s}^{−ε}p_t^{−ε}Y_{t+s}`. -/
noncomputable def psi2 (θ ι πbar bϕ : ℝ) (π p Λ Y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑' s, bϕ ^ s * Λ (t + s) * xIdx ι πbar π t s *
    (xIdx ι πbar π t s * p t) ^ (-((1 + θ) / θ)) * Y (t + s)

/-- **(4.66b)** (HM, pp. 200 and 219–220), in levels: `Ψ₁_t = Λ_tmc_tp_t^{−ε}Y_t +
βϕ(π_t^ιπ̄^{1−ι}p_t/(π_{t+1}p_{t+1}))^{−ε}Ψ₁_{t+1}` (perfect foresight, summable sum). -/
theorem eq_4_66b {θ ι πbar bϕ : ℝ} {π p Λ mc Y : ℕ → ℝ} (hπ : ∀ t, 0 < π t) (hb : 0 < πbar)
    (hp : ∀ t, 0 < p t) (t : ℕ)
    (hs : Summable fun s => bϕ ^ s * Λ (t + s) * mc (t + s) *
      (xIdx ι πbar π t s * p t) ^ (-((1 + θ) / θ)) * Y (t + s)) :
    psi1 θ ι πbar bϕ π p Λ mc Y t = Λ t * mc t * p t ^ (-((1 + θ) / θ)) * Y t +
      bϕ * (π t ^ ι * πbar ^ (1 - ι) * p t / (π (t + 1) * p (t + 1))) ^ (-((1 + θ) / θ)) *
        psi1 θ ι πbar bϕ π p Λ mc Y (t + 1) := by
  unfold psi1
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  have hx0 : xIdx ι πbar π t 0 = 1 := by simp [xIdx]
  simp only [pow_zero, one_mul, add_zero, hx0]
  congr 1
  refine tsum_congr fun s => ?_
  have hX := xIdx_pos (ι := ι) hπ hb (t + 1) s
  have hpt := hp t
  have hpt1 := hp (t + 1)
  have hπt := hπ t
  have hπt1 := hπ (t + 1)
  have e1 : xIdx ι πbar π t (s + 1) * p t =
      (π t ^ ι * πbar ^ (1 - ι) * p t / (π (t + 1) * p (t + 1))) *
        (xIdx ι πbar π (t + 1) s * p (t + 1)) := by
    rw [appx_8_2]; field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity), show t + (s + 1) = t + 1 + s by ring,
    pow_succ]
  ring

/-- **(4.66c)** (HM, pp. 200 and 220–221), in levels: `Ψ₂_t = Λ_tp_t^{−ε}Y_t +
βϕ(π_t^ιπ̄^{1−ι}/π_{t+1})^{1−ε}(p_t/p_{t+1})^{−ε}Ψ₂_{t+1}` (`1 − ε = −1/θ`). -/
theorem eq_4_66c {θ ι πbar bϕ : ℝ} {π p Λ Y : ℕ → ℝ} (hπ : ∀ t, 0 < π t) (hb : 0 < πbar)
    (hp : ∀ t, 0 < p t) (t : ℕ)
    (hs : Summable fun s => bϕ ^ s * Λ (t + s) * xIdx ι πbar π t s *
      (xIdx ι πbar π t s * p t) ^ (-((1 + θ) / θ)) * Y (t + s)) :
    psi2 θ ι πbar bϕ π p Λ Y t = Λ t * p t ^ (-((1 + θ) / θ)) * Y t +
      bϕ * (π t ^ ι * πbar ^ (1 - ι) / π (t + 1)) ^ (1 - (1 + θ) / θ) *
        (p t / p (t + 1)) ^ (-((1 + θ) / θ)) * psi2 θ ι πbar bϕ π p Λ Y (t + 1) := by
  unfold psi2
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  have hx0 : xIdx ι πbar π t 0 = 1 := by simp [xIdx]
  simp only [pow_zero, one_mul, add_zero, hx0, mul_one]
  congr 1
  refine tsum_congr fun s => ?_
  set c := π t ^ ι * πbar ^ (1 - ι) / π (t + 1) with hcdef
  have hc : 0 < c :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (hπ t) _) (Real.rpow_pos_of_pos hb _)) (hπ _)
  have hX := xIdx_pos (ι := ι) hπ hb (t + 1) s
  have hpt := hp t
  have hpt1 := hp (t + 1)
  have e0 : xIdx ι πbar π t (s + 1) = c * xIdx ι πbar π (t + 1) s := appx_8_2 ι πbar π t s
  have e1 : xIdx ι πbar π t (s + 1) * p t =
      (c * (p t / p (t + 1))) * (xIdx ι πbar π (t + 1) s * p (t + 1)) := by
    rw [e0]; field_simp
  have hcε : c * c ^ (-((1 + θ) / θ)) = c ^ (1 - (1 + θ) / θ) := by
    rw [show 1 - (1 + θ) / θ = 1 + -((1 + θ) / θ) by ring, Real.rpow_add hc, Real.rpow_one]
  rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le (by positivity),
    e0, show t + (s + 1) = t + 1 + s by ring, pow_succ, ← hcε]
  ring

/-- HM, (4.66b)–(4.66c), p. 200: in the scaled variables `ψᵢ = A_t^{η−1}Ψᵢ` (with
`Λ_{t+s}Y_{t+s} = λ_{t+s}y_{t+s}A_{t+s}^{1−η}` and `A_{t+s} = a^sA_t`) each discounted term
`(βϕ)^sA_{t+s}^{1−η}` becomes `A_t^{1−η}(βa^{1−η}ϕ)^s`: the discount factor `βa^{1−η}ϕ`. -/
theorem psi_scaling {a A bϕ η : ℝ} (ha : 0 < a) (hA : 0 < A) (s : ℕ) :
    bϕ ^ s * (a ^ s * A) ^ (1 - η) = A ^ (1 - η) * (bϕ * a ^ (1 - η)) ^ s := by
  rw [Real.mul_rpow (pow_pos ha s).le hA.le, mul_pow, ← Real.rpow_natCast (a ^ (1 - η)),
    ← Real.rpow_mul ha.le, ← Real.rpow_natCast a s, ← Real.rpow_mul ha.le,
    mul_comm (s : ℝ) (1 - η)]
  ring

/-- **(4.66d)** (HM, pp. 201 and 221): with a mass `1 − ϕ` of optimisers at `P_t(A)` and a mass `ϕ`
of rule-of-thumb producers at `P_t(N) = π_{t−1}^ιπ̄^{1−ι}P_{t−1}`, the price index
`P_t^{−1/θ} = (1 − ϕ)P_t(A)^{−1/θ} + ϕP_t(N)^{−1/θ}` gives
`1 = (1 − ϕ)p_t^{−1/θ} + ϕ(π_{t−1}^ιπ̄^{1−ι}/π_t)^{−1/θ}` with `π_t = P_t/P_{t−1}`. -/
theorem eq_4_66d {θ ϕ ι πbar Pt Pm PA πm : ℝ} (hPt : 0 < Pt) (hPm : 0 < Pm) (hPA : 0 < PA)
    (hπm : 0 < πm) (hb : 0 < πbar)
    (h : Pt ^ (-(1 / θ)) = (1 - ϕ) * PA ^ (-(1 / θ)) +
      ϕ * (πm ^ ι * πbar ^ (1 - ι) * Pm) ^ (-(1 / θ))) :
    1 = (1 - ϕ) * (PA / Pt) ^ (-(1 / θ)) +
      ϕ * (πm ^ ι * πbar ^ (1 - ι) / (Pt / Pm)) ^ (-(1 / θ)) := by
  have hc : 0 < πm ^ ι * πbar ^ (1 - ι) :=
    mul_pos (Real.rpow_pos_of_pos hπm _) (Real.rpow_pos_of_pos hb _)
  have hq : πm ^ ι * πbar ^ (1 - ι) / (Pt / Pm) = πm ^ ι * πbar ^ (1 - ι) * Pm / Pt := by
    field_simp
  rw [hq, Real.div_rpow hPA.le hPt.le, Real.div_rpow (by positivity) hPt.le]
  have : 0 < Pt ^ (-(1 / θ)) := Real.rpow_pos_of_pos hPt _
  field_simp
  linarith

/-- **(4.66e)** (HM, pp. 201 and 221): with the demands (4.39),
`Ỹ = ∫Y(j)dj = (P̃/P)^{−ε}Y` where `P̃^{−ε} = ∫P(j)^{−ε}dj`: `Ỹ = s_YY`. -/
theorem eq_4_66e {ε P Y : ℝ} (hP : 0 < P) (Pj : ℝ → ℝ) (hPj : ∀ j, 0 < Pj j) :
    ∫ j in Set.Icc (0 : ℝ) 1, (Pj j / P) ^ (-ε) * Y =
      ((∫ j in Set.Icc (0 : ℝ) 1, Pj j ^ (-ε)) / P ^ (-ε)) * Y := by
  have e : (fun j => (Pj j / P) ^ (-ε) * Y) = fun j => Pj j ^ (-ε) * (Y / P ^ (-ε)) := by
    funext j
    rw [Real.div_rpow (hPj j).le hP.le]
    ring
  rw [e, MeasureTheory.integral_mul_const]
  ring

/-- **(4.66f)** (HM, pp. 201 and 221), **corrected weight**: with
`P̃_t^{−ε} = (1 − ϕ)P_t(A)^{−ε} + ϕ(π_{t−1}^ιπ̄^{1−ι}P̃_{t−1})^{−ε}` (weight `ϕ` on the
non-optimisers), the dispersion `s_{Y,t} = (P̃_t/P_t)^{−ε}` follows
`s_{Y,t} = (1 − ϕ)p_t^{−ε} + ϕ(π_{t−1}^ιπ̄^{1−ι}/π_t)^{−ε}s_{Y,t−1}`. -/
theorem eq_4_66f {ε ϕ ι πbar Pt Pm PA Ptil Ptilm πm : ℝ} (hPt : 0 < Pt) (hPm : 0 < Pm)
    (hPA : 0 < PA) (hπm : 0 < πm) (hb : 0 < πbar) (hPtm : 0 < Ptilm)
    (h : Ptil = (1 - ϕ) * PA ^ (-ε) + ϕ * (πm ^ ι * πbar ^ (1 - ι) * Ptilm) ^ (-ε)) :
    Ptil / Pt ^ (-ε) = (1 - ϕ) * (PA / Pt) ^ (-ε) +
      ϕ * (πm ^ ι * πbar ^ (1 - ι) / (Pt / Pm)) ^ (-ε) * (Ptilm / Pm) ^ (-ε) := by
  have hc : 0 < πm ^ ι * πbar ^ (1 - ι) :=
    mul_pos (Real.rpow_pos_of_pos hπm _) (Real.rpow_pos_of_pos hb _)
  rw [h, Real.div_rpow hPA.le hPt.le, Real.div_rpow hc.le (div_pos hPt hPm).le,
    Real.div_rpow hPt.le hPm.le, Real.div_rpow hPtm.le hPm.le,
    Real.mul_rpow hc.le hPtm.le]
  have h1 : 0 < Pt ^ (-ε) := Real.rpow_pos_of_pos hPt _
  have h2 : 0 < Pm ^ (-ε) := Real.rpow_pos_of_pos hPm _
  field_simp

/-- HM, Appendix A.8, pp. 220–221, **the printed recursion is wrong**: the printed
`P̃_t^{−ε} = (1 − ϕ)P_t(j)^{−ε} + (1 − ϕ)(π_{t−1}^ιπ̄^{1−ι}P̃_{t−1})^{−ε}` fails at the
zero-inflation stationary state with all prices equal to one (`π = π̄ = 1`) unless `ϕ = 1/2`,
while the corrected recursion (weight `ϕ`) holds there for every `ϕ`. -/
theorem appx_8_printed_false {ε ι ϕ : ℝ} (hϕ : ϕ ≠ 1 / 2) :
    (1 : ℝ) ^ (-ε) ≠ (1 - ϕ) * (1 : ℝ) ^ (-ε) + (1 - ϕ) * ((1 : ℝ) ^ ι * 1 ^ (1 - ι) * 1) ^ (-ε) ∧
      (1 : ℝ) ^ (-ε) = (1 - ϕ) * (1 : ℝ) ^ (-ε) + ϕ * ((1 : ℝ) ^ ι * 1 ^ (1 - ι) * 1) ^ (-ε) := by
  simp only [Real.one_rpow, mul_one]
  refine ⟨fun h => hϕ (by linarith), by ring⟩

/-- HM, p. 201: at `π_t = π_{t−1} = π̄`, (4.66d) `1 = (1 − ϕ)p^{−1/θ} + ϕ` gives `p = 1`. -/
theorem nk_price_ss_p {θ ϕ ι πbar p : ℝ} (hθ : 0 < θ) (hϕ : ϕ < 1) (hb : 0 < πbar) (hp : 0 < p)
    (h : 1 = (1 - ϕ) * p ^ (-(1 / θ)) + ϕ * (πbar ^ ι * πbar ^ (1 - ι) / πbar) ^ (-(1 / θ))) :
    p = 1 := by
  have hb1 : πbar ^ ι * πbar ^ (1 - ι) / πbar = 1 := by
    rw [← Real.rpow_add hb, add_sub_cancel, Real.rpow_one, div_self hb.ne']
  rw [hb1, Real.one_rpow, mul_one] at h
  have hpp : p ^ (-(1 / θ)) = 1 := by
    have : (1 - ϕ) * (p ^ (-(1 / θ)) - 1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by linarith)
    linarith
  have := congrArg (fun z => z ^ (-θ)) hpp
  simp only [Real.one_rpow] at this
  rwa [← Real.rpow_mul hp.le, show -(1 / θ) * -θ = 1 by field_simp, Real.rpow_one] at this

/-- HM, p. 201: with `p = 1` and `π_t = π_{t−1} = π̄`, (4.66f) `s = (1 − ϕ) + ϕs` gives
`s_Y = 1`. -/
theorem nk_price_ss_s {ϕ s : ℝ} (hϕ : ϕ < 1) (h : s = (1 - ϕ) * 1 + ϕ * 1 * s) : s = 1 := by
  have : (1 - ϕ) * (s - 1) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left (by linarith)
  linarith

/-- **(4.68a)–(4.68b)** (HM, p. 201): at the stationary solution (`p = 1`, constant inflation)
the recursions (4.66b)–(4.66c) are `ψ = λymc + bψ` and `ψ = λy + bψ` (`b = βa^{1−η}ϕ < 1`), so
`ψ₁ = λymc/(1 − b)` and `ψ₂ = λy/(1 − b)`. -/
theorem eq_4_68ab {b lam y mc ψ1 ψ2 : ℝ} (hb : b < 1) (h1 : ψ1 = lam * mc * y + b * ψ1)
    (h2 : ψ2 = lam * y + b * ψ2) : ψ1 = lam * y * mc / (1 - b) ∧ ψ2 = lam * y / (1 - b) := by
  have hb' : (1 : ℝ) - b ≠ 0 := by linarith
  constructor <;> rw [eq_div_iff hb'] <;> linarith

/-- **(4.68c)** (HM, p. 201): with `p = 1`, (4.66a) `p = (1 + θ)ψ₁/ψ₂` gives `mc = 1/(1 + θ)`. -/
theorem eq_4_68c {θ b lam y mc : ℝ} (hθ : 0 < θ) (hb : b < 1) (hl : 0 < lam) (hy : 0 < y)
    (h : 1 = (1 + θ) * (lam * y * mc / (1 - b)) / (lam * y / (1 - b))) : mc = 1 / (1 + θ) := by
  have hb' : (1 : ℝ) - b ≠ 0 := by linarith
  have h1 : (1 : ℝ) + θ ≠ 0 := by linarith
  have : (1 + θ) * (lam * y * mc / (1 - b)) / (lam * y / (1 - b)) = (1 + θ) * mc := by
    field_simp
  rw [this] at h
  field_simp
  linarith

/-- The log-linearisation lemma: for `A, B > 0`, `τ ↦ log(Ae^{τu} + Be^{τv})` has derivative
`(Au + Bv)/(A + B)` at `0`, the share-weighted average of the log-derivatives. -/
theorem loglin_two {A B u v : ℝ} (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (fun τ => Real.log (A * Real.exp (τ * u) + B * Real.exp (τ * v)))
      ((A * u + B * v) / (A + B)) 0 := by
  have hu : HasDerivAt (fun τ => τ * u) u 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const u
  have hv : HasDerivAt (fun τ => τ * v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const v
  have hs := (hu.exp.const_mul A).add (hv.exp.const_mul B)
  have := hs.log (by simp only [Pi.add_apply, zero_mul, Real.exp_zero, mul_one]; positivity)
  convert this using 1
  simp only [Pi.add_apply, zero_mul, Real.exp_zero, one_mul, mul_one]

/-- Along the path `x_k e^{τ x̂_k}` a monomial `Π x_k^{e_k}` is `Π x_k^{e_k}·exp(τΣe_kx̂_k)`
(the reason each term of (4.66b)–(4.66d) is an exponential in `τ`). -/
theorem exp_monomial {x e xh τ : ℝ} (hx : 0 < x) :
    (x * Real.exp (τ * xh)) ^ e = x ^ e * Real.exp (τ * (e * xh)) := by
  rw [Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

/-- **(A.8.4b)** (HM, p. 222): at the stationary solution the two terms of (4.66b) are the
shares `1 − b` and `b` of `ψ₁` (`b = βϕa^{1−η}`); along a direction of log-deviations the first
term moves with `λ̂ + m̂c − εp̂ + ŷ` and the second with `−ε(ιπ̂ + p̂) + ε(p̂' + π̂') + ψ̂₁'`, so
the
log-derivative of the right-hand side is the printed (A.8.4b). -/
theorem appx_8_4b {b ψ ε ι lh mch ph yh πh ph' πh' ψh' : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hψ : 0 < ψ) :
    HasDerivAt (fun τ => Real.log ((1 - b) * ψ * Real.exp (τ * (lh + mch - ε * ph + yh)) +
        b * ψ * Real.exp (τ * (-ε * (ι * πh + ph) + ε * (ph' + πh') + ψh'))))
      ((1 - b) * (-ε * ph + yh + mch + lh) - ε * b * (ι * πh + ph) +
        ε * b * (ph' + πh') + b * ψh') 0 := by
  have := loglin_two (A := (1 - b) * ψ) (B := b * ψ) (u := lh + mch - ε * ph + yh)
    (v := -ε * (ι * πh + ph) + ε * (ph' + πh') + ψh') (by nlinarith) (by positivity)
  convert this using 1
  field_simp
  ring

/-- **(A.8.4c)** (HM, p. 222): likewise for (4.66c), whose second term moves with
`(1 − ε)(ιπ̂ − π̂') − ε(p̂ − p̂') + ψ̂₂'` (`1 − ε = −1/θ`). -/
theorem appx_8_4c {b ψ θ ι lh ph yh πh ph' πh' ψh' : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hψ : 0 < ψ) (hθ : 0 < θ) :
    HasDerivAt (fun τ => Real.log ((1 - b) * ψ *
        Real.exp (τ * (lh - (1 + θ) / θ * ph + yh)) +
        b * ψ * Real.exp (τ * (-(1 / θ) * (ι * πh - πh') - (1 + θ) / θ * (ph - ph') + ψh'))))
      ((1 - b) * (-((1 + θ) / θ) * ph + yh + lh) - (1 + θ) / θ * b * (ph - ph') -
        1 / θ * b * (ι * πh - πh') + b * ψh') 0 := by
  have := loglin_two (A := (1 - b) * ψ) (B := b * ψ) (u := lh - (1 + θ) / θ * ph + yh)
    (v := -(1 / θ) * (ι * πh - πh') - (1 + θ) / θ * (ph - ph') + ψh') (by nlinarith)
    (by positivity)
  convert this using 1
  field_simp
  ring

/-- **(A.8.4d)** (HM, p. 222): the log of the right-hand side of (4.66d),
`(1 − ϕ)p^{−1/θ} + ϕ(π_{t−1}^ιπ̄^{1−ι}/π_t)^{−1/θ}`, has derivative
`−(1/θ)[(1 − ϕ)p̂ + ϕ(ιπ̂_{t−1} − π̂_t)]`; since the left-hand side is constant it vanishes, giving
`p̂_t = ϕ/(1 − ϕ)·(π̂_t − ιπ̂_{t−1})`. -/
theorem appx_8_4d {ϕ θ ι ph πh πmh : ℝ} (hϕ0 : 0 < ϕ) (hϕ1 : ϕ < 1) (hθ : 0 < θ)
    (h : ((1 - ϕ) * (-(1 / θ) * ph) + ϕ * (-(1 / θ) * (ι * πmh - πh))) / ((1 - ϕ) + ϕ) = 0) :
    HasDerivAt (fun τ => Real.log ((1 - ϕ) * Real.exp (τ * (-(1 / θ) * ph)) +
        ϕ * Real.exp (τ * (-(1 / θ) * (ι * πmh - πh)))))
      (((1 - ϕ) * (-(1 / θ) * ph) + ϕ * (-(1 / θ) * (ι * πmh - πh))) / ((1 - ϕ) + ϕ)) 0 ∧
      ph = ϕ / (1 - ϕ) * (πh - ι * πmh) := by
  refine ⟨loglin_two (by linarith) hϕ0, ?_⟩
  have h1 : (1 : ℝ) - ϕ ≠ 0 := by linarith
  rw [show (1 - ϕ) + ϕ = 1 by ring, div_one] at h
  field_simp at h ⊢
  linarith

/-- HM, p. 222: subtracting (A.8.4c) from (A.8.4b) and using (A.8.4a) `p̂ = ψ̂₁ − ψ̂₂`,
`p̂_t = (1 − b)m̂c_t − ιbπ̂_t + bπ̂_{t+1} + bp̂_{t+1}` (`b = βϕa^{1−η}`). -/
theorem appx_8_pc {b θ ι ph ψ1 ψ2 yh mch lh πh ph' πh' ψ1' ψ2' : ℝ} (hθ : 0 < θ)
    (ha : ph = ψ1 - ψ2) (ha' : ph' = ψ1' - ψ2')
    (hb : ψ1 = (1 - b) * (-((1 + θ) / θ) * ph + yh + mch + lh) -
      (1 + θ) / θ * b * (ι * πh + ph) + (1 + θ) / θ * b * (ph' + πh') + b * ψ1')
    (hc : ψ2 = (1 - b) * (-((1 + θ) / θ) * ph + yh + lh) - (1 + θ) / θ * b * (ph - ph') -
      1 / θ * b * (ι * πh - πh') + b * ψ2') :
    ph = (1 - b) * mch - ι * b * πh + b * πh' + b * ph' := by
  have hε : (1 + θ) / θ - 1 / θ = 1 := by field_simp; ring
  rw [ha, hb, hc]
  linear_combination (-b) * ha' + (b * πh' - ι * b * πh) * hε

/-- HM, p. 222, **the hybrid New Keynesian Phillips curve**: from `p̂_t = (1 − b)m̂c_t − ιbπ̂_t +
bπ̂_{t+1} + bp̂_{t+1}` and (A.8.4d) at `t` and `t + 1`, with `b = ϕβ̃`, `β̃ = βa^{1−η}`:
`π̂_t = (1 − ϕ)(1 − β̃ϕ)/(ϕ(1 + ιβ̃))·m̂c_t + ι/(1 + ιβ̃)·π̂_{t−1} + β̃/(1 + ιβ̃)·π̂_{t+1}`. -/
theorem appx_8_nkpc {ϕ bt ι mch πh πm πp ph ph' : ℝ} (hϕ0 : 0 < ϕ) (hϕ1 : ϕ < 1)
    (hbt : 0 < bt) (hι : 0 ≤ ι)
    (hpc : ph = (1 - ϕ * bt) * mch - ι * (ϕ * bt) * πh + ϕ * bt * πp + ϕ * bt * ph')
    (hd : ph = ϕ / (1 - ϕ) * (πh - ι * πm)) (hd' : ph' = ϕ / (1 - ϕ) * (πp - ι * πh)) :
    πh = (1 - ϕ) * (1 - bt * ϕ) / (ϕ * (1 + ι * bt)) * mch + ι / (1 + ι * bt) * πm +
      bt / (1 + ι * bt) * πp := by
  have h1 : (1 : ℝ) - ϕ ≠ 0 := by linarith
  have h2 : 0 < 1 + ι * bt := by positivity
  rw [hd, hd'] at hpc
  field_simp at hpc ⊢
  linear_combination hpc

end HM.PerturbationApplications
