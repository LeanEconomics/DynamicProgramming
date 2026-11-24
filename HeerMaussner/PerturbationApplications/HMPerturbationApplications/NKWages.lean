/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationApplications.NKPrices

/-!
# Wage staggering and the wage block

HM, §4.6.3–§4.6.4, pp. 202–206, and Appendix A.9, pp. 223–224. The union re-optimises the wage of
a fraction `1 − ϕ_L` of labour services; the others are indexed,
`W_t(h) = aπ_{t−1}^{ι_L}π̄^{1−ι_L}W_{t−1}(h)` (4.69). Write `ε = (1 + θ_L)/θ_L`.

* `eq_4_70`: the real wage per efficiency unit of a union that last re-optimised at `t` is
  `W_{t+s}(h)/(A_{t+s}P_{t+s}) = X^L_{t,s}w^o_t` with the same `X_{t,s}` as (4.63) (the factor `a`
  cancels against `A_{t+s} = aA_{t+s−1}`). (The book's (4.70) writes "`1` for `s = 1`" for `s = 0`.)
* `eq_4_71_term`: the derivative of each term of the union's objective is
  `(1/θ_L)[−X + (1 + θ_L)w_{t+s}/w^o]L_{t+s}(h)`, which gives (4.71); `eq_4_72a`: its solution
  `w^o = (1 + θ_L)Ξ₁/Ξ₂`.
* `appx_9_xi1`, `appx_9_xi2`: the sums `Ξ₁`, `Ξ₂` of (A.9.1)–(A.9.2) are the price-block sums
  `psi1`, `psi2` with `mc := w`, `p := w^o` and `Y := w̃^εL̃`, so their recursions (4.72b)–(4.72c)
  in
  levels follow from `eq_4_66b`, `eq_4_66c`.
* `wage_discount_corrected`, `union_real_profit`, **correction** (moderate confidence, §4.6.3 and
  A.9): the union's real profits in final-good units are `A_{t+s}(X^Lw^o − w_{t+s})L`, not the
  book's `(X^Lw^o − w_{t+s})L`; with `Λ_{t+s} = λ_{t+s}A_{t+s}^{−η}` the scaled discount factor is
  then `βa^{1−η}ϕ_L` (as in the price block), not the printed `βa^{−η}ϕ_L` of (4.72b), (4.72c),
  (4.74a), (4.74b), (4.78v), (4.78w). The stationary solution is unaffected (`eq_4_74`).
* `eq_4_72d`, `eq_4_72e`, `eq_4_72f`: the wage index, `L = s_LL̃` and the wage-dispersion
  recursion.
* `eq_4_74`, `eq_4_74c`, `nk_wage_ss_w`: the stationary solution `w^o = w̃`, `s_L = 1`, `L = L̃`,
  `ξ₁ = λwL̃/(1 − b)`, `ξ₂ = λL̃/(1 − b)` (for any discount factor `b < 1`) and
  `w^o = w̃ = (1 + θ_L)w`; §4.6.4: `w = w̃/(1 + θ_L)`.
-/

namespace HM.PerturbationApplications

open Finset

/-- **(4.70)** (HM, p. 202): under (4.69) from `t` on, `A_{u+1} = aA_u` and `π_{u+1} = P_{u+1}/P_u`,
the real wage per efficiency unit is `W_{t+s}(h)/(A_{t+s}P_{t+s}) = X^L_{t,s}w^o_t`. -/
theorem eq_4_70 {ι πbar a : ℝ} (ha : 0 < a) (P A Wh π : ℕ → ℝ) (hP : ∀ u, 0 < P u)
    (hA : ∀ u, 0 < A u) (t : ℕ) (hAg : ∀ u, A (u + 1) = a * A u)
    (hrule : ∀ u, Wh (t + u + 1) = a * π (t + u) ^ ι * πbar ^ (1 - ι) * Wh (t + u))
    (hπ : ∀ u, π (u + 1) = P (u + 1) / P u) (s : ℕ) :
    Wh (t + s) / (A (t + s) * P (t + s)) = xIdx ι πbar π t s * (Wh t / (A t * P t)) := by
  induction s with
  | zero => simp [xIdx]
  | succ s ih =>
    have h1 := hP (t + s)
    have h2 := hP (t + s + 1)
    have h3 := hA (t + s)
    have e : xIdx ι πbar π t (s + 1) * (Wh t / (A t * P t)) =
        (π (t + s) ^ ι * πbar ^ (1 - ι) / π (t + s + 1)) *
          (xIdx ι πbar π t s * (Wh t / (A t * P t))) := by
      unfold xIdx; rw [prod_range_succ]; ring
    rw [e, ← ih, show t + (s + 1) = t + s + 1 by ring, hrule s, hπ (t + s), hAg (t + s)]
    field_simp

/-- HM, (4.71), p. 202: the term `(Xw − c)(Xw/w̃)^{−ε}L̃` of the union's objective has derivative
`(1/θ)[−X + (1 + θ)c/w]·(Xw/w̃)^{−ε}L̃` in `w = w^o_t` (`c = w_{t+s}`, `ε = (1 + θ)/θ`). -/
theorem eq_4_71_term {θ X c wt Lt w : ℝ} (hθ : 0 < θ) (hX : 0 < X) (hwt : 0 < wt) (hw : 0 < w) :
    HasDerivAt (fun v => (X * v - c) * (X * v / wt) ^ (-((1 + θ) / θ)) * Lt)
      (1 / θ * (-X + (1 + θ) * c / w) * ((X * w / wt) ^ (-((1 + θ) / θ)) * Lt)) w := by
  have hk : ∀ v, 0 < v → (X * v / wt) ^ (-((1 + θ) / θ)) =
      (X / wt) ^ (-((1 + θ) / θ)) * v ^ (-((1 + θ) / θ)) := fun v hv => by
    rw [show X * v / wt = X / wt * v by ring, Real.mul_rpow (div_pos hX hwt).le hv.le]
  have h1 := ((((hasDerivAt_id w).const_mul X).sub_const c).mul
    ((Real.hasDerivAt_rpow_const (p := -((1 + θ) / θ)) (Or.inl hw.ne')).const_mul
      ((X / wt) ^ (-((1 + θ) / θ))))).mul_const Lt
  have hev : (fun v => (X * v - c) * (X * v / wt) ^ (-((1 + θ) / θ)) * Lt) =ᶠ[nhds w]
      fun v => (X * id v - c) * ((X / wt) ^ (-((1 + θ) / θ)) * v ^ (-((1 + θ) / θ))) * Lt := by
    filter_upwards [lt_mem_nhds hw] with v hv
    rw [hk v hv]; rfl
  refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hk w hw, Real.rpow_sub_one hw.ne']
  simp only [id, mul_one]
  field_simp
  ring

/-- **(4.72a)** (HM, p. 203): if the first-order condition (4.71)
`Σₛdₛ(−Xₛ + (1 + θ)cₛ/w)Lₛ = 0` holds (summable terms), `w = (1 + θ)Ξ₁/Ξ₂` with
`Ξ₁ = ΣdₛcₛLₛ`, `Ξ₂ = ΣdₛXₛLₛ`. -/
theorem eq_4_72a {θ w : ℝ} (hw : 0 < w) (d c X L : ℕ → ℝ) (h1 : Summable fun s => d s * c s * L s)
    (h2 : Summable fun s => d s * X s * L s) (hΞ2 : ∑' s, d s * X s * L s ≠ 0)
    (hfoc : ∑' s, d s * (-X s + (1 + θ) * c s / w) * L s = 0) :
    w = (1 + θ) * (∑' s, d s * c s * L s) / ∑' s, d s * X s * L s := by
  have e : (fun s => d s * (-X s + (1 + θ) * c s / w) * L s) =
      fun s => (1 + θ) / w * (d s * c s * L s) - d s * X s * L s := by
    funext s; field_simp; ring
  rw [e, (h1.mul_left _).tsum_sub h2, tsum_mul_left] at hfoc
  rw [eq_div_iff hΞ2]
  field_simp at hfoc
  linarith

/-- **(A.9.1)**, **(4.72b)** in levels (HM, pp. 203 and 223–224): `Ξ₁` is the price-block sum `psi1`
with `mc := w`, `p := w^o` and `Y := w̃^εL̃`, since `(Xw^o/w̃)^{−ε} = (Xw^o)^{−ε}w̃^ε`; its
recursion
is `eq_4_66b`. -/
theorem appx_9_xi1 {θ ι πbar bϕ : ℝ} {π wo Λ w wt Lt : ℕ → ℝ} (hπ : ∀ t, 0 < π t)
    (hb : 0 < πbar) (hwo : ∀ t, 0 < wo t) (hwt : ∀ t, 0 < wt t) (t : ℕ) :
    (∑' s, bϕ ^ s * Λ (t + s) * w (t + s) *
      (xIdx ι πbar π t s * wo t / wt (t + s)) ^ (-((1 + θ) / θ)) * Lt (t + s)) =
      psi1 θ ι πbar bϕ π wo Λ w (fun u => wt u ^ ((1 + θ) / θ) * Lt u) t := by
  unfold psi1
  refine tsum_congr fun s => ?_
  have hX := xIdx_pos (ι := ι) hπ hb t s
  have h1 := hwo t
  have h2 := hwt (t + s)
  rw [Real.div_rpow (by positivity) h2.le, Real.rpow_neg h2.le ((1 + θ) / θ)]
  field_simp

/-- **(A.9.2)**, **(4.72c)** in levels (HM, pp. 203 and 224): `Ξ₂` is the price-block sum `psi2`
with the same substitutions; its recursion is `eq_4_66c`. -/
theorem appx_9_xi2 {θ ι πbar bϕ : ℝ} {π wo Λ wt Lt : ℕ → ℝ} (hπ : ∀ t, 0 < π t)
    (hb : 0 < πbar) (hwo : ∀ t, 0 < wo t) (hwt : ∀ t, 0 < wt t) (t : ℕ) :
    (∑' s, bϕ ^ s * Λ (t + s) * xIdx ι πbar π t s *
      (xIdx ι πbar π t s * wo t / wt (t + s)) ^ (-((1 + θ) / θ)) * Lt (t + s)) =
      psi2 θ ι πbar bϕ π wo Λ (fun u => wt u ^ ((1 + θ) / θ) * Lt u) t := by
  unfold psi2
  refine tsum_congr fun s => ?_
  have hX := xIdx_pos (ι := ι) hπ hb t s
  have h1 := hwo t
  have h2 := hwt (t + s)
  rw [Real.div_rpow (by positivity) h2.le, Real.rpow_neg h2.le ((1 + θ) / θ)]
  field_simp

/-- HM, §4.6.3, **correction**: the union's real profit from selling `L` at the nominal wage
`W(h)` and buying it at `W` is `(W(h) − W)L/P = A·(W(h)/(AP) − W/(AP))L`, i.e. `A_{t+s}` times the
book's per-efficiency-unit expression `(X^Lw^o − w_{t+s})L`. -/
theorem union_real_profit {Wh W L P A : ℝ} (hP : 0 < P) (hA : 0 < A) :
    (Wh - W) * L / P = A * (Wh / (A * P) - W / (A * P)) * L := by
  field_simp

/-- HM, (4.72b)–(4.72c), **correction**: with the real profits `A_{t+s}(…)`, `A_{t+s} = a^sA_t` and
`Λ_{t+s} = λ_{t+s}A_{t+s}^{−η}`, the discounted weight `(βϕ_L)^sΛ_{t+s}A_{t+s}` is
`A_t^{1−η}(βa^{1−η}ϕ_L)^sλ_{t+s}`: the scaled discount factor is `βa^{1−η}ϕ_L`. Dropping the factor
`A_{t+s}` (as the book does) gives `A_t^{−η}(βa^{−η}ϕ_L)^sλ_{t+s}`, the printed `βa^{−η}ϕ_L`. -/
theorem wage_discount_corrected {a At bϕ η lam : ℝ} (ha : 0 < a) (hA : 0 < At) (s : ℕ) :
    bϕ ^ s * (lam * (a ^ s * At) ^ (-η)) * (a ^ s * At) =
        At ^ (1 - η) * (bϕ * a ^ (1 - η)) ^ s * lam ∧
      bϕ ^ s * (lam * (a ^ s * At) ^ (-η)) = At ^ (-η) * (bϕ * a ^ (-η)) ^ s * lam := by
  have hx : 0 < a ^ s * At := mul_pos (pow_pos ha s) hA
  constructor
  · have := psi_scaling (bϕ := bϕ) (η := η) ha hA s
    rw [← this, show (1 - η) = -η + 1 by ring, Real.rpow_add_one hx.ne']
    ring
  · rw [Real.mul_rpow (pow_pos ha s).le hA.le, mul_pow, ← Real.rpow_natCast (a ^ (-η)),
      ← Real.rpow_mul ha.le, ← Real.rpow_natCast a s, ← Real.rpow_mul ha.le,
      mul_comm (s : ℝ) (-η)]
    ring

/-- **(4.72d)** (HM, p. 203): the wage index `W̃_t^{−1/θ} = (1 − ϕ)(W^o_t)^{−1/θ} +
ϕ(aπ_{t−1}^ιπ̄^{1−ι}W̃_{t−1})^{−1/θ}`, divided by `(A_tP_t)^{−1/θ}` with `A_t = aA_{t−1}` and
`π_t = P_t/P_{t−1}`, gives `1 = (1 − ϕ)(w^o/w̃)^{−1/θ} +
ϕ(π_{t−1}^ιπ̄^{1−ι}w̃_{t−1}/(π_tw̃_t))^{−1/θ}`. -/
theorem eq_4_72d {θ ϕ ι πbar a Wt Wm Wo Am Pt Pm πm : ℝ} (ha : 0 < a) (hWt : 0 < Wt)
    (hWm : 0 < Wm) (hWo : 0 < Wo) (hAm : 0 < Am) (hPt : 0 < Pt) (hPm : 0 < Pm) (hπm : 0 < πm)
    (hb : 0 < πbar)
    (h : Wt ^ (-(1 / θ)) = (1 - ϕ) * Wo ^ (-(1 / θ)) +
      ϕ * (a * πm ^ ι * πbar ^ (1 - ι) * Wm) ^ (-(1 / θ))) :
    1 = (1 - ϕ) * ((Wo / (a * Am * Pt)) / (Wt / (a * Am * Pt))) ^ (-(1 / θ)) +
      ϕ * (πm ^ ι * πbar ^ (1 - ι) * (Wt / Wt * (Wm / (Am * Pm))) /
        ((Pt / Pm) * (Wt / (a * Am * Pt)))) ^ (-(1 / θ)) := by
  have hc : 0 < πm ^ ι * πbar ^ (1 - ι) :=
    mul_pos (Real.rpow_pos_of_pos hπm _) (Real.rpow_pos_of_pos hb _)
  have e1 : (Wo / (a * Am * Pt)) / (Wt / (a * Am * Pt)) = Wo / Wt := by field_simp
  have e2 : πm ^ ι * πbar ^ (1 - ι) * (Wt / Wt * (Wm / (Am * Pm))) /
      ((Pt / Pm) * (Wt / (a * Am * Pt))) = a * πm ^ ι * πbar ^ (1 - ι) * Wm / Wt := by
    field_simp
  rw [e1, e2, Real.div_rpow hWo.le hWt.le, Real.div_rpow (by positivity) hWt.le]
  have : 0 < Wt ^ (-(1 / θ)) := Real.rpow_pos_of_pos hWt _
  field_simp
  linarith

/-- **(4.72e)** (HM, p. 203): labour supplied by the household is
`L = ∫L(h)dh = ∫(W(h)/W̃)^{−ε}L̃ = s_LL̃` with `s_L = (∫W(h)^{−ε}dh)/W̃^{−ε}` (`eq_4_66e`). -/
theorem eq_4_72e {ε Wt Lt : ℝ} (hWt : 0 < Wt) (Wh : ℝ → ℝ) (hWh : ∀ h, 0 < Wh h) :
    ∫ h in Set.Icc (0 : ℝ) 1, (Wh h / Wt) ^ (-ε) * Lt =
      ((∫ h in Set.Icc (0 : ℝ) 1, Wh h ^ (-ε)) / Wt ^ (-ε)) * Lt :=
  eq_4_66e hWt Wh hWh

/-- **(4.72f)** (HM, p. 203): with
`W̄_t^{−ε} = (1 − ϕ)(W^o_t)^{−ε} + ϕ(aπ_{t−1}^ιπ̄^{1−ι}W̄_{t−1})^{−ε}`
(`W̄^{−ε} = ∫W(h)^{−ε}`), `s_{L,t} = (W̄_t/W̃_t)^{−ε}` follows
`s_{L,t} = (1 − ϕ)(w^o/w̃)^{−ε} + ϕ(aπ_{t−1}^ιπ̄^{1−ι}W̃_{t−1}/W̃_t)^{−ε}s_{L,t−1}`, and
`aπ_{t−1}^ιπ̄^{1−ι}W̃_{t−1}/W̃_t = π_{t−1}^ιπ̄^{1−ι}w̃_{t−1}/(π_tw̃_t)`. -/
theorem eq_4_72f {ε ϕ ι πbar a Wt Wm Wo Wbar Wbarm πm : ℝ} (ha : 0 < a) (hWt : 0 < Wt)
    (hWm : 0 < Wm) (hWo : 0 < Wo) (hπm : 0 < πm) (hb : 0 < πbar) (hWbm : 0 < Wbarm)
    (h : Wbar = (1 - ϕ) * Wo ^ (-ε) + ϕ * (a * πm ^ ι * πbar ^ (1 - ι) * Wbarm) ^ (-ε)) :
    Wbar / Wt ^ (-ε) = (1 - ϕ) * (Wo / Wt) ^ (-ε) +
      ϕ * (a * πm ^ ι * πbar ^ (1 - ι) * Wm / Wt) ^ (-ε) * (Wbarm / Wm) ^ (-ε) := by
  have hc : 0 < a * πm ^ ι * πbar ^ (1 - ι) :=
    mul_pos (mul_pos ha (Real.rpow_pos_of_pos hπm _)) (Real.rpow_pos_of_pos hb _)
  rw [h, Real.div_rpow hWo.le hWt.le, Real.div_rpow (by positivity) hWt.le,
    Real.div_rpow hWbm.le hWm.le, Real.mul_rpow hc.le hWbm.le, Real.mul_rpow hc.le hWm.le]
  have h1 : 0 < Wt ^ (-ε) := Real.rpow_pos_of_pos hWt _
  have h2 : 0 < Wm ^ (-ε) := Real.rpow_pos_of_pos hWm _
  field_simp

/-- HM, (4.70) with `π_{t+i} = π̄`: `π̄^ιπ̄^{1−ι}/π̄ = 1`, so `X^L_{t,s} = 1` at the stationary
solution. -/
theorem nk_wage_ss_w {ι πbar : ℝ} (hb : 0 < πbar) :
    πbar ^ ι * πbar ^ (1 - ι) / πbar = 1 := by
  rw [← Real.rpow_add hb, add_sub_cancel, Real.rpow_one, div_self hb.ne']

/-- **(4.74)** (HM, p. 204): at the stationary solution (4.72d) gives `w^o = w̃` (`nk_price_ss_p`
with `p = w^o/w̃`), (4.72f) gives `s_L = 1`, (4.72e) `L = L̃`, and the recursions give
`ξ₁ = λwL̃/(1 − b)` and `ξ₂ = λL̃/(1 − b)` for any discount factor `b < 1` (the printed
`βa^{−η}ϕ_L` or the corrected `βa^{1−η}ϕ_L`). -/
theorem eq_4_74 {θ ϕ ι πbar wo wt sL L Lt b lam w ξ1 ξ2 : ℝ} (hθ : 0 < θ) (hϕ : ϕ < 1)
    (hb0 : 0 < πbar) (hwo : 0 < wo) (hwt : 0 < wt) (hb : b < 1)
    (hd : 1 = (1 - ϕ) * (wo / wt) ^ (-(1 / θ)) +
      ϕ * (πbar ^ ι * πbar ^ (1 - ι) / πbar) ^ (-(1 / θ)))
    (hf : sL = (1 - ϕ) * 1 + ϕ * 1 * sL) (he : L = sL * Lt)
    (h1 : ξ1 = lam * w * Lt + b * ξ1) (h2 : ξ2 = lam * Lt + b * ξ2) :
    wo = wt ∧ sL = 1 ∧ L = Lt ∧ ξ1 = lam * w * Lt / (1 - b) ∧ ξ2 = lam * Lt / (1 - b) := by
  have hp := nk_price_ss_p hθ hϕ hb0 (div_pos hwo hwt) hd
  have hs := nk_price_ss_s hϕ hf
  have hb' : (1 : ℝ) - b ≠ 0 := by linarith
  refine ⟨by field_simp at hp; linarith, hs, by rw [he, hs, one_mul], ?_, ?_⟩ <;>
    rw [eq_div_iff hb'] <;> linarith

/-- **(4.74c)** (HM, p. 204) and §4.6.4 (p. 204): with (4.72a) `w^o = (1 + θ_L)ξ₁/ξ₂` and the
stationary `ξ₁, ξ₂`, `w^o = w̃ = (1 + θ_L)w`, i.e. `w = w̃/(1 + θ_L)`. (The book writes `θ` for
`θ_L` in (4.74c).) -/
theorem eq_4_74c {θL b lam w Lt wo wt : ℝ} (hθ : 0 < θL) (hb : b < 1) (hl : 0 < lam)
    (hL : 0 < Lt) (hwo : wo = wt)
    (ha : wo = (1 + θL) * (lam * w * Lt / (1 - b)) / (lam * Lt / (1 - b))) :
    wo = (1 + θL) * w ∧ wt = (1 + θL) * w ∧ w = wt / (1 + θL) := by
  have hb' : (1 : ℝ) - b ≠ 0 := by linarith
  have e : (1 + θL) * (lam * w * Lt / (1 - b)) / (lam * Lt / (1 - b)) = (1 + θL) * w := by
    field_simp
  rw [e] at ha
  refine ⟨ha, hwo ▸ ha, ?_⟩
  rw [← hwo, ha]
  field_simp

end HM.PerturbationApplications
