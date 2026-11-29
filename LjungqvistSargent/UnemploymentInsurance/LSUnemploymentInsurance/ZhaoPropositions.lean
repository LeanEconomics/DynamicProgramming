/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSUnemploymentInsurance.ZhaoSetup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Zhao's three propositions

LS, §23.3.3–§23.3.4, pp. 1002–1004. High effort `a_H` is induced, the alternative is `a_L`;
`λ`, `ν` are the multipliers of the Lagrangian of p. 1001.

* Unemployed state: (23.3.9a)–(23.3.9c) are (23.3.7) with one output and the transition (23.3.3)
  (`eq_23_3_9`). Assumption 3 gives `(1 − π_ue(a_L))/(1 − π_ue(a_H)) > 1 > π_ue(a_L)/π_ue(a_H)`
  (`zh_ratio_ineq`), hence (23.3.10) (`eq_23_3_10`). **Proposition** (benefits fall over a spell):
  (23.3.11) along a spell `c_u(t) > c_u(t + 1)` (`eq_23_3_11`), and (23.3.12) with convexity of
  `C(·, u)` the continuation values fall (`eq_23_3_12`). With a slack constraint (`ν = 0`)
  benefits are constant (`zh_unemployed_slack`): the binding constraint is what makes them fall.
  A closed-form path satisfies all hypotheses (`zh_unemployed_instance`).
* Employed state: under the monotone likelihood ratio property `d > 0` (`zh_d_pos`);
  (23.3.14a)–(23.3.14c) (`eq_23_3_14a`, `eq_23_3_14b`, `eq_23_3_14c`). **Proposition** (wages and
  continuation values increase with output) (`zh_proposition_employed`).
* **Proposition** (replacement rates): with output-dependent separation (23.3.15) holds
  (`eq_23_3_15`) and the replacement rate is 100% (`zh_replacement_full`); with effort-dependent
  separation (23.3.16) holds (`eq_23_3_16`) and the replacement rate is below 100%
  (`zh_replacement_partial`).

Corrections: the second equation labelled (23.3.13b) on p. 1003 is (23.3.13c) (as (23.3.14c)
cites it); in the proof of the replacement-rate proposition (p. 1004), `1/c_u(t+1)` should be
`1/u′(c_u(t+1))` (`zh_replacement_full`). "When search effort is high, the effort-inducing
constraint binds" is asserted, not derived; here `ν > 0` is a hypothesis.
-/

namespace LS.UnemploymentInsurance

/-- LS, (23.3.9a)–(23.3.9c), p. 1002: in the unemployed state there is one output (`π_z = 1`) and
the transition is (23.3.3), so (23.3.7) becomes `1/u′(c) = λ`,
`C_v(w(0, u), u) = λ + ν[1 − (1 − π_ue(ã))/(1 − π_ue(a))]` and
`C_v(w(0, e), e) = λ + ν[1 − π_ue(ã)/π_ue(a)]`. -/
theorem eq_23_3_9 {πue : ℝ → ℝ} {a at' lam ν du CvU CvE : ℝ}
    (h7a : 1 / du = lam + ν * (1 - (1 : ℝ) / 1))
    (h7bu : CvU = lam + ν * (1 - 1 * zh_psU πue at' false / (1 * zh_psU πue a false)))
    (h7be : CvE = lam + ν * (1 - 1 * zh_psU πue at' true / (1 * zh_psU πue a true))) :
    1 / du = lam ∧ CvU = lam + ν * (1 - (1 - πue at') / (1 - πue a)) ∧
      CvE = lam + ν * (1 - πue at' / πue a) := by
  simp only [zh_psU, one_mul, div_one, sub_self, mul_zero, add_zero, ite_true,
    Bool.false_eq_true, ite_false] at h7a h7bu h7be
  exact ⟨h7a, h7bu, h7be⟩

/-- LS, p. 1002: by Assumption 3, `(1 − π_ue(a_L))/(1 − π_ue(a_H)) > 1 > π_ue(a_L)/π_ue(a_H)`. -/
theorem zh_ratio_ineq {πL πH : ℝ} (hL : 0 < πL) (hLH : πL < πH) (hH : πH < 1) :
    1 < (1 - πL) / (1 - πH) ∧ πL / πH < 1 := by
  constructor
  · rw [one_lt_div (by linarith)]
    linarith
  · rw [div_lt_one (by linarith)]
    exact hLH

/-- LS, (23.3.10), p. 1002: with the effort-inducing constraint binding (`ν > 0`),
`C_v(w(0, e), e) > Ψ_v(v, u, a_H) > C_v(w(0, u), u)`. -/
theorem eq_23_3_10 {πL πH lam ν Ψv CvU CvE : ℝ} (hL : 0 < πL) (hLH : πL < πH) (hH : πH < 1)
    (hν : 0 < ν) (h8a : Ψv = lam) (h9b : CvU = lam + ν * (1 - (1 - πL) / (1 - πH)))
    (h9c : CvE = lam + ν * (1 - πL / πH)) : Ψv < CvE ∧ CvU < Ψv := by
  obtain ⟨h1, h2⟩ := zh_ratio_ineq hL hLH hH
  constructor
  · rw [h8a, h9c]
    have : 0 < ν * (1 - πL / πH) := mul_pos hν (by linarith)
    linarith
  · rw [h8a, h9b]
    have : ν * (1 - (1 - πL) / (1 - πH)) < 0 := mul_neg_of_pos_of_neg hν (by linarith)
    linarith

/-- LS, (23.3.11), p. 1002, **Proposition**: "to induce high search effort, unemployment benefits
must fall over an unemployment spell". Along a spell with `v_u(t + 1) = w(0, u)` at `t`,
(23.3.9a) `1/u′(c_u(t)) = λ_t`, the envelope conditions `C_v(v_u(t), u) = λ_t`, (23.3.9b) and
`ν_t > 0`: `1/u′(c_u(t)) = Ψ_v > C_v(v_u(t + 1), u) = 1/u′(c_u(t + 1))`, so `c_u(t) > c_u(t + 1)`
by strict concavity of `u`. -/
theorem eq_23_3_11 {U : Set ℝ} {u du dC : ℝ → ℝ} {πL πH : ℝ} (hu : StrictConcaveOn ℝ U u)
    (hdu : ∀ x ∈ U, HasDerivAt u (du x) x) (hdupos : ∀ x ∈ U, 0 < du x) (hL : 0 < πL)
    (hLH : πL < πH) (hH : πH < 1) (c lam ν v : ℕ → ℝ) (hc : ∀ t, c t ∈ U)
    (hν : ∀ t, 0 < ν t) (h9a : ∀ t, 1 / du (c t) = lam t) (henv : ∀ t, dC (v t) = lam t)
    (h9b : ∀ t, dC (v (t + 1)) = lam t + ν t * (1 - (1 - πL) / (1 - πH))) :
    ∀ t, dC (v (t + 1)) < 1 / du (c t) ∧ 1 / du (c (t + 1)) = dC (v (t + 1)) ∧
      c (t + 1) < c t := by
  intro t
  have hlt : dC (v (t + 1)) < 1 / du (c t) := by
    have h := (zh_ratio_ineq hL hLH hH).1
    rw [h9b t, h9a t]
    have : ν t * (1 - (1 - πL) / (1 - πH)) < 0 := mul_neg_of_pos_of_neg (hν t) (by linarith)
    linarith
  have heq : 1 / du (c (t + 1)) = dC (v (t + 1)) := by rw [h9a, henv]
  refine ⟨hlt, heq, ?_⟩
  exact ui_lt_of_inv_deriv_lt hu hdu hdupos (hc (t + 1)) (hc t) (by rw [heq]; exact hlt)

/-- LS, (23.3.12), p. 1002: `C_v(w(0, u), u) − C_v(v, u) = ν[1 − (1 − π_ue(a_L))/(1 − π_ue(a_H))]`,
which is negative when `ν > 0`; with `C(·, u)` convex, continuation values fall with the duration
of unemployment: `w(0, u) < v`. -/
theorem eq_23_3_12 {S : Set ℝ} {C dC : ℝ → ℝ} {πL πH lam ν v w0u : ℝ}
    (hC : ConvexOn ℝ S C) (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) (hv : v ∈ S) (hw : w0u ∈ S)
    (hL : 0 < πL) (hLH : πL < πH) (hH : πH < 1) (hν : 0 < ν) (henv : dC v = lam)
    (h9b : dC w0u = lam + ν * (1 - (1 - πL) / (1 - πH))) :
    dC w0u - dC v = ν * (1 - (1 - πL) / (1 - πH)) ∧ w0u < v := by
  have hdiff : dC w0u - dC v = ν * (1 - (1 - πL) / (1 - πH)) := by rw [h9b, henv]; ring
  refine ⟨hdiff, ui_lt_of_deriv_lt hC hd hw hv ?_⟩
  have h := (zh_ratio_ineq hL hLH hH).1
  have : ν * (1 - (1 - πL) / (1 - πH)) < 0 := mul_neg_of_pos_of_neg hν (by linarith)
  linarith

/-- LS, p. 1002, the converse direction: if the effort-inducing constraint is slack (`ν = 0`),
(23.3.9) and the envelope conditions give `c_u(t + 1) = c_u(t)`: benefits fall only because the
constraint binds. -/
theorem zh_unemployed_slack {U : Set ℝ} {u du dC : ℝ → ℝ} {R lamt v1 ct ct1 : ℝ}
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x) (hct : ct ∈ U)
    (hct1 : ct1 ∈ U) (h9a : 1 / du ct = lamt) (h9b : dC v1 = lamt + 0 * (1 - R))
    (henv : 1 / du ct1 = dC v1) : ct1 = ct :=
  ui_eq_of_inv_deriv_eq hu hdu hct1 hct (by rw [henv, h9b, h9a]; ring)

/-- Non-vacuity of `eq_23_3_11` and `eq_23_3_12`: with `u = log`, `π_ue(a_L) = 1/2`,
`π_ue(a_H) = 3/4` (ratio `2`), `C(·, u) = exp`, `c_u(t) = λ_t = 2^{−t}`, `ν_t = 2^{−t}/2` and
`v_u(t) = log 2^{−t}`, every hypothesis holds. -/
theorem zh_unemployed_instance :
    StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt Real.log (x⁻¹) x) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < x⁻¹) ∧ ConvexOn ℝ Set.univ Real.exp ∧
      (∀ x ∈ (Set.univ : Set ℝ), HasDerivAt Real.exp (Real.exp x) x) ∧
      ∀ t : ℕ, ((1 : ℝ) / 2) ^ t ∈ Set.Ioi 0 ∧ 0 < ((1 : ℝ) / 2) ^ t / 2 ∧
        1 / (((1 : ℝ) / 2) ^ t)⁻¹ = ((1 : ℝ) / 2) ^ t ∧
        Real.exp (Real.log (((1 : ℝ) / 2) ^ t)) = ((1 : ℝ) / 2) ^ t ∧
        Real.exp (Real.log (((1 : ℝ) / 2) ^ (t + 1))) = ((1 : ℝ) / 2) ^ t +
          ((1 : ℝ) / 2) ^ t / 2 * (1 - (1 - 1 / 2) / (1 - 3 / 4)) := by
  refine ⟨strictConcaveOn_log_Ioi, fun x hx => Real.hasDerivAt_log (Set.mem_Ioi.1 hx).ne',
    fun x hx => inv_pos.2 hx, convexOn_exp, fun x _ => Real.hasDerivAt_exp x, fun t => ?_⟩
  have hpos : (0 : ℝ) < (1 / 2) ^ t := by positivity
  refine ⟨hpos, by positivity, by simp, Real.exp_log hpos, ?_⟩
  rw [Real.exp_log (by positivity), pow_succ]
  norm_num
  ring

/-- LS, p. 1003: under Assumption 1 (the likelihood ratio `p(y; a_H)/p(y; a_L)` strictly
increasing in `y`, both probabilities positive), for `y > ỹ`,
`d = p(ỹ; a_L)/p(ỹ; a_H) − p(y; a_L)/p(y; a_H) > 0`. -/
theorem zh_d_pos {ι : Type*} [LinearOrder ι] {pH pL : ι → ℝ} (hH : ∀ i, 0 < pH i)
    (hL : ∀ i, 0 < pL i) (hmlrp : StrictMono fun i => pH i / pL i) {y yt : ι} (hy : yt < y) :
    0 < pL yt / pH yt - pL y / pH y := by
  have h := hmlrp hy
  simp only at h
  have e1 : pL yt / pH yt = 1 / (pH yt / pL yt) := by field_simp [(hH yt).ne', (hL yt).ne']
  have e2 : pL y / pH y = 1 / (pH y / pL y) := by field_simp [(hH y).ne', (hL y).ne']
  rw [e1, e2, sub_pos]
  exact one_div_lt_one_div_of_lt (div_pos (hH yt) (hL yt)) h

/-- LS, (23.3.14a), p. 1003: from (23.3.13a) at `y` and `ỹ` (recommended `a_H`, alternative
`a_L`), `1/u′(c(y)) − 1/u′(c(ỹ)) = ν d`. -/
theorem eq_23_3_14a {ι : Type*} {pH pL : ι → ℝ} {c : ι → ℝ} {du : ℝ → ℝ} {lam ν : ℝ}
    (h13a : ∀ i, 1 / du (c i) = lam + ν * (1 - pL i / pH i)) (y yt : ι) :
    1 / du (c y) - 1 / du (c yt) = ν * (pL yt / pH yt - pL y / pH y) := by
  rw [h13a, h13a]
  ring

/-- LS, (23.3.14b), p. 1003: from (23.3.13b) with separation ratio
`π_eu(y, a_L)/π_eu(y, a_H) = k` the same at every output (`k = 1` when separation depends on
output, `k = π_eu(a_L)/π_eu(a_H)` when it depends on effort),
`C_v(w(y, u), u) − C_v(w(ỹ, u), u) = ν k d`. -/
theorem eq_23_3_14b {ι : Type*} {pH pL πL πH : ι → ℝ} {wU : ι → ℝ} {dCu : ℝ → ℝ} {lam ν k : ℝ}
    (h13b : ∀ i, dCu (wU i) = lam + ν * (1 - pL i / pH i * (πL i / πH i)))
    (hk : ∀ i, πL i / πH i = k) (y yt : ι) :
    dCu (wU y) - dCu (wU yt) = ν * k * (pL yt / pH yt - pL y / pH y) := by
  rw [h13b, h13b, hk, hk]
  ring

/-- LS, (23.3.14c), p. 1003: from (23.3.13c) (printed as a second (23.3.13b)) with
`(1 − π_eu(y, a_L))/(1 − π_eu(y, a_H)) = k′` the same at every output,
`C_v(w(y, e), e) − C_v(w(ỹ, e), e) = ν k′ d`. -/
theorem eq_23_3_14c {ι : Type*} {pH pL πL πH : ι → ℝ} {wE : ι → ℝ} {dCe : ℝ → ℝ}
    {lam ν k' : ℝ}
    (h13c : ∀ i, dCe (wE i) = lam + ν * (1 - pL i / pH i * ((1 - πL i) / (1 - πH i))))
    (hk : ∀ i, (1 - πL i) / (1 - πH i) = k') (y yt : ι) :
    dCe (wE y) - dCe (wE yt) = ν * k' * (pL yt / pH yt - pL y / pH y) := by
  rw [h13c, h13c, hk, hk]
  ring

/-- LS, p. 1003, **Proposition**: "to induce high work effort, wages and continuation values
increase with current output". Under Assumption 1, `ν > 0`, (23.3.13a)–(23.3.13c) with
separation ratios constant across outputs (`k, k′ > 0`), `u` strictly concave and `C(·, u)`,
`C(·, e)` convex: for `ỹ < y`, `c(ỹ) < c(y)`, `w(ỹ, u) < w(y, u)` and `w(ỹ, e) < w(y, e)`. -/
theorem zh_proposition_employed {ι : Type*} [LinearOrder ι] {pH pL πL πH : ι → ℝ}
    {c wU wE : ι → ℝ} {U SU SE : Set ℝ} {u du Cu dCu Ce dCe : ℝ → ℝ} {lam ν k k' : ℝ}
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hdupos : ∀ x ∈ U, 0 < du x) (hCu : ConvexOn ℝ SU Cu)
    (hdCu : ∀ x ∈ SU, HasDerivAt Cu (dCu x) x) (hCe : ConvexOn ℝ SE Ce)
    (hdCe : ∀ x ∈ SE, HasDerivAt Ce (dCe x) x) (hc : ∀ i, c i ∈ U) (hwU : ∀ i, wU i ∈ SU)
    (hwE : ∀ i, wE i ∈ SE) (hH : ∀ i, 0 < pH i) (hL : ∀ i, 0 < pL i)
    (hmlrp : StrictMono fun i => pH i / pL i) (hν : 0 < ν) (hkpos : 0 < k) (hk'pos : 0 < k')
    (h13a : ∀ i, 1 / du (c i) = lam + ν * (1 - pL i / pH i))
    (h13b : ∀ i, dCu (wU i) = lam + ν * (1 - pL i / pH i * (πL i / πH i)))
    (h13c : ∀ i, dCe (wE i) = lam + ν * (1 - pL i / pH i * ((1 - πL i) / (1 - πH i))))
    (hk : ∀ i, πL i / πH i = k) (hk' : ∀ i, (1 - πL i) / (1 - πH i) = k') {y yt : ι}
    (hy : yt < y) : c yt < c y ∧ wU yt < wU y ∧ wE yt < wE y := by
  have hd := zh_d_pos hH hL hmlrp hy
  refine ⟨?_, ?_, ?_⟩
  · have h := eq_23_3_14a h13a y yt
    have : 0 < ν * (pL yt / pH yt - pL y / pH y) := mul_pos hν hd
    exact ui_lt_of_inv_deriv_lt hu hdu hdupos (hc yt) (hc y) (by linarith)
  · have h := eq_23_3_14b h13b hk y yt
    have : 0 < ν * k * (pL yt / pH yt - pL y / pH y) := mul_pos (mul_pos hν hkpos) hd
    exact ui_lt_of_deriv_lt hCu hdCu (hwU yt) (hwU y) (by linarith)
  · have h := eq_23_3_14c h13c hk' y yt
    have : 0 < ν * k' * (pL yt / pH yt - pL y / pH y) := mul_pos (mul_pos hν hk'pos) hd
    exact ui_lt_of_deriv_lt hCe hdCe (hwE yt) (hwE y) (by linarith)

/-- LS, (23.3.15), p. 1003: if the separation rate depends on output only,
`π_eu(y, a_L) = π_eu(y, a_H)`, then (23.3.13a)–(23.3.13c) give
`1/u′(c(y)) = C_v(w(y, u), u) = C_v(w(y, e), e)`. -/
theorem eq_23_3_15 {pHy pLy πLy πHy lam ν cinv CvU CvE : ℝ} (hπ : πLy = πHy) (hπ0 : πHy ≠ 0)
    (hπ1 : 1 - πHy ≠ 0) (h13a : cinv = lam + ν * (1 - pLy / pHy))
    (h13b : CvU = lam + ν * (1 - pLy / pHy * (πLy / πHy)))
    (h13c : CvE = lam + ν * (1 - pLy / pHy * ((1 - πLy) / (1 - πHy)))) :
    cinv = CvU ∧ CvU = CvE := by
  rw [hπ, div_self hπ0, mul_one] at h13b
  rw [hπ, div_self hπ1, mul_one] at h13c
  exact ⟨by rw [h13a, h13b], by rw [h13b, h13c]⟩

/-- LS, p. 1004, **Proposition** (first part), corrected: with output-dependent separation the
replacement rate immediately after a job loss is 100%. From (23.3.15),
`1/u′(c_e(t)) = C_v(v_{u,t+1}, u)`, and by the envelope condition and (23.3.9a) next period
`C_v(v_{u,t+1}, u) = 1/u′(c_u(t+1))` (the book prints `1/c_u(t+1)`), so `c_e(t) = c_u(t+1)`. -/
theorem zh_replacement_full {U : Set ℝ} {u du : ℝ → ℝ} {ce cu1 Cv : ℝ}
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x) (hce : ce ∈ U)
    (hcu1 : cu1 ∈ U) (hce0 : 0 < ce) (h15 : 1 / du ce = Cv) (henv : Cv = 1 / du cu1) :
    ce = cu1 ∧ cu1 / ce = 1 := by
  have h := ui_eq_of_inv_deriv_eq hu hdu hce hcu1 (h15.trans henv)
  subst h
  exact ⟨rfl, div_self hce0.ne'⟩

/-- LS, (23.3.16), p. 1004: if the separation rate depends on effort only,
`1/u′(c(y)) − C_v(w(y, u), u) = ν (p(y; a_L)/p(y; a_H))[π_eu(a_L)/π_eu(a_H) − 1]`. -/
theorem eq_23_3_16 {pHy pLy πL πH lam ν cinv CvU : ℝ} (h13a : cinv = lam + ν * (1 - pLy / pHy))
    (h13b : CvU = lam + ν * (1 - pLy / pHy * (πL / πH))) :
    cinv - CvU = ν * (pLy / pHy) * (πL / πH - 1) := by
  rw [h13a, h13b]
  ring

/-- LS, p. 1004, **Proposition** (second part): with effort-dependent separation and Assumption 2
(`π_eu(a_L) > π_eu(a_H) > 0`), the right side of (23.3.16) is positive, so
`1/u′(c_e(t)) > C_v(v_u(t + 1), u) = 1/u′(c_u(t + 1))` and `c_u(t + 1) < c_e(t)`: the replacement
rate is below 100%. -/
theorem zh_replacement_partial {U : Set ℝ} {u du : ℝ → ℝ} {pHy pLy πL πH lam ν ce cu1 Cv : ℝ}
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hdupos : ∀ x ∈ U, 0 < du x) (hce : ce ∈ U) (hcu1 : cu1 ∈ U) (hν : 0 < ν) (hpH : 0 < pHy)
    (hpL : 0 < pLy) (hπH : 0 < πH) (hπ : πH < πL)
    (h13a : 1 / du ce = lam + ν * (1 - pLy / pHy))
    (h13b : Cv = lam + ν * (1 - pLy / pHy * (πL / πH))) (henv : Cv = 1 / du cu1) :
    Cv < 1 / du ce ∧ cu1 < ce := by
  have h16 := eq_23_3_16 h13a h13b
  have hk : 1 < πL / πH := by rw [one_lt_div hπH]; exact hπ
  have hpos : 0 < ν * (pLy / pHy) * (πL / πH - 1) :=
    mul_pos (mul_pos hν (div_pos hpL hpH)) (by linarith)
  have hlt : Cv < 1 / du ce := by linarith
  exact ⟨hlt, ui_lt_of_inv_deriv_lt hu hdu hdupos hcu1 hce (by rw [← henv]; exact hlt)⟩

end LS.UnemploymentInsurance
