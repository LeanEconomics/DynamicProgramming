/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LSInternationalTrade.Regions

/-!
# Exercises 26.1 and 26.2

Ljungqvist and Sargent (LS), Exercises, p. 1119.

* Exercise 26.1: `γ_S = 0.4`, `u_L(t) = −0.5(t − 0.5)²`, `u_W(t) = −0.5t²`, so
  `u_S(t) = 1/8 − t/2`; this economy is a `TGEnv` (`ex_env`) with `τ = 0.6` and `t^N = 0.5`.
  (a) `Δ_L = 1/8`, `Δ_S = 1/4`, `β_c = 1/√2`, `v*_L = 1/(8β)`, `v**_L = (2β − 1)/(8(1 − β))`
  (`exercise_26_1_a`). (b) The constrained Pareto frontier: `P(v) = −v` on `[0, v**_L]`, and on
  `(v**_L, v**_L + 1/8]` `P(v) = 1/8 − t*/2 − β/(8(1 − β))` with
  `t* = 1/2 − √(1/4 − 2(v − v**_L))` (`exercise_26_1_b`); in terms of the multiplier,
  (26.3.35a) gives `t = (θ − 1)/(2θ)` (`exercise_26_1_b_theta`). (c) For `v ∈ (v^N_L, v*_L)`:
  `e_S = v`, `e'_S = 1/(8β)`, `y = 1/(8β)` (`exercise_26_1_c`).
* Exercise 26.2: in region III, `μ_L > 0` and `μ_S = 0` lead to a contradiction: the pair
  `(v_L, P(v_L))` would be both on and off the unconstrained frontier (`exercise_26_2`).

The "compute" parts of Exercise 26.1 have closed forms, proved here; plotting the frontier is not
formalised.
-/

namespace LS.InternationalTrade

open Set

/-- Exercise 26.1's `u_L(t) = −0.5(t − 0.5)²`. -/
noncomputable def ex_uL (t : ℝ) : ℝ := -(1 / 2) * (t - 1 / 2) ^ 2

/-- Exercise 26.1's `u_S = u_W − u_L` with `u_W(t) = −0.5t²`: `u_S(t) = 1/8 − t/2`. -/
noncomputable def ex_uS (t : ℝ) : ℝ := -(1 / 2) * t ^ 2 - ex_uL t

/-- `u_S(t) = 1/8 − t/2`. -/
theorem ex_uS_eq (t : ℝ) : ex_uS t = 1 / 8 - t / 2 := by
  unfold ex_uS ex_uL
  ring

/-- The economy of Exercise 26.1 as a `TGEnv`: `τ = 1 − γ_S = 0.6`, `t^N = 0.5`. -/
noncomputable def ex_env : TGEnv where
  uL := ex_uL
  uS := ex_uS
  τ := 3 / 5
  tN := 1 / 2
  tN_pos := by norm_num
  tN_le := by norm_num
  uL_le := fun t _ => by
    unfold ex_uL
    nlinarith [sq_nonneg (t - 1 / 2)]
  uL_strictMonoOn := fun a ha b hb hab => by
    unfold ex_uL
    simp only [mem_Icc] at ha hb
    nlinarith
  uW_antitoneOn := fun a ha b hb hab => by
    simp only [mem_Icc] at ha hb
    simp only [ex_uS, sub_add_cancel]
    nlinarith
  uW_lt := fun t ht => by
    simp only [mem_Ioc] at ht
    simp only [ex_uS, sub_add_cancel]
    nlinarith
  uL_cont := by
    unfold ex_uL
    exact Continuous.continuousOn (by fun_prop)
  uS_cont := by
    unfold ex_uS ex_uL
    exact Continuous.continuousOn (by fun_prop)
  uL_concave := ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => by
    unfold ex_uL
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  uW_concave := ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => by
    simp only [ex_uS, sub_add_cancel, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩

/-- LS, Exercise 26.1, p. 1119: `t^N = min{arg max u_L, 1 − γ_S} = min{0.5, 0.6} = 0.5`. -/
theorem exercise_26_1_tN : ex_env.tN = min (1 / 2) (1 - 2 / 5) ∧
    ∀ t, ex_uL t ≤ ex_uL (1 / 2) := by
  refine ⟨by norm_num [ex_env], fun t => ?_⟩
  unfold ex_uL
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- LS, Exercise 26.1(a), p. 1119: `Δ_L = 1/8`, `Δ_S = 1/4`, the cutoff (26.3.23) is
`β_c = √(1/2) = 1/√2`, and for `β ∈ (β_c, 1)`, `v*_L = 1/(8β)` and
`v**_L = (2β − 1)/(8(1 − β))`, with `v*_L < v**_L`. -/
theorem exercise_26_1_a {β : ℝ} (hβc : tg_betac ex_env < β) (hβ1 : β < 1) :
    tg_DL ex_env = 1 / 8 ∧ tg_DS ex_env = 1 / 4 ∧ tg_betac ex_env = 1 / Real.sqrt 2 ∧
      tg_vstar ex_env β = 1 / (8 * β) ∧ tg_vss ex_env β = (2 * β - 1) / (8 * (1 - β)) ∧
      tg_vstar ex_env β < tg_vss ex_env β := by
  have hβ0 : 0 < β := (tg_betac_mem ex_env).1.trans hβc
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hDL : tg_DL ex_env = 1 / 8 := by
    simp only [tg_DL, ex_env, ex_uL]
    norm_num
  have hDS : tg_DS ex_env = 1 / 4 := by
    simp only [tg_DS, ex_env, ex_uS_eq]
    norm_num
  refine ⟨hDL, hDS, ?_, ?_, ?_, (eq_26_3_23 ex_env hβ0 hβ1).1.2 hβc⟩
  · unfold tg_betac
    rw [hDL, hDS, show (1 / 8 : ℝ) / (1 / 4) = 2⁻¹ by norm_num, Real.sqrt_inv, one_div]
  · simp only [tg_vstar, tg_vNL, ex_env, ex_uL]
    field_simp
    ring
  · unfold tg_vss
    rw [hDS]
    simp only [ex_env, ex_uL]
    field_simp
    ring

/-- LS, Exercise 26.1(b), p. 1119, the frontier: with `β ∈ (β_c, 1)`, `P(v) = −v` on
`[v^N_L, v**_L] = [0, v**_L]` (regions I and III), and on region II `(v**_L, v**_L + 1/8]`
`P(v) = 1/8 − t*/2 − β/(8(1 − β))` with `t* = 1/2 − √(1/4 − 2(v − v**_L))`. -/
theorem exercise_26_1_b {β : ℝ} (hβc : tg_betac ex_env < β) (hβ1 : β < 1) :
    (∀ v ∈ Icc 0 (tg_vss ex_env β), gr_P ex_env β v = -v) ∧
      ∀ v ∈ Ioc (tg_vss ex_env β) (tg_vss ex_env β + 1 / 8),
        gr_P ex_env β v = 1 / 8 - (1 / 2 - Real.sqrt (1 / 4 - 2 * (v - tg_vss ex_env β))) / 2 -
          β / (8 * (1 - β)) := by
  have hβ0 : 0 < β := (tg_betac_mem ex_env).1.trans hβc
  have hlt := (eq_26_3_23 ex_env hβ0 hβ1).1.2 hβc
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hvN : tg_vNL ex_env β = 0 := by
    simp only [tg_vNL, ex_env, ex_uL]
    norm_num
  have hW : tg_W ex_env β = 0 := by
    simp only [tg_W, ex_env, ex_uS, ex_uL]
    norm_num
  have hDL : tg_DL ex_env = 1 / 8 := (exercise_26_1_a hβc hβ1).1
  constructor
  · intro v hv
    rw [gr_P_frontier ex_env hβ0 hβ1 hlt.le (hvN ▸ hv), hW, zero_sub]
  · intro v hv
    have hv' : v ∈ Ioc (tg_vss ex_env β) (gr_vmax ex_env β) := by
      unfold gr_vmax
      rw [hDL]
      exact hv
    obtain ⟨ts, hts, htc, hP, _, _⟩ := gr_P_regionII ex_env hβ0 hβ1 hlt.le hv'
    rw [hP]
    change ex_uL ts = ex_uL 0 + v - tg_vss ex_env β at htc
    unfold ex_uL at htc
    have hts2 : ts ≤ 1 / 2 := hts.2
    have hsq : (1 / 2 - ts) ^ 2 = 1 / 4 - 2 * (v - tg_vss ex_env β) := by nlinarith
    have hroot : Real.sqrt (1 / 4 - 2 * (v - tg_vss ex_env β)) = 1 / 2 - ts := by
      rw [← hsq, Real.sqrt_sq (by linarith)]
    rw [hroot]
    change ex_uS ts + β * (ex_uS (1 / 2) / (1 - β)) = _
    rw [ex_uS_eq, ex_uS_eq]
    field_simp
    ring

/-- LS, Exercise 26.1(b), p. 1119, via (26.3.35a): for `θ > 1`, `u_S'(t) + θu_L'(t) = 0` with
`u_S' = −1/2` and `u_L'(t) = 1/2 − t` has the solution `t = (θ − 1)/(2θ) ∈ (0, 1/2)`; these are the
derivatives of `ex_uS` and `ex_uL`. -/
theorem exercise_26_1_b_theta {θ : ℝ} (hθ : 1 < θ) :
    (∀ t, HasDerivAt ex_uS (-(1 / 2)) t ∧ HasDerivAt ex_uL (1 / 2 - t) t) ∧
      -(1 / 2) + θ * (1 / 2 - (θ - 1) / (2 * θ)) = 0 ∧ 0 < (θ - 1) / (2 * θ) ∧
      (θ - 1) / (2 * θ) < 1 / 2 := by
  have hθ0 : 0 < θ := by linarith
  refine ⟨fun t => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have : ex_uS = fun s => 1 / 8 - s / 2 := funext ex_uS_eq
    rw [this]
    have := ((hasDerivAt_id' t).div_const 2).const_sub (1 / 8 : ℝ)
    convert this using 1
  · unfold ex_uL
    have h := ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).pow 2
    have := h.const_mul (-(1 / 2) : ℝ)
    convert this using 1
    push_cast
    ring
  · field_simp
    ring
  · have : 0 < θ - 1 := by linarith
    positivity
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- LS, Exercise 26.1(c), p. 1119: for `v ∈ (v^N_L, v*_L) = (0, 1/(8β))` the baseline policy of
region III (26.3.36) — free trade, period-0 transfer `e_S = v`, transfers `e'_S = 1/(8β)` from
date 1 on, continuation value `y = v*_L = 1/(8β)` — is sustainable and attains
`(v, P(v)) = (v, −v)`; transfers rise, `e'_S − e_S = y − v > 0`. -/
theorem exercise_26_1_c {β v : ℝ} (hβc : tg_betac ex_env < β) (hβ1 : β < 1)
    (hv : v ∈ Ioo 0 (1 / (8 * β))) :
    gr_Sust ex_env β (gr_cons 0 (fun _ => 0)) (gr_cons v (fun _ => 1 / (8 * β))) ∧
      gr_vL ex_env β (gr_cons 0 (fun _ => 0)) (gr_cons v (fun _ => 1 / (8 * β))) 0 = v ∧
      gr_vS ex_env β (gr_cons 0 (fun _ => 0)) (gr_cons v (fun _ => 1 / (8 * β))) 0 = -v ∧
      gr_vL ex_env β (gr_cons 0 (fun _ => 0)) (gr_cons v (fun _ => 1 / (8 * β))) 1 =
        1 / (8 * β) ∧ gr_P ex_env β v = -v ∧ 0 < 1 / (8 * β) - v := by
  have hβ0 : 0 < β := (tg_betac_mem ex_env).1.trans hβc
  have ha := exercise_26_1_a hβc hβ1
  have hlt := ha.2.2.2.2.2
  have hvs := ha.2.2.2.1
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hvN : tg_vNL ex_env β = 0 := by
    simp only [tg_vNL, ex_env, ex_uL]
    norm_num
  have hW : tg_W ex_env β = 0 := by
    simp only [tg_W, ex_env, ex_uS, ex_uL]
    norm_num
  have huL0 : ex_env.uL 0 = -(1 / 8) := by
    simp only [ex_env, ex_uL]
    norm_num
  have hvdom : v ∈ Icc (tg_vNL ex_env β) (tg_vss ex_env β) :=
    ⟨by rw [hvN]; exact hv.1.le, by rw [← hvs] at hv; exact hv.2.le.trans hlt.le⟩
  have hy : tg_vstar ex_env β ∈ Icc (tg_vstar ex_env β) (tg_vss ex_env β) := ⟨le_rfl, hlt.le⟩
  have he0 : v - ex_env.uL 0 - β * tg_vstar ex_env β = v := by
    rw [huL0, hvs]
    field_simp
    ring
  have he' : (1 - β) * tg_vstar ex_env β - ex_env.uL 0 = 1 / (8 * β) := by
    rw [huL0, hvs]
    field_simp
    ring
  obtain ⟨hs, hL, hS⟩ := gr_frontier_policy ex_env hβ0 hβ1 hvdom hy (by rw [he0]; exact hv.1.le)
  rw [he0, he'] at hs hL hS
  refine ⟨hs, hL, by rw [hS, hW, zero_sub], ?_, ?_, by linarith [hv.2]⟩
  · rw [gr_vL_cons]
    exact (gr_tsum_const hβ0.le hβ1 _).trans (by
      change (ex_uL 0 + 1 / (8 * β)) / (1 - β) = 1 / (8 * β)
      unfold ex_uL
      field_simp
      ring)
  · rw [gr_P_frontier ex_env hβ0 hβ1 hlt.le hvdom, hW, zero_sub]

/-- LS, Exercise 26.2, p. 1119. Assume, in region III (`v ∈ [v^N_L, v*_L]`, with `β > β_c`),
that the period-0 choice `(t, e, y)` of an optimal policy satisfies promise keeping
`v = u_L(t) + e + βy`, delivers `P(v) = u_S(t) − e + βP(y)`, has `e > 0`, and satisfies the
first-order conditions (26.3.28a) and (26.3.28c) with `μ_L > 0` and `μ_S = 0`. Then `θ = 1`;
(26.3.28a) fails at `t = 0` (because `u_W'(0) = 0 < u_L'(0)`), so `t > 0`, and then
`v + P(v) = u_W(t) + β(y + P(y)) < W` — but `P(v) = W − v` in region III. Contradiction. -/
theorem exercise_26_2 (E : TGEnv) {β v t e y θ μL μS dS dL dS0 dL0 : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hβc : tg_vstar E β ≤ tg_vss E β)
    (hv : v ∈ Icc (tg_vNL E β) (tg_vstar E β)) (ht : t ∈ Icc 0 E.τ) (he : 0 < e)
    (hy : y ∈ Icc (tg_vNL E β) (gr_vmax E β)) (hpk : v = E.uL t + e + β * y)
    (hval : gr_P E β v = E.uS t - e + β * gr_P E β y)
    (hdS : HasDerivAt E.uS dS t) (hdL : HasDerivAt E.uL dL t)
    (hdS0 : HasDerivAt E.uS dS0 0) (hdL0 : HasDerivAt E.uL dL0 0)
    (hW0 : dS0 + dL0 = 0) (hL0 : 0 < dL0)
    (h28a : dS + (θ + μL) * dL ≤ 0) (h28c : 0 < e → -1 + θ - μS = 0) (hμL : 0 < μL) (hμS : μS = 0) :
    False := by
  have hθ : θ = 1 := by linarith [h28c he]
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at hdS hdL
      have e1 := hdS.unique hdS0
      have e2 := hdL.unique hdL0
      rw [e1, e2, hθ] at h28a
      nlinarith
    · exact h
  have hvdom : v ∈ Icc (tg_vNL E β) (tg_vss E β) := ⟨hv.1, hv.2.trans hβc⟩
  have hPv := gr_P_frontier E hβ0 hβ1 hβc hvdom
  have hPy : gr_P E β y ≤ tg_W E β - y := by
    rw [gr_P_eq E hβ0 hβ1 hβc hy]
    have hc : gr_c E β y ≤ E.uL E.tN := by
      unfold gr_c
      rw [gr_key E hβ1]
      have := hy.2
      unfold gr_vmax tg_DL at this
      linarith
    obtain ⟨t', ht', _, hg⟩ := gr_g_attained E hc
    rw [hg]
    have := E.uW_antitoneOn ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩ ht' ht'.1
    linarith [gr_W_rec E hβ1]
  have hlt := E.uW_lt t ⟨htpos, ht.2⟩
  have hWr := gr_W_rec E hβ1
  nlinarith [mul_le_mul_of_nonneg_left hPy hβ0.le]

end LS.InternationalTrade
