/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMOLGPerfectForesight.Utility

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
