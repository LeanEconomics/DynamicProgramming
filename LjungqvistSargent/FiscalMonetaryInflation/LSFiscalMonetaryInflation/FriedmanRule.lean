/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import LSFiscalMonetaryInflation.ShoppingTime

/-!
# Optimal inflation tax: the Friedman rule (LS §27.5, pp. 1148–1152)

Ljungqvist and Sargent (LS), §27.5, following Correia and Teles (1996). Output is produced from
labour, `c_t + g_t = n_t` (27.5.1); time is `1 = ℓ_t + s_t + n_t` (27.5.2); shopping time is
homogeneous of degree `ν ≥ 0`, `s_t = H(c_t, m̂_{t+1}) = c_tᵛ H(1, m̂_{t+1}/c_t)` (27.5.3); the
government levies a flat labour tax `τ_t` and the inflation tax.

* (27.5.3)–(27.5.5): for `H(c, m̂) = cᵛh(m̂/c)` the partial derivatives (`fr_H_deriv_c`,
  `fr_H_deriv_m`), Euler's identity `H_c c + H_m m̂ = νH` (`eq_27_5_4`) and the scaling of the
  satiation point (`eq_27_5_5`).
* (27.5.6): the present-value budget constraint, derived from the flow constraints and the
  transversality conditions (`fr_flow_consolidate`, `eq_27_5_6`).
* (27.5.8)–(27.5.11): the household's first-order conditions as derivatives of its Lagrangian
  (`fr_hh_deriv_c`, `fr_hh_deriv_l`, `fr_hh_deriv_m`) and their consequences (`eq_27_5_9`,
  `eq_27_5_10`, `eq_27_5_11`).
* (27.5.12): the implementability condition, termwise and summed (`fr_impl_term`,
  `eq_27_5_12`).
* (27.5.14): the partial derivatives of the Ramsey Lagrangian (`fr_J_deriv_c`, `fr_J_deriv_l`,
  `fr_J_deriv_m`). The `ℓ_t` condition is `… = +θ_t`, not the printed `… = −θ_t`
  (`eq_27_5_14b`, `fr_eq_27_5_14b_printed_false`, `fr_printed_14b_theta_neg`); with the
  correct sign `θ_t ≥ u_ℓ(t) > 0` follows (`fr_theta_pos`).
* (27.5.15) and the three cases `ν > 1`, `ν = 1`, `ν < 1` (`eq_27_5_15`, `fr_case_nu_gt_one`,
  `fr_case_nu_eq_one`, `fr_subst_15`, `fr_case_nu_lt_one`), and the **Correia–Teles theorem**:
  at every critical point of the Ramsey Lagrangian satisfying the book's sign conditions,
  `H_m̂ = 0`, so the nominal interest rate is zero (`theorem_27_5_friedman`). The argument of the
  case `ν < 1` in fact covers every `ν ≥ 0`.
* (27.5.16)–(27.5.17): implementation; the interest earnings on the government's assets just
  retire the currency needed for deflation at rate `R` (`eq_27_5_17`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology

/-- LS, (27.5.3), p. 1148: the partial derivative in `c > 0` of `H(c, m̂) = cᵛh(m̂/c)` is
`νc^{ν−1}h(m̂/c) − cᵛh'(m̂/c)m̂/c²`. -/
theorem fr_H_deriv_c {ν c m h' : ℝ} {h : ℝ → ℝ} (hc : 0 < c) (hh : HasDerivAt h h' (m / c)) :
    HasDerivAt (fun c => c ^ ν * h (m / c))
      (ν * c ^ (ν - 1) * h (m / c) - c ^ ν * (h' * (m / c ^ 2))) c := by
  have hinv : HasDerivAt (fun c => m / c) (-(m / c ^ 2)) c := by
    have := (hasDerivAt_inv hc.ne').const_mul m
    convert this using 1
    · funext x; ring
    · ring
  have hcomp := hh.comp c hinv
  have hp := Real.hasDerivAt_rpow_const (p := ν) (Or.inl hc.ne')
  convert hp.mul hcomp using 1
  · funext x; simp [Function.comp_apply, div_eq_mul_inv]
  · simp only [Function.comp_apply]; ring

/-- LS, (27.5.3), p. 1148: the partial derivative in `m̂` of `H(c, m̂) = cᵛh(m̂/c)` is
`cᵛh'(m̂/c)/c`. -/
theorem fr_H_deriv_m {ν c m h' : ℝ} {h : ℝ → ℝ} (hh : HasDerivAt h h' (m / c)) :
    HasDerivAt (fun m => c ^ ν * h (m / c)) (c ^ ν * (h' * (1 / c))) m := by
  have hd : HasDerivAt (fun m => m / c) (1 / c) m := by
    simpa using (hasDerivAt_id m).div_const c
  exact (hh.comp m hd).const_mul (c ^ ν)

/-- LS, (27.5.4), p. 1148, Euler's theorem: for `H(c, m̂) = cᵛh(m̂/c)` and `c > 0`,
`H_c(c, m̂)c + H_m̂(c, m̂)m̂ = νH(c, m̂)`. -/
theorem eq_27_5_4 {ν c m h' : ℝ} {h : ℝ → ℝ} (hc : 0 < c) :
    (ν * c ^ (ν - 1) * h (m / c) - c ^ ν * (h' * (m / c ^ 2))) * c +
      c ^ ν * (h' * (1 / c)) * m = ν * (c ^ ν * h (m / c)) := by
  rw [Real.rpow_sub_one hc.ne']
  field_simp
  ring

/-- LS, (27.5.5), p. 1149: if `h(z) = 0` for `z ≥ ψ`, then `H(c, m̂) = cᵛh(m̂/c) = 0` whenever
`m̂ ≥ ψc` (`c > 0`): the satiation point scales with consumption, `ψc`. -/
theorem eq_27_5_5 {ν c m ψ : ℝ} {h : ℝ → ℝ} (hc : 0 < c) (hsat : ∀ z, ψ ≤ z → h z = 0)
    (hm : ψ * c ≤ m) : c ^ ν * h (m / c) = 0 := by
  rw [hsat _ ((le_div_iff₀ hc).2 hm), mul_zero]

/-- LS, §27.5.2, p. 1149: consolidating the flow budget constraints. If total assets evolve as
`A_{t+1} = R_t(A_t + y_t − x_t)` (with `x_t = c_t + (i_t/(1 + i_t))m̂_{t+1}` and
`y_t = (1 − τ_t)(1 − ℓ_t − s_t)`; see (27.2.7)) and `q_0 = 1`, `q_{t+1} = q_t/R_t`, then
`∑_{t<T} q_t x_t + q_T A_T = A_0 + ∑_{t<T} q_t y_t`. -/
theorem fr_flow_consolidate {A x y R q : ℕ → ℝ} (hR : ∀ t, R t ≠ 0) (hq0 : q 0 = 1)
    (hq : ∀ t, q (t + 1) = q t / R t) (hA : ∀ t, A (t + 1) = R t * (A t + y t - x t)) (T : ℕ) :
    ∑ t ∈ Finset.range T, q t * x t + q T * A T = A 0 + ∑ t ∈ Finset.range T, q t * y t := by
  induction T with
  | zero => simp [hq0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hq, hA]
    have := hR n
    field_simp
    field_simp at ih
    linarith

/-- LS, (27.5.6)–(27.5.7), p. 1149: with the transversality condition `q_T A_T → 0` and
summable present values, the household's present-value budget constraint is
`∑_t q_t x_t = A_0 + ∑_t q_t y_t`. -/
theorem eq_27_5_6 {A x y R q : ℕ → ℝ} {X Y : ℝ} (hR : ∀ t, R t ≠ 0) (hq0 : q 0 = 1)
    (hq : ∀ t, q (t + 1) = q t / R t) (hA : ∀ t, A (t + 1) = R t * (A t + y t - x t))
    (hX : HasSum (fun t => q t * x t) X) (hY : HasSum (fun t => q t * y t) Y)
    (hTVC : Tendsto (fun T => q T * A T) atTop (𝓝 0)) : X = A 0 + Y := by
  have h1 : Tendsto (fun T => ∑ t ∈ Finset.range T, q t * x t + q T * A T) atTop (𝓝 (X + 0)) :=
    hX.tendsto_sum_nat.add hTVC
  have h2 : Tendsto (fun T => A 0 + ∑ t ∈ Finset.range T, q t * y t) atTop (𝓝 (A 0 + Y)) :=
    tendsto_const_nhds.add hY.tendsto_sum_nat
  simp_rw [fr_flow_consolidate hR hq0 hq hA] at h1
  have := tendsto_nhds_unique h1 h2
  linarith

/-- LS, (27.5.8a), p. 1149: the household's Lagrangian term
`βᵗu(c, ℓ) − λq_t[c + (i/(1 + i))m̂ − (1 − τ)(1 − ℓ − H(c, m̂))]` has `c`-derivative
`βᵗu_c − λq_t[(1 − τ)H_c + 1]`. -/
theorem fr_hh_deriv_c {β lam q τ κ uc Hc c l m : ℝ} (t : ℕ) {u H : ℝ → ℝ}
    (hu : HasDerivAt u uc c) (hH : HasDerivAt H Hc c) :
    HasDerivAt (fun c => β ^ t * u c - lam * q * (c + κ * m - (1 - τ) * (1 - l - H c)))
      (β ^ t * uc - lam * q * ((1 - τ) * Hc + 1)) c := by
  have h1 := hu.const_mul (β ^ t)
  have h2 := (((hasDerivAt_id c).add_const (κ * m)).sub
    (((hH.const_sub (1 - l)).const_mul (1 - τ)))).const_mul (lam * q)
  convert h1.sub h2 using 1
  · funext x; simp only [Pi.sub_apply, id]
  · ring

/-- LS, (27.5.8b), p. 1149: the `ℓ`-derivative is `βᵗu_ℓ − λq_t(1 − τ)`. -/
theorem fr_hh_deriv_l {β lam q τ κ ul c l m s : ℝ} (t : ℕ) {u : ℝ → ℝ}
    (hu : HasDerivAt u ul l) :
    HasDerivAt (fun l => β ^ t * u l - lam * q * (c + κ * m - (1 - τ) * (1 - l - s)))
      (β ^ t * ul - lam * q * (1 - τ)) l := by
  have h1 := hu.const_mul (β ^ t)
  have h2 := ((((hasDerivAt_id l).const_sub 1).sub_const s).const_mul (1 - τ)).const_sub
    (c + κ * m) |>.const_mul (lam * q)
  convert h1.sub h2 using 1
  · funext x; simp only [Pi.sub_apply, id]
  · ring

/-- LS, (27.5.8c), p. 1149: the `m̂`-derivative is `−λq_t[(1 − τ)H_m̂ + i/(1 + i)]`. -/
theorem fr_hh_deriv_m {β lam q τ κ Hm c l m : ℝ} (t : ℕ) (uct : ℝ) {H : ℝ → ℝ}
    (hH : HasDerivAt H Hm m) :
    HasDerivAt (fun m => β ^ t * uct - lam * q * (c + κ * m - (1 - τ) * (1 - l - H m)))
      (-(lam * q * ((1 - τ) * Hm + κ))) m := by
  have h2 := ((((hasDerivAt_id m).const_mul κ).const_add c).sub
    ((hH.const_sub (1 - l)).const_mul (1 - τ))).const_mul (lam * q)
  convert h2.const_sub (β ^ t * uct) using 1
  · funext x; simp only [Pi.sub_apply, id]
  · ring

/-- LS, (27.5.9), p. 1150: from (27.5.8a)–(27.5.8b), `u_ℓ(t)/(1 − τ_t) = u_c(t) − u_ℓ(t)H_c(t)`. -/
theorem eq_27_5_9 {β lam q τ uc ul Hc : ℝ} (t : ℕ) (hτ : 1 - τ ≠ 0)
    (ha : β ^ t * uc - lam * q * ((1 - τ) * Hc + 1) = 0) (hb : β ^ t * ul - lam * q * (1 - τ) = 0)
    (hβ : β ^ t ≠ 0) : ul / (1 - τ) = uc - ul * Hc := by
  have hlq : lam * q = β ^ t * ul / (1 - τ) := by field_simp; linarith
  rw [hlq] at ha
  field_simp at ha ⊢
  have : β ^ t * (uc * (1 - τ) - ul * ((1 - τ) * Hc + 1)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hβ
  · linarith

/-- LS, (27.5.10), p. 1150: from (27.5.8b) at `t` and at `0` with `q_0 = 1`,
`q_t = βᵗ (u_ℓ(t)/u_ℓ(0)) (1 − τ_0)/(1 − τ_t)`. -/
theorem eq_27_5_10 {β lam q τ τ0 ul ul0 : ℝ} (t : ℕ) (hτ : 1 - τ ≠ 0) (hτ0 : 1 - τ0 ≠ 0)
    (hul0 : ul0 ≠ 0) (hb : β ^ t * ul - lam * q * (1 - τ) = 0)
    (hb0 : β ^ 0 * ul0 - lam * 1 * (1 - τ0) = 0) :
    q = β ^ t * (ul / ul0) * ((1 - τ0) / (1 - τ)) := by
  have hlam : lam = ul0 / (1 - τ0) := by simp at hb0; field_simp; linarith
  rw [hlam] at hb
  field_simp at hb ⊢
  linarith

/-- LS, (27.5.11), p. 1150: from (27.5.8c) with `λq_t ≠ 0`,
`i_t/(1 + i_t) = −(1 − τ_t)H_m̂(t)`. -/
theorem eq_27_5_11 {lam q τ κ Hm : ℝ} (hlq : lam * q ≠ 0)
    (hc : -(lam * q * ((1 - τ) * Hm + κ)) = 0) : κ = -(1 - τ) * Hm := by
  have : lam * q * ((1 - τ) * Hm + κ) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hlq
  · linarith

/-- LS, §27.5.3, p. 1150, implementability termwise. Using (27.5.9)–(27.5.11), `s = H`, the time
constraint and Euler's identity `H_c c + H_m̂ m̂ = νH`, the present-value budget summand
multiplied by `u_ℓ(0)/(1 − τ_0)` is `βᵗ{u_c c − u_ℓ[1 − ℓ − (1 − ν)H]}`. -/
theorem fr_impl_term {β q τ τ0 ul ul0 uc Hc Hm H ν c l m κ : ℝ} (t : ℕ) (hτ : 1 - τ ≠ 0)
    (hτ0 : 1 - τ0 ≠ 0) (hul0 : ul0 ≠ 0)
    (h9 : ul / (1 - τ) = uc - ul * Hc) (h10 : q = β ^ t * (ul / ul0) * ((1 - τ0) / (1 - τ)))
    (h11 : κ = -(1 - τ) * Hm) (heul : Hc * c + Hm * m = ν * H) :
    ul0 / (1 - τ0) * (q * (c + κ * m - (1 - τ) * (1 - l - H))) =
      β ^ t * (uc * c - ul * (1 - l - (1 - ν) * H)) := by
  have huc : uc = ul / (1 - τ) + ul * Hc := by linarith
  rw [h10, h11, huc]
  field_simp
  linear_combination (-(β ^ t * ul * (1 - τ))) * heul

/-- LS, (27.5.12), p. 1150: with zero initial assets, the present-value budget constraint
(27.5.6) `∑ q_t[c_t + (i_t/(1 + i_t))m̂_{t+1} − (1 − τ_t)(1 − ℓ_t − s_t)] = 0` becomes the
implementability condition `∑ βᵗ{u_c(t)c_t − u_ℓ(t)[1 − ℓ_t − (1 − ν)H(c_t, m̂_{t+1})]} = 0`. -/
theorem eq_27_5_12 {β ν τ0 ul0 : ℝ} {q τ ul uc Hc Hm H c l m κ : ℕ → ℝ}
    (hτ : ∀ t, 1 - τ t ≠ 0) (hτ0 : 1 - τ0 ≠ 0) (hul0 : ul0 ≠ 0)
    (h9 : ∀ t, ul t / (1 - τ t) = uc t - ul t * Hc t)
    (h10 : ∀ t, q t = β ^ t * (ul t / ul0) * ((1 - τ0) / (1 - τ t)))
    (h11 : ∀ t, κ t = -(1 - τ t) * Hm t) (heul : ∀ t, Hc t * c t + Hm t * m t = ν * H t)
    (hpv : ∑' t, q t * (c t + κ t * m t - (1 - τ t) * (1 - l t - H t)) = 0) :
    ∑' t, β ^ t * (uc t * c t - ul t * (1 - l t - (1 - ν) * H t)) = 0 := by
  have e : (fun t => β ^ t * (uc t * c t - ul t * (1 - l t - (1 - ν) * H t))) =
      fun t => ul0 / (1 - τ0) * (q t * (c t + κ t * m t - (1 - τ t) * (1 - l t - H t))) := by
    funext t
    exact (fr_impl_term t (hτ t) hτ0 hul0 (h9 t) (h10 t) (h11 t) (heul t)).symm
  rw [e, tsum_mul_left, hpv, mul_zero]

/-- The time-`t` term of the Ramsey Lagrangian (scaled by `β⁻ᵗ`):
`u(c, ℓ) + Φ{u_c(c, ℓ)c − u_ℓ(c, ℓ)[1 − ℓ − (1 − ν)H(c, m̂)]} + θ[1 − ℓ − H(c, m̂) − c − g]`. -/
noncomputable def frJ (u uc ul H : ℝ → ℝ → ℝ) (Φ θ ν g c l m : ℝ) : ℝ :=
  u c l + Φ * (uc c l * c - ul c l * (1 - l - (1 - ν) * H c m)) + θ * (1 - l - H c m - c - g)

/-- LS, (27.5.14a), p. 1151: the `c`-derivative of the Ramsey Lagrangian is
`u_c + Φ{u_cc c + u_c − u_ℓc[1 − ℓ − (1 − ν)H] + (1 − ν)u_ℓH_c} − θ[H_c + 1]`. -/
theorem fr_J_deriv_c {u uc ul H : ℝ → ℝ → ℝ} {Φ θ ν g c l m uc0 ucc ulc Hc : ℝ}
    (hu : HasDerivAt (fun c => u c l) (uc c l) c) (huc : HasDerivAt (fun c => uc c l) ucc c)
    (hul : HasDerivAt (fun c => ul c l) ulc c) (hH : HasDerivAt (fun c => H c m) Hc c)
    (h0 : uc c l = uc0) :
    HasDerivAt (fun c => frJ u uc ul H Φ θ ν g c l m)
      (uc0 + Φ * (ucc * c + uc0 - ulc * (1 - l - (1 - ν) * H c m) + (1 - ν) * ul c l * Hc) -
        θ * (Hc + 1)) c := by
  unfold frJ
  have h1 := (huc.mul (hasDerivAt_id c)).sub (hul.mul ((hH.const_mul (1 - ν)).const_sub (1 - l)))
  have h2 := (((hH.const_sub (1 - l)).sub (hasDerivAt_id c)).sub_const g).const_mul θ
  convert (hu.add (h1.const_mul Φ)).add h2 using 1
  · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
  · rw [← h0]; simp only [id]; ring

/-- LS, (27.5.14b), p. 1151: the `ℓ`-derivative of the Ramsey Lagrangian is
`u_ℓ + Φ{u_cℓ c + u_ℓ − u_ℓℓ[1 − ℓ − (1 − ν)H]} − θ`. -/
theorem fr_J_deriv_l {u uc ul H : ℝ → ℝ → ℝ} {Φ θ ν g c l m ucl ull : ℝ}
    (hu : HasDerivAt (fun l => u c l) (ul c l) l) (huc : HasDerivAt (fun l => uc c l) ucl l)
    (hul : HasDerivAt (fun l => ul c l) ull l) :
    HasDerivAt (fun l => frJ u uc ul H Φ θ ν g c l m)
      (ul c l + Φ * (ucl * c + ul c l - ull * (1 - l - (1 - ν) * H c m)) - θ) l := by
  unfold frJ
  have h1 := (huc.mul_const c).sub (hul.mul (((hasDerivAt_id l).const_sub 1).sub_const
    ((1 - ν) * H c m)))
  have h2 := ((((hasDerivAt_id l).const_sub 1).sub_const (H c m + c + g))).const_mul θ
  convert (hu.add (h1.const_mul Φ)).add h2 using 1
  · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]; ring
  · simp only [id]; ring

/-- LS, (27.5.14c), p. 1151: the `m̂`-derivative of the Ramsey Lagrangian is
`H_m̂[Φ(1 − ν)u_ℓ − θ]`. -/
theorem fr_J_deriv_m {u uc ul H : ℝ → ℝ → ℝ} {Φ θ ν g c l m Hm : ℝ}
    (hH : HasDerivAt (fun m => H c m) Hm m) :
    HasDerivAt (fun m => frJ u uc ul H Φ θ ν g c l m) (Hm * (Φ * (1 - ν) * ul c l - θ)) m := by
  unfold frJ
  have h1 := ((hH.const_mul (1 - ν)).const_sub (1 - l)).const_mul (ul c l)
  have h2 := ((hH.const_sub (1 - l)).sub_const (c + g)).const_mul θ
  have h := ((h1.const_sub (uc c l * c)).const_mul Φ).const_add (u c l) |>.add h2
  convert h using 1
  · funext x; simp only [Pi.add_apply]; ring
  · ring

/-- LS, (27.5.14b), p. 1151, corrected: setting the `ℓ`-derivative to zero gives
`u_ℓ + Φ{u_cℓ c + u_ℓ − u_ℓℓ[1 − ℓ − (1 − ν)H]} = +θ` (printed `= −θ`). -/
theorem eq_27_5_14b {ul ucl ull Φ θ c B : ℝ} (h : ul + Φ * (ucl * c + ul - ull * B) - θ = 0) :
    ul + Φ * (ucl * c + ul - ull * B) = θ := by linarith

/-- LS, (27.5.14b), p. 1151: the printed sign is wrong. At the critical point `u_ℓ = 1`,
`Φ = 0`, `θ = 1` of the `ℓ`-derivative (`u_ℓ + Φ{…} − θ = 0`), the printed condition
`u_ℓ + Φ{…} = −θ` fails. -/
theorem fr_eq_27_5_14b_printed_false :
    (1 : ℝ) + 0 * (0 * 1 + 1 - 0 * 0) - 1 = 0 ∧ ¬ ((1 : ℝ) + 0 * (0 * 1 + 1 - 0 * 0) = -1) := by
  norm_num

/-- With the printed sign `u_ℓ + Φ{u_cℓ c + u_ℓ − u_ℓℓ B} = −θ` and the book's signs
(`u_ℓ > 0`, `Φ ≥ 0`, `u_cℓ ≥ 0`, `c ≥ 0`, `u_ℓℓ ≤ 0`, `B ≥ 0`), `θ < 0`, contradicting the book's
claim (p. 1151) that `θ_t` is strictly positive. -/
theorem fr_printed_14b_theta_neg {ul ucl ull Φ θ c B : ℝ} (hul : 0 < ul) (hΦ : 0 ≤ Φ)
    (hucl : 0 ≤ ucl) (hc : 0 ≤ c) (hull : ull ≤ 0) (hB : 0 ≤ B)
    (h : ul + Φ * (ucl * c + ul - ull * B) = -θ) : θ < 0 := by
  have : 0 ≤ ucl * c + ul - ull * B := by nlinarith [mul_nonneg hucl hc]
  nlinarith [mul_nonneg hΦ this]

/-- LS, p. 1151: with the time constraint `1 = ℓ + s + n` and `s = H`,
`1 − ℓ − (1 − ν)H = n + νH ≥ 0`. -/
theorem fr_bracket_nonneg {l s n H ν : ℝ} (htime : 1 = l + s + n) (hs : s = H) (hn : 0 ≤ n)
    (hH : 0 ≤ H) (hν : 0 ≤ ν) : 1 - l - (1 - ν) * H = n + ν * H ∧ 0 ≤ 1 - l - (1 - ν) * H := by
  have e : 1 - l - (1 - ν) * H = n + ν * H := by subst hs; linarith
  exact ⟨e, by rw [e]; positivity⟩

/-- LS, p. 1151: with the corrected (27.5.14b) and the book's signs, `θ_t ≥ u_ℓ(t) > 0`: the
multiplier on feasibility is strictly positive, as the book asserts. -/
theorem fr_theta_pos {ul ucl ull Φ θ c B : ℝ} (hul : 0 < ul) (hΦ : 0 ≤ Φ) (hucl : 0 ≤ ucl)
    (hc : 0 ≤ c) (hull : ull ≤ 0) (hB : 0 ≤ B) (h : ul + Φ * (ucl * c + ul - ull * B) = θ) :
    ul ≤ θ ∧ 0 < θ := by
  have : 0 ≤ ucl * c + ul - ull * B := by nlinarith [mul_nonneg hucl hc]
  have := mul_nonneg hΦ this
  constructor <;> linarith

/-- LS, (27.5.15), p. 1151: (27.5.14c) holds iff `H_m̂ = 0` or `θ_t = Φ(1 − ν)u_ℓ(t)`. -/
theorem eq_27_5_15 {Hm Φ ν ul θ : ℝ} :
    Hm * (Φ * (1 - ν) * ul - θ) = 0 ↔ Hm = 0 ∨ θ = Φ * (1 - ν) * ul := by
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := Φ * (1 - ν) * ul)]

/-- LS, p. 1151, case `ν > 1`: `Φ(1 − ν)u_ℓ ≤ 0 < θ`, so (27.5.15) cannot hold. -/
theorem fr_case_nu_gt_one {Φ ν ul θ : ℝ} (hν : 1 < ν) (hΦ : 0 ≤ Φ) (hul : 0 < ul)
    (hθ : 0 < θ) : θ ≠ Φ * (1 - ν) * ul := by
  have : Φ * (1 - ν) * ul ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hΦ (by linarith)) hul.le
  intro h; linarith

/-- LS, p. 1151, case `ν = 1`: (27.5.15) would give `θ = 0`. -/
theorem fr_case_nu_eq_one {Φ ul θ : ℝ} (hθ : 0 < θ) : θ ≠ Φ * (1 - 1) * ul := by
  simp only [sub_self, mul_zero, zero_mul]; exact hθ.ne'

/-- LS, p. 1151: substituting (27.5.15) into the corrected (27.5.14b) gives the book's display
`u_ℓ + Φ{u_cℓ c + νu_ℓ − u_ℓℓ[1 − ℓ − (1 − ν)H]} = 0`. -/
theorem fr_subst_15 {ul ucl ull Φ θ ν c B : ℝ} (h : ul + Φ * (ucl * c + ul - ull * B) = θ)
    (h15 : θ = Φ * (1 - ν) * ul) : ul + Φ * (ucl * c + ν * ul - ull * B) = 0 := by
  rw [h15] at h; linarith

/-- LS, p. 1151, case `ν ∈ [0, 1)` (indeed any `ν ≥ 0`): the left side of the display in
`fr_subst_15` is strictly positive, so (27.5.15) cannot hold. -/
theorem fr_case_nu_lt_one {ul ucl ull Φ θ ν c B : ℝ} (hul : 0 < ul) (hΦ : 0 ≤ Φ)
    (hucl : 0 ≤ ucl) (hc : 0 ≤ c) (hull : ull ≤ 0) (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (h : ul + Φ * (ucl * c + ul - ull * B) = θ) : θ ≠ Φ * (1 - ν) * ul := by
  intro h15
  have := fr_subst_15 h h15
  have : 0 ≤ ucl * c + ν * ul - ull * B := by
    nlinarith [mul_nonneg hucl hc, mul_nonneg hν hul.le]
  nlinarith [mul_nonneg hΦ this]

/-- **The Friedman rule** (Correia and Teles; LS, §27.5.3, pp. 1150–1151). Let `(c, ℓ, m̂)` be a
critical point of the time-`t` Ramsey Lagrangian `frJ` (its three partial derivatives vanish)
with `Φ ≥ 0`, at an allocation satisfying the time constraint `1 = ℓ + H(c, m̂) + n` with
`n ≥ 0`, `c ≥ 0`, `H ≥ 0`, and `u_ℓ > 0`, `u_cℓ ≥ 0`, `u_ℓℓ ≤ 0`, `ν ≥ 0`. Then the feasibility
multiplier is positive and `H_m̂ = 0`: the planner satiates the economy with real balances.
If the household's money condition (27.5.11) holds, the nominal interest rate is zero. -/
theorem theorem_27_5_friedman {u uc ul H : ℝ → ℝ → ℝ} {Φ θ ν g c l m n ucl ull Hm τ κ : ℝ}
    (hu : HasDerivAt (fun l => u c l) (ul c l) l) (huc : HasDerivAt (fun l => uc c l) ucl l)
    (hul : HasDerivAt (fun l => ul c l) ull l) (hH : HasDerivAt (fun m => H c m) Hm m)
    (hcrit_l : deriv (fun l => frJ u uc ul H Φ θ ν g c l m) l = 0)
    (hcrit_m : deriv (fun m => frJ u uc ul H Φ θ ν g c l m) m = 0)
    (hΦ : 0 ≤ Φ) (hν : 0 ≤ ν) (htime : 1 = l + H c m + n) (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hH0 : 0 ≤ H c m) (hul0 : 0 < ul c l) (hucl : 0 ≤ ucl) (hull : ull ≤ 0)
    (h11 : κ = -(1 - τ) * Hm) : 0 < θ ∧ Hm = 0 ∧ κ = 0 := by
  have hl := (fr_J_deriv_l (H := H) (Φ := Φ) (θ := θ) (ν := ν) (g := g) (m := m) hu huc hul).deriv
  have hm := (fr_J_deriv_m (u := u) (uc := uc) (ul := ul) (Φ := Φ) (θ := θ) (ν := ν) (g := g)
    (l := l) hH).deriv
  rw [hl] at hcrit_l
  rw [hm] at hcrit_m
  have h14b := eq_27_5_14b hcrit_l
  have hB := (fr_bracket_nonneg htime rfl hn hH0 hν).2
  have hθ := (fr_theta_pos hul0 hΦ hucl hc hull hB h14b).2
  have hHm : Hm = 0 := by
    rcases eq_27_5_15.1 hcrit_m with h | h
    · exact h
    · exact absurd h (fr_case_nu_lt_one hul0 hΦ hucl hc hull hB hν h14b)
  exact ⟨hθ, hHm, by rw [h11, hHm, mul_zero]⟩

/-- A concrete instance of `theorem_27_5_friedman`'s hypotheses: `u(c, ℓ) = c + ℓ`
(`u_ℓ = 1`, `u_cℓ = u_ℓℓ = 0`), `H(c, m̂) = 0` (satiated), `Φ = 0`, `θ = 1`, `ν = 1`, at
`c = n = 1/2`, `ℓ = 1/2`: both critical-point conditions hold. -/
theorem fr_friedman_instance :
    deriv (fun l => frJ (fun c l => c + l) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0)
      0 1 1 0 (1 / 2) l 0) (1 / 2) = 0 ∧
    deriv (fun m => frJ (fun c l => c + l) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0)
      0 1 1 0 (1 / 2) (1 / 2) m) 0 = 0 ∧ (1 : ℝ) = 1 / 2 + 0 + 1 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [(fr_J_deriv_l (u := fun c l => c + l) (uc := fun _ _ => 1) (ul := fun _ _ => 1)
      (H := fun _ _ => 0) (Φ := 0) (θ := 1) (ν := 1) (g := 0) (c := 1 / 2) (l := 1 / 2) (m := 0)
      (ucl := 0) (ull := 0) ((hasDerivAt_id _).const_add _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)).deriv]
    norm_num
  · rw [(fr_J_deriv_m (u := fun c l => c + l) (uc := fun _ _ => 1) (ul := fun _ _ => 1)
      (H := fun _ _ => 0) (Φ := 0) (θ := 1) (ν := 1) (g := 0) (c := 1 / 2) (l := 1 / 2) (m := 0)
      (Hm := 0) (hasDerivAt_const _ _)).deriv]
    norm_num

/-- LS, (27.5.16)–(27.5.17), p. 1152: with constant satiating real balances
`M_{t+1}/p_t = ψĉ` and `p_t/p_{t+1} = R`, the nominal rate is zero (`R/R_m = 1`) and the
government's net real return on the assets acquired at `t = 0`,
`(R − 1)ψĉ = R M_t/p_{t−1} − M_{t+1}/p_t = (M_t − M_{t+1})/p_t`, just retires the currency
needed for the deflation. -/
theorem eq_27_5_17 {R ψc M1 M2 p0 p1 : ℝ} (hR : R ≠ 0) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0)
    (h1 : M1 / p0 = ψc) (h2 : M2 / p1 = ψc) (hRm : p0 / p1 = R) :
    R / (p0 / p1) = 1 ∧ (R - 1) * ψc = R * (M1 / p0) - M2 / p1 ∧
      R * (M1 / p0) - M2 / p1 = (M1 - M2) / p1 := by
  refine ⟨by rw [hRm, div_self hR], by rw [h1, h2]; ring, ?_⟩
  rw [← hRm]
  field_simp

end LS.FiscalMonetaryInflation
