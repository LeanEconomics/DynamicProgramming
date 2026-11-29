/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import LSOptimalTaxation.NominalDebt

/-!
# Zero tax on human capital; should all taxes be zero? (LS §16.18–§16.19, pp. 733–739)

Ljungqvist and Sargent (LS), §16.18 (Jones, Manuelli and Rossi, 1997) and §16.19. The
household accumulates human capital `h_{t+1} = (1 − δ_h)h_t + H(x_h, h, n_h)` (16.18.1) and
supplies efficiency units `e = M(x_m, h, n_m)` (16.18.2), `H`, `M` homogeneous of degree one in
`(x, h)`.

* Euler's theorem for degree-one homogeneity (`jm_euler_homog`); the household's conditions
  (16.18.5e,f) give (16.18.6) (`eq_16_18_6`); the present-value simplification (16.18.7)
  (`eq_16_18_7`), which with (16.18.6) and a transversality condition leaves the value of
  initial human capital (`jm_pv_human_capital`).
* Prices and taxes from the allocation (16.18.8a–d) (`eq_16_18_8`), the extra constraint
  (16.18.9) (`eq_16_18_9`) and the implementability condition (16.18.10) (`eq_16_18_10`).
* At a steady state of (16.18.12), `V_{nm} = V_{nh}` (`jm_V_n_equal`), (16.18.14)–(16.18.17)
  (`eq_16_18_14`, `eq_16_18_15`, `jm_steady_constraint`, `eq_16_18_16`, `eq_16_18_17`) and
  `τⁿ = τ^m = 0` (`jm_tau_zero`). The book substitutes (16.18.14) "into (16.18.13g)"; it goes
  into (16.18.13f), the condition for `h`.
* §16.19: the consumption tax (16.19.1)–(16.19.3) (`jm_V_derivs`, `eq_16_19_1`, `eq_16_19_2`,
  `eq_16_19_3`); `τ^c = 0` when `Φ = 0` and, for `Φ ≠ 0`, iff (16.19.4) (`jm_tau_c_first_best`,
  `eq_16_19_4`); the class `c^{1−σ}v(ℓ)/(1 − σ)` and `log c + v(ℓ)` satisfies (16.19.4)
  (`jm_crra_partials`, `jm_crra_class`, `jm_log_class`).
* The steady-state debt with zero taxes is `b = g/(β − 1)`, not the printed `βg/(β − 1)` (which
  is its market value `b/R`) (`jm_steady_debt`, `jm_steady_debt_printed_false`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, p. 734: Euler's theorem. If `H(κx, κh, n) = κH(x, h, n)` for `κ > 0` and the ray
derivative at `κ = 1` is `H_x x + H_h h` (chain rule), then `H = H_x x + H_h h`; so (16.18.1)
reads `h_{t+1} = (1 − δ_h)h_t + H_x x_h + H_h h_t`, and likewise `M = M_x x_m + M_h h`. -/
theorem jm_euler_homog {H : ℝ → ℝ → ℝ → ℝ} {x h n Hx Hh : ℝ}
    (hhom : ∀ κ > 0, H (κ * x) (κ * h) n = κ * H x h n)
    (hd : HasDerivAt (fun κ => H (κ * x) (κ * h) n) (Hx * x + Hh * h) 1) :
    H x h n = Hx * x + Hh * h := by
  have hev : (fun κ => κ * H x h n) =ᶠ[𝓝 1] fun κ => H (κ * x) (κ * h) n := by
    filter_upwards [Ioi_mem_nhds one_pos] with κ hκ
    rw [hhom κ hκ]
  have h1 : HasDerivAt (fun κ => H (κ * x) (κ * h) n) (1 * H x h n) 1 :=
    ((hasDerivAt_id (1 : ℝ)).mul_const (H x h n)).congr_of_eventuallyEq hev.symm
  rw [one_mul] at h1
  exact h1.unique hd

/-- **(16.18.6)** (LS, p. 734): substituting (16.18.5e) `λq_t⁰ = α_tH_x(t)` (at `t` and `t + 1`)
into (16.18.5f), `q_t⁰/H_x(t) = q_{t+1}⁰{[1 − δ_h + H_h(t+1)]/H_x(t+1)
+ (1 − τ_{t+1}ⁿ)w_{t+1}M_h(t+1)}`. -/
theorem eq_16_18_6 {lam q q' α α' Hx Hx' Hh' τ' w' Mh' δh : ℝ} (hl : lam ≠ 0) (hx : Hx ≠ 0)
    (hx' : Hx' ≠ 0) (h5e : lam * q = α * Hx) (h5e' : lam * q' = α' * Hx')
    (h5f : -α + lam * q' * (1 - τ') * w' * Mh' + α' * (1 - δh + Hh') = 0) :
    q / Hx = q' * ((1 - δh + Hh') / Hx' + (1 - τ') * w' * Mh') := by
  have ea : α = lam * q / Hx := by rw [h5e]; field_simp
  have ea' : α' = lam * q' / Hx' := by rw [h5e']; field_simp
  rw [ea, ea'] at h5f
  have : lam * (q' * ((1 - δh + Hh') / Hx' + (1 - τ') * w' * Mh') - q / Hx) = 0 := by
    rw [← h5f]
    ring
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hl)).symm

/-- **(16.18.7)** (LS, p. 734), finite horizon: with `e = M_x x_m + M_h h` and
`x_h = [h_{t+1} − (1 − δ_h + H_h)h_t]/H_x` (homogeneity) and (16.18.5d)
`(1 − τⁿ)wM_x = 1 + τ^m`, the sum on the right of (16.18.4) up to `T` is
`a₀h₀ − ∑_{t=1}^{T} h_t[q_{t−1}⁰/H_x(t−1) − a_t] − q_T⁰h_{T+1}/H_x(T)`, where
`a_t = q_t⁰{[1 − δ_h + H_h(t)]/H_x(t) + (1 − τ_tⁿ)w_tM_h(t)}`. -/
theorem eq_16_18_7 {δh : ℝ} {q τ w Mx Mh xm τm h Hx Hh : ℕ → ℝ}
    (h5d : ∀ t, (1 - τ t) * w t * Mx t = 1 + τm t) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), q t * ((1 - τ t) * w t * (Mx t * xm t + Mh t * h t) -
        (1 + τm t) * xm t - (h (t + 1) - (1 - δh + Hh t) * h t) / Hx t) =
      q 0 * ((1 - δh + Hh 0) / Hx 0 + (1 - τ 0) * w 0 * Mh 0) * h 0 -
        ∑ t ∈ Finset.range T, h (t + 1) * (q t / Hx t -
          q (t + 1) * ((1 - δh + Hh (t + 1)) / Hx (t + 1) + (1 - τ (t + 1)) * w (t + 1) *
            Mh (t + 1))) - q T * h (T + 1) / Hx T := by
  induction T with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, sub_zero]
    linear_combination q 0 * xm 0 * h5d 0
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    linear_combination q (T + 1) * xm (T + 1) * h5d (T + 1)

/-- LS, pp. 734–735: with (16.18.6) the braces of (16.18.7) vanish, and if
`q_T⁰h_{T+1}/H_x(T) → 0` the right side of (16.18.4) is the value of initial human capital,
`a₀h₀`. -/
theorem jm_pv_human_capital {δh : ℝ} {q τ w Mx Mh xm τm h Hx Hh : ℕ → ℝ}
    (h5d : ∀ t, (1 - τ t) * w t * Mx t = 1 + τm t)
    (h186 : ∀ t, q t / Hx t =
      q (t + 1) * ((1 - δh + Hh (t + 1)) / Hx (t + 1) + (1 - τ (t + 1)) * w (t + 1) * Mh (t + 1)))
    (htvc : Tendsto (fun T => q T * h (T + 1) / Hx T) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range (T + 1), q t * ((1 - τ t) * w t *
        (Mx t * xm t + Mh t * h t) - (1 + τm t) * xm t - (h (t + 1) - (1 - δh + Hh t) * h t) /
        Hx t)) atTop (𝓝 (q 0 * ((1 - δh + Hh 0) / Hx 0 + (1 - τ 0) * w 0 * Mh 0) * h 0)) := by
  have e : ∀ T, ∑ t ∈ Finset.range (T + 1), q t * ((1 - τ t) * w t *
        (Mx t * xm t + Mh t * h t) - (1 + τm t) * xm t - (h (t + 1) - (1 - δh + Hh t) * h t) /
        Hx t) = q 0 * ((1 - δh + Hh 0) / Hx 0 + (1 - τ 0) * w 0 * Mh 0) * h 0 -
          q T * h (T + 1) / Hx T := by
    intro T
    rw [eq_16_18_7 h5d T, Finset.sum_eq_zero fun t _ => by rw [h186 t, sub_self, mul_zero],
      sub_zero]
  simp_rw [e]
  simpa using (tendsto_const_nhds (x := q 0 * ((1 - δh + Hh 0) / Hx 0 +
    (1 - τ 0) * w 0 * Mh 0) * h 0)).sub htvc

/-- **(16.18.8a–d)** (LS, p. 735): from (16.18.5a–e) with `w = F_e`, `q₀⁰ = 1` and zero
time-0 taxes (so `λ = u_c(0)`), and `b = βᵗ`: (a) `q = βᵗu_c/[u_c(0)(1 + τ^c)]`,
(b) `(1 + τ^c)u_ℓ/u_c = (1 − τⁿ)F_eM_n`, (c) `(1 + τ^c)u_ℓ/u_c = H_n/H_x`,
(d) `1 + τ^m = (1 − τⁿ)F_eM_x`. -/
theorem eq_16_18_8 {b uc ul uc0 q τc τn τm Fe Mn Mx Hn Hx α : ℝ} (hb : b ≠ 0) (huc : uc ≠ 0)
    (huc0 : uc0 ≠ 0) (hq : q ≠ 0) (hc : 1 + τc ≠ 0) (hx : Hx ≠ 0)
    (h5a : b * uc = uc0 * q * (1 + τc)) (h5b : b * ul = uc0 * q * (1 - τn) * Fe * Mn)
    (h5c : b * ul = α * Hn) (h5d : uc0 * q * ((1 - τn) * Fe * Mx - (1 + τm)) = 0)
    (h5e : uc0 * q = α * Hx) :
    q = b * uc / (uc0 * (1 + τc)) ∧ (1 + τc) * ul / uc = (1 - τn) * Fe * Mn ∧
      (1 + τc) * ul / uc = Hn / Hx ∧ 1 + τm = (1 - τn) * Fe * Mx := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero huc0 hc)]
    linarith
  · rw [div_eq_iff huc]
    refine mul_left_cancel₀ hb ?_
    linear_combination (1 + τc) * h5b - (1 - τn) * Fe * Mn * h5a
  · rw [div_eq_iff huc]
    refine mul_left_cancel₀ hb ?_
    have hα : α = uc0 * q / Hx := by rw [h5e]; field_simp
    rw [hα] at h5c
    linear_combination (1 + τc) * h5c - Hn / Hx * h5a
  · have := (mul_eq_zero.1 h5d).resolve_left (mul_ne_zero huc0 hq)
    linarith

/-- **(16.18.9)** (LS, p. 736): the extra constraint. With (16.18.8a,c) at dates `t − 1` (`p`)
and `t`, (16.18.8b) at `t`, and (16.18.6) between them (`bp = β^{t−1}`):
`u_ℓ(t−1)H_n(t) = βu_ℓ(t)H_n(t−1)[1 − δ_h + H_h(t) + H_n(t)M_h(t)/M_n(t)]`. -/
theorem eq_16_18_9 {β bp U0 δh ucp ulp τcp Hnp Hxp qp uct ult τct τnt Fet Mnt Hnt Hxt Hht Mht
    qt : ℝ} (hβ : β ≠ 0) (hbp : bp ≠ 0) (hU0 : U0 ≠ 0) (hcp : 1 + τcp ≠ 0) (hct : 1 + τct ≠ 0)
    (hucp : ucp ≠ 0) (huct : uct ≠ 0) (hHnp : Hnp ≠ 0) (hHnt : Hnt ≠ 0) (hxp : Hxp ≠ 0)
    (hxt : Hxt ≠ 0) (hMn : Mnt ≠ 0)
    (h8ap : qp = bp * ucp / (U0 * (1 + τcp))) (h8at : qt = β * bp * uct / (U0 * (1 + τct)))
    (h8cp : (1 + τcp) * ulp / ucp = Hnp / Hxp) (h8ct : (1 + τct) * ult / uct = Hnt / Hxt)
    (h8bt : (1 + τct) * ult / uct = (1 - τnt) * Fet * Mnt)
    (h186 : qp / Hxp = qt * ((1 - δh + Hht) / Hxt + (1 - τnt) * Fet * Mht)) :
    ulp * Hnt = β * ult * Hnp * (1 - δh + Hht + Hnt * Mht / Mnt) := by
  have e1 : qp / Hxp = bp * ulp / (U0 * Hnp) := by
    have : ulp = Hnp * ucp / (Hxp * (1 + τcp)) := by
      field_simp at h8cp ⊢
      linarith
    rw [h8ap, this]
    field_simp
  have e2 : qt = β * bp * ult * Hxt / (U0 * Hnt) := by
    have : uct = (1 + τct) * ult * Hxt / Hnt := by
      field_simp at h8ct ⊢
      linarith
    rw [h8at, this]
    field_simp
  have e3 : (1 - τnt) * Fet = Hnt / (Hxt * Mnt) := by
    rw [h8ct] at h8bt
    field_simp at h8bt ⊢
    linarith
  have e3' : (1 - τnt) * Fet * Mht = Hnt / (Hxt * Mnt) * Mht := by rw [e3]
  rw [e1, e2, e3'] at h186
  have key : ulp * Hnt - β * ult * Hnp * (1 - δh + Hht + Hnt * Mht / Mnt) =
      (U0 * Hnp * Hnt / bp) * (bp * ulp / (U0 * Hnp) - β * bp * ult * Hxt / (U0 * Hnt) *
        ((1 - δh + Hht) / Hxt + Hnt / (Hxt * Mnt) * Mht)) := by
    field_simp
  rw [← sub_eq_zero, key, h186, sub_self, mul_zero]

/-- **(16.18.10)** (LS, p. 736): with (16.18.8a) `q_t⁰(1 + τ_t^c) = βᵗu_c(t)/u_c(0)`, the
budget (16.18.4) with the right side simplified by (16.18.7) to
`a₀h₀ + [F_k(0) + 1 − δ_k]k₀ + b₀` becomes `∑ βᵗu_c(t)c_t = Ã` with
`Ã = u_c(0){a₀h₀ + [F_k(0) + 1 − δ_k]k₀ + b₀}`. -/
theorem eq_16_18_10 {β uc0 A0 : ℝ} {q τc uc c : ℕ → ℝ} (huc0 : uc0 ≠ 0)
    (h8a : ∀ t, q t * (1 + τc t) = β ^ t * uc t / uc0)
    (hPV : HasSum (fun t => q t * (1 + τc t) * c t) A0) :
    HasSum (fun t => β ^ t * uc t * c t) (uc0 * A0) := by
  have e : (fun t => β ^ t * uc t * c t) = fun t => uc0 * (q t * (1 + τc t) * c t) := by
    funext t
    rw [h8a]
    field_simp
  rw [e]
  exact hPV.mul_left uc0

/-- LS, p. 737: `V(c, n_m, n_h, Φ)` (16.18.11) depends on `n_m, n_h` only through
`ℓ = 1 − n_m − n_h`, so with `V = W(n_m + n_h)` the two partials coincide:
`V_{nm} = V_{nh} = W'`. -/
theorem jm_V_n_equal {W : ℝ → ℝ} {W' nm nh : ℝ} (hW : HasDerivAt W W' (nm + nh)) :
    HasDerivAt (fun x => W (x + nh)) W' nm ∧ HasDerivAt (fun y => W (nm + y)) W' nh := by
  constructor
  · exact hW.comp_add_const nm nh
  · exact hW.comp_const_add nm nh

/-- **(16.18.14)** (LS, p. 737): with `V_{nm} = V_{nh}`, (16.18.13b,c) give
`θ/ν = H_n/(F_eM_n)`. -/
theorem eq_16_18_14 {θ ν Vnm Vnh Fe Mn Hn : ℝ} (hν : ν ≠ 0) (hFM : Fe * Mn ≠ 0)
    (heq : Vnm = Vnh) (h13b : Vnm = -θ * Fe * Mn) (h13c : Vnh = -ν * Hn) :
    θ / ν = Hn / (Fe * Mn) := by
  rw [div_eq_div_iff hν hFM]
  linarith

/-- **(16.18.15)** (LS, p. 737): substituting (16.18.14) into the `h` condition (16.18.13f)
`1 = β[1 − δ_h + H_h + (θ/ν)F_eM_h]` (the book says "(16.18.13g)", which is the `k` condition):
`1 = β[1 − δ_h + H_h + H_nM_h/M_n]`. -/
theorem eq_16_18_15 {β θ ν δh Hh Fe Mh Mn Hn : ℝ} (hFe : Fe ≠ 0) (hMn : Mn ≠ 0)
    (h13f : 1 = β * (1 - δh + Hh + θ / ν * Fe * Mh)) (h14 : θ / ν = Hn / (Fe * Mn)) :
    1 = β * (1 - δh + Hh + Hn * Mh / Mn) := by
  have e : Hn / (Fe * Mn) * Fe * Mh = Hn * Mh / Mn := by field_simp
  rw [h14, e] at h13f
  exact h13f

/-- LS, p. 737: at a steady state (`u_ℓ`, `H_n` constant, `u_ℓH_n ≠ 0`) the constraint (16.18.9)
is (16.18.15); so it is satisfied at a steady state of (16.18.12). -/
theorem jm_steady_constraint {β δh ul Hn Hh Mh Mn : ℝ} (h : ul * Hn ≠ 0) :
    ul * Hn = β * ul * Hn * (1 - δh + Hh + Hn * Mh / Mn) ↔
      1 = β * (1 - δh + Hh + Hn * Mh / Mn) := by
  constructor
  · intro e
    refine mul_left_cancel₀ h ?_
    linear_combination e
  · intro e
    linear_combination (ul * Hn) * e

/-- **(16.18.16)** (LS, p. 737): substituting (16.18.13e) `θ = νH_x` into (16.18.14):
`H_x = H_n/(F_eM_n)`. -/
theorem eq_16_18_16 {θ ν Hx Hn Fe Mn : ℝ} (hν : ν ≠ 0) (h13e : θ = ν * Hx)
    (h14 : θ / ν = Hn / (Fe * Mn)) : Hx = Hn / (Fe * Mn) := by
  rw [← h14, h13e]
  field_simp

/-- **(16.18.17)** (LS, p. 737): at a steady state (16.18.8b,c) give
`(1 − τⁿ)H_x = H_n/(F_eM_n)`. -/
theorem eq_16_18_17 {τc τn ul uc Fe Mn Hn Hx : ℝ} (hFM : Fe * Mn ≠ 0) (hx : Hx ≠ 0)
    (h8b : (1 + τc) * ul / uc = (1 - τn) * Fe * Mn) (h8c : (1 + τc) * ul / uc = Hn / Hx) :
    (1 - τn) * Hx = Hn / (Fe * Mn) := by
  rw [h8b] at h8c
  rw [eq_div_iff hFM]
  field_simp at h8c
  linarith

/-- LS, pp. 737–738: (16.18.16) and (16.18.17) give `τⁿ = 0`; then (16.18.8d) and (16.18.13d)
`1 = F_eM_x` give `τ^m = 0`. -/
theorem jm_tau_zero {τn τm Hx Hn Fe Mn Mx : ℝ} (hx : Hx ≠ 0) (h16 : Hx = Hn / (Fe * Mn))
    (h17 : (1 - τn) * Hx = Hn / (Fe * Mn)) (h8d : 1 + τm = (1 - τn) * Fe * Mx)
    (h13d : 1 = Fe * Mx) : τn = 0 ∧ τm = 0 := by
  have hn : τn = 0 := by
    rw [← h16] at h17
    have : τn * Hx = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hx
  refine ⟨hn, ?_⟩
  rw [hn, sub_zero, one_mul, ← h13d] at h8d
  linarith

/-- LS, p. 738: the partial derivatives of `V = u(c, 1 − n) + Φu_c(c, 1 − n)c` (16.18.11):
`V_c = u_c + Φ(u_c + u_cc c)` and `V_{nm} = −(u_ℓ + Φu_cℓ c)`. -/
theorem jm_V_derivs {Φ c n uc ucc ul ucl : ℝ} {U Uc : ℝ → ℝ} {U' Uc' : ℝ → ℝ}
    (hU : HasDerivAt U uc c) (hUc : HasDerivAt Uc ucc c) (h1 : Uc c = uc)
    (hU' : HasDerivAt U' (-ul) n) (hUc' : HasDerivAt Uc' (-ucl) n) :
    HasDerivAt (fun x => U x + Φ * (Uc x * x)) (uc + Φ * (uc + ucc * c)) c ∧
      HasDerivAt (fun y => U' y + Φ * (Uc' y * c)) (-(ul + Φ * ucl * c)) n := by
  constructor
  · have := hU.add ((hUc.mul (hasDerivAt_id' c)).const_mul Φ)
    convert this using 1
    rw [h1]
    ring
  · have := hU'.add ((hUc'.mul_const c).const_mul Φ)
    convert this using 1
    ring

/-- **(16.19.1)** (LS, p. 738): (16.18.8b) with `τⁿ = 0`, `1 + τ^c = (u_c/u_ℓ)F_eM_n`. -/
theorem eq_16_19_1 {τc ul uc Fe Mn : ℝ} (hul : ul ≠ 0) (huc : uc ≠ 0)
    (h8b : (1 + τc) * ul / uc = (1 - 0) * Fe * Mn) : 1 + τc = uc / ul * (Fe * Mn) := by
  field_simp at h8b ⊢
  linarith

/-- **(16.19.2)** (LS, p. 738): (16.18.13a,b) `V_c = θ`, `V_{nm} = −θF_eM_n` give
`F_eM_n = −V_{nm}/V_c = (u_ℓ + Φu_cℓ c)/(u_c + Φ(u_c + u_cc c))`. -/
theorem eq_16_19_2 {θ Φ c uc ucc ul ucl Vc Vnm Fe Mn : ℝ} (hθ : θ ≠ 0)
    (hVc : Vc = uc + Φ * (uc + ucc * c)) (hVn : Vnm = -(ul + Φ * ucl * c)) (h13a : Vc = θ)
    (h13b : Vnm = -θ * Fe * Mn) :
    Fe * Mn = -Vnm / Vc ∧ Fe * Mn = (ul + Φ * ucl * c) / (uc + Φ * (uc + ucc * c)) := by
  have h1 : Fe * Mn = -Vnm / Vc := by
    rw [h13a, h13b]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1, hVn, hVc]
  ring

/-- **(16.19.3)** (LS, p. 738): combining (16.19.1) and (16.19.2),
`1 + τ^c = (u_cu_ℓ + Φu_cu_cℓ c)/(u_cu_ℓ + Φ(u_cu_ℓ + u_ccu_ℓ c))`. -/
theorem eq_16_19_3 {τc Φ c uc ucc ul ucl Fe Mn : ℝ} (hul : ul ≠ 0)
    (h1 : 1 + τc = uc / ul * (Fe * Mn))
    (h2 : Fe * Mn = (ul + Φ * ucl * c) / (uc + Φ * (uc + ucc * c))) :
    1 + τc = (uc * ul + Φ * uc * ucl * c) / (uc * ul + Φ * (uc * ul + ucc * ul * c)) := by
  rw [h1, h2]
  rcases eq_or_ne (uc + Φ * (uc + ucc * c)) 0 with hd | hd
  · have : uc * ul + Φ * (uc * ul + ucc * ul * c) = ul * (uc + Φ * (uc + ucc * c)) := by ring
    rw [this, hd]
    simp
  · field_simp

/-- LS, p. 738: in the first best (`Φ = 0`), (16.19.3) gives `τ^c = 0`. -/
theorem jm_tau_c_first_best {τc Φ c uc ucc ul ucl : ℝ} (hΦ : Φ = 0) (h : uc * ul ≠ 0)
    (h3 : 1 + τc = (uc * ul + Φ * uc * ucl * c) / (uc * ul + Φ * (uc * ul + ucc * ul * c))) :
    τc = 0 := by
  subst hΦ
  simp only [zero_mul, add_zero, div_self h] at h3
  linarith

/-- **(16.19.4)** (LS, p. 738): for `Φ ≠ 0` (and a nonzero denominator in (16.19.3)),
`τ^c = 0` iff `u_cu_cℓ c = u_cu_ℓ + u_ccu_ℓ c`. -/
theorem eq_16_19_4 {τc Φ c uc ucc ul ucl : ℝ} (hΦ : Φ ≠ 0)
    (hD : uc * ul + Φ * (uc * ul + ucc * ul * c) ≠ 0)
    (h3 : 1 + τc = (uc * ul + Φ * uc * ucl * c) / (uc * ul + Φ * (uc * ul + ucc * ul * c))) :
    τc = 0 ↔ uc * ucl * c = uc * ul + ucc * ul * c := by
  rw [eq_div_iff hD] at h3
  constructor
  · intro h
    rw [h, add_zero, one_mul] at h3
    exact mul_left_cancel₀ hΦ (by linarith)
  · intro h
    have hND : uc * ul + Φ * (uc * ul + ucc * ul * c) = uc * ul + Φ * uc * ucl * c := by
      rw [← h]
      ring
    have : τc * (uc * ul + Φ * (uc * ul + ucc * ul * c)) = 0 := by
      linear_combination h3 - hND
    exact (mul_eq_zero.1 this).resolve_right hD

/-- LS, p. 738: for `u = c^{1−σ}v(ℓ)/(1 − σ)`, `σ ≠ 1`, `c > 0`: `u_c = c^{−σ}v` and
`u_cc = −σc^{−σ−1}v`. -/
theorem jm_crra_partials {σ c v : ℝ} (hσ : σ ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun x => x ^ (1 - σ) * v / (1 - σ)) (c ^ (-σ) * v) c ∧
      HasDerivAt (fun x => x ^ (-σ) * v) (-σ * c ^ (-σ - 1) * v) c := by
  constructor
  · have := ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hc.ne')).mul_const v).div_const
      (1 - σ)
    convert this using 1
    rw [show 1 - σ - 1 = -σ by ring]
    have : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
    field_simp
  · simpa using (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hc.ne')).mul_const v

/-- LS, p. 738: the class `u = c^{1−σ}v(ℓ)/(1 − σ)` satisfies (16.19.4): with `u_c = c^{−σ}v`,
`u_cc = −σc^{−σ−1}v`, `u_ℓ = c^{1−σ}v'/(1 − σ)`, `u_cℓ = c^{−σ}v'`,
`u_cu_cℓ c = u_cu_ℓ + u_ccu_ℓ c`. -/
theorem jm_crra_class {σ c v v' : ℝ} (hσ : σ ≠ 1) (hc : 0 < c) :
    (c ^ (-σ) * v) * (c ^ (-σ) * v') * c =
      (c ^ (-σ) * v) * (c ^ (1 - σ) * v' / (1 - σ)) +
        (-σ * c ^ (-σ - 1) * v) * (c ^ (1 - σ) * v' / (1 - σ)) * c := by
  have e1 : c ^ (1 - σ) = c ^ (-σ) * c := by
    rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add_one hc.ne']
  have e2 : c ^ (-σ - 1) = c ^ (-σ) / c := Real.rpow_sub_one hc.ne' (-σ)
  have : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
  rw [e1, e2]
  field_simp
  ring

/-- LS, p. 738: `u = log c + v(ℓ)` (`u_c = 1/c`, `u_cc = −1/c²`, `u_ℓ = v'`, `u_cℓ = 0`)
satisfies (16.19.4). -/
theorem jm_log_class {c v' : ℝ} (hc : c ≠ 0) :
    (1 / c) * 0 * c = (1 / c) * v' + (-1 / c ^ 2) * v' * c := by
  field_simp
  ring

/-- LS, p. 739: with zero taxes and `R = β⁻¹`, the government budget (16.2.5)
`g = b_{t+1}/R − b_t` at a constant debt gives `b = g/(β − 1)` (negative for `g > 0`); the
printed `βg/(β − 1)` is the end-of-period market value `b/R`. -/
theorem jm_steady_debt {β g b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (h : g = b / β⁻¹ - b) :
    b = g / (β - 1) ∧ b / β⁻¹ = β * g / (β - 1) ∧ (0 < g → b < 0) := by
  have hb1 : β - 1 ≠ 0 := by linarith
  have e : g = b * (β - 1) := by rw [h]; field_simp
  have hb : b = g / (β - 1) := by rw [e]; field_simp
  refine ⟨hb, by rw [hb]; field_simp, fun hg => ?_⟩
  rw [hb]
  exact div_neg_of_pos_of_neg hg (by linarith)

/-- LS, p. 739: the printed steady-state debt `b = βg/(β − 1)` is false: with `β = 1/2`, `g = 1`,
`b = g/(β − 1) = −2` solves (16.2.5) with zero taxes and `R = β⁻¹`, while `βg/(β − 1) = −1`. -/
theorem jm_steady_debt_printed_false :
    ∃ β g b : ℝ, 0 < β ∧ β < 1 ∧ g = b / β⁻¹ - b ∧ b ≠ β * g / (β - 1) :=
  ⟨1 / 2, 1, -2, by norm_num, by norm_num, by norm_num, by norm_num⟩

end LS.OptimalTaxation
