/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Monotone.Basic

/-!
# A shopping time monetary economy (LS §27.2, pp. 1124–1132)

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §27.2. A representative
household with one unit of time spends `s_t = H(c_t, m_{t+1}/p_t)` shopping, holds money and
real bonds, and faces the budget constraints (27.2.6); the government finances `g_t` by
lump-sum taxes, bonds and money creation (27.2.18).

* (27.2.7)–(27.2.8): the consolidated two-period budget constraint (`eq_27_2_7`); the coefficient
  on real balances is `1 − R_m/R = i/(1 + i)` (`eq_27_2_8`), and the budget set is bounded iff
  that coefficient is nonnegative, i.e. iff `R_m ≤ R` (`st_budget_bounded_iff`).
* The household's Lagrangian: its partial derivatives are the first-order conditions
  (27.2.9)–(27.2.12) (`st_lagrangian_deriv_c`, `st_lagrangian_deriv_l`, `st_lagrangian_deriv_b`,
  `st_lagrangian_deriv_m`); their consequences (27.2.13)–(27.2.16) (`eq_27_2_13`,
  `eq_27_2_14`, `eq_27_2_15`, `eq_27_2_16`).
* (27.2.17): the money demand `F(c, R_m/R)` defined by (27.2.16) is increasing in both arguments.
  The implicit-function rule is proved as a sign computation on the partial derivatives of the
  left side of (27.2.16) (`st_Gm_pos`, `st_Gρ_neg`, `st_Gc_nonpos`, `eq_27_2_17_signs`), and
  monotonicity is also proved without derivatives from the monotonicity of the left side
  (`st_zero_mono`, `eq_27_2_17_mono`).
* §27.2.5–§27.2.7: the stationary equilibrium. `R = β⁻¹` (`eq_27_2_21`); along stationary
  paths, the government budget constraints for `t ≥ 1` are equivalent to (27.2.22) and the one
  at `t = 0` to (27.2.23) (`eq_27_2_22`, `eq_27_2_23`, `st_footnote_5`), so the two equations
  determine an equilibrium (`st_equilibrium_iff`).
* Footnote 1: with complete markets and no transaction role, money held for ever has no value
  (`st_footnote_1`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology

/-- LS, (27.2.7), p. 1125: two consecutive budget constraints (27.2.6) consolidate, after
eliminating `b_{t+1}`, into
`c_t + c_{t+1}/R_t + (1 − (p_t/p_{t+1})/R_t) m_{t+1}/p_t + b_{t+2}/(R_t R_{t+1})
  + (m_{t+2}/p_{t+1})/R_t = y − τ_t + (y − τ_{t+1})/R_t + b_t + m_t/p_t`. -/
theorem eq_27_2_7 {y c0 c1 τ0 τ1 b0 b1 b2 m0 m1 m2 p0 p1 R0 R1 : ℝ} (hR0 : R0 ≠ 0)
    (hR1 : R1 ≠ 0) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0)
    (h0 : c0 + b1 / R0 + m1 / p0 = y - τ0 + b0 + m0 / p0)
    (h1 : c1 + b2 / R1 + m2 / p1 = y - τ1 + b1 + m1 / p1) :
    c0 + c1 / R0 + (1 - p0 / p1 / R0) * (m1 / p0) + b2 / (R0 * R1) + m2 / p1 / R0 =
      y - τ0 + (y - τ1) / R0 + b0 + m0 / p0 := by
  have hb1 : b1 = c1 + b2 / R1 + m2 / p1 - (y - τ1) - m1 / p1 := by linarith
  rw [hb1] at h0
  have e : (1 - p0 / p1 / R0) * (m1 / p0) = m1 / p0 - m1 / p1 / R0 := by
    field_simp
  rw [e]
  have e2 : (c1 + b2 / R1 + m2 / p1 - (y - τ1) - m1 / p1) / R0 =
      c1 / R0 + b2 / (R0 * R1) + m2 / p1 / R0 - (y - τ1) / R0 - m1 / p1 / R0 := by
    field_simp
  rw [e2] at h0
  linarith

/-- LS, (27.2.8), p. 1125: with `R_m = p_t/p_{t+1}` and `1 + i = R/R_m`,
`1 − R_m/R = i/(1 + i)`, and this is nonnegative iff `R_m ≤ R` iff `i ≥ 0`. -/
theorem eq_27_2_8 {R Rm : ℝ} (hR : 0 < R) (hRm : 0 < Rm) :
    1 - Rm / R = (R / Rm - 1) / (1 + (R / Rm - 1)) ∧ (0 ≤ 1 - Rm / R ↔ Rm ≤ R) ∧
      (Rm ≤ R ↔ 0 ≤ R / Rm - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have := hR.ne'
    have := hRm.ne'
    rw [show 1 + (R / Rm - 1) = R / Rm by ring]
    field_simp
  · rw [sub_nonneg, div_le_one hR]
  · rw [sub_nonneg, one_le_div hRm]

/-- LS, p. 1125, the arbitrage condition (27.2.8): with the consolidated constraint
`c_t + c_{t+1}/R + κ m = W` (`κ = 1 − R_m/R` the coefficient on nonnegative real balances `m`),
the set of affordable discounted consumption `c_t + c_{t+1}/R` is bounded above iff `κ ≥ 0`.
Otherwise arbitrarily large money holdings financed by bonds buy unbounded consumption. -/
theorem st_budget_bounded_iff {R κ W : ℝ} :
    (∃ C, ∀ c0 c1 m : ℝ, 0 ≤ m → c0 + c1 / R + κ * m = W → c0 + c1 / R ≤ C) ↔ 0 ≤ κ := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hκ
    push Not at hκ
    have hm : 0 ≤ (|W| + |C| + 1) / (-κ) := div_nonneg (by positivity) (by linarith)
    have h := hC (W - κ * ((|W| + |C| + 1) / (-κ))) 0 _ hm (by ring)
    have e : κ * ((|W| + |C| + 1) / (-κ)) = -(|W| + |C| + 1) := by
      have : κ ≠ 0 := hκ.ne
      field_simp
    rw [e] at h
    have := le_abs_self C
    have := neg_abs_le W
    simp at h
    linarith
  · intro hκ
    refine ⟨W, fun c0 c1 m hm h => ?_⟩
    nlinarith

/-- LS, (27.2.9), p. 1126: the partial derivative of the time-`t` term of the household's
Lagrangian in `c_t` is `βᵗ(u_c(t) − λ_t − μ_t H_c(t))`. -/
theorem st_lagrangian_deriv_c {β lt μt uc Hc c : ℝ} (t : ℕ) {u H : ℝ → ℝ}
    (hu : HasDerivAt u uc c) (hH : HasDerivAt H Hc c) :
    HasDerivAt (fun c => β ^ t * (u c - lt * c - μt * H c)) (β ^ t * (uc - lt - μt * Hc)) c := by
  have := HasDerivAt.const_mul (β ^ t)
    ((hu.sub ((hasDerivAt_id c).const_mul lt)).sub (hH.const_mul μt))
  simpa using this

/-- LS, (27.2.10), p. 1126: the partial derivative in `ℓ_t` is `βᵗ(u_ℓ(t) − μ_t)`. -/
theorem st_lagrangian_deriv_l {β μt ul l : ℝ} (t : ℕ) {u : ℝ → ℝ} (hu : HasDerivAt u ul l) :
    HasDerivAt (fun l => β ^ t * (u l - μt * l)) (β ^ t * (ul - μt)) l := by
  have := HasDerivAt.const_mul (β ^ t) (hu.sub ((hasDerivAt_id l).const_mul μt))
  simpa using this

/-- LS, (27.2.11), p. 1126: the partial derivative in `b_{t+1}` (which enters at `t` as
`−b_{t+1}/R_t` and at `t + 1` as `+b_{t+1}`) is `βᵗ(−λ_t/R_t + βλ_{t+1})`. -/
theorem st_lagrangian_deriv_b {β lt lt1 R b : ℝ} (t : ℕ) :
    HasDerivAt (fun b => β ^ t * (lt * (-(b / R))) + β ^ (t + 1) * (lt1 * b))
      (β ^ t * (-lt * (1 / R) + β * lt1)) b := by
  have h1 := (((hasDerivAt_id b).div_const R).neg.const_mul lt).const_mul (β ^ t)
  have h2 := ((hasDerivAt_id b).const_mul lt1).const_mul (β ^ (t + 1))
  convert h1.add h2 using 1
  · funext x
    simp only [Pi.add_apply, Pi.neg_apply, id]
  · rw [pow_succ]
    ring

/-- LS, (27.2.12), p. 1126: the partial derivative in `m_{t+1}` (entering through `−m_{t+1}/p_t`
and the shopping time `H(c_t, m_{t+1}/p_t)` at `t`, and `+m_{t+1}/p_{t+1}` at `t + 1`) is
`βᵗ(−λ_t/p_t − μ_t H_{m/p}(t)/p_t + βλ_{t+1}/p_{t+1})`. -/
theorem st_lagrangian_deriv_m {β lt lt1 μt p0 p1 Hm m : ℝ} (t : ℕ) {H : ℝ → ℝ}
    (hH : HasDerivAt H Hm (m / p0)) :
    HasDerivAt (fun m => β ^ t * (lt * (-(m / p0)) - μt * H (m / p0)) +
        β ^ (t + 1) * (lt1 * (m / p1)))
      (β ^ t * (-lt * (1 / p0) - μt * Hm * (1 / p0) + β * lt1 * (1 / p1))) m := by
  have hd : HasDerivAt (fun m => m / p0) (1 / p0) m := by
    simpa using (hasDerivAt_id m).div_const p0
  have hc := hH.comp m hd
  have h1 := ((hd.neg.const_mul lt).sub (hc.const_mul μt)).const_mul (β ^ t)
  have h2 := (((hasDerivAt_id m).div_const p1).const_mul lt1).const_mul (β ^ (t + 1))
  convert h1.add h2 using 1
  · funext x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Function.comp_apply, id]
  · rw [pow_succ]
    ring

/-- LS, (27.2.13), p. 1126: from (27.2.9) and (27.2.10), `λ_t = u_c(t) − u_ℓ(t)H_c(t)`. -/
theorem eq_27_2_13 {uc ul Hc lt μt : ℝ} (h9 : uc - lt - μt * Hc = 0) (h10 : ul - μt = 0) :
    lt = uc - ul * Hc := by
  have : μt = ul := by linarith
  subst this
  linarith

/-- LS, (27.2.14), p. 1126: from (27.2.11) and (27.2.13),
`R_t = β⁻¹ (u_c(t) − u_ℓ(t)H_c(t)) / (u_c(t+1) − u_ℓ(t+1)H_c(t+1))`. -/
theorem eq_27_2_14 {β R uc ul Hc uc1 ul1 Hc1 : ℝ} (hβ : β ≠ 0) (hR : R ≠ 0)
    (hlam1 : uc1 - ul1 * Hc1 ≠ 0)
    (h11 : -(uc - ul * Hc) * (1 / R) + β * (uc1 - ul1 * Hc1) = 0) :
    R = 1 / β * ((uc - ul * Hc) / (uc1 - ul1 * Hc1)) := by
  field_simp at h11 ⊢
  linarith

/-- LS, (27.2.15), p. 1126: (27.2.11) and (27.2.12) give `((R_t − R_{mt})/R_t) λ_t =
−μ_t H_{m/p}(t)`, with `R_{mt} = p_t/p_{t+1}`. -/
theorem eq_27_2_15 {β R lt lt1 μt Hm p0 p1 : ℝ} (hR : R ≠ 0) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0)
    (h11 : -lt * (1 / R) + β * lt1 = 0)
    (h12 : -lt * (1 / p0) - μt * Hm * (1 / p0) + β * lt1 * (1 / p1) = 0) :
    (R - p0 / p1) / R * lt = -μt * Hm := by
  have hb : β * lt1 = lt / R := by field_simp at h11 ⊢; linarith
  have e : β * lt1 * (1 / p1) = lt / R / p1 := by rw [hb]; ring
  rw [e] at h12
  field_simp at h12 ⊢
  linarith

/-- LS, (27.2.16), p. 1127: substituting (27.2.10) and (27.2.13) into (27.2.15) gives
`(1 − R_{mt}/R_t)[u_c(t)/u_ℓ(t) − H_c(t)] + H_{m/p}(t) = 0`. -/
theorem eq_27_2_16 {R Rm lt μt uc ul Hc Hm : ℝ} (hR : R ≠ 0) (hul : ul ≠ 0)
    (h15 : (R - Rm) / R * lt = -μt * Hm) (h10 : ul - μt = 0) (h13 : lt = uc - ul * Hc) :
    (1 - Rm / R) * (uc / ul - Hc) + Hm = 0 := by
  have hμ : μt = ul := by linarith
  subst hμ h13
  field_simp at h15 ⊢
  linarith

/-- The `m`-partial derivative of the left side `G = (1 − ρ)[u_c/u_ℓ − H_c] + H_m` of (27.2.16)
(with `ℓ = 1 − H(c, m)`), from `∂(u_c/u_ℓ)/∂m = H_m(u_c u_ℓℓ − u_cℓ u_ℓ)/u_ℓ²`. -/
noncomputable def stGm (ρ uc ul ucl ull Hm Hcm Hmm : ℝ) : ℝ :=
  (1 - ρ) * (Hm * (uc * ull - ucl * ul) / ul ^ 2 - Hcm) + Hmm

/-- The `c`-partial derivative of the left side of (27.2.16), from
`∂(u_c/u_ℓ)/∂c = [(u_cc − u_cℓ H_c)u_ℓ − u_c(u_ℓc − u_ℓℓ H_c)]/u_ℓ²`. -/
noncomputable def stGc (ρ uc ul ucc ucl ull Hc Hcc Hcm : ℝ) : ℝ :=
  (1 - ρ) * (((ucc - ucl * Hc) * ul - uc * (ucl - ull * Hc)) / ul ^ 2 - Hcc) + Hcm

/-- The `ρ`-partial derivative of the left side of (27.2.16), `−(u_c/u_ℓ − H_c)`. -/
noncomputable def stGρ (uc ul Hc : ℝ) : ℝ := -(uc / ul - Hc)

/-- LS, p. 1127 (implicit function rule for (27.2.17)): under the book's signs
(`u_c, u_ℓ > 0`, `u_ℓℓ < 0`, `u_cℓ ≥ 0`, `H_{m/p} < 0` at an unsatiated point,
`H_{c,m/p} ≤ 0`, `H_{m/p,m/p} ≥ 0`) and `ρ = R_m/R < 1`, the left side of (27.2.16) is
strictly increasing in real balances: `G_m > 0`. -/
theorem st_Gm_pos {ρ uc ul ucl ull Hm Hcm Hmm : ℝ} (hρ : ρ < 1) (huc : 0 < uc) (hul : 0 < ul)
    (hull : ull < 0) (hucl : 0 ≤ ucl) (hHm : Hm < 0) (hHcm : Hcm ≤ 0) (hHmm : 0 ≤ Hmm) :
    0 < stGm ρ uc ul ucl ull Hm Hcm Hmm := by
  unfold stGm
  have h1 : uc * ull - ucl * ul < 0 := by nlinarith
  have h2 : 0 < Hm * (uc * ull - ucl * ul) / ul ^ 2 := div_pos (mul_pos_of_neg_of_neg hHm h1)
    (by positivity)
  have h3 : 0 < 1 - ρ := by linarith
  nlinarith

/-- LS, p. 1127: `G_ρ < 0` when the multiplier `λ = u_c − u_ℓH_c` is positive. -/
theorem st_Gρ_neg {uc ul Hc : ℝ} (hul : 0 < ul) (hlam : 0 < uc - ul * Hc) : stGρ uc ul Hc < 0 := by
  unfold stGρ
  have : 0 < uc / ul - Hc := by
    rw [sub_pos, lt_div_iff₀ hul]; linarith
  linarith

/-- LS, p. 1127: `G_c ≤ 0` under the book's signs (`u_cc < 0`, `u_cℓ ≥ 0`, `u_ℓℓ < 0`,
`H_c ≥ 0`, `H_cc ≥ 0`, `H_{c,m/p} ≤ 0`) and `ρ ≤ 1`. -/
theorem st_Gc_nonpos {ρ uc ul ucc ucl ull Hc Hcc Hcm : ℝ} (hρ : ρ ≤ 1) (huc : 0 < uc)
    (hul : 0 < ul) (hucc : ucc < 0) (hucl : 0 ≤ ucl) (hull : ull < 0) (hHc : 0 ≤ Hc)
    (hHcc : 0 ≤ Hcc) (hHcm : Hcm ≤ 0) : stGc ρ uc ul ucc ucl ull Hc Hcc Hcm ≤ 0 := by
  unfold stGc
  have h1 : (ucc - ucl * Hc) * ul - uc * (ucl - ull * Hc) ≤ 0 := by
    have : ucl * Hc ≥ 0 := mul_nonneg hucl hHc
    have : ull * Hc ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hull.le hHc
    nlinarith
  have h2 : ((ucc - ucl * Hc) * ul - uc * (ucl - ull * Hc)) / ul ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h1 (by positivity)
  have h3 : 0 ≤ 1 - ρ := by linarith
  nlinarith

/-- LS, (27.2.17), p. 1127: the implicit function rule. If the money demand `F` satisfies
`G(c, F(c, ρ), ρ) = 0` identically, differentiating gives `G_c + G_m F_c = 0` and
`G_ρ + G_m F_ρ = 0`; with the signs above, `F_c ≥ 0` and `F_ρ > 0`: money demand is increasing
in both arguments. -/
theorem eq_27_2_17_signs {ρ uc ul ucc ucl ull Hc Hm Hcc Hcm Hmm Fc Fρ : ℝ} (hρ : ρ < 1)
    (huc : 0 < uc) (hul : 0 < ul) (hucc : ucc < 0) (hucl : 0 ≤ ucl) (hull : ull < 0)
    (hHc : 0 ≤ Hc) (hHm : Hm < 0) (hHcc : 0 ≤ Hcc) (hHcm : Hcm ≤ 0) (hHmm : 0 ≤ Hmm)
    (hlam : 0 < uc - ul * Hc)
    (hFc : stGc ρ uc ul ucc ucl ull Hc Hcc Hcm + stGm ρ uc ul ucl ull Hm Hcm Hmm * Fc = 0)
    (hFρ : stGρ uc ul Hc + stGm ρ uc ul ucl ull Hm Hcm Hmm * Fρ = 0) :
    0 ≤ Fc ∧ 0 < Fρ := by
  have hm := st_Gm_pos hρ huc hul hull hucl hHm hHcm hHmm
  have hc := st_Gc_nonpos hρ.le huc hul hucc hucl hull hHc hHcc hHcm
  have hr := st_Gρ_neg hul hlam
  constructor
  · by_contra h
    push Not at h
    nlinarith
  · by_contra h
    push Not at h
    nlinarith

/-- Monotone comparative statics of a zero: if `G q` is strictly increasing in `m` for each `q`,
and `G q' m ≤ G q m` whenever `q ≤ q'`, then the zero `F q` of `G q` is monotone in `q`. -/
theorem st_zero_mono {G : ℝ → ℝ → ℝ} {F : ℝ → ℝ} (hG : ∀ q, StrictMono (G q))
    (hanti : ∀ q q' m, q ≤ q' → G q' m ≤ G q m) (hF : ∀ q, G q (F q) = 0) : Monotone F := by
  intro q q' hqq
  by_contra h
  push Not at h
  have h1 := hG q' h
  have h2 := hanti q q' (F q) hqq
  rw [hF q'] at h1
  rw [hF q] at h2
  linarith

/-- LS, (27.2.17), p. 1127, without derivatives: if the left side `G(c, m, ρ)` of (27.2.16) is
strictly increasing in `m`, weakly decreasing in `ρ` and in `c`, then the money demand `F(c, ρ)`
solving `G(c, F(c, ρ), ρ) = 0` is increasing in `ρ = R_m/R` and in `c`. -/
theorem eq_27_2_17_mono {G : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hm : ∀ c ρ, StrictMono fun m => G c m ρ)
    (hρ : ∀ c m ρ ρ', ρ ≤ ρ' → G c m ρ' ≤ G c m ρ)
    (hc : ∀ c c' m ρ, c ≤ c' → G c' m ρ ≤ G c m ρ) (hF : ∀ c ρ, G c (F c ρ) ρ = 0) :
    (∀ c, Monotone fun ρ => F c ρ) ∧ ∀ ρ, Monotone fun c => F c ρ := by
  refine ⟨fun c => ?_, fun ρ => ?_⟩
  · exact st_zero_mono (G := fun ρ m => G c m ρ) (fun ρ => hm c ρ)
      (fun q q' m h => hρ c m q q' h) (fun ρ => hF c ρ)
  · exact st_zero_mono (G := fun c m => G c m ρ) (fun c => hm c ρ)
      (fun q q' m h => hc q q' m ρ h) (fun c => hF c ρ)

/-- A concrete instance of the money demand: with the left side
`G(c, m, ρ) = m − c − ρ` (strictly increasing in `m`, decreasing in `c` and `ρ`), the demand
`F(c, ρ) = c + ρ` is increasing in both arguments; the hypotheses of `eq_27_2_17_mono` are
satisfiable. -/
theorem st_moneyDemand_instance :
    (∀ c, Monotone fun ρ : ℝ => c + ρ) ∧ ∀ ρ, Monotone fun c : ℝ => c + ρ :=
  eq_27_2_17_mono (G := fun c m ρ => m - c - ρ) (F := fun c ρ => c + ρ)
    (fun c ρ => fun m m' h => by dsimp only; linarith) (fun c m ρ ρ' h => by linarith)
    (fun c c' m ρ h => by linarith) (fun c ρ => by ring)

/-- LS, (27.2.21), p. 1129: in a stationary equilibrium (constant `c` and `s`, so
`λ_t = λ_{t+1} = u_c − u_ℓH_c ≠ 0`), (27.2.14) gives `R = β⁻¹`. -/
theorem eq_27_2_21 {β R uc ul Hc : ℝ} (hβ : β ≠ 0) (hR : R ≠ 0) (hlam : uc - ul * Hc ≠ 0)
    (h11 : -(uc - ul * Hc) * (1 / R) + β * (uc - ul * Hc) = 0) : R = β⁻¹ := by
  have := eq_27_2_14 hβ hR hlam h11
  rw [this, div_self hlam]
  simp

/-- The government budget constraint (27.2.18) at `t`:
`g_t = τ_t + B_{t+1}/R − B_t + (M_{t+1} − M_t)/p_t`. -/
def stGovBC (g τ B M p : ℕ → ℝ) (R : ℝ) (t : ℕ) : Prop :=
  g t = τ t + B (t + 1) / R - B t + (M (t + 1) - M t) / p t

/-- LS, footnote 5, p. 1129: along a stationary path with `M_{t+1}/p_t = f` and
`p_{t−1}/p_t = R_m`, seigniorage is `(M_{t+1} − M_t)/p_t = f(1 − R_m)`. -/
theorem st_footnote_5 {f Rm M1 M2 p0 p1 : ℝ} (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (h1 : M1 / p0 = f)
    (h2 : M2 / p1 = f) (hRm : p0 / p1 = Rm) : (M2 - M1) / p1 = f * (1 - Rm) := by
  have e : (M2 - M1) / p1 = M2 / p1 - M1 / p0 * (p0 / p1) := by field_simp
  rw [e, h1, h2, hRm]
  ring

/-- LS, (27.2.22), p. 1129. Under the stationary policy (27.2.19) (`g_t = g`, `τ_t = τ` and
`B_t = B` for `t ≥ 1`) and stationary prices (27.2.20)–(27.2.21) (`p_t/p_{t+1} = R_m`,
`M_{t+1}/p_t = f(R_m)`), the government budget constraint at any `t ≥ 1` is equivalent to
`g − τ + B(R − 1)/R = f(R_m)(1 − R_m)`. -/
theorem eq_27_2_22 {g τ B R f Rm : ℝ} {gs τs Bs M p : ℕ → ℝ} (hR : R ≠ 0)
    (hp : ∀ t, p t ≠ 0) (hg : ∀ t, gs t = g) (hτ : ∀ t, 1 ≤ t → τs t = τ)
    (hB : ∀ t, 1 ≤ t → Bs t = B) (hM : ∀ t, M (t + 1) / p t = f)
    (hRm : ∀ t, p t / p (t + 1) = Rm) {t : ℕ} (ht : 1 ≤ t) :
    stGovBC gs τs Bs M p R t ↔ g - τ + B * (R - 1) / R = f * (1 - Rm) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs := st_footnote_5 (hp s) (hp (s + 1)) (hM s) (hM (s + 1)) (hRm s)
  unfold stGovBC
  rw [hg, hτ _ ht, hB _ ht, hB _ (by omega), hs]
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith

/-- LS, (27.2.23), p. 1130: with `M_1/p_0 = f(R_m)`, `B_1 = B` and `g_0 = g`, the government
budget constraint at `t = 0` is equivalent to `M_0/p_0 = f(R_m) − (g + B_0 − τ_0) + B/R`. -/
theorem eq_27_2_23 {g B R f : ℝ} {gs τs Bs M p : ℕ → ℝ} (hp0 : p 0 ≠ 0) (hg : gs 0 = g)
    (hB : Bs 1 = B) (hM : M 1 / p 0 = f) :
    stGovBC gs τs Bs M p R 0 ↔ M 0 / p 0 = f - (g + Bs 0 - τs 0) + B / R := by
  unfold stGovBC
  have e : (M (0 + 1) - M 0) / p 0 = f - M 0 / p 0 := by
    rw [← hM]; field_simp
  rw [e, hg, show (0 : ℕ) + 1 = 1 from rfl, hB]
  constructor <;> intro h <;> linarith

/-- LS, §27.2.7, p. 1130: equilibrium determination. Along stationary paths, the government
budget constraints hold at every date iff (27.2.22) and (27.2.23) hold; the system is
recursive, (27.2.22) determining `R_m` and then (27.2.23) determining `p_0`. -/
theorem st_equilibrium_iff {g τ B R f Rm : ℝ} {gs τs Bs M p : ℕ → ℝ} (hR : R ≠ 0)
    (hp : ∀ t, p t ≠ 0) (hg : ∀ t, gs t = g) (hτ : ∀ t, 1 ≤ t → τs t = τ)
    (hB : ∀ t, 1 ≤ t → Bs t = B) (hM : ∀ t, M (t + 1) / p t = f)
    (hRm : ∀ t, p t / p (t + 1) = Rm) :
    (∀ t, stGovBC gs τs Bs M p R t) ↔
      g - τ + B * (R - 1) / R = f * (1 - Rm) ∧ M 0 / p 0 = f - (g + Bs 0 - τs 0) + B / R := by
  constructor
  · intro h
    exact ⟨(eq_27_2_22 hR hp hg hτ hB hM hRm le_rfl).1 (h 1),
      (eq_27_2_23 (hp 0) (hg 0) (hB 1 le_rfl) (hM 0)).1 (h 0)⟩
  · rintro ⟨h1, h0⟩ t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact (eq_27_2_23 (hp 0) (hg 0) (hB 1 le_rfl) (hM 0)).2 h0
    · exact (eq_27_2_22 hR hp hg hτ hB hM hRm ht).2 h1

/-- LS, footnote 1, p. 1123. If money's real return equals the bond return, `R_t = p_t/p_{t+1}`,
the transversality term `(∏_{t<T} R_t⁻¹) m_{T+1}/p_T` equals `m_{T+1}/p_0`; so if money is held
for ever (`m_{T+1} → m* > 0`), the transversality condition fails at every finite positive
`p_0`: an inconvertible money must be valueless. -/
theorem st_footnote_1 {R p m : ℕ → ℝ} {mstar : ℝ} (hp : ∀ t, 0 < p t)
    (hR : ∀ t, R t = p t / p (t + 1)) (hm : Tendsto m atTop (𝓝 mstar)) (hmstar : 0 < mstar) :
    (∀ T, (∏ t ∈ Finset.range T, (R t)⁻¹) * (m (T + 1) / p T) = m (T + 1) / p 0) ∧
      ¬ Tendsto (fun T => (∏ t ∈ Finset.range T, (R t)⁻¹) * (m (T + 1) / p T)) atTop (𝓝 0) := by
  have hprod : ∀ T, ∏ t ∈ Finset.range T, (R t)⁻¹ = p T / p 0 := by
    intro T
    induction T with
    | zero => simp [(hp 0).ne']
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, hR]
      have := (hp n).ne'
      have := (hp (n + 1)).ne'
      field_simp
  have key : ∀ T, (∏ t ∈ Finset.range T, (R t)⁻¹) * (m (T + 1) / p T) = m (T + 1) / p 0 := by
    intro T
    rw [hprod]
    have := (hp T).ne'
    have := (hp 0).ne'
    field_simp
  refine ⟨key, fun h => ?_⟩
  simp_rw [key] at h
  have h2 : Tendsto (fun T => m (T + 1) / p 0) atTop (𝓝 (mstar / p 0)) :=
    ((hm.comp (tendsto_add_atTop_nat 1)).div_const (p 0))
  have := tendsto_nhds_unique h h2
  have : 0 < mstar / p 0 := div_pos hmstar (hp 0)
  linarith

end LS.FiscalMonetaryInflation
