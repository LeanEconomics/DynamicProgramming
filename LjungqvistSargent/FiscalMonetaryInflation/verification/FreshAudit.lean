import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LSCredibleGovernmentI.Repeated
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Ten monetary doctrines (LS §27.3, pp. 1132–1143)

Ljungqvist and Sargent (LS), §27.3. The doctrines are statements about the stationary
seigniorage equation (27.2.22), `g − τ + B(R − 1)/R = f(R_m)(1 − R_m)`, and the initial price
level equation (27.2.23), `M_0/p_0 = f(R_m) − (g + B_0 − τ_0) + B/R`. Write
`s(R_m) = f(R_m)(1 − R_m)` for seigniorage and `D = g − τ + B(R − 1)/R` for the stationary
gross-of-interest deficit.

* §27.3.1, quantity theory: scaling `M_0` scales `p_0` and the price and money paths, leaving
  `R_m` unchanged (`doc_paths_scale`, `doc_quantity_theory`).
* §27.3.2, the Laffer curve: the roots of (27.2.22) in `[a, 1]` form a compact set with a
  highest root when nonempty (`docRoots`, `doc_high_root_exists`); above the highest root
  seigniorage is below the deficit (`doc_above_high_root`); with `s(1) = 0` the highest root is
  strictly decreasing in the deficit (`doc_high_root_anti`, the classical comparative dynamics).
  For `s(R_m) = R_m(1 − R_m)` there are two roots and the lower one moves the "perverse" way
  (`doc_quad_root_iff`, `doc_quad_high`, `doc_quad_low`, `doc_lower_root_perverse`).
* §27.3.3, zero inflation iff `B = R(τ − g)/(R − 1) = ∑_{t ≥ 0} R⁻ᵗ(τ − g)`
  (`doc_zero_inflation`).
* §27.3.4, unpleasant monetarist arithmetic: a bond sale lowers `R_m` (`doc_uma_Rm`); its effect
  on `p_0` can go either way (`doc_uma_p0_ambiguous`, two explicit economies).
* §27.3.5, the neutral open market operation (27.3.1) (`eq_27_3_1`, `doc_neutral_omo`).
* §27.3.6, the optimum quantity of money: satiation `H_{m/p} = 0` needs `R_m = R`
  (`doc_friedman_satiation`); any `R_m ∈ (1, β⁻¹)` is attained by a surplus
  (`doc_friedman_surplus`).
* §27.3.7, legal restrictions: raising money demand raises the highest root
  (`doc_legal_restrictions`).
* §27.3.8, one big open market operation (27.3.2) (`eq_27_3_2`, `doc_obomo_first_term_pos`,
  `doc_obomo_needs_lending`, `doc_obomo_example`, `doc_obomo_limit`).
* §27.3.9, the fiscal theory of the price level (27.3.3)–(27.3.5) (`eq_27_3_3`, `eq_27_3_4`,
  `eq_27_3_5`, `doc_ftpl_unique`, `doc_peg`).
* §27.3.10–§27.3.11, Kareken–Wallace indeterminacy and its fiscal resolution
  (`doc_kw_e_constant`, `eq_27_3_7`, `eq_27_3_8`, `eq_27_3_9`, `eq_27_3_10`, `eq_27_3_12`,
  `doc_kw_zero_seigniorage`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology

/-- LS, §27.3.1 and §27.3.5: stationary price and money paths `p_{t+1} = p_t/R_m`,
`M_{t+1} = f p_t` are proportional when their initial price levels are: `p_0' = κ p_0` gives
`p_t' = κ p_t` and `M_{t+1}' = κ M_{t+1}`. -/
theorem doc_paths_scale {Rm f κ : ℝ} {p p' M M' : ℕ → ℝ} (hp : ∀ t, p (t + 1) = p t / Rm)
    (hp' : ∀ t, p' (t + 1) = p' t / Rm) (hM : ∀ t, M (t + 1) = f * p t)
    (hM' : ∀ t, M' (t + 1) = f * p' t) (h0 : p' 0 = κ * p 0) :
    (∀ t, p' t = κ * p t) ∧ ∀ t, M' (t + 1) = κ * M (t + 1) := by
  have hpt : ∀ t, p' t = κ * p t := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih => rw [hp', hp, ih]; ring
  exact ⟨hpt, fun t => by rw [hM', hM, hpt]; ring⟩

/-- LS, §27.3.1, p. 1132, the quantity theory of money. Multiplying `M_0` by `λ > 0` (fiscal
policy fixed) leaves (27.2.22), hence `R_m`, unchanged; (27.2.23) then holds with `λp_0`, and the
price and money paths are multiplied by `λ`. -/
theorem doc_quantity_theory {lam M0 p0 V Rm f : ℝ} {p p' M M' : ℕ → ℝ} (hlam : lam ≠ 0)
    (h23 : M0 / p0 = V) (hp : ∀ t, p (t + 1) = p t / Rm) (hp' : ∀ t, p' (t + 1) = p' t / Rm)
    (hM : ∀ t, M (t + 1) = f * p t) (hM' : ∀ t, M' (t + 1) = f * p' t) (hp0 : p 0 = p0)
    (hp'0 : p' 0 = lam * p0) :
    lam * M0 / (lam * p0) = V ∧ (∀ t, p' t = lam * p t) ∧ ∀ t, M' (t + 1) = lam * M (t + 1) := by
  refine ⟨?_, doc_paths_scale hp hp' hM hM' (by rw [hp'0, hp0])⟩
  rw [mul_div_mul_left _ _ hlam, h23]

/-- The roots of the stationary seigniorage equation `s(R_m) = D` in `[a, 1]`. -/
def docRoots (s : ℝ → ℝ) (a D : ℝ) : Set ℝ := Set.Icc a 1 ∩ s ⁻¹' {D}

/-- LS, §27.3.2, p. 1132: when (27.2.22) has a root in `[a, 1]` and seigniorage is continuous,
there is a highest root (the one the book selects). -/
theorem doc_high_root_exists {s : ℝ → ℝ} {a D : ℝ} (hs : ContinuousOn s (Set.Icc a 1))
    (hne : (docRoots s a D).Nonempty) : ∃ x, IsGreatest (docRoots s a D) x := by
  have hcl : IsClosed (docRoots s a D) :=
    hs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact (isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left).exists_isGreatest hne

/-- LS, §27.3.2, p. 1132: if `s(1) = 0 < D` and `x` is the highest root of `s = D`, then
seigniorage is strictly below the deficit on `(x, 1]` (by the intermediate value theorem). -/
theorem doc_above_high_root {s : ℝ → ℝ} {a D x : ℝ} (hs : ContinuousOn s (Set.Icc a 1))
    (hs1 : s 1 = 0) (hD : 0 < D) (hx : IsGreatest (docRoots s a D) x) {y : ℝ} (hxy : x < y)
    (hy1 : y ≤ 1) : s y < D := by
  by_contra h
  push Not at h
  have hax : a ≤ x := hx.1.1.1
  have hsub : Set.Icc y 1 ⊆ Set.Icc a 1 := Set.Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨z, hz, hzD⟩ := intermediate_value_Icc' hy1 (hs.mono hsub) ⟨by rw [hs1]; exact hD.le, h⟩
  have : z ≤ x := hx.2 ⟨hsub hz, hzD⟩
  linarith [hz.1]

/-- LS, §27.3.2, pp. 1132–1133, the classical doctrine "sustained deficits cause inflation":
with continuous seigniorage, `s(1) = 0` and `0 < D₁ < D₂`, the highest root for the larger
deficit is strictly smaller: a larger stationary deficit lowers the rate of return on currency. -/
theorem doc_high_root_anti {s : ℝ → ℝ} {a D1 D2 x1 x2 : ℝ} (hs : ContinuousOn s (Set.Icc a 1))
    (hs1 : s 1 = 0) (hD1 : 0 < D1) (hD : D1 < D2) (hx1 : IsGreatest (docRoots s a D1) x1)
    (hx2 : IsGreatest (docRoots s a D2) x2) : x2 < x1 := by
  by_contra h
  push Not at h
  have h2 : s x2 = D2 := hx2.1.2
  rcases h.lt_or_eq with hlt | heq
  · have := doc_above_high_root hs hs1 hD1 hx1 hlt hx2.1.1.2
    linarith
  · have : s x1 = D1 := hx1.1.2
    rw [heq] at this
    linarith

/-- The roots of `x(1 − x) = r(1 − r)` are `r` and `1 − r`. -/
theorem doc_quad_root_iff {x r : ℝ} : x * (1 - x) = r * (1 - r) ↔ x = r ∨ x = 1 - r := by
  constructor
  · intro h
    have : (x - r) * (x - (1 - r)) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> ring

/-- LS, §27.3.2, Figure 27.2.1: for the seigniorage curve `s(R_m) = R_m(1 − R_m)` (money demand
`f(R_m) = R_m`) and `0 ≤ r ≤ 1/2`, the highest root of `s = r(1 − r)` in `[0, 1]` is `1 − r`. -/
theorem doc_quad_high {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    IsGreatest (docRoots (fun x => x * (1 - x)) 0 (r * (1 - r))) (1 - r) := by
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · simp only [Set.mem_preimage, Set.mem_singleton_iff]
    ring
  rintro x ⟨_, hx⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rcases doc_quad_root_iff.1 hx with rfl | rfl <;> linarith

/-- For `s(R_m) = R_m(1 − R_m)` and `0 ≤ r ≤ 1/2`, the lowest root of `s = r(1 − r)` is `r`. -/
theorem doc_quad_low {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    IsLeast (docRoots (fun x => x * (1 - x)) 0 (r * (1 - r))) r := by
  refine ⟨⟨⟨hr0, by linarith⟩, by simp only [Set.mem_preimage, Set.mem_singleton_iff]⟩, ?_⟩
  rintro x ⟨_, hx⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rcases doc_quad_root_iff.1 hx with rfl | rfl <;> linarith

/-- LS, §27.3.2, pp. 1132–1133: there can be two stationary rates of return, and the lower one
has "perverse" comparative dynamics. For `s(R_m) = R_m(1 − R_m)`, raising the deficit from
`3/16` to `2/9` lowers the highest root from `3/4` to `2/3` but raises the lowest root from
`1/4` to `1/3`. -/
theorem doc_lower_root_perverse :
    IsGreatest (docRoots (fun x => x * (1 - x)) 0 (3 / 16)) (3 / 4) ∧
      IsGreatest (docRoots (fun x => x * (1 - x)) 0 (2 / 9)) (2 / 3) ∧
      IsLeast (docRoots (fun x => x * (1 - x)) 0 (3 / 16)) (1 / 4) ∧
      IsLeast (docRoots (fun x => x * (1 - x)) 0 (2 / 9)) (1 / 3) ∧
      (3 / 16 : ℝ) < 2 / 9 ∧ (2 / 3 : ℝ) < 3 / 4 ∧ (1 / 4 : ℝ) < 1 / 3 := by
  have h1 := doc_quad_high (r := 1 / 4) (by norm_num) (by norm_num)
  have h2 := doc_quad_high (r := 1 / 3) (by norm_num) (by norm_num)
  have h3 := doc_quad_low (r := 1 / 4) (by norm_num) (by norm_num)
  have h4 := doc_quad_low (r := 1 / 3) (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4, by norm_num, by norm_num, by norm_num⟩

/-- LS, §27.3.3, p. 1133: with `R > 1`, `R_m = 1` solves (27.2.22) iff
`g − τ + B(R − 1)/R = 0` iff `B = R(τ − g)/(R − 1) = ∑_{t ≥ 0} R⁻ᵗ(τ − g)`: debt equals the
present value of net-of-interest surpluses, with no inflation tax. -/
theorem doc_zero_inflation {g τ B R : ℝ} (hR : 1 < R) (f : ℝ → ℝ) :
    (g - τ + B * (R - 1) / R = f 1 * (1 - 1) ↔ g - τ + B * (R - 1) / R = 0) ∧
      (g - τ + B * (R - 1) / R = 0 ↔ B = R / (R - 1) * (τ - g)) ∧
      R / (R - 1) * (τ - g) = ∑' t : ℕ, (1 / R) ^ t * (τ - g) := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  refine ⟨by simp, ?_, ?_⟩
  · constructor <;> intro h
    · field_simp at h ⊢; linarith
    · rw [h]; field_simp; ring
  · rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 hR)]
    field_simp

/-- LS, §27.3.4, p. 1133, unpleasant monetarist arithmetic: an open market sale (`B₁ < B₂`,
fiscal policy otherwise fixed) raises the gross-of-interest deficit by `(R − 1)/R` times the
increase in `B`, and so (on the Laffer hypotheses of `doc_high_root_anti`) lowers the
stationary return on money `R_m`. -/
theorem doc_uma_Rm {s : ℝ → ℝ} {a g τ R B1 B2 x1 x2 : ℝ} (hR : 1 < R) (hB : B1 < B2)
    (hs : ContinuousOn s (Set.Icc a 1)) (hs1 : s 1 = 0) (hD1 : 0 < g - τ + B1 * (R - 1) / R)
    (hx1 : IsGreatest (docRoots s a (g - τ + B1 * (R - 1) / R)) x1)
    (hx2 : IsGreatest (docRoots s a (g - τ + B2 * (R - 1) / R)) x2) :
    g - τ + B2 * (R - 1) / R - (g - τ + B1 * (R - 1) / R) = (R - 1) / R * (B2 - B1) ∧
      x2 < x1 := by
  have hR0 : 0 < R := by linarith
  have hD : g - τ + B1 * (R - 1) / R < g - τ + B2 * (R - 1) / R := by
    have : B1 * (R - 1) / R < B2 * (R - 1) / R :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hB (by linarith)) hR0
    linarith
  exact ⟨by ring, doc_high_root_anti hs hs1 hD1 hD hx1 hx2⟩

/-- LS, §27.3.4, pp. 1133–1134: the effect of an open market sale on `p_0` can go either way.
Take `s(R_m) = R_m(1 − R_m)` (`f(R_m) = R_m`), `R = 5/4`, `g = τ`, `g + B_0 − τ_0 = 0` and
`M_0 > 0`, so `D = B/5` and `M_0/p_0 = R_m + B/R`. Raising `B` from `0` to `15/16` lowers the
highest root from `1` to `3/4` and lowers `p_0`; raising `B` from `75/64` to `5/4` lowers it
from `5/8` to `1/2` and raises `p_0`. -/
theorem doc_uma_p0_ambiguous {M0 : ℝ} (hM0 : 0 < M0) :
    IsGreatest (docRoots (fun x => x * (1 - x)) 0 (0 * (5 / 4 - 1) / (5 / 4))) 1 ∧
      IsGreatest (docRoots (fun x => x * (1 - x)) 0 (15 / 16 * (5 / 4 - 1) / (5 / 4))) (3 / 4) ∧
      M0 / (3 / 4 + 15 / 16 / (5 / 4)) < M0 / (1 + 0 / (5 / 4)) ∧
      IsGreatest (docRoots (fun x => x * (1 - x)) 0 (75 / 64 * (5 / 4 - 1) / (5 / 4))) (5 / 8) ∧
      IsGreatest (docRoots (fun x => x * (1 - x)) 0 (5 / 4 * (5 / 4 - 1) / (5 / 4))) (1 / 2) ∧
      M0 / (5 / 8 + 75 / 64 / (5 / 4)) < M0 / (1 / 2 + 5 / 4 / (5 / 4)) := by
  have h1 := doc_quad_high (r := 0) le_rfl (by norm_num)
  have h2 := doc_quad_high (r := 1 / 4) (by norm_num) (by norm_num)
  have h3 := doc_quad_high (r := 3 / 8) (by norm_num) (by norm_num)
  have h4 := doc_quad_high (r := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  refine ⟨h1, h2, ?_, h3, h4, ?_⟩
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [div_lt_div_iff_of_pos_left hM0 (by norm_num) (by norm_num)]; norm_num

/-- LS, (27.3.1), p. 1134: an open market operation accompanied by the tax change
`(1 − 1/R)(B̂ − B̄) = τ̂ − τ̄` leaves the stationary deficit, hence the roots of (27.2.22) and
`R_m`, unchanged. -/
theorem eq_27_3_1 {g R Bbar Bhat τbar τhat : ℝ} (hR : R ≠ 0)
    (h : (1 - 1 / R) * (Bhat - Bbar) = τhat - τbar) (s : ℝ → ℝ) (a : ℝ) :
    g - τhat + Bhat * (R - 1) / R = g - τbar + Bbar * (R - 1) / R ∧
      docRoots s a (g - τhat + Bhat * (R - 1) / R) =
        docRoots s a (g - τbar + Bbar * (R - 1) / R) := by
  have e : g - τhat + Bhat * (R - 1) / R = g - τbar + Bbar * (R - 1) / R := by
    have : τhat = τbar + (1 - 1 / R) * (Bhat - Bbar) := by linarith
    rw [this]; field_simp; ring
  exact ⟨e, by rw [e]⟩

/-- LS, §27.3.5, p. 1134: under (27.3.1) with `τ̂_0 = τ̄_0`, the operation that raises `B`
lowers the price and money paths proportionally. With `R_m` unchanged, (27.2.23) gives
`M_0/p̂_0 = V̂ > V̄ = M_0/p̄_0`, so `p̂_t = κ p̄_t` and `M̂_{t+1} = κ M̄_{t+1}` with
`κ = V̄/V̂ < 1`. -/
theorem doc_neutral_omo {M0 R Rm f K Bbar Bhat : ℝ} {p p' M M' : ℕ → ℝ} (hM0 : 0 < M0)
    (hR : 0 < R) (hB : Bbar < Bhat) (hV : 0 < f - K + Bbar / R)
    (h23 : M0 / p 0 = f - K + Bbar / R) (h23' : M0 / p' 0 = f - K + Bhat / R)
    (hp : ∀ t, p (t + 1) = p t / Rm) (hp' : ∀ t, p' (t + 1) = p' t / Rm)
    (hM : ∀ t, M (t + 1) = f * p t) (hM' : ∀ t, M' (t + 1) = f * p' t) :
    (∀ t, p' t = (f - K + Bbar / R) / (f - K + Bhat / R) * p t) ∧
      (∀ t, M' (t + 1) = (f - K + Bbar / R) / (f - K + Bhat / R) * M (t + 1)) ∧
      (f - K + Bbar / R) / (f - K + Bhat / R) < 1 := by
  have hlt : Bbar / R < Bhat / R := div_lt_div_of_pos_right hB hR
  have hV' : 0 < f - K + Bhat / R := by linarith
  have hp0 : p 0 = M0 / (f - K + Bbar / R) := by
    rw [← h23]; have : p 0 ≠ 0 := by rintro h; rw [h, div_zero] at h23; linarith
    field_simp
  have hp0' : p' 0 = M0 / (f - K + Bhat / R) := by
    rw [← h23']; have : p' 0 ≠ 0 := by rintro h; rw [h, div_zero] at h23'; linarith
    field_simp
  have h0 : p' 0 = (f - K + Bbar / R) / (f - K + Bhat / R) * p 0 := by
    rw [hp0, hp0', div_mul_div_comm, mul_comm (f - K + Bbar / R) M0,
      mul_div_mul_right _ _ hV.ne']
  obtain ⟨h1, h2⟩ := doc_paths_scale hp hp' hM hM' h0
  exact ⟨h1, h2, (div_lt_one hV').2 (by linarith)⟩

/-- LS, §27.3.6, p. 1135: by (27.2.15) with `λ_t, μ_t > 0`, satiation in real balances
(`H_{m/p} = 0`) is attained iff `R_m = R`. -/
theorem doc_friedman_satiation {R Rm lt μt Hm : ℝ} (hR : 0 < R) (hl : 0 < lt) (hμ : 0 < μt)
    (h15 : (R - Rm) / R * lt = -μt * Hm) : Hm = 0 ↔ Rm = R := by
  constructor
  · intro h
    rw [h, mul_zero] at h15
    have : (R - Rm) / R = 0 := by
      rcases mul_eq_zero.1 h15 with h' | h'
      · exact h'
      · linarith
    rw [div_eq_zero_iff] at this
    rcases this with h' | h'
    · linarith
    · linarith
  · intro h
    rw [h, sub_self, zero_div, zero_mul] at h15
    have : μt * Hm = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'

/-- LS, §27.3.6, p. 1135: given `(g, B)` and a target `R_m ∈ (1, R)` with `f(R_m) > 0`, the tax
`τ = g + B(R − 1)/R − f(R_m)(1 − R_m)` satisfies (27.2.22) at `R_m`, and the gross-of-interest
deficit is negative: a surplus retires currency and creates the deflation. -/
theorem doc_friedman_surplus {g B R Rm : ℝ} (f : ℝ → ℝ) (hRm : 1 < Rm) (hf : 0 < f Rm) :
    g - (g + B * (R - 1) / R - f Rm * (1 - Rm)) + B * (R - 1) / R = f Rm * (1 - Rm) ∧
      g - (g + B * (R - 1) / R - f Rm * (1 - Rm)) + B * (R - 1) / R < 0 := by
  refine ⟨by ring, ?_⟩
  have : f Rm * (1 - Rm) < 0 := mul_neg_of_pos_of_neg hf (by linarith)
  linarith

/-- LS, §27.3.7, p. 1135, legal restrictions. If a restriction raises money demand so that
seigniorage `s̃ ≥ s` on `[a, 1]` (with `s̃` continuous, `s̃(1) = 0` and deficit `D > 0`), the
highest root rises weakly, and strictly when `s̃ > s` at the old root. -/
theorem doc_legal_restrictions {s st : ℝ → ℝ} {a D x xt : ℝ}
    (hst : ContinuousOn st (Set.Icc a 1)) (hst1 : st 1 = 0) (hD : 0 < D)
    (hle : ∀ y ∈ Set.Icc a 1, s y ≤ st y) (hx : IsGreatest (docRoots s a D) x)
    (hxt : IsGreatest (docRoots st a D) xt) :
    x ≤ xt ∧ (s x < st x → x < xt) := by
  have hsx : s x = D := hx.1.2
  have key : x ≤ xt := by
    by_contra h
    push Not at h
    have := doc_above_high_root hst hst1 hD hxt h hx.1.1.2
    have := hle x hx.1.1
    linarith
  refine ⟨key, fun hlt => lt_of_le_of_ne key ?_⟩
  rintro rfl
  have : st x = D := hxt.1.2
  linarith

/-- LS, (27.3.2), p. 1137: eliminating `f(R_m)` between (27.2.22) and (27.2.23) (with
`R_m ≠ 1`) gives `M_0/p_0 = ((R − R_m)/(1 − R_m)) B/R + (g − τ)/(1 − R_m) − (g + B_0 − τ_0)`. -/
theorem eq_27_3_2 {g τ τ0 B B0 R Rm f M0 p0 : ℝ} (hR : R ≠ 0) (hRm : Rm ≠ 1)
    (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm))
    (h23 : M0 / p0 = f - (g + B0 - τ0) + B / R) :
    M0 / p0 = (R - Rm) / (1 - Rm) * (B / R) + (g - τ) / (1 - Rm) - (g + B0 - τ0) := by
  have h1 : 1 - Rm ≠ 0 := sub_ne_zero.2 (Ne.symm hRm)
  have hf : f = (g - τ + B * (R - 1) / R) / (1 - Rm) := by
    rw [h22]; field_simp
  rw [h23, hf]
  field_simp
  ring

/-- LS, p. 1137: when `B < 0` and `1 < R_m < R`, the first term of (27.3.2) is positive. -/
theorem doc_obomo_first_term_pos {B R Rm : ℝ} (hB : B < 0) (h1 : 1 < Rm) (hR : Rm < R) :
    0 < (R - Rm) / (1 - Rm) * (B / R) := by
  have hR0 : 0 < R := by linarith
  have : (R - Rm) / (1 - Rm) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
  exact mul_pos_of_neg_of_neg this (div_neg_of_neg_of_pos hB hR0)

/-- LS, p. 1137: with a nonnegative net-of-interest deficit `g − τ ≥ 0`, a target `R_m > 1` and
`f(R_m) > 0`, (27.2.22) requires `B < 0`: the government must be a net lender. -/
theorem doc_obomo_needs_lending {g τ B R Rm f : ℝ} (hR : 1 < R) (hgτ : 0 ≤ g - τ)
    (hRm : 1 < Rm) (hf : 0 < f) (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm)) : B < 0 := by
  have hneg : f * (1 - Rm) < 0 := mul_neg_of_pos_of_neg hf (by linarith)
  have : B * (R - 1) / R < 0 := by linarith
  have hR0 : 0 < R := by linarith
  rw [div_neg_iff] at this
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · by_contra hB
    push Not at hB
    have : 0 ≤ B * (R - 1) := mul_nonneg hB (by linarith)
    linarith

/-- LS, p. 1137, the example `g − τ = 0`, `g + B_0 − τ_0 = 0`: then
`M_0/p_0 = (R − R_m) f(R_m)/(R − 1) > 0` for `1 < R_m < R`, and
`M_0/p_0 = B/R + M_1/p_0`. -/
theorem doc_obomo_example {g τ τ0 B B0 R Rm f M0 p0 : ℝ} (hRm : 1 < Rm)
    (hRmR : Rm < R) (hf : 0 < f) (hgτ : g - τ = 0) (h0 : g + B0 - τ0 = 0)
    (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm))
    (h23 : M0 / p0 = f - (g + B0 - τ0) + B / R) :
    M0 / p0 = (R - Rm) * f / (R - 1) ∧ 0 < M0 / p0 ∧ M0 / p0 = B / R + f := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  have hB : B / R = f * (1 - Rm) / (R - 1) := by
    rw [hgτ, zero_add] at h22
    field_simp at h22 ⊢
    linarith
  have e : M0 / p0 = (R - Rm) * f / (R - 1) := by
    rw [h23, h0, hB]; field_simp; ring
  refine ⟨e, ?_, by rw [h23, h0]; ring⟩
  rw [e]
  exact div_pos (mul_pos (by linarith) hf) (by linarith)

/-- LS, p. 1137: as `R_m → R` (an arbitrarily large open market operation) with `f` continuous
at `R`, `M_0/p_0 = (R − R_m)f(R_m)/(R − 1) → 0`: a hyperinflation at time 0. -/
theorem doc_obomo_limit {R : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f R) :
    Tendsto (fun Rm => (R - Rm) * f Rm / (R - 1)) (𝓝 R) (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := R)).sub tendsto_id).mul hf.tendsto
  have h2 := h.div_const (R - 1)
  simpa using h2

/-- LS, (27.3.3), p. 1139: with `R > 1`, (27.2.22) rearranges to
`B/R = (τ − g)/(R − 1) + f(R_m)(1 − R_m)/(R − 1)`, and
`(τ − g)/(R − 1) = ∑_{t ≥ 1} R⁻ᵗ(τ − g)`. -/
theorem eq_27_3_3 {g τ B R Rm f : ℝ} (hR : 1 < R)
    (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm)) :
    B / R = (τ - g) / (R - 1) + f * (1 - Rm) / (R - 1) ∧
      (τ - g) / (R - 1) = ∑' t : ℕ, (1 / R) ^ (t + 1) * (τ - g) := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp at h22 ⊢; linarith
  · simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 hR)]
    field_simp

/-- LS, (27.3.4), p. 1139: substituting (27.3.3) into (27.2.23),
`M_0/p_0 + B_0 = (τ_0 − g) + ∑_{t ≥ 1} R⁻ᵗ(τ − g) + ∑_{t ≥ 1} R⁻ᵗ f(R_m)(R − R_m)`: the price
level equates the real value of initial government liabilities to the present value of
surpluses including seigniorage. -/
theorem eq_27_3_4 {g τ τ0 B B0 R Rm f M0 p0 : ℝ} (hR : 1 < R)
    (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm))
    (h23 : M0 / p0 = f - (g + B0 - τ0) + B / R) :
    M0 / p0 + B0 = (τ0 - g) + (τ - g) / (R - 1) + f * (1 + (1 - Rm) / (R - 1)) ∧
      M0 / p0 + B0 = (τ0 - g) + ∑' t : ℕ, (1 / R) ^ (t + 1) * (τ - g) +
        ∑' t : ℕ, (1 / R) ^ (t + 1) * (f * (R - Rm)) := by
  obtain ⟨h3, h3'⟩ := eq_27_3_3 hR h22
  have hR1 : R - 1 ≠ 0 := by linarith
  have e1 : M0 / p0 + B0 = (τ0 - g) + (τ - g) / (R - 1) + f * (1 + (1 - Rm) / (R - 1)) := by
    rw [h23, h3]; field_simp; ring
  refine ⟨e1, ?_⟩
  rw [e1, ← h3']
  have h4 : f * (1 + (1 - Rm) / (R - 1)) = ∑' t : ℕ, (1 / R) ^ (t + 1) * (f * (R - Rm)) := by
    have := (eq_27_3_3 (g := 0) (τ := f * (R - Rm)) (B := f * (R - Rm) * R / (R - 1))
      (Rm := 1) (f := 0) hR (by field_simp; ring)).2
    simp only [sub_zero] at this
    rw [← this]
    field_simp
    ring
  rw [h4]

/-- LS, (27.3.5), p. 1139: real balances are then given by the demand function,
`M_1/p_0 = f(R_m)`, i.e. `M_1 = f(R_m) p_0` is endogenous. -/
theorem eq_27_3_5 {M1 p0 f : ℝ} (hp0 : p0 ≠ 0) : M1 / p0 = f ↔ M1 = f * p0 := by
  rw [div_eq_iff hp0]

/-- LS, §27.3.9, pp. 1139–1140: under the Sims–Woodford assignment the government chooses
`(g, τ, τ_0, R_m)`; then (27.3.3) determines `B` and (27.3.4) determines `p_0` uniquely (when
its right side `W` is positive and `M_0 > 0`). -/
theorem doc_ftpl_unique {M0 B0 W p0 p0' : ℝ} (hM0 : 0 < M0) (h : M0 / p0 + B0 = W)
    (h' : M0 / p0' + B0 = W) (hp0 : p0 ≠ 0) (hp0' : p0' ≠ 0) : p0 = p0' := by
  have : M0 / p0 = M0 / p0' := by linarith
  field_simp at this
  nlinarith

/-- LS, p. 1139: in a stationary equilibrium `R = 1/β`, so with `1 + i = R/R_m`,
`β(1 + i) = 1/R_m`: pegging the nominal rate pegs the inflation rate. -/
theorem doc_peg {β Rm i : ℝ} (hβ : β ≠ 0) (hRm : Rm ≠ 0) (hi : 1 + i = (1 / β) / Rm) :
    β * (1 + i) = 1 / Rm := by
  rw [hi]; field_simp

/-- LS, §27.3.10, p. 1141: if both currencies are valued and bear the same return,
`p_{1t}/p_{1,t+1} = p_{2t}/p_{2,t+1}`, then the exchange rate `e_t = p_{1t}/p_{2t}` is
constant. -/
theorem doc_kw_e_constant {p1 p2 : ℕ → ℝ} (h1 : ∀ t, 0 < p1 t) (h2 : ∀ t, 0 < p2 t)
    (h : ∀ t, p1 t / p1 (t + 1) = p2 t / p2 (t + 1)) : ∀ t, p1 t / p2 t = p1 0 / p2 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have hh := h n
    have := (h1 n).ne'
    have := (h1 (n + 1)).ne'
    have := (h2 n).ne'
    have := (h2 (n + 1)).ne'
    field_simp at hh ⊢
    linarith

/-- LS, (27.3.7), p. 1141: government `i`'s stationary budget constraint
`g_i = τ_i + B_i/R − B_i + (M_{i,t+1} − M_{it})/p_{it}` reads
`τ_i = g_i − B_i(1 − R)/R − (M_{i,t+1} − M_{it})/p_{it}`. -/
theorem eq_27_3_7 {g τ B R M0 M1 p : ℝ} (hR : R ≠ 0) :
    g = τ + B / R - B + (M1 - M0) / p ↔ τ = g - B * (1 - R) / R - (M1 - M0) / p := by
  constructor <;> intro h
  · rw [h]; field_simp; ring
  · rw [h]; field_simp; ring

/-- LS, (27.3.8), p. 1141, Kareken–Wallace indeterminacy: with `M_{11}, M_{21} > 0` and
`f(R_m) > 0`, every `e > 0` is an equilibrium exchange rate: `p_{10} = (M_{11} + eM_{21})/f`
clears the world money market and `p_{20} = p_{10}/e > 0`; the set of equilibrium exchange
rates is `(0, ∞)`. -/
theorem eq_27_3_8 {M11 M21 f : ℝ} (hM1 : 0 < M11) (hM2 : 0 < M21) (hf : 0 < f) :
    {e : ℝ | 0 < e ∧ ∃ p10, 0 < p10 ∧ 0 < p10 / e ∧ (M11 + e * M21) / p10 = f} = Set.Ioi 0 := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · exact fun h => h.1
  · intro he
    have hp : 0 < (M11 + e * M21) / f := div_pos (by positivity) hf
    refine ⟨he, (M11 + e * M21) / f, hp, div_pos hp he, ?_⟩
    have : M11 + e * M21 ≠ 0 := by positivity
    field_simp

/-- LS, (27.3.9), p. 1142: with a real seigniorage target `x_i = (M_{i,t+1} − M_{it})/p_{it}`,
government `i`'s budget reads `τ_i = g_i − B_i(1 − R)/R − x_i`. -/
theorem eq_27_3_9 {g τ B R M0 M1 p x : ℝ} (hR : R ≠ 0) (hx : (M1 - M0) / p = x) :
    g = τ + B / R - B + (M1 - M0) / p ↔ τ = g - B * (1 - R) / R - x := by
  rw [← hx]; exact eq_27_3_7 hR

/-- LS, (27.3.10)–(27.3.11), p. 1142: with common money growth `M_{t+1} = (1 + ε)M_t`, the
return `R_m = (1 + ε)⁻¹` and world real balances `M_{t+1}/p_{1t} = f(R_m)`, world seigniorage
is `(M_{t+1} − M_t)/p_{1t} = f(R_m)(1 − R_m)`, so the targets satisfy
`x₁ + x₂ = f(R_m)(1 − R_m)`. -/
theorem eq_27_3_10 {ε M0 M1 p f x1 x2 : ℝ} (hε : 1 + ε ≠ 0) (hp : p ≠ 0)
    (hM : M1 = (1 + ε) * M0) (hf : M1 / p = f) (hx : (M1 - M0) / p = x1 + x2) :
    (M1 - M0) / p = f * (1 - (1 + ε)⁻¹) ∧ x1 + x2 = f * (1 - (1 + ε)⁻¹) := by
  have e : (M1 - M0) / p = f * (1 - (1 + ε)⁻¹) := by
    rw [← hf, hM]; field_simp
  exact ⟨e, by rw [← hx, e]⟩

/-- LS, (27.3.12), p. 1142, and the exchange rate: if `εM_{it}/p_{it} = x_i` with
`x₁, x₂ ≠ 0`, then `e = p_{1t}/p_{2t} = M_{1t}x₂/(M_{2t}x₁)`; with `M_{it} = (1 + ε)ᵗM_{i0}`
this is `M_{10}x₂/(M_{20}x₁)`, the same at every date: the exchange rate is determinate. -/
theorem eq_27_3_12 {ε x1 x2 M10 M20 : ℝ} {M1 M2 p1 p2 : ℕ → ℝ} (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (hp1 : ∀ t, p1 t ≠ 0) (hp2 : ∀ t, p2 t ≠ 0) (hM2 : ∀ t, M2 t ≠ 0)
    (h1 : ∀ t, ε * M1 t / p1 t = x1) (h2 : ∀ t, ε * M2 t / p2 t = x2)
    (hM1g : ∀ t, M1 t = (1 + ε) ^ t * M10) (hM2g : ∀ t, M2 t = (1 + ε) ^ t * M20) (t : ℕ) :
    p1 t / p2 t = M1 t * x2 / (M2 t * x1) ∧ p1 t / p2 t = M10 * x2 / (M20 * x1) := by
  have hε : ε ≠ 0 := by
    rintro rfl
    have := h1 t
    simp at this
    exact hx1 this.symm
  have e1 : p1 t = ε * M1 t / x1 := by
    have := h1 t; have := hp1 t; field_simp at * ; linarith
  have e2 : p2 t = ε * M2 t / x2 := by
    have := h2 t; have := hp2 t; field_simp at * ; linarith
  have key : p1 t / p2 t = M1 t * x2 / (M2 t * x1) := by
    rw [e1, e2]; have := hM2 t; field_simp
  refine ⟨key, ?_⟩
  rw [key, hM1g, hM2g]
  have hpow : (1 + ε) ^ t ≠ 0 := by
    intro h0
    have := hM2 t
    rw [hM2g, h0, zero_mul] at this
    exact this rfl
  field_simp

/-- LS, pp. 1142–1143: with zero seigniorage targets `x₁ = x₂ = 0` and `f(R_m) > 0`, (27.3.10)
forces `R_m = 1`, so `ε = 0`; then (27.3.12) holds at all price levels and every `e > 0`
clears the world money market: the exchange rate is indeterminate. -/
theorem doc_kw_zero_seigniorage {Rm f M11 M21 : ℝ} (hf : 0 < f) (hM1 : 0 < M11) (hM2 : 0 < M21)
    (h10 : (0 : ℝ) + 0 = f * (1 - Rm)) :
    Rm = 1 ∧ (∀ M p : ℝ, (Rm⁻¹ - 1) * M / p = 0) ∧
      ∀ e : ℝ, 0 < e → ∃ p10, 0 < p10 ∧ (M11 + e * M21) / p10 = f := by
  have hRm : Rm = 1 := by
    have : f * (1 - Rm) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  refine ⟨hRm, fun M p => by rw [hRm]; simp, fun e he => ?_⟩
  have h := (eq_27_3_8 hM1 hM2 hf).symm ▸ (Set.mem_Ioi.2 he)
  obtain ⟨_, p10, hp, _, hp'⟩ := h
  exact ⟨p10, hp, hp'⟩

end LS.FiscalMonetaryInflation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# An example of exchange rate (in)determinacy (LS §27.4, pp. 1143–1147)

Ljungqvist and Sargent (LS), §27.4. Two symmetric countries (27.4.1) with no purchases and no
debt hand their seigniorage to their households (27.4.2). A sunspot with three equally likely
values selects `e ∈ {0, 1, ∞}`.

* (27.4.2): `−τ_i = x_i = εM_{it}/p_{it}` (`eq_27_4_2`).
* §27.4.1, trading after the sunspot: the households of the country with the valued currency
  are richer. Model the after-sunspot outcome as state-contingent real endowments
  `(y/2 + δ, y/2, y/2 − δ)` for country 1 and the mirror image for country 2 (`sunEndow`).
  Trading before the sunspot in complete contingent-claim markets, the prices `q_s = 1/3` and
  perfect pooling `c = y/2` in every state form an Arrow–Debreu equilibrium for any concave
  increasing utility (`sun_endow_clear`, `sun_pooling_budget`, `sun_pooling_optimal`), and
  pooling is ex ante at least as good as the after-sunspot outcome
  (`sun_pooling_dominates`).
* §27.4.2, the fiscal theory: with `M_{10} = M_{20}` and the targets
  `x₁ = x₂ = (1/2) f(1/(1 + ε))(1 − 1/(1 + ε)) > 0`, the targets exhaust world seigniorage and
  the only consistent exchange rate is `e = 1` (`sun_ftpl_targets`, `sun_ftpl_e_one`); a
  worthless currency cannot deliver a positive real seigniorage target (`sun_ftpl_worthless`).
-/

namespace LS.FiscalMonetaryInflation

/-- LS, (27.4.2), p. 1143: with `M_{i,t+1} = (1 + ε)M_{it}`, government `i`'s budget is
`−τ_i = (M_{i,t+1} − M_{it})/p_{it} = εM_{it}/p_{it}`. -/
theorem eq_27_4_2 {ε τ M0 M1 p : ℝ} (hM : M1 = (1 + ε) * M0) (h : -τ = (M1 - M0) / p) :
    -τ = ε * M0 / p := by
  rw [h, hM]; ring

/-- The after-sunspot real endowments of §27.4.1: in state `0` (`e = 0`, currency 2 worthless)
country 1 is richer by `δ`, in state `1` (`e = 1`) the countries are equal, in state `2`
(`e = ∞`) country 2 is richer by `δ`. -/
noncomputable def sunEndow (y δ : ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![![y / 2 + δ, y / 2, y / 2 - δ], ![y / 2 - δ, y / 2, y / 2 + δ]]

/-- LS, §27.4.1: in every sunspot state the two countries' endowments add up to world output
`y` (`c₁ + c₂ = y`). -/
theorem sun_endow_clear (y δ : ℝ) (s : Fin 3) : sunEndow y δ 0 s + sunEndow y δ 1 s = y := by
  fin_cases s <;> simp [sunEndow]

/-- LS, pp. 1144–1145: at the symmetric contingent-claim prices `q_s = 1/3` (the sunspot
probabilities; aggregate endowment is the same in every state) each household can afford the
pooled allocation `y/2` in every state: its endowment has the same value `y/2`. -/
theorem sun_pooling_budget (y δ : ℝ) (i : Fin 2) :
    ∑ s : Fin 3, (1 / 3 : ℝ) * sunEndow y δ i s = ∑ _s : Fin 3, (1 / 3 : ℝ) * (y / 2) := by
  fin_cases i <;> simp [sunEndow, Fin.sum_univ_three] <;> ring

/-- LS, pp. 1144–1145, perfect pooling: with a concave, increasing utility `u` on `[0, ∞)`, at
prices `q_s = 1/3` no affordable nonnegative state-contingent plan gives household `i` a higher
expected utility than consuming `y/2` in every state. Together with `sun_endow_clear` and
`sun_pooling_budget`, `q = 1/3` and `c = y/2` form an Arrow–Debreu equilibrium. -/
theorem sun_pooling_optimal {u : ℝ → ℝ} {y δ : ℝ} (hy : 0 ≤ y) (hu : ConcaveOn ℝ (Set.Ici 0) u)
    (humono : MonotoneOn u (Set.Ici 0)) (i : Fin 2) (c : Fin 3 → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hbud : ∑ s : Fin 3, (1 / 3 : ℝ) * c s ≤ ∑ s : Fin 3, (1 / 3 : ℝ) * sunEndow y δ i s) :
    ∑ s : Fin 3, (1 / 3 : ℝ) * u (c s) ≤ ∑ _s : Fin 3, (1 / 3 : ℝ) * u (y / 2) := by
  rw [sun_pooling_budget] at hbud
  have hJ := hu.le_map_sum (t := Finset.univ) (w := fun _ => (1 / 3 : ℝ)) (p := c)
    (fun _ _ => by norm_num) (by simp) (fun s _ => hc s)
  simp only [smul_eq_mul] at hJ
  have hmean : ∑ s : Fin 3, (1 / 3 : ℝ) * c s ≤ y / 2 := by
    have : ∑ _s : Fin 3, (1 / 3 : ℝ) * (y / 2) = y / 2 := by
      simp
    linarith
  have h0 : 0 ≤ ∑ s : Fin 3, (1 / 3 : ℝ) * c s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (by norm_num) (hc s)
  have hm := humono (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (by linarith)) hmean
  have : ∑ _s : Fin 3, (1 / 3 : ℝ) * u (y / 2) = u (y / 2) := by
    simp
  linarith

/-- LS, pp. 1144–1145: ex ante, pooling is at least as good as keeping the after-sunspot
endowments (when they are nonnegative, `|δ| ≤ y/2`): households use security markets to pool
the sunspot risk. -/
theorem sun_pooling_dominates {u : ℝ → ℝ} {y δ : ℝ} (hy : 0 ≤ y) (hδ : |δ| ≤ y / 2)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (humono : MonotoneOn u (Set.Ici 0)) (i : Fin 2) :
    ∑ s : Fin 3, (1 / 3 : ℝ) * u (sunEndow y δ i s) ≤ ∑ _s : Fin 3, (1 / 3 : ℝ) * u (y / 2) := by
  have h1 := neg_abs_le δ
  have h2 := le_abs_self δ
  refine sun_pooling_optimal hy hu humono i (sunEndow y δ i) (fun s => ?_) le_rfl
  fin_cases i <;> fin_cases s <;> simp [sunEndow] <;> linarith

/-- LS, §27.4.2, p. 1145: the seigniorage targets `x₁ = x₂ = (1/2) f(1/(1 + ε))(1 − 1/(1 + ε))`
split world seigniorage at gross money growth `1 + ε`, (27.3.10)–(27.3.11), and are positive
when `ε > 0` and `f > 0`. -/
theorem sun_ftpl_targets {ε : ℝ} (f : ℝ → ℝ) (hε : 0 < ε) (hf : 0 < f (1 / (1 + ε))) :
    1 / 2 * f (1 / (1 + ε)) * (1 - 1 / (1 + ε)) + 1 / 2 * f (1 / (1 + ε)) * (1 - 1 / (1 + ε)) =
      f (1 / (1 + ε)) * (1 - 1 / (1 + ε)) ∧ 0 < 1 / 2 * f (1 / (1 + ε)) * (1 - 1 / (1 + ε)) := by
  refine ⟨by ring, ?_⟩
  have : 1 / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have : 0 < 1 - 1 / (1 + ε) := by linarith
  positivity

/-- LS, §27.4.2, p. 1145: with `M_{10} = M_{20}` and equal nonzero seigniorage targets, (27.3.12)
pins the exchange rate at `e = 1` at every date (case ii). -/
theorem sun_ftpl_e_one {ε x M0 : ℝ} {M1 M2 p1 p2 : ℕ → ℝ} (hx : x ≠ 0) (hp1 : ∀ t, p1 t ≠ 0)
    (hp2 : ∀ t, p2 t ≠ 0) (hM2 : ∀ t, M2 t ≠ 0) (hM0 : M0 ≠ 0)
    (h1 : ∀ t, ε * M1 t / p1 t = x) (h2 : ∀ t, ε * M2 t / p2 t = x)
    (hM1g : ∀ t, M1 t = (1 + ε) ^ t * M0) (hM2g : ∀ t, M2 t = (1 + ε) ^ t * M0) (t : ℕ) :
    p1 t / p2 t = 1 := by
  rw [(eq_27_3_12 hx hx hp1 hp2 hM2 h1 h2 hM1g hM2g t).2]
  field_simp

/-- LS, §27.4.2, pp. 1145–1146: a government whose currency is worthless (real balances
`M_{it}/p_{it} = 0`, "`p_{it} = ∞`") raises no real seigniorage, so it cannot meet a positive
target `x_i`: under the fiscal theory cases i) and iii) are not equilibria. -/
theorem sun_ftpl_worthless {ε x m : ℝ} (hx : 0 < x) (hm : m = 0) : ε * m ≠ x := by
  rw [hm, mul_zero]; exact hx.ne

end LS.FiscalMonetaryInflation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Time consistency of monetary policy: Ireland's model (LS §27.6.1–§27.6.3, pp. 1153–1160)

Ljungqvist and Sargent (LS), §27.6. Households with preferences `∑ βᵗ(c^γ/γ − n)` (27.6.1),
`0 < β, γ < 1`, set nominal wages for their labour types; output is the CES aggregate (27.6.2)
with `0 < α < 1`; money growth `x_t ∈ [β, x̄]` (27.6.4); a cash-in-advance constraint (27.6.5).
Write `A = (1 − α)/(1 + α)` and `K = Aβ`.

* (27.6.3): the marginal product of labour type `i` is `ŵ(y, n_i) = (y/n_i)^{2α/(1+α)}`, proved
  for a type of positive mass `w` facing an aggregate `A₀` of the others (`eq_27_6_3`); constant
  returns in the symmetric case, `y = n`, `ŵ = 1` (`ir_symmetric`).
* (27.6.8): the elasticity `ε = −(1 + α)/(2α)` (`ir_wage_deriv`, `ir_elasticity`) and the markup
  `ŵ = ((1 + α)/(1 − α))λ⁻¹ = λ⁻¹/(1 + ε⁻¹)` (`eq_27_6_8`); the returns (27.6.9) (`eq_27_6_9`,
  `ir_mu_pos_iff`).
* (27.6.10)–(27.6.11): the equilibrium Euler equation `c_t = K c_{t+1}^γ / x_{t+1}` and its log
  form (`eq_27_6_10`, `ir_log_form`). The forward solution `irCons` satisfies it
  (`ir_cons_rec`), and it is the only solution with `log c_t` bounded (`eq_27_6_11`, from the
  general `ir_forward_unique`). The book's "bounded" is not enough: `c_t = c̄ exp(−γ^{−t})` is a
  second bounded solution (`ir_eq_27_6_11_bounded_not_unique`).
* (27.6.12): `c ≤ c_t ≤ c̄ < 1` (`eq_27_6_12`), attained by constant money growth `x̄` and `β`
  (`ir_cons_const`, `ir_cons_xbar`, `ir_cons_beta`).
* §27.6.3, the Ramsey plan: the return `c^γ/γ − c` (27.6.13) is maximised at `c = 1`, strictly
  increasing on `[0, 1]` and strictly concave (`ir_u_le_one`, `ir_u_strictMonoOn`,
  `ir_u_strictConcave`); the Ramsey plan sets `x_{t+1} = β`, giving `c_t = c̄` (`ir_ramsey`);
  the markup wedge (27.6.14) (`eq_27_6_14`), its vanishing as `α → 0` (`ir_cbar_tendsto`); with a
  preset wage, `x_0 = w_0/M_0` attains the first best `c_0 = 1` (`ir_preset_wage`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology

/-- `K = ((1 − α)/(1 + α))β`. -/
noncomputable def irK (α β : ℝ) : ℝ := (1 - α) / (1 + α) * β

/-- (27.6.11): equilibrium consumption when future gross money growth is
`z_j = x_{t+1+j}`: `exp(log K/(1 − γ) − ∑_j γʲ log z_j)`. -/
noncomputable def irCons (α β γ : ℝ) (z : ℕ → ℝ) : ℝ :=
  Real.exp (Real.log (irK α β) / (1 - γ) - ∑' j, γ ^ j * Real.log (z j))

/-- (27.6.12): the lower bound `c = ((β/x̄)(1 − α)/(1 + α))^{1/(1−γ)}`. -/
noncomputable def irClo (α β γ xbar : ℝ) : ℝ := (β / xbar * ((1 - α) / (1 + α))) ^ (1 / (1 - γ))

/-- (27.6.12): the upper bound `c̄ = ((1 − α)/(1 + α))^{1/(1−γ)}`. -/
noncomputable def irCbar (α γ : ℝ) : ℝ := ((1 - α) / (1 + α)) ^ (1 / (1 - γ))

/-- (27.6.13): the one-period return `c^γ/γ − c`. -/
noncomputable def irU (γ c : ℝ) : ℝ := c ^ γ / γ - c

theorem ir_A_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < (1 - α) / (1 + α) :=
  div_pos (by linarith) (by linarith)

theorem ir_A_lt_one {α : ℝ} (hα0 : 0 < α) : (1 - α) / (1 + α) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

/-- LS, (27.6.3), p. 1154. For labour type `i` of mass `w > 0` supplying `n > 0`, with the other
types contributing `A₀ ≥ 0` to `∫ n^ρ`, `ρ = (1 − α)/(1 + α)`, output is
`y = (A₀ + w n^ρ)^{1/ρ}` and `∂y/∂n = w (y/n)^{2α/(1+α)}`: per unit mass, the marginal product
is `ŵ(y, n) = (y/n)^{2α/(1+α)}`. -/
theorem eq_27_6_3 {α A0 w n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA0 : 0 ≤ A0) (hw : 0 < w)
    (hn : 0 < n) :
    HasDerivAt (fun n => (A0 + w * n ^ ((1 - α) / (1 + α))) ^ (1 / ((1 - α) / (1 + α))))
      (w * ((A0 + w * n ^ ((1 - α) / (1 + α))) ^ (1 / ((1 - α) / (1 + α))) / n) ^
        (2 * α / (1 + α))) n := by
  set ρ := (1 - α) / (1 + α) with hρdef
  have hρ : 0 < ρ := ir_A_pos hα0 hα1
  have hq : 2 * α / (1 + α) = 1 - ρ := by rw [hρdef]; field_simp; ring
  have hS : 0 < A0 + w * n ^ ρ := by positivity
  have hin : HasDerivAt (fun n => A0 + w * n ^ ρ) (w * (ρ * n ^ (ρ - 1))) n :=
    ((Real.hasDerivAt_rpow_const (Or.inl hn.ne')).const_mul w).const_add A0
  have h := hin.rpow_const (p := 1 / ρ) (Or.inl hS.ne')
  convert h using 1
  rw [hq, Real.div_rpow (by positivity) hn.le, ← Real.rpow_mul hS.le,
    Real.rpow_sub hn, Real.rpow_one, Real.rpow_sub hS, Real.rpow_sub_one hn.ne']
  have : 1 / ρ * (1 - ρ) = 1 / ρ - 1 := by field_simp
  rw [this, Real.rpow_sub hS, Real.rpow_one]
  have : 0 < n ^ ρ := by positivity
  field_simp

/-- LS, p. 1154: constant returns in the symmetric case. If every type supplies `n > 0`
(the others contribute `(1 − w)n^ρ`), output is `y = n` and the marginal product is
`ŵ(n, n) = 1`. -/
theorem ir_symmetric {α w n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < n) :
    ((1 - w) * n ^ ((1 - α) / (1 + α)) + w * n ^ ((1 - α) / (1 + α))) ^
        (1 / ((1 - α) / (1 + α))) = n ∧ (n / n) ^ (2 * α / (1 + α)) = 1 := by
  have hρ := (ir_A_pos hα0 hα1).ne'
  refine ⟨?_, by rw [div_self hn.ne', Real.one_rpow]⟩
  rw [show (1 - w) * n ^ ((1 - α) / (1 + α)) + w * n ^ ((1 - α) / (1 + α)) =
    n ^ ((1 - α) / (1 + α)) by ring, ← Real.rpow_mul hn.le, mul_one_div_cancel hρ,
    Real.rpow_one]

/-- LS, p. 1156: `∂ŵ/∂n = −q ŵ/n` for `ŵ(y, n) = (y/n)^q`, `q = 2α/(1 + α)`. -/
theorem ir_wage_deriv {y n q : ℝ} (hy : 0 < y) (hn : 0 < n) :
    HasDerivAt (fun n => (y / n) ^ q) (-q * (y / n) ^ q / n) n := by
  have e : (fun n => (y / n) ^ q) =ᶠ[𝓝 n] fun n => y ^ q * n ^ (-q) := by
    filter_upwards [lt_mem_nhds hn] with m hm
    rw [Real.div_rpow hy.le hm.le, Real.rpow_neg hm.le]
    ring
  have h := (Real.hasDerivAt_rpow_const (p := -q) (Or.inl hn.ne')).const_mul (y ^ q)
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  rw [Real.div_rpow hy.le hn.le, Real.rpow_sub_one hn.ne', Real.rpow_neg hn.le]
  have : 0 < n ^ q := by positivity
  field_simp

/-- LS, (27.6.8), p. 1156: the elasticity of labour demand,
`ε = [(∂ŵ/∂n)(n/ŵ)]⁻¹ = −(1 + α)/(2α) < 0`. -/
theorem ir_elasticity {α y n : ℝ} (hα0 : 0 < α) (hy : 0 < y) (hn : 0 < n) :
    ((-(2 * α / (1 + α)) * (y / n) ^ (2 * α / (1 + α)) / n) *
        (n / (y / n) ^ (2 * α / (1 + α))))⁻¹ = -(1 + α) / (2 * α) ∧ -(1 + α) / (2 * α) < 0 := by
  have : 0 < (y / n) ^ (2 * α / (1 + α)) := by positivity
  refine ⟨?_, div_neg_of_neg_of_pos (by linarith) (by linarith)⟩
  have h1 : (1 + α) ≠ 0 := by linarith
  field_simp

/-- LS, (27.6.8), p. 1156: the first-order condition (27.6.7b) `−1 + λ(ŵ_n n + ŵ) = 0` with
`ŵ_n = −qŵ/n` (`q = 2α/(1 + α)`) gives the markup `ŵ = ((1 + α)/(1 − α))λ⁻¹`, which is
`λ⁻¹/(1 + ε⁻¹)` with `ε = −(1 + α)/(2α)`. -/
theorem eq_27_6_8 {α lam wh n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : lam ≠ 0) (hn : n ≠ 0)
    (h7b : -1 + lam * (-(2 * α / (1 + α)) * wh / n * n + wh) = 0) :
    wh = (1 + α) / (1 - α) * lam⁻¹ ∧ (1 + α) / (1 - α) * lam⁻¹ =
      lam⁻¹ / (1 + (-(1 + α) / (2 * α))⁻¹) := by
  have h1 : 1 + α ≠ 0 := by linarith
  have h2 : 1 - α ≠ 0 := by linarith
  have h3 : α ≠ 0 := hα0.ne'
  constructor
  · field_simp at h7b ⊢
    linarith
  · rw [inv_div]
    have : 1 + 2 * α / -(1 + α) = (1 - α) / (1 + α) := by field_simp; ring
    rw [this]
    field_simp

/-- LS, (27.6.9a–b), p. 1157: from (27.6.7c) and (27.6.7d),
`p_t/p_{t+1} = λ_t/(β(λ_{t+1} + μ_{t+1}))` and `R_t = (λ_t + μ_t)/(β(λ_{t+1} + μ_{t+1}))`. -/
theorem eq_27_6_9 {β lam lam1 μ μ1 p0 p1 R : ℝ} (hβ : β ≠ 0) (hs1 : lam1 + μ1 ≠ 0)
    (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hR : R ≠ 0)
    (h7c : -lam * (1 / p0) + β * (lam1 + μ1) * (1 / p1) = 0)
    (h7d : -(lam + μ) * (1 / R) + β * (lam1 + μ1) = 0) :
    p0 / p1 = lam / (β * (lam1 + μ1)) ∧ R = (lam + μ) / (β * (lam1 + μ1)) := by
  constructor
  · field_simp at h7c ⊢; linarith
  · field_simp at h7d ⊢; linarith

/-- LS, p. 1157: with `λ_t > 0` and `μ_t ≥ 0`, the return on money relative to bonds is
`R_{mt}/R_t = λ_t/(λ_t + μ_t)`, which is `< 1` (a positive nominal rate) iff `μ_t > 0`. -/
theorem ir_mu_pos_iff {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    lam / (lam + μ) < 1 ↔ 0 < μ := by
  rw [div_lt_one (by linarith)]; constructor <;> intro h <;> linarith

/-- LS, (27.6.10), pp. 1157–1158: in the symmetric equilibrium (`ŵ = 1`, so
`λ = (1 + α)/(1 − α)` by (27.6.8); `λ_{t+1} + μ_{t+1} = c_{t+1}^{γ−1}` by (27.6.7a);
`p_t = M_{t+1}/c_t` by (27.6.10c); `M_{t+2} = x_{t+1}M_{t+1}`), (27.6.9a) gives
`c_t = ((1 − α)/(1 + α)) β c_{t+1}^γ / x_{t+1}`. -/
theorem eq_27_6_10 {α β γ c0 c1 x1 M1 M2 p0 p1 lam : ℝ} (hα1 : α < 1) (hα0 : 0 < α)
    (hβ : 0 < β) (hc0 : 0 < c0) (hc1 : 0 < c1) (hx1 : 0 < x1) (hM1 : 0 < M1)
    (hlam : lam = (1 + α) / (1 - α)) (h9a : p0 / p1 = lam / (β * c1 ^ (γ - 1)))
    (hp0 : p0 = M1 / c0) (hp1 : p1 = M2 / c1) (hM2 : M2 = x1 * M1) :
    c0 = (1 - α) / (1 + α) * β * c1 ^ γ / x1 := by
  rw [hp0, hp1, hM2, hlam, Real.rpow_sub_one hc1.ne'] at h9a
  have : 0 < c1 ^ γ := by positivity
  have h1 : 1 + α ≠ 0 := by linarith
  have h2 : 1 - α ≠ 0 := by linarith
  field_simp at h9a ⊢
  linarith

/-- LS, p. 1158: taking logs, `log c_t = log((1 − α)β/(1 + α)) + γ log c_{t+1} − log x_{t+1}`. -/
theorem ir_log_form {α β γ c0 c1 x1 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hc1 : 0 < c1) (hx1 : 0 < x1) (h : c0 = (1 - α) / (1 + α) * β * c1 ^ γ / x1) :
    Real.log c0 = Real.log (irK α β) + γ * Real.log c1 - Real.log x1 := by
  have hK : 0 < irK α β := mul_pos (ir_A_pos hα0 hα1) hβ
  rw [h, Real.log_div (by positivity) hx1.ne', show (1 - α) / (1 + α) * β * c1 ^ γ =
    irK α β * c1 ^ γ by rfl, Real.log_mul hK.ne' (by positivity), Real.log_rpow hc1]

/-- Forward solution of `d_t = a_t + γ d_{t+1}` (LS, p. 1158, and Chapter 2's appendix): if
`|γ| < 1` and `a`, `d` are bounded, then `d_t = ∑_j γʲ a_{t+j}`. -/
theorem ir_forward_unique {γ B C : ℝ} {a d : ℕ → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : ∀ t, |d t| ≤ B) (ha : ∀ t, |a t| ≤ C) (h : ∀ t, d t = a t + γ * d (t + 1)) (t : ℕ) :
    d t = ∑' j, γ ^ j * a (t + j) := by
  have hsum : Summable fun j => γ ^ j * a (t + j) := by
    refine ((summable_geometric_of_lt_one hγ0 hγ1).mul_left C).of_norm_bounded (fun j => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 j), mul_comm]
    exact mul_le_mul_of_nonneg_right (ha _) (pow_nonneg hγ0 j)
  have hiter : ∀ n s, d s = ∑ j ∈ Finset.range n, γ ^ j * a (s + j) + γ ^ n * d (s + n) := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [ih s, h (s + n), Finset.sum_range_succ]
      simp only [pow_succ, add_assoc]
      ring
  have hrem : Tendsto (fun n => γ ^ n * d (t + n)) atTop (𝓝 0) := by
    have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const B
    rw [zero_mul] at hg
    refine squeeze_zero_norm (fun n => ?_) hg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 n)]
    exact mul_le_mul_of_nonneg_left (hd _) (pow_nonneg hγ0 n)
  have h1 : Tendsto (fun n => ∑ j ∈ Finset.range n, γ ^ j * a (t + j) + γ ^ n * d (t + n))
      atTop (𝓝 (∑' j, γ ^ j * a (t + j) + 0)) := hsum.hasSum.tendsto_sum_nat.add hrem
  have h2 : (fun n => ∑ j ∈ Finset.range n, γ ^ j * a (t + j) + γ ^ n * d (t + n)) =
      fun _ => d t := by funext n; exact (hiter n t).symm
  rw [h2, add_zero] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- With `β ≤ z_j ≤ x̄` (`β > 0`), `|log z_j| ≤ |log β| + |log x̄|`. -/
theorem ir_log_abs_le {β xbar z : ℝ} (hβ : 0 < β) (h1 : β ≤ z) (h2 : z ≤ xbar) :
    |Real.log z| ≤ |Real.log β| + |Real.log xbar| := by
  have hz : 0 < z := by linarith
  have l1 := Real.log_le_log hβ h1
  have l2 := Real.log_le_log hz h2
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log β); have := abs_nonneg (Real.log xbar); linarith
  · have := le_abs_self (Real.log xbar); have := abs_nonneg (Real.log β); linarith

theorem ir_summable {β γ xbar : ℝ} {z : ℕ → ℝ} (hβ : 0 < β) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hz : ∀ j, β ≤ z j ∧ z j ≤ xbar) : Summable fun j => γ ^ j * Real.log (z j) := by
  refine ((summable_geometric_of_lt_one hγ0 hγ1).mul_left
    (|Real.log β| + |Real.log xbar|)).of_norm_bounded (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 j), mul_comm]
  exact mul_le_mul_of_nonneg_right (ir_log_abs_le hβ (hz j).1 (hz j).2) (pow_nonneg hγ0 j)

/-- `∑_j γʲ L = L/(1 − γ)`. -/
theorem ir_tsum_const {γ L : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∑' j : ℕ, γ ^ j * L = L / (1 - γ) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_inv_mul]

/-- LS, (27.6.11), p. 1158: `irCons` solves the equilibrium difference equation,
`c_t = K c_{t+1}^γ / x_{t+1}` with `c_t = irCons(x_{t+1}, x_{t+2}, …)`. -/
theorem ir_cons_rec {α β γ xbar : ℝ} {z : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hz : ∀ j, β ≤ z j ∧ z j ≤ xbar) :
    irCons α β γ z = irK α β * irCons α β γ (fun j => z (j + 1)) ^ γ / z 0 := by
  have hK : 0 < irK α β := mul_pos (ir_A_pos hα0 hα1) hβ
  have hz0 : 0 < z 0 := by linarith [(hz 0).1]
  have hs := ir_summable hβ hγ0 hγ1 hz
  have hs' := ir_summable (z := fun j => z (j + 1)) hβ hγ0 hγ1 (fun j => hz (j + 1))
  have hsplit : ∑' j, γ ^ j * Real.log (z j) =
      Real.log (z 0) + γ * ∑' j, γ ^ j * Real.log (z (j + 1)) := by
    rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, pow_succ]
    congr 1
    refine tsum_congr fun j => by ring
  have eK : ∀ X, irK α β * Real.exp X / z 0 =
      Real.exp (Real.log (irK α β) + X - Real.log (z 0)) := fun X => by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hK, Real.exp_log hz0]
  unfold irCons
  rw [← Real.exp_mul, eK, hsplit]
  congr 1
  have : 1 - γ ≠ 0 := by linarith
  field_simp
  ring

/-- LS, (27.6.11), p. 1158: the equilibrium consumption sequence. If `c_t > 0` solves
`c_t = K c_{t+1}^γ / x_{t+1}` for money growth `x_t ∈ [β, x̄]` and `log c_t` is bounded, then
`log c_t = log K/(1 − γ) − ∑_j γʲ log x_{t+1+j}`, i.e. `c_t = irCons(x_{t+1}, x_{t+2}, …)`. -/
theorem eq_27_6_11 {α β γ xbar B : ℝ} {x c : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hx : ∀ t, β ≤ x t ∧ x t ≤ xbar) (hc : ∀ t, 0 < c t)
    (hB : ∀ t, |Real.log (c t)| ≤ B) (h : ∀ t, c t = irK α β * c (t + 1) ^ γ / x (t + 1))
    (t : ℕ) :
    Real.log (c t) = Real.log (irK α β) / (1 - γ) - ∑' j, γ ^ j * Real.log (x (t + 1 + j)) ∧
      c t = irCons α β γ (fun j => x (t + 1 + j)) := by
  have hK : 0 < irK α β := mul_pos (ir_A_pos hα0 hα1) hβ
  have hrec : ∀ s, Real.log (c s) =
      (Real.log (irK α β) - Real.log (x (s + 1))) + γ * Real.log (c (s + 1)) := by
    intro s
    have hx1 : 0 < x (s + 1) := by linarith [(hx (s + 1)).1]
    have := ir_log_form hα0 hα1 hβ (hc (s + 1)) hx1 (h s)
    rw [this]; ring
  have hab : ∀ s, |Real.log (irK α β) - Real.log (x (s + 1))| ≤
      |Real.log (irK α β)| + (|Real.log β| + |Real.log xbar|) := by
    intro s
    refine (abs_sub _ _).trans ?_
    have := ir_log_abs_le hβ (hx (s + 1)).1 (hx (s + 1)).2
    linarith
  have hfw := ir_forward_unique hγ0 hγ1 hB hab hrec t
  have hs := ir_summable (z := fun j => x (t + 1 + j)) hβ hγ0 hγ1 (fun j => hx _)
  have hsk : Summable fun j : ℕ => γ ^ j * Real.log (irK α β) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right _
  have e : ∑' j, γ ^ j * (Real.log (irK α β) - Real.log (x (t + j + 1))) =
      Real.log (irK α β) / (1 - γ) - ∑' j, γ ^ j * Real.log (x (t + 1 + j)) := by
    rw [← ir_tsum_const hγ0 hγ1, ← hsk.tsum_sub hs]
    refine tsum_congr fun j => ?_
    rw [show t + 1 + j = t + j + 1 by ring]
    ring
  rw [e] at hfw
  refine ⟨hfw, ?_⟩
  unfold irCons
  rw [← hfw, Real.exp_log (hc t)]

/-- LS, (27.6.11), p. 1158: the book selects "the particular solution that yields a bounded
sequence", but boundedness of `c_t` does not single it out. With constant money growth
`x_t = β`, `c_t = c̄ exp(−γ^{−t})` solves `c_t = K c_{t+1}^γ / x_{t+1}`, is positive and bounded
by `c̄`, and differs from the stationary solution `c̄` (it tends to `0`). Uniqueness needs
`log c_t` bounded (`eq_27_6_11`). -/
theorem ir_eq_27_6_11_bounded_not_unique {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let c : ℕ → ℝ := fun t => irCbar α γ * Real.exp (-(γ⁻¹) ^ t)
    (∀ t, c t = irK α β * c (t + 1) ^ γ / β) ∧ (∀ t, 0 < c t ∧ c t ≤ irCbar α γ) ∧
      c 0 ≠ irCbar α γ := by
  intro c
  have hA := ir_A_pos hα0 hα1
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos hA _
  have hfix : irCbar α γ = (1 - α) / (1 + α) * irCbar α γ ^ γ := by
    unfold irCbar
    rw [← Real.rpow_mul hA.le]
    have e : (1 - α) / (1 + α) * ((1 - α) / (1 + α)) ^ (1 / (1 - γ) * γ) =
        ((1 - α) / (1 + α)) ^ (1 + 1 / (1 - γ) * γ) := by
      rw [Real.rpow_add hA, Real.rpow_one]
    rw [e]
    congr 1
    have : 1 - γ ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨fun t => ?_, fun t => ⟨by positivity, ?_⟩, ?_⟩
  · simp only [c]
    have hγ : γ ≠ 0 := hγ0.ne'
    have hexp : -(γ⁻¹) ^ (t + 1) * γ = -(γ⁻¹) ^ t := by
      rw [pow_succ]; field_simp
    rw [Real.mul_rpow hcb.le (Real.exp_pos _).le, ← Real.exp_mul, hexp]
    unfold irK
    have e : (1 - α) / (1 + α) * β * (irCbar α γ ^ γ * Real.exp (-(γ⁻¹) ^ t)) / β =
        (1 - α) / (1 + α) * irCbar α γ ^ γ * Real.exp (-(γ⁻¹) ^ t) := by
      field_simp
    rw [e, ← hfix]
  · simp only [c]
    have : Real.exp (-(γ⁻¹) ^ t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := pow_pos (inv_pos.2 hγ0) t; linarith
    nlinarith
  · simp only [c, pow_zero]
    intro h
    have : Real.exp (-1) = 1 := by
      have := mul_left_cancel₀ hcb.ne' (h.trans (mul_one _).symm)
      exact this
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith

/-- LS, (27.6.11)–(27.6.12): with constant money growth `x > 0`,
`c = (K/x)^{1/(1−γ)}`. -/
theorem ir_cons_const {α β γ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hx : 0 < x) :
    irCons α β γ (fun _ => x) = (irK α β / x) ^ (1 / (1 - γ)) := by
  have hK : 0 < irK α β := mul_pos (ir_A_pos hα0 hα1) hβ
  unfold irCons
  rw [ir_tsum_const hγ0 hγ1, Real.rpow_def_of_pos (div_pos hK hx), Real.log_div hK.ne' hx.ne']
  congr 1
  ring

/-- LS, p. 1162: permanent money growth `x̄` gives the lower bound, `c = irClo`. -/
theorem ir_cons_xbar {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hx : 0 < xbar) : irCons α β γ (fun _ => xbar) = irClo α β γ xbar := by
  rw [ir_cons_const hα0 hα1 hβ hγ0 hγ1 hx]
  unfold irK irClo
  congr 1
  ring

/-- LS, p. 1159: money growth `β` (the Friedman rule) gives the upper bound, `c = c̄`. -/
theorem ir_cons_beta {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : irCons α β γ (fun _ => β) = irCbar α γ := by
  rw [ir_cons_const hα0 hα1 hβ hγ0 hγ1 hβ]
  unfold irK irCbar
  congr 1
  field_simp

/-- LS, (27.6.12), p. 1158: for money growth in `[β, x̄]`, equilibrium consumption lies in
`[c, c̄]`, with `0 < c` and `c̄ < 1`. -/
theorem eq_27_6_12 {α β γ xbar : ℝ} {z : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hz : ∀ j, β ≤ z j ∧ z j ≤ xbar) :
    irClo α β γ xbar ≤ irCons α β γ z ∧ irCons α β γ z ≤ irCbar α γ ∧
      0 < irClo α β γ xbar ∧ irCbar α γ < 1 := by
  have hxb : 0 < xbar := by linarith [(hz 0).1, (hz 0).2]
  have hs := ir_summable hβ hγ0 hγ1 hz
  have hsc : ∀ L : ℝ, Summable fun j : ℕ => γ ^ j * L :=
    fun L => (summable_geometric_of_lt_one hγ0 hγ1).mul_right L
  have hlo : ∑' j, γ ^ j * Real.log (z j) ≤ Real.log xbar / (1 - γ) := by
    rw [← ir_tsum_const hγ0 hγ1]
    exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith [(hz j).1]) (hz j).2) (pow_nonneg hγ0 j)) hs (hsc _)
  have hhi : Real.log β / (1 - γ) ≤ ∑' j, γ ^ j * Real.log (z j) := by
    rw [← ir_tsum_const hγ0 hγ1]
    exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
      (Real.log_le_log hβ (hz j).1) (pow_nonneg hγ0 j)) (hsc _) hs
  have hA := ir_A_pos hα0 hα1
  refine ⟨?_, ?_, Real.rpow_pos_of_pos (by positivity) _,
    Real.rpow_lt_one hA.le (ir_A_lt_one hα0) (by
      have : 0 < 1 - γ := by linarith
      positivity)⟩
  · rw [← ir_cons_xbar hα0 hα1 hβ hγ0 hγ1 hxb]
    unfold irCons
    rw [Real.exp_le_exp, ir_tsum_const hγ0 hγ1]
    linarith
  · rw [← ir_cons_beta hα0 hα1 hβ hγ0 hγ1]
    unfold irCons
    rw [Real.exp_le_exp, ir_tsum_const hγ0 hγ1]
    linarith

/-- LS, p. 1159: the one-period return (27.6.13) is maximised at `c = 1`: for `c ≥ 0`,
`c^γ/γ − c ≤ 1/γ − 1` (Bernoulli's inequality). -/
theorem ir_u_le_one {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) :
    irU γ c ≤ irU γ 1 := by
  unfold irU
  have h := rpow_one_add_le_one_add_mul_self (s := c - 1) (by linarith) hγ0.le hγ1
  rw [show 1 + (c - 1) = c by ring] at h
  rw [Real.one_rpow]
  have : c ^ γ / γ ≤ (1 + γ * (c - 1)) / γ := div_le_div_of_nonneg_right h hγ0.le
  rw [show (1 + γ * (c - 1)) / γ = 1 / γ + (c - 1) by field_simp] at this
  linarith

/-- LS, p. 1159: the return `c^γ/γ − c` is strictly increasing on `[0, 1]` (its derivative
`c^{γ−1} − 1` is positive on `(0, 1)`). -/
theorem ir_u_strictMonoOn {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictMonoOn (irU γ) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ (fun c hc => ?_)
  · exact (((Real.continuous_rpow_const hγ0.le).div_const γ).sub continuous_id).continuousOn
  · rw [interior_Icc] at hc
    have hd : HasDerivAt (irU γ) (γ * c ^ (γ - 1) / γ - 1) c :=
      ((Real.hasDerivAt_rpow_const (Or.inl hc.1.ne')).div_const γ).sub (hasDerivAt_id c)
    rw [hd.deriv]
    have : 1 < c ^ (γ - 1) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hc.1 hc.2 (by linarith)
    rw [mul_div_cancel_left₀ _ hγ0.ne']
    linarith

/-- LS, p. 1159: the return `c^γ/γ − c` is strictly concave on `[0, ∞)`. -/
theorem ir_u_strictConcave {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (irU γ) := by
  have h := (Real.strictConcaveOn_rpow hγ0 hγ1)
  have h2 : StrictConcaveOn ℝ (Set.Ici 0) fun c : ℝ => γ⁻¹ * c ^ γ := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := h.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have hg : 0 < γ⁻¹ := inv_pos.2 hγ0
    nlinarith [mul_lt_mul_of_pos_left this hg]
  have h3 : ConcaveOn ℝ (Set.Ici 0) fun c : ℝ => -c := by
    exact (convexOn_id (𝕜 := ℝ) (convex_Ici (0 : ℝ))).neg
  have := h2.add_concaveOn h3
  convert this using 1
  funext c
  unfold irU
  simp only [Pi.add_apply]
  ring

/-- LS, §27.6.3, p. 1159, the Ramsey plan. For any money growth `x_t ∈ [β, x̄]`, equilibrium
consumption `c_t = irCons(x_{t+1}, …)` has `u(c_t) ≤ u(c̄)`, so welfare
`∑ βᵗu(c_t) ≤ u(c̄)/(1 − β)`; `x_{t+1} = β` for `t ≥ 0` (any `x_0`) gives `c_t = c̄` and attains
the bound. -/
theorem ir_ramsey {α β γ xbar : ℝ} {x : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hx : ∀ t, β ≤ x t ∧ x t ≤ xbar) :
    (∀ t, irU γ (irCons α β γ (fun j => x (t + 1 + j))) ≤ irU γ (irCbar α γ)) ∧
      ∑' t, β ^ t * irU γ (irCons α β γ (fun j => x (t + 1 + j))) ≤
        irU γ (irCbar α γ) / (1 - β) ∧
      ((∀ t, x (t + 1) = β) → (∀ t, irCons α β γ (fun j => x (t + 1 + j)) = irCbar α γ) ∧
        ∑' t, β ^ t * irU γ (irCons α β γ (fun j => x (t + 1 + j))) =
          irU γ (irCbar α γ) / (1 - β)) := by
  have hb : ∀ t, irClo α β γ xbar ≤ irCons α β γ (fun j => x (t + 1 + j)) ∧
      irCons α β γ (fun j => x (t + 1 + j)) ≤ irCbar α γ ∧ 0 < irClo α β γ xbar ∧
      irCbar α γ < 1 := fun t => eq_27_6_12 hα0 hα1 hβ hγ0.le hγ1 (fun j => hx _)
  have hle : ∀ t, irU γ (irCons α β γ (fun j => x (t + 1 + j))) ≤ irU γ (irCbar α γ) := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hb t
    exact (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ h2
  have hbd : ∀ t, |irU γ (irCons α β γ (fun j => x (t + 1 + j)))| ≤ 1 / γ + 1 := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hb t
    set c := irCons α β γ (fun j => x (t + 1 + j))
    have hc0 : 0 ≤ c := by linarith
    have hc1 : c ≤ 1 := by linarith
    have hp : c ^ γ ≤ 1 := Real.rpow_le_one hc0 hc1 hγ0.le
    have hp0 : 0 ≤ c ^ γ := Real.rpow_nonneg hc0 _
    unfold irU
    rw [abs_le]
    have : c ^ γ / γ ≤ 1 / γ := div_le_div_of_nonneg_right hp hγ0.le
    have : 0 ≤ c ^ γ / γ := div_nonneg hp0 hγ0.le
    constructor <;> linarith
  have hsum : Summable fun t => β ^ t * irU γ (irCons α β γ (fun j => x (t + 1 + j))) := by
    refine ((summable_geometric_of_lt_one hβ.le hβ1).mul_left (1 / γ + 1)).of_norm_bounded
      (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ.le t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd t) (pow_nonneg hβ.le t)
  have hgeo : ∑' t : ℕ, β ^ t * irU γ (irCbar α γ) = irU γ (irCbar α γ) / (1 - β) :=
    ir_tsum_const hβ.le hβ1
  refine ⟨hle, ?_, fun hF => ?_⟩
  · rw [← hgeo]
    exact Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hle t)
      (pow_nonneg hβ.le t)) hsum ((summable_geometric_of_lt_one hβ.le hβ1).mul_right _)
  · have hc : ∀ t, irCons α β γ (fun j => x (t + 1 + j)) = irCbar α γ := by
      intro t
      have : (fun j => x (t + 1 + j)) = fun _ => β := by
        funext j; rw [show t + 1 + j = (t + j) + 1 by ring, hF]
      rw [this, ir_cons_beta hα0 hα1 hβ hγ0.le hγ1]
    refine ⟨hc, ?_⟩
    simp_rw [hc]
    exact hgeo

/-- LS, (27.6.14), p. 1159: with real wage `ŵ = 1`, (27.6.8) gives `λ = (1 + α)/(1 − α)`, and
(27.6.7a) gives `c^{γ−1} = μ + (1 + α)/(1 − α) > 1` for `μ ≥ 0`: the monopoly markup keeps the
marginal utility of consumption above that of leisure (`= 1`). -/
theorem eq_27_6_14 {α γ c μ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ)
    (h7a : c ^ (γ - 1) - μ - lam = 0) (h8 : 1 = (1 + α) / (1 - α) * lam⁻¹) :
    c ^ (γ - 1) = μ + (1 + α) / (1 - α) ∧ 1 < μ + (1 + α) / (1 - α) := by
  have h1 : 1 - α ≠ 0 := by linarith
  have hl : lam = (1 + α) / (1 - α) := by
    have hlam : lam ≠ 0 := by rintro rfl; simp at h8
    field_simp at h8 ⊢; linarith
  refine ⟨by rw [← hl]; linarith, ?_⟩
  have : 1 < (1 + α) / (1 - α) := by rw [one_lt_div (by linarith)]; linarith
  linarith

/-- LS, p. 1159: the Ramsey consumption converges to the first best as households' market power
vanishes: `c̄ = ((1 − α)/(1 + α))^{1/(1−γ)} → 1` as `α → 0`. -/
theorem ir_cbar_tendsto (γ : ℝ) : Tendsto (fun α => irCbar α γ) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fun α : ℝ => ((1 - α) / (1 + α)) ^ (1 / (1 - γ))) 0 := by
    refine ContinuousAt.rpow_const ?_ (Or.inl (by norm_num))
    exact (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
      (by norm_num)
  have := h.tendsto
  simpa [irCbar] using this

/-- LS, p. 1160, the Ramsey plan with a preset wage `w_0 > 0`: choosing `x_0 = w_0/M_0` gives
`M_1 = w_0`, the price `p_0 = w_0` and `c_0 = M_1/p_0 = 1`, the first best, which maximises the
return (27.6.13). -/
theorem ir_preset_wage {γ w0 M0 : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hw : 0 < w0) (hM : 0 < M0) :
    w0 / M0 * M0 = w0 ∧ w0 / M0 * M0 / w0 = 1 ∧ ∀ c, 0 ≤ c → irU γ c ≤ irU γ 1 := by
  refine ⟨by field_simp, by field_simp, fun c hc => ir_u_le_one hγ0 hγ1 hc⟩

end LS.FiscalMonetaryInflation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Credibility of the Friedman rule (LS §27.6.4, pp. 1160–1163)

Ljungqvist and Sargent (LS), §27.6.4. The strategic setting is that of LS Chapter 24, imported
from `LSCredibleGovernmentI` (built on Miao's `DynamicGames`): a profile
`σ : CGProfile W X` maps the history of (scaled wage, money growth) pairs to the current pair
`(w̃_t, x_t)`, with `X = [β, x̄]` and `W = [β/c̄, x̄/c]` (the wages compatible with some
perfect-foresight equilibrium). Period-`t` consumption is `c_t = x_t/w̃_t` (27.6.15) and the
government's return is `r(w̃, x) = u(x/w̃)`, `u(c) = c^γ/γ − c` (27.6.13).

* The SPE of §27.6.4 (`crIsSPE`): (1) after every history the wage is a perfect-foresight
  (monopolistically competitive) equilibrium given the money growth the profile prescribes from
  then on, i.e. `x_t/w̃_t = irCons(x_{t+1}, x_{t+2}, …)` (27.6.11); (2) no one-period deviation
  `η ∈ X` improves the government's value, `LS.CredibleGovernmentI.ls_IsSPE` (LS Definition 6).
* `σ̂` (maximal money growth `x̄` and wage `x̄/c` after every history) is an SPE with value
  `u(c)` (`cr_hat_isSPE`, `cr_hat_value`), and it is the worst SPE: every SPE has value at least
  `u(c)` (`cr_hat_worst`).
* The Friedman rule with reversion to `σ̂` (`crFR`, the trigger strategy of LS (24.7.1)) is an
  SPE iff the one-shot deviation condition holds (`cr_credible_iff`). When a surprise can raise
  output to its efficient level (`x̄c̄ ≥ β`) this is exactly (27.6.16) (`eq_27_6_16`,
  `cr_16_form`). Without that hypothesis (27.6.16) is still sufficient (`cr_16_sufficient`) but
  not necessary (`cr_eq_27_6_16_not_necessary`, with `α = 1/3`, `γ = 1/2`, `β = 1/2`,
  `x̄ = 3/4`).
* Comparative statics: `c` is strictly decreasing in `x̄` (`cr_clo_strictAnti`), so credibility at
  `x̄` implies credibility at every larger `x̄` (`cr_more_credible_xbar`); as `x̄ → ∞`, `c → 0`
  and the condition tends to `u(c̄) ≥ (1 − β)u(1)` (`cr_clo_tendsto`, `cr_rhs_tendsto`), which
  is the book's display (`cr_limit_display`); it holds for `β` close to `1`
  (`cr_limit_large_beta`) and for `α` close to `0` (`cr_limit_small_alpha`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology Miao.DynamicGames LS.CredibleGovernmentI

/-- The set of scaled wages `W = [β/c̄, x̄/c]`. -/
abbrev crWset (α β γ xbar : ℝ) : Set ℝ := Set.Icc (β / irCbar α γ) (xbar / irClo α β γ xbar)

/-- The government's return `r(w̃, η) = u(η/w̃)`, with consumption `c = η/w̃` from (27.6.15). -/
noncomputable def crR (γ : ℝ) {s t : Set ℝ} (w : ↥s) (η : ↥t) : ℝ := irU γ ((η : ℝ) / (w : ℝ))

/-- The subgame perfect equilibrium of LS §27.6.4, p. 1161: (1) after every history, the wage
is a perfect-foresight equilibrium given the prescribed money growth path, and (2) the
government cannot gain from a one-period deviation (LS Definition 6, `ls_IsSPE`). -/
def crIsSPE (α β γ xbar : ℝ) (σ : CGProfile ↥(crWset α β γ xbar) ↥(Set.Icc β xbar)) : Prop :=
  (∀ h, ((σ h).2 : ℝ) / ((σ h).1 : ℝ) =
      irCons α β γ (fun j => ((cg_path (cg_cont σ (h ++ [σ h])) j).2 : ℝ))) ∧
    ls_IsSPE β (crR γ) Set.univ σ

/-- `β/c̄ ≤ x̄/c`, so the wage set `W` is nonempty. -/
theorem cr_W_le {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hβx : β ≤ xbar) : β / irCbar α γ ≤ xbar / irClo α β γ xbar := by
  have h := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0 hγ1 (fun _ => ⟨hβx, le_rfl⟩)
  obtain ⟨h1, h2, h3, _⟩ := h
  exact div_le_div₀ (by linarith) hβx h3 (h1.trans h2)

/-- The return is bounded: `|u(η/w̃)| ≤ (1 + C)/γ + C` with `C = x̄c̄/β`. -/
theorem cr_bound {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (w : ↥(crWset α β γ xbar)) (η : ↥(Set.Icc β xbar)) :
    |crR γ w η| ≤ (1 + xbar * irCbar α γ / β) / γ + xbar * irCbar α γ / β := by
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos (ir_A_pos hα0 hα1) _
  have hw : β / irCbar α γ ≤ (w : ℝ) := w.2.1
  have hw0 : 0 < (w : ℝ) := lt_of_lt_of_le (div_pos hβ hcb) hw
  have hη0 : 0 < (η : ℝ) := lt_of_lt_of_le hβ η.2.1
  set c := (η : ℝ) / (w : ℝ)
  have hc0 : 0 ≤ c := (div_pos hη0 hw0).le
  have hcC : c ≤ xbar * irCbar α γ / β := by
    have h1 : (η : ℝ) / (w : ℝ) ≤ xbar / (β / irCbar α γ) :=
      div_le_div₀ (by linarith [η.2.1, η.2.2]) η.2.2 (div_pos hβ hcb) hw
    rw [div_div_eq_mul_div] at h1
    exact h1
  have hp : c ^ γ ≤ 1 + c := by
    rcases le_total c 1 with h | h
    · have := Real.rpow_le_one hc0 h hγ0.le; linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hγ1.le; rw [Real.rpow_one] at this; linarith
  have hp0 : 0 ≤ c ^ γ := Real.rpow_nonneg hc0 _
  unfold crR irU
  rw [abs_le]
  have h1 : c ^ γ / γ ≤ (1 + c) / γ := div_le_div_of_nonneg_right hp hγ0.le
  have h2 : (1 + c) / γ ≤ (1 + xbar * irCbar α γ / β) / γ :=
    div_le_div_of_nonneg_right (by linarith) hγ0.le
  have h3 : 0 ≤ c ^ γ / γ := div_nonneg hp0 hγ0.le
  have h4 : 0 ≤ (1 + c) / γ := div_nonneg (by linarith) hγ0.le
  constructor <;> linarith

/-- The path of a constant profile is constant. -/
theorem cr_path_const {X Y : Type*} (q : X × Y) (j : ℕ) : cg_path (fun _ => q) j = q := by
  induction j with
  | zero => rfl
  | succ n ih => exact ih

/-- The continuation of the trigger strategy (24.7.1) after any history is the trigger strategy
itself or the reversion profile. -/
theorem cr_trigger_cont {X Y : Type*} (xt : X) (yt : Y) (xN : X) (yN : Y) (h : List (X × Y)) :
    cg_cont (rep_trigger xt yt xN yN) h = rep_trigger xt yt xN yN ∨
      cg_cont (rep_trigger xt yt xN yN) h = fun _ => (xN, yN) := by
  classical
  induction h with
  | nil => left; rfl
  | cons a h ih =>
    have e : cg_cont (rep_trigger xt yt xN yN) (a :: h) =
        cg_cont (cg_cont (rep_trigger xt yt xN yN) [a]) h := by
      rw [cg_cont_cont]; rfl
    rw [e, (eq_24_7_1 xt yt xN yN a).2]
    split_ifs
    · exact ih
    · right; rfl

/-- The trigger strategy's own path is `(x̃, ỹ)` in every period. -/
theorem cr_trigger_path {X Y : Type*} (xt : X) (yt : Y) (xN : X) (yN : Y) (j : ℕ) :
    cg_path (rep_trigger xt yt xN yN) j = (xt, yt) := by
  classical
  induction j with
  | zero => rfl
  | succ n ih =>
    have e : cg_path (rep_trigger xt yt xN yN) (n + 1) =
        cg_path (cg_cont (rep_trigger xt yt xN yN) [rep_trigger xt yt xN yN []]) n := rfl
    rw [e, (eq_24_7_1 xt yt xN yN _).2]
    have : rep_trigger xt yt xN yN [] = (xt, yt) := (eq_24_7_1 xt yt xN yN (xt, yt)).1
    simp only [this, ↓reduceIte]
    exact ih

/-- The maximal wage `x̄/c ∈ W`. -/
noncomputable def crWhat {α β γ xbar : ℝ} (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    ↥(crWset α β γ xbar) := ⟨xbar / irClo α β γ xbar, hW, le_rfl⟩

/-- The Friedman-rule wage `β/c̄ ∈ W`. -/
noncomputable def crWFR {α β γ xbar : ℝ} (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    ↥(crWset α β γ xbar) := ⟨β / irCbar α γ, le_rfl, hW⟩

/-- The strategy profile `σ̂` of p. 1161: `σ̂ʰ = x̄/c`, `σ̂ᵍ = x̄` after every history. -/
noncomputable def crHat {α β γ xbar : ℝ} (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar)
    (hβx : β ≤ xbar) : CGProfile ↥(crWset α β γ xbar) ↥(Set.Icc β xbar) :=
  fun _ => (crWhat hW, ⟨xbar, hβx, le_rfl⟩)

/-- The Friedman rule supported by reversion to `σ̂`: play `(β/c̄, β)` while it has always been
played, and `σ̂` after any deviation. -/
noncomputable def crFR {α β γ xbar : ℝ} (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar)
    (hβx : β ≤ xbar) : CGProfile ↥(crWset α β γ xbar) ↥(Set.Icc β xbar) :=
  rep_trigger (crWFR hW) ⟨β, le_rfl, hβx⟩ (crWhat hW) ⟨xbar, hβx, le_rfl⟩

/-- Under `σ̂`, consumption is `x̄/(x̄/c) = c`; under the Friedman rule it is `β/(β/c̄) = c̄`. -/
theorem cr_cons_values {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβx : β ≤ xbar) :
    xbar / (xbar / irClo α β γ xbar) = irClo α β γ xbar ∧ β / (β / irCbar α γ) = irCbar α γ := by
  have h := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0 hγ1 (fun _ => ⟨hβx, le_rfl⟩)
  have hcb : 0 < irCbar α γ := lt_of_lt_of_le h.2.2.1 (h.1.trans h.2.1)
  have hxb : 0 < xbar := by linarith
  exact ⟨by field_simp [h.2.2.1.ne'], by field_simp⟩

/-- `(x̄/c, x̄)` is a static best response: `u(ηc/x̄) ≤ u(c)` for `η ∈ [β, x̄]`. -/
theorem cr_hat_nash {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hβx : β ≤ xbar) (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    cg_IsNash Set.univ (crR γ) (crWhat hW) (⟨xbar, hβx, le_rfl⟩ : ↥(Set.Icc β xbar)) := by
  refine ⟨Set.mem_univ _, fun η => ?_⟩
  have h := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0.le hγ1 (fun _ => ⟨hβx, le_rfl⟩)
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hxb : 0 < xbar := by linarith
  unfold crR crWhat
  simp only
  have e : (η : ℝ) / (xbar / irClo α β γ xbar) = (η : ℝ) / xbar * irClo α β γ xbar := by
    field_simp
  rw [e, (cr_cons_values hα0 hα1 hβ hγ0.le hγ1 hβx).1]
  have hη : (η : ℝ) / xbar ≤ 1 := (div_le_one hxb).2 η.2.2
  have hη0 : 0 ≤ (η : ℝ) / xbar := div_nonneg (by linarith [η.2.1]) hxb.le
  refine (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨by positivity, ?_⟩ ⟨h3.le, by linarith⟩ ?_
  · nlinarith
  · nlinarith

/-- LS, p. 1162: `σ̂` is a subgame perfect equilibrium. Requirement (1) holds because
consumption `x̄/(x̄/c) = c` is the perfect-foresight consumption under permanent money growth
`x̄`; requirement (2) because the continuation is `σ̂` whatever happens and
`u(cη/x̄) ≤ u(c)`. -/
theorem cr_hat_isSPE {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) : crIsSPE α β γ xbar (crHat hW hβx) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hz : (fun j => ((cg_path (cg_cont (crHat hW hβx) (h ++ [crHat hW hβx h])) j).2 : ℝ)) =
        fun _ => xbar := by
      funext j
      have : cg_cont (crHat hW hβx) (h ++ [crHat hW hβx h]) = crHat hW hβx := rfl
      rw [this]
      unfold crHat
      rw [cr_path_const]
    rw [hz, ir_cons_xbar hα0 hα1 hβ hγ0.le hγ1 (by linarith)]
    exact (cr_cons_values hα0 hα1 hβ hγ0.le hγ1 hβx).1
  · exact (rep_nash_repetition hβ.le hβ1 (fun w η => cr_bound hα0 hα1 hβ hγ0 hγ1 w η)
      (cr_hat_nash hα0 hα1 hβ hγ0 hγ1 hβx hW)).1

/-- LS, p. 1162: the value of `σ̂` is `u(c)`. -/
theorem cr_hat_value {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    cg_U β (crR γ) (crHat hW hβx) = irU γ (irClo α β γ xbar) := by
  unfold crHat
  rw [cg_U_const hβ.le hβ1]
  unfold crR crWhat
  simp only
  rw [(cr_cons_values hα0 hα1 hβ hγ0.le hγ1 hβx).1]

/-- LS, p. 1162: `σ̂` is the worst SPE. In every SPE, each period's consumption is a
perfect-foresight consumption, hence at least `c` (27.6.12), so every SPE has value at least
`u(c)`, the value of `σ̂`. -/
theorem cr_hat_worst {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {σ : CGProfile ↥(crWset α β γ xbar) ↥(Set.Icc β xbar)}
    (hσ : crIsSPE α β γ xbar σ) : irU γ (irClo α β γ xbar) ≤ cg_U β (crR γ) σ := by
  have hr : ∀ h, irU γ (irClo α β γ xbar) ≤ crR γ (σ h).1 (σ h).2 := by
    intro h
    have hb := eq_27_6_12 (xbar := xbar) (z := fun j => ((cg_path (cg_cont σ (h ++ [σ h])) j).2
      : ℝ)) hα0 hα1 hβ hγ0.le hγ1 (fun j => ⟨(cg_path (cg_cont σ (h ++ [σ h])) j).2.2.1,
        (cg_path (cg_cont σ (h ++ [σ h])) j).2.2.2⟩)
    obtain ⟨h1, h2, h3, h4⟩ := hb
    unfold crR
    rw [hσ.1 h]
    exact (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨h3.le, by linarith⟩
      ⟨by linarith, by linarith⟩ h1
  unfold cg_U
  refine cg_le_pathValue hβ.le hβ1 (fun w η => cr_bound hα0 hα1 hβ hγ0 hγ1 w η) (fun t => ?_)
  rw [cg_path_spec σ t]
  exact hr _

/-- LS, §27.6.4, pp. 1162–1163: the Friedman rule with reversion to `σ̂` is an SPE iff no
one-period surprise pays: `(1 − β)u(ηc̄/β) + βu(c) ≤ u(c̄)` for every `η ∈ [β, x̄]`. -/
theorem cr_credible_iff {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    crIsSPE α β γ xbar (crFR hW hβx) ↔ ∀ η : ℝ, β ≤ η → η ≤ xbar →
      (1 - β) * irU γ (η * irCbar α γ / β) + β * irU γ (irClo α β γ xbar) ≤
        irU γ (irCbar α γ) := by
  have hM := fun (w : ↥(crWset α β γ xbar)) (η : ↥(Set.Icc β xbar)) =>
    cr_bound hα0 hα1 hβ hγ0 hγ1 w η
  have hN := cr_hat_nash hα0 hα1 hβ hγ0 hγ1 hβx hW
  have hcv := cr_cons_values hα0 hα1 hβ hγ0.le hγ1 hβx
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos (ir_A_pos hα0 hα1) _
  have hrFR : ∀ η : ↥(Set.Icc β xbar), crR γ (crWFR hW) η = irU γ ((η : ℝ) * irCbar α γ / β) := by
    intro η; unfold crR crWFR; simp only; congr 1; field_simp
  have hrβ : crR γ (crWFR hW) (⟨β, le_rfl, hβx⟩ : ↥(Set.Icc β xbar)) = irU γ (irCbar α γ) := by
    unfold crR crWFR; simp only; rw [hcv.2]
  have hrN : crR γ (crWhat hW) (⟨xbar, hβx, le_rfl⟩ : ↥(Set.Icc β xbar)) =
      irU γ (irClo α β γ xbar) := by
    unfold crR crWhat; simp only; rw [hcv.1]
  obtain ⟨_, hsuff, hnec⟩ := eq_24_7_2 hβ.le hβ1 hM (C := Set.univ) (Set.mem_univ
    ((crWFR hW, (⟨β, le_rfl, hβx⟩ : ↥(Set.Icc β xbar))))) hN
  constructor
  · intro hspe η hη1 hη2
    by_cases he : η = β
    · rw [he, show β * irCbar α γ / β = irCbar α γ by field_simp]
      have h := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0.le hγ1 (fun _ => ⟨hβx, le_rfl⟩)
      have : irU γ (irClo α β γ xbar) ≤ irU γ (irCbar α γ) :=
        (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨h.2.2.1.le, by linarith [h.1, h.2.1]⟩
          ⟨hcb.le, h.2.2.2.le⟩ (h.1.trans h.2.1)
      nlinarith
    · have := hnec hspe.2 ⟨η, hη1, hη2⟩ (fun h => he (congrArg Subtype.val h))
      rw [hrFR, hrβ, hrN] at this
      exact this
  · intro hIC
    refine ⟨fun h => ?_, hsuff (fun η => ?_)⟩
    · rcases cr_trigger_cont (crWFR hW) (⟨β, le_rfl, hβx⟩ : ↥(Set.Icc β xbar)) (crWhat hW)
        ⟨xbar, hβx, le_rfl⟩ h with hc | hc
      · have hh : crFR hW hβx h = (crWFR hW, ⟨β, le_rfl, hβx⟩) := by
          have := congrFun hc []
          simp only [cg_cont, List.append_nil] at this
          rw [crFR, this]; rfl
        have hf : cg_cont (crFR hW hβx) (h ++ [crFR hW hβx h]) = crFR hW hβx := by
          rw [hh, ← cg_cont_cont]
          unfold crFR
          rw [hc, (eq_24_7_1 _ _ _ _ _).2]
          simp only [↓reduceIte]
        rw [hf, hh]
        have hz : (fun j => ((cg_path (crFR hW hβx) j).2 : ℝ)) = fun _ => β := by
          funext j; unfold crFR; rw [cr_trigger_path]
        rw [hz, ir_cons_beta hα0 hα1 hβ hγ0.le hγ1]
        exact hcv.2
      · have hh : crFR hW hβx h = (crWhat hW, ⟨xbar, hβx, le_rfl⟩) := by
          have := congrFun hc []
          simp only [cg_cont, List.append_nil] at this
          rw [crFR, this]
        have hf : cg_cont (crFR hW hβx) (h ++ [crFR hW hβx h]) =
            fun _ => (crWhat hW, ⟨xbar, hβx, le_rfl⟩) := by
          rw [hh, ← cg_cont_cont]
          unfold crFR
          rw [hc]
          rfl
        rw [hf, hh]
        have hz : (fun j => ((cg_path (fun _ => ((crWhat hW, ⟨xbar, hβx, le_rfl⟩) :
            ↥(crWset α β γ xbar) × ↥(Set.Icc β xbar))) j).2 : ℝ)) = fun _ => xbar := by
          funext j; rw [cr_path_const]
        rw [hz, ir_cons_xbar hα0 hα1 hβ hγ0.le hγ1 (by linarith)]
        exact hcv.1
    · rw [hrFR, hrβ, hrN]
      exact hIC η η.2.1 η.2.2

/-- LS, (27.6.16), p. 1162: the book's form `u(c̄)/(1 − β) ≥ u(1) + βu(c)/(1 − β)` is
`(1 − β)u(1) + βu(c) ≤ u(c̄)`. -/
theorem cr_16_form {β u1 uc ucb : ℝ} (hβ1 : β < 1) :
    (1 - β) * u1 + β * uc ≤ ucb ↔ u1 + β * uc / (1 - β) ≤ ucb / (1 - β) := by
  have h : 0 < 1 - β := by linarith
  have e : u1 + β * uc / (1 - β) = ((1 - β) * u1 + β * uc) / (1 - β) := by field_simp
  rw [e, div_le_div_iff_of_pos_right h]

/-- LS, (27.6.16), p. 1162: the Friedman rule is credible iff
`(c̄^γ/γ − c̄)/(1 − β) ≥ (1/γ − 1) + β(c^γ/γ − c)/(1 − β)`, when a surprise can raise output to
its efficient level, `x̄c̄ ≥ β` (then the best deviation is `η = β/c̄`, giving `c = 1`). -/
theorem eq_27_6_16 {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) (hdev : β ≤ xbar * irCbar α γ) :
    crIsSPE α β γ xbar (crFR hW hβx) ↔
      irU γ 1 + β * irU γ (irClo α β γ xbar) / (1 - β) ≤ irU γ (irCbar α γ) / (1 - β) := by
  rw [← cr_16_form hβ1, cr_credible_iff hα0 hα1 hβ hβ1 hγ0 hγ1 hβx hW]
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos (ir_A_pos hα0 hα1) _
  have hcb1 : irCbar α γ < 1 :=
    (eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0.le hγ1 (fun _ => ⟨hβx, le_rfl⟩)).2.2.2
  constructor
  · intro h
    have := h (β / irCbar α γ) ((le_div_iff₀ hcb).2 (by nlinarith))
      ((div_le_iff₀ hcb).2 (by linarith))
    have e : β / irCbar α γ * irCbar α γ / β = 1 := by field_simp
    rw [e] at this
    exact this
  · intro h η hη1 _
    have hu := ir_u_le_one hγ0 hγ1.le (c := η * irCbar α γ / β)
      (div_nonneg (mul_nonneg (by linarith) hcb.le) hβ.le)
    nlinarith

/-- LS, (27.6.16): for any `x̄`, (27.6.16) is sufficient for the Friedman rule to be credible. -/
theorem cr_16_sufficient {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar)
    (h16 : (1 - β) * irU γ 1 + β * irU γ (irClo α β γ xbar) ≤ irU γ (irCbar α γ)) :
    crIsSPE α β γ xbar (crFR hW hβx) := by
  rw [cr_credible_iff hα0 hα1 hβ hβ1 hγ0 hγ1 hβx hW]
  intro η hη1 _
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos (ir_A_pos hα0 hα1) _
  have hu := ir_u_le_one hγ0 hγ1.le (c := η * irCbar α γ / β)
    (div_nonneg (mul_nonneg (by linarith) hcb.le) hβ.le)
  nlinarith

/-- LS, p. 1162: "the Friedman rule is credible if and only if (27.6.16) holds" fails without
`x̄c̄ ≥ β`. With `α = 1/3`, `γ = 1/2`, `β = 1/2`, `x̄ = 3/4`: `c̄ = 1/4`, `c = 1/9`, the largest
surprise only raises consumption to `3/8`, the Friedman rule is credible, yet (27.6.16) fails
(`(1 − β)u(1) + βu(c) = 7/9 > 3/4 = u(c̄)`). -/
theorem cr_eq_27_6_16_not_necessary :
    ∃ (hW : (1 / 2 : ℝ) / irCbar (1 / 3) (1 / 2) ≤
        (3 / 4) / irClo (1 / 3) (1 / 2) (1 / 2) (3 / 4)) (hβx : (1 / 2 : ℝ) ≤ 3 / 4),
      crIsSPE (1 / 3) (1 / 2) (1 / 2) (3 / 4) (crFR hW hβx) ∧
      ¬ ((1 - 1 / 2) * irU (1 / 2) 1 + 1 / 2 * irU (1 / 2) (irClo (1 / 3) (1 / 2) (1 / 2) (3 / 4))
        ≤ irU (1 / 2) (irCbar (1 / 3) (1 / 2))) := by
  have hcb : irCbar (1 / 3) (1 / 2) = 1 / 4 := by
    unfold irCbar
    rw [show (1 : ℝ) / (1 - 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcl : irClo (1 / 3) (1 / 2) (1 / 2) (3 / 4) = 1 / 9 := by
    unfold irClo
    rw [show (1 : ℝ) / (1 - 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hu : ∀ c : ℝ, 0 ≤ c → irU (1 / 2) c = 2 * Real.sqrt c - c := by
    intro c _
    unfold irU
    rw [Real.sqrt_eq_rpow]
    ring
  have hW : (1 / 2 : ℝ) / irCbar (1 / 3) (1 / 2) ≤
      (3 / 4) / irClo (1 / 3) (1 / 2) (1 / 2) (3 / 4) :=
    cr_W_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hW, by norm_num, ?_, ?_⟩
  · rw [cr_credible_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hW]
    intro η hη1 hη2
    rw [hcb, hcl]
    have hle : irU (1 / 2) (η * (1 / 4) / (1 / 2)) ≤ irU (1 / 2) (3 / 8) :=
      (ir_u_strictMonoOn (by norm_num) (by norm_num)).monotoneOn ⟨by nlinarith, by nlinarith⟩
        ⟨by norm_num, by norm_num⟩ (by nlinarith)
    rw [hu (3 / 8) (by norm_num)] at hle
    rw [hu (1 / 9) (by norm_num), hu (1 / 4) (by norm_num)]
    have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt (1 / 9) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h38 : Real.sqrt (3 / 8) ≤ 95 / 144 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h4, h9]
    nlinarith
  · rw [hcb, hcl, hu 1 (by norm_num), hu (1 / 9) (by norm_num), hu (1 / 4) (by norm_num),
      Real.sqrt_one]
    have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt (1 / 9) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, h9]
    norm_num

/-- LS, p. 1162: `c` depends negatively on `x̄`: it is strictly decreasing on `(0, ∞)`. -/
theorem cr_clo_strictAnti {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ1 : γ < 1) : StrictAntiOn (irClo α β γ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold irClo
  have hA := ir_A_pos hα0 hα1
  refine Real.rpow_lt_rpow (mul_nonneg (div_nonneg hβ.le (le_of_lt hy)) hA.le) ?_ (by
    have : 0 < 1 - γ := by linarith
    positivity)
  have : β / y < β / x := div_lt_div_of_pos_left hβ hx hxy
  nlinarith

/-- LS, p. 1162: a higher `x̄` is a larger penalty for deviating. If (27.6.16) holds at `x̄` it
holds at every `x̄' ≥ x̄`; with `x̄c̄ ≥ β`, the Friedman rule is then credible at `x̄'`. -/
theorem cr_more_credible_xbar {α β γ xbar xbar' : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar) (hxx : xbar ≤ xbar')
    (h16 : (1 - β) * irU γ 1 + β * irU γ (irClo α β γ xbar) ≤ irU γ (irCbar α γ)) :
    (1 - β) * irU γ 1 + β * irU γ (irClo α β γ xbar') ≤ irU γ (irCbar α γ) := by
  have hb := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0.le hγ1 (fun _ => ⟨hβx, le_rfl⟩)
  have hb' := eq_27_6_12 (z := fun _ => xbar') hα0 hα1 hβ hγ0.le hγ1
    (fun _ => ⟨hβx.trans hxx, le_rfl⟩)
  have hle : irClo α β γ xbar' ≤ irClo α β γ xbar :=
    (cr_clo_strictAnti hα0 hα1 hβ hγ1).antitoneOn (Set.mem_Ioi.2 (by linarith))
      (Set.mem_Ioi.2 (by linarith)) hxx
  have hu : irU γ (irClo α β γ xbar') ≤ irU γ (irClo α β γ xbar) :=
    (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨hb'.2.2.1.le, by linarith [hb'.1, hb'.2.1]⟩
      ⟨hb.2.2.1.le, by linarith [hb.1, hb.2.1]⟩ hle
  nlinarith

/-- LS, p. 1162: as `x̄ → ∞`, `c → 0`. -/
theorem cr_clo_tendsto {α β γ : ℝ} (hγ1 : γ < 1) :
    Tendsto (fun xbar => irClo α β γ xbar) atTop (𝓝 0) := by
  have hq : 0 < 1 / (1 - γ) := by
    have : 0 < 1 - γ := by linarith
    positivity
  have hb : Tendsto (fun xbar : ℝ => β / xbar * ((1 - α) / (1 + α))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := β)).div_atTop tendsto_id
    simpa using this.mul_const ((1 - α) / (1 + α))
  have hc : ContinuousAt (fun b : ℝ => b ^ (1 / (1 - γ))) 0 :=
    Real.continuousAt_rpow_const 0 _ (Or.inr hq.le)
  have := hc.tendsto.comp hb
  rw [Real.zero_rpow hq.ne'] at this
  exact this

/-- LS, p. 1162: as `x̄ → ∞` the right side of (27.6.16) tends to `(1 − β)u(1)`. -/
theorem cr_rhs_tendsto {α β γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun xbar => (1 - β) * irU γ 1 + β * irU γ (irClo α β γ xbar)) atTop
      (𝓝 ((1 - β) * irU γ 1)) := by
  have hu : ContinuousAt (irU γ) 0 :=
    (((Real.continuous_rpow_const hγ0.le).div_const γ).sub continuous_id).continuousAt
  have h := hu.tendsto.comp (cr_clo_tendsto (α := α) (β := β) hγ1)
  have h0 : irU γ 0 = 0 := by unfold irU; rw [Real.zero_rpow hγ0.ne']; ring
  rw [h0] at h
  have := (h.const_mul β).const_add ((1 - β) * irU γ 1)
  simpa using this

/-- LS, p. 1162: the limiting condition is the book's display,
`u(c̄) = ((1 − α)/(1 + α))^{γ/(1−γ)}(1/γ − (1 − α)/(1 + α))`, and `u(1) = 1/γ − 1`. -/
theorem cr_limit_display {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ1 : γ < 1) :
    irU γ (irCbar α γ) = ((1 - α) / (1 + α)) ^ (γ / (1 - γ)) * (1 / γ - (1 - α) / (1 + α)) ∧
      irU γ 1 = 1 / γ - 1 := by
  have hA := ir_A_pos hα0 hα1
  have h1 : 1 - γ ≠ 0 := by linarith
  refine ⟨?_, by unfold irU; rw [Real.one_rpow]⟩
  unfold irU irCbar
  rw [← Real.rpow_mul hA.le]
  have e : ((1 - α) / (1 + α)) ^ (1 / (1 - γ)) =
      ((1 - α) / (1 + α)) ^ (γ / (1 - γ)) * ((1 - α) / (1 + α)) := by
    rw [← Real.rpow_add_one hA.ne']
    congr 1
    field_simp
    ring
  rw [e, show 1 / (1 - γ) * γ = γ / (1 - γ) by ring]
  ring

/-- `u(c) > 0` for `0 < c ≤ 1` (since `c^γ ≥ c` and `1/γ > 1`). -/
theorem cr_u_pos {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 < irU γ c := by
  unfold irU
  have h1 : c ≤ c ^ γ := by
    have := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 hγ1.le
    rwa [Real.rpow_one] at this
  have h2 : c ^ γ < c ^ γ / γ := by
    rw [lt_div_iff₀ hγ0]
    have : 0 < c ^ γ := Real.rpow_pos_of_pos hc0 _
    nlinarith
  linarith

/-- LS, pp. 1162–1163: the limiting condition `u(c̄) ≥ (1 − β)u(1)` holds for every `β` at least
`1 − u(c̄)/u(1) < 1` (`c̄` does not depend on `β`): the Friedman rule is sustained for patient
enough households. -/
theorem cr_limit_large_beta {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 - irU γ (irCbar α γ) / irU γ 1 < 1 ∧
      ∀ β, 1 - irU γ (irCbar α γ) / irU γ 1 ≤ β → (1 - β) * irU γ 1 ≤ irU γ (irCbar α γ) := by
  have hb := eq_27_6_12 (z := fun _ => 1) hα0 hα1 one_pos hγ0.le hγ1
    (fun _ => ⟨le_rfl, le_rfl⟩)
  have hcb : 0 < irCbar α γ := lt_of_lt_of_le hb.2.2.1 (hb.1.trans hb.2.1)
  have hu := cr_u_pos hγ0 hγ1 hcb hb.2.2.2.le
  have hu1 := cr_u_pos hγ0 hγ1 one_pos le_rfl
  refine ⟨by have := div_pos hu hu1; linarith, fun β hβ => ?_⟩
  have : irU γ (irCbar α γ) / irU γ 1 * irU γ 1 = irU γ (irCbar α γ) := by field_simp
  nlinarith

/-- LS, p. 1163: for every `β ∈ (0, 1)`, the limiting condition holds strictly for all `α` close
enough to `0`: households with little market power make the Friedman rule credible. -/
theorem cr_limit_small_alpha {β γ : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ α in 𝓝 0, (1 - β) * irU γ 1 < irU γ (irCbar α γ) := by
  have hu : ContinuousAt (irU γ) 1 :=
    (((Real.continuous_rpow_const hγ0.le).div_const γ).sub continuous_id).continuousAt
  have h := hu.tendsto.comp (ir_cbar_tendsto γ)
  have hu1 := cr_u_pos hγ0 hγ1 one_pos le_rfl
  have hlt : (1 - β) * irU γ 1 < irU γ 1 := by nlinarith
  exact h.eventually (lt_mem_nhds hlt)

end LS.FiscalMonetaryInflation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 27 (LS, pp. 1164–1170)

Ljungqvist and Sargent (LS), Exercises 27.1–27.8, analytic parts.

* 27.1: the budget constraint (1), the interest-component identity and `α_t` in (a), (b)
  (`exercise_27_1_budget`, `exercise_27_1_identity`, `exercise_27_1_a`, `exercise_27_1_b`).
* 27.2 (Brock): the equilibrium (`exBrockEq`, `exercise_27_2_a`); the stationary equilibrium
  exists iff `γ(y − g) > g − τ` and is unique (`exercise_27_2_b_exists`, `exercise_27_2_b_unique`);
  the difference equation `h_{t+1} = (h_t − γ(y − g))/β + (g − τ)` and its sufficiency
  (`exercise_27_2_c`, `exercise_27_2_c_converse`); its positive fixed point agrees with (b), and a
  continuum of nonstationary equilibria (`exercise_27_2_d`, `exercise_27_2_d_continuum`).
* 27.3 (α = 0 with a labour tax): the Euler equation with the combined wedge `(1 − τ_t)/x_{t+1}`
  (`exercise_27_3_euler`), the first best under the Friedman rule without taxes
  (`exercise_27_3_first_best`), and policy invariance when purchases are paid with new money
  (`exercise_27_3_invariance`).
* 27.4 (Manuelli): the reduced form `A^{1−α}c^κ h^{1−α}` (`exercise_27_4_a_utility`), the money
  demand and its slope in `i` (`exercise_27_4_a_mrs`, `exercise_27_4_a`); `R = 1/β`
  (`exercise_27_4_b`); seigniorage, its supremum and the inflation effect of deficits
  (`exercise_27_4_c_seigniorage`, `exercise_27_4_c_sup`, `exercise_27_4_c_root`,
  `exercise_27_4_c_inflation`); open market operations (`exercise_27_4_d`, `exercise_27_4_e`).
* 27.5: a bond sale raises `p_0` iff the elasticity of money demand with respect to `R_m`
  exceeds `R_m/(R − R_m) = 1/i` (`exercise_27_5`).
* 27.6 (dollarization): the compensation and the tax increase (`exercise_27_6_a`,
  `exercise_27_6_b`).
* 27.7 (currency boards): the budget, income, foreign inflation and devaluation
  (`exercise_27_7_budget`, `exercise_27_7_a`, `exercise_27_7_b_inflation`, `exercise_27_7_b_tax`,
  `exercise_27_7_b_inelastic`, `exercise_27_7_c`).
* 27.8 (growth): money demand grows with the economy, the real rate depends on growth, and a
  constant price level yields seigniorage (`exercise_27_8_a`, `exercise_27_8_b_lambda`,
  `exercise_27_8_b`, `exercise_27_8_c`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology

/-! ### Exercise 27.1 -/

/-- LS, Exercise 27.1, equation (1), p. 1164: the government budget constraint
`g_t + b_t = τ_t + b_{t+1}/R_t + (M_{t+1} − M_t)/p_t` reads
`g_t − τ_t + (b_t/R_{t−1})(R_{t−1} − 1) = b_{t+1}/R_t − b_t/R_{t−1} + M_{t+1}/p_t − M_t/p_t`. -/
theorem exercise_27_1_budget {g τ b b1 R R0 M0 M1 p : ℝ} (hR0 : R0 ≠ 0) :
    g + b = τ + b1 / R + (M1 - M0) / p ↔
      g - τ + b / R0 * (R0 - 1) = b1 / R - b / R0 + M1 / p - M0 / p := by
  have e : b / R0 * (R0 - 1) = b - b / R0 := by field_simp
  rw [e, sub_div]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 27.1, p. 1164: `b_t(1 − 1/R_{t−1}) = α_t b_t(1 − p_{t−1}/(R_{t−1}p_t))` with
`α_t = (R_{t−1} − 1)/(R_{t−1} − p_{t−1}/p_t)`. -/
theorem exercise_27_1_identity {b R q : ℝ} (hR : R ≠ 0) (hRq : R - q ≠ 0) :
    b * (1 - 1 / R) = (R - 1) / (R - q) * (b * (1 - q / R)) := by
  field_simp

/-- LS, Exercise 27.1(a), p. 1165: with `R = 1.02` and zero net inflation (`p_{t−1}/p_t = 1`),
`α_t = 1`. -/
theorem exercise_27_1_a : ((1.02 : ℝ) - 1) / (1.02 - 1) = 1 := by norm_num

/-- LS, Exercise 27.1(b), p. 1165: with `b/y = 0.5`, `R = 1.02` and 100 percent net inflation
(`p_{t−1}/p_t = 1/2`), `α = 0.02/0.52 = 1/26`; the nominal interest component
`0.5(1 − 1/2.04) = 13/51` overstates the real one `0.5(1 − 1/1.02) = 1/102` by the factor `26`. -/
theorem exercise_27_1_b :
    ((1.02 : ℝ) - 1) / (1.02 - 1 / 2) = 1 / 26 ∧ (0.5 : ℝ) * (1 - (1 / 2) / 1.02) = 13 / 51 ∧
      (0.5 : ℝ) * (1 - 1 / 1.02) = 1 / 102 ∧ (1 / 26 : ℝ) * (13 / 51) = 1 / 102 := by
  norm_num

/-! ### Exercise 27.2 -/

/-- LS, Exercise 27.2(a), p. 1165: a competitive equilibrium of Brock's economy. Prices and
money are positive; the household's budget (2) and the government's budget (3) hold with
`m_t = M_t`; and the household's first-order condition for money,
`1/(c_t p_t) = γ/M_{t+1} + β/(c_{t+1}p_{t+1})` (from `λ_t = 1/c_t`), holds. -/
def exBrockEq (β γ y : ℝ) (g τ M p c : ℕ → ℝ) : Prop :=
  (∀ t, 0 < p t ∧ 0 < M (t + 1) ∧ 0 < c t) ∧
    (∀ t, c t + M (t + 1) / p t = y - τ t + M t / p t) ∧
    (∀ t, g t = τ t + (M (t + 1) - M t) / p t) ∧
    ∀ t, 1 / (c t * p t) = γ / M (t + 1) + β / (c (t + 1) * p (t + 1))

/-- LS, Exercise 27.2(a): in equilibrium `c_t = y − g_t`. -/
theorem exercise_27_2_a {β γ y : ℝ} {g τ M p c : ℕ → ℝ} (h : exBrockEq β γ y g τ M p c)
    (t : ℕ) : c t = y - g t := by
  have h1 := h.2.1 t
  have h2 := h.2.2.1 t
  have hp := (h.1 t).1.ne'
  rw [sub_div] at h2
  linarith

/-- The real balances of the stationary equilibrium, `h = (γ(y − g) − β(g − τ))/(1 − β)`. -/
noncomputable def exBrockH (β γ y g τ : ℝ) : ℝ := (γ * (y - g) - β * (g - τ)) / (1 - β)

/-- The return on money of the stationary equilibrium,
`R_m = (γ(y − g) − (g − τ))/(γ(y − g) − β(g − τ))`. -/
noncomputable def exBrockRm (β γ y g τ : ℝ) : ℝ :=
  (γ * (y - g) - (g - τ)) / (γ * (y - g) - β * (g - τ))

/-- LS, Exercise 27.2(b), uniqueness: in any stationary equilibrium (constant `g`, `τ` and
return on money `R_m = p_t/p_{t+1}`), `R_m = exBrockRm`, real balances are
`M_{t+1}/p_t = exBrockH`, and necessarily `γ(y − g) > g − τ` (from `M_0/p_0 > 0`, given
`M_0 > 0`). -/
theorem exercise_27_2_b_unique {β γ y g τ Rm : ℝ} {M p c : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ : 0 < γ) (hgy : g < y) (hM0 : 0 < M 0)
    (he : exBrockEq β γ y (fun _ => g) (fun _ => τ) M p c) (hRm : ∀ t, p t / p (t + 1) = Rm) :
    Rm = exBrockRm β γ y g τ ∧ (∀ t, M (t + 1) / p t = exBrockH β γ y g τ) ∧
      g - τ < γ * (y - g) := by
  have hc : ∀ t, c t = y - g := fun t => exercise_27_2_a he t
  obtain ⟨hpos, _, hgov, heul⟩ := he
  set k := γ * (y - g)
  set d := g - τ
  have hk : 0 < k := mul_pos hγ (by linarith)
  have hyg : 0 < y - g := by linarith
  -- real balances from the Euler equation
  have hhk : ∀ t, M (t + 1) / p t * (1 - β * Rm) = k := by
    intro t
    have e := heul t
    rw [hc, hc] at e
    have hp0 := (hpos t).1.ne'
    have hp1 := (hpos (t + 1)).1.ne'
    have hM := (hpos t).2.1.ne'
    have hr : p (t + 1) = p t / Rm := by
      have hRm0 : Rm ≠ 0 := by
        rw [← hRm t]; exact div_ne_zero hp0 hp1
      have := hRm t; field_simp at this ⊢; linarith
    have hRm0 : Rm ≠ 0 := by rw [← hRm t]; exact div_ne_zero hp0 hp1
    rw [hr] at e
    field_simp at e ⊢
    linarith
  have h1βR : 1 - β * Rm ≠ 0 := by
    intro h0; have := hhk 0; rw [h0, mul_zero] at this; linarith
  have hh : ∀ t, M (t + 1) / p t = k / (1 - β * Rm) := fun t => by
    rw [← hhk t]; field_simp
  -- the government budget at t = 1
  have hg1 := hgov 1
  have hM1 : M 1 / p 1 = M 1 / p 0 * Rm := by
    rw [← hRm 0]; field_simp [(hpos 0).1.ne', (hpos 1).1.ne']
  simp only at hg1
  rw [sub_div, hh 1, hM1, hh 0] at hg1
  have hst : k * (1 - Rm) = d * (1 - β * Rm) := by
    field_simp at hg1; linarith
  have hden : k - β * d ≠ 0 := by
    intro h0
    have hk' : k = β * d := by linarith
    have : d * (1 - β) = 0 := by rw [hk'] at hst; linear_combination (-1 : ℝ) * hst
    rcases mul_eq_zero.1 this with h | h
    · rw [h, mul_zero, sub_zero] at h0; linarith
    · linarith
  have hRmv : Rm = (k - d) / (k - β * d) := by
    rw [eq_div_iff hden]; linear_combination (-1 : ℝ) * hst
  refine ⟨hRmv, fun t => ?_, ?_⟩
  · rw [hh t, hRmv]
    change k / (1 - β * ((k - d) / (k - β * d))) = (k - β * d) / (1 - β)
    have : 1 - β * ((k - d) / (k - β * d)) = k * (1 - β) / (k - β * d) := by
      field_simp; ring
    rw [this]
    have : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
  · -- M_0/p_0 = h - d > 0
    have hg0 := hgov 0
    simp only at hg0
    rw [sub_div, hh 0] at hg0
    have hMp0 : 0 < M 0 / p 0 := div_pos hM0 (hpos 0).1
    have hpos' : 0 < k / (1 - β * Rm) - d := by linarith
    have h1 : 0 < 1 - β * Rm := by
      have := hhk 0
      have := div_pos (hpos 0).2.1 (hpos 0).1
      nlinarith
    rw [hRmv] at hpos' h1
    have : k / (1 - β * ((k - d) / (k - β * d))) - d = (k - d) / (1 - β) := by
      have : 1 - β * ((k - d) / (k - β * d)) = k * (1 - β) / (k - β * d) := by
        field_simp; ring
      rw [this]
      have : (1 : ℝ) - β ≠ 0 := by linarith
      field_simp
      ring
    rw [this] at hpos'
    have := (div_pos_iff.1 hpos')
    rcases this with ⟨h2, _⟩ | ⟨_, h3⟩
    · linarith
    · linarith

/-- LS, Exercise 27.2(c): in any equilibrium with constant `g` and `τ`, real balances
`h_t = M_{t+1}/p_t` satisfy `h_{t+1} = (h_t − γ(y − g))/β + (g − τ)`. -/
theorem exercise_27_2_c {β γ y g τ : ℝ} {M p c : ℕ → ℝ} (hβ0 : 0 < β)
    (he : exBrockEq β γ y (fun _ => g) (fun _ => τ) M p c) (t : ℕ) :
    M (t + 2) / p (t + 1) = (M (t + 1) / p t - γ * (y - g)) / β + (g - τ) := by
  have hc : ∀ t, c t = y - g := fun t => exercise_27_2_a he t
  obtain ⟨hpos, _, hgov, heul⟩ := he
  have e := heul t
  rw [hc, hc] at e
  have hg := hgov (t + 1)
  simp only at hg
  have hp0 := (hpos t).1.ne'
  have hp1 := (hpos (t + 1)).1.ne'
  have hM := (hpos t).2.1.ne'
  have hc0 : y - g ≠ 0 := by have := (hpos t).2.2; rw [hc] at this; exact this.ne'
  -- from the Euler equation: h_t = γ(y − g) + β M_{t+1}/p_{t+1}
  have h1 : M (t + 1) / p t = γ * (y - g) + β * (M (t + 1) / p (t + 1)) := by
    field_simp at e ⊢
    linarith
  have h2 : M (t + 1) / p (t + 1) = M (t + 2) / p (t + 1) - (g - τ) := by
    rw [sub_div] at hg; linarith
  rw [h2] at h1
  rw [h1]
  field_simp
  ring

/-- The price path generated by real balances `h` and `M_0`:
`p_0 = M_0/(h_0 − d)`, `p_{t+1} = p_t h_t/(h_{t+1} − d)`. -/
noncomputable def exBrockP (M0 d : ℝ) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => M0 / (h 0 - d)
  | t + 1 => exBrockP M0 d h t * h t / (h (t + 1) - d)

/-- The money path generated by `h`: `M_0` given, `M_{t+1} = h_t p_t`. -/
noncomputable def exBrockM (M0 d : ℝ) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => M0
  | t + 1 => h t * exBrockP M0 d h t

/-- LS, Exercise 27.2(c), sufficiency: any positive solution `h` of the difference equation with
`h_t > g − τ` for all `t` is the real-balance path of an equilibrium (with `M_0 > 0`, `g < y`). -/
theorem exercise_27_2_c_converse {β γ y g τ M0 : ℝ} {h : ℕ → ℝ} (hβ0 : 0 < β) (hgy : g < y)
    (hM0 : 0 < M0) (hpos : ∀ t, 0 < h t) (hd : ∀ t, g - τ < h t)
    (hdiff : ∀ t, h (t + 1) = (h t - γ * (y - g)) / β + (g - τ)) :
    exBrockEq β γ y (fun _ => g) (fun _ => τ) (exBrockM M0 (g - τ) h) (exBrockP M0 (g - τ) h)
      (fun _ => y - g) := by
  set d := g - τ
  have hp : ∀ t, 0 < exBrockP M0 d h t := by
    intro t
    induction t with
    | zero => exact div_pos hM0 (by linarith [hd 0])
    | succ n ih =>
      exact div_pos (mul_pos ih (hpos n)) (by linarith [hd (n + 1)])
  have hMp : ∀ t, exBrockM M0 d h (t + 1) / exBrockP M0 d h t = h t := fun t => by
    simp only [exBrockM]; field_simp [(hp t).ne']
  have hMt : ∀ t, exBrockM M0 d h t / exBrockP M0 d h t = h t - d := by
    intro t
    cases t with
    | zero =>
      simp only [exBrockM, exBrockP]
      have : h 0 - d ≠ 0 := by linarith [hd 0]
      field_simp
    | succ n =>
      simp only [exBrockM, exBrockP]
      have : h (n + 1) - d ≠ 0 := by linarith [hd (n + 1)]
      have := (hp n).ne'
      have := (hpos n).ne'
      field_simp
  refine ⟨fun t => ⟨hp t, ?_, by simp only; linarith⟩, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp only [exBrockM]; exact mul_pos (hpos t) (hp t)
  · simp only; rw [hMp, hMt]; linarith
  · simp only; rw [sub_div, hMp, hMt]; ring
  · simp only
    have hyg : 0 < y - g := by linarith
    have e1 : exBrockM M0 d h (t + 1) = h t * exBrockP M0 d h t := rfl
    have e2 : exBrockP M0 d h (t + 1) = exBrockP M0 d h t * h t / (h (t + 1) - d) := rfl
    rw [e1, e2]
    have h1 : h (t + 1) - d ≠ 0 := by linarith [hd (t + 1)]
    have := (hp t).ne'
    have := (hpos t).ne'
    have hdt := hdiff t
    field_simp
    field_simp at hdt
    nlinarith

/-- LS, Exercise 27.2(d): the difference equation has the fixed point
`h* = (γ(y − g) − β(g − τ))/(1 − β)`, equal to the stationary real balances of (b); it is
positive, and exceeds `g − τ`, when `γ(y − g) > g − τ`. -/
theorem exercise_27_2_d {β γ y g τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hgy : g < y)
    (hcond : g - τ < γ * (y - g)) :
    exBrockH β γ y g τ = (exBrockH β γ y g τ - γ * (y - g)) / β + (g - τ) ∧
      0 < exBrockH β γ y g τ ∧ g - τ < exBrockH β γ y g τ := by
  have h1 : 0 < 1 - β := by linarith
  have hk : 0 < γ * (y - g) := mul_pos hγ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold exBrockH; field_simp; ring
  · unfold exBrockH
    refine div_pos ?_ h1
    rcases le_total 0 (g - τ) with hd | hd <;> nlinarith
  · unfold exBrockH
    rw [lt_div_iff₀ h1]
    nlinarith

/-- LS, Exercise 27.2(d) and the "strange" feature of Brock's example: the stationary
equilibrium is unique, but for every `h_0 ≥ h*` the path `h_t = h* + (h_0 − h*)β^{−t}` solves
the difference equation and stays above `g − τ`, so it is the real-balance path of an
equilibrium (`exercise_27_2_c_converse`): there is a continuum of nonstationary equilibria,
with initial price levels `M_0/(h_0 − (g − τ))`. -/
theorem exercise_27_2_d_continuum {β γ y g τ h0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    (hgy : g < y) (hcond : g - τ < γ * (y - g)) (hh0 : exBrockH β γ y g τ ≤ h0) :
    let h : ℕ → ℝ := fun t => exBrockH β γ y g τ + (h0 - exBrockH β γ y g τ) * (β⁻¹) ^ t
    (∀ t, h (t + 1) = (h t - γ * (y - g)) / β + (g - τ)) ∧ (∀ t, 0 < h t) ∧
      ∀ t, g - τ < h t := by
  intro h
  obtain ⟨hfix, hpos, hgt⟩ := exercise_27_2_d hβ0 hβ1 hγ hgy hcond
  have hnn : ∀ t, 0 ≤ (h0 - exBrockH β γ y g τ) * (β⁻¹) ^ t :=
    fun t => mul_nonneg (by linarith) (pow_nonneg (inv_nonneg.2 hβ0.le) t)
  refine ⟨fun t => ?_, fun t => by simp only [h]; linarith [hnn t],
    fun t => by simp only [h]; linarith [hnn t]⟩
  simp only [h, pow_succ]
  have hβ : β ≠ 0 := hβ0.ne'
  have e : (exBrockH β γ y g τ + (h0 - exBrockH β γ y g τ) * (β⁻¹) ^ t - γ * (y - g)) / β +
      (g - τ) = ((exBrockH β γ y g τ - γ * (y - g)) / β + (g - τ)) +
        (h0 - exBrockH β γ y g τ) * (β⁻¹) ^ t * β⁻¹ := by
    field_simp; ring
  rw [e, ← hfix]
  ring

/-- LS, Exercise 27.2(b), existence: if `g < y` and `γ(y − g) > g − τ` (and `M_0 > 0`), constant
real balances `h = exBrockH` (the fixed point of (d)) generate a stationary equilibrium: the
return on money is constant, `p_t/p_{t+1} = R_m = exBrockRm > 0`, and `M_{t+1}/p_t = h`. -/
theorem exercise_27_2_b_exists {β γ y g τ M0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    (hgy : g < y) (hcond : g - τ < γ * (y - g)) (hM0 : 0 < M0) :
    exBrockEq β γ y (fun _ => g) (fun _ => τ) (exBrockM M0 (g - τ) fun _ => exBrockH β γ y g τ)
        (exBrockP M0 (g - τ) fun _ => exBrockH β γ y g τ) (fun _ => y - g) ∧
      (∀ t, exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t /
        exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) = exBrockRm β γ y g τ) ∧
      0 < exBrockRm β γ y g τ ∧
      ∀ t, exBrockM M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) /
        exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t = exBrockH β γ y g τ := by
  obtain ⟨hfix, hpos, hgt⟩ := exercise_27_2_d hβ0 hβ1 hγ hgy hcond
  have he := exercise_27_2_c_converse (h := fun _ => exBrockH β γ y g τ) hβ0 hgy hM0
    (fun _ => hpos) (fun _ => hgt) (fun _ => hfix)
  have hp := fun t => (he.1 t).1
  have h1 : 0 < 1 - β := by linarith
  have hk : 0 < γ * (y - g) := mul_pos hγ (by linarith)
  have hden : 0 < γ * (y - g) - β * (g - τ) := by
    rcases le_total 0 (g - τ) with hd | hd <;> nlinarith
  have hratio : ∀ t, exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t /
      exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) = exBrockRm β γ y g τ := by
    intro t
    have e : exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) =
        exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t * exBrockH β γ y g τ /
          (exBrockH β γ y g τ - (g - τ)) := rfl
    rw [e]
    have := (hp t).ne'
    have h2 : exBrockH β γ y g τ - (g - τ) ≠ 0 := by linarith
    rw [div_div_eq_mul_div, mul_div_mul_left _ _ this]
    unfold exBrockRm
    unfold exBrockH at h2 ⊢
    field_simp
    ring
  refine ⟨he, hratio, div_pos (by linarith) hden, fun t => ?_⟩
  have e : exBrockM M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) =
      exBrockH β γ y g τ * exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t := rfl
  rw [e]
  field_simp [(hp t).ne']

/-! ### Exercise 27.3 -/

/-- LS, Exercise 27.3, p. 1166: Ireland's model with `α = 0` (competitive labour, real wage
`1`) and a flat labour tax `τ_t`. The first-order conditions `c_t^{γ−1} = λ_t + μ_t`,
`λ_t(1 − τ_t) = 1` and `λ_t/p_t = β(λ_{t+1} + μ_{t+1})/p_{t+1}`, with `p_t = M_{t+1}/c_t` and
`M_{t+2} = x_{t+1}M_{t+1}`, give `c_t = β(1 − τ_t)c_{t+1}^γ / x_{t+1}`: the labour tax enters
exactly like the markup factor `(1 − α)/(1 + α)` of (27.6.10), and the two taxes act on the
allocation only through the wedge `(1 − τ_t)/x_{t+1}`. -/
theorem exercise_27_3_euler {β γ τ c0 c1 x1 M1 M2 p0 p1 lam lam1 μ1 : ℝ}
    (hτ : τ < 1) (hc1 : 0 < c1) (hx1 : 0 < x1) (hM1 : 0 < M1)
    (h7a : c1 ^ (γ - 1) = lam1 + μ1) (h7b : lam * (1 - τ) = 1)
    (h7c : lam / p0 = β * (lam1 + μ1) / p1) (hp0 : p0 = M1 / c0) (hp1 : p1 = M2 / c1)
    (hM2 : M2 = x1 * M1) :
    c0 = β * (1 - τ) * c1 ^ γ / x1 := by
  have hlam : lam = 1 / (1 - τ) := by
    have : 1 - τ ≠ 0 := by linarith
    field_simp; linarith
  rw [← h7a, hlam, hp0, hp1, hM2, Real.rpow_sub_one hc1.ne'] at h7c
  have : 0 < c1 ^ γ := by positivity
  have h1 : 1 - τ ≠ 0 := by linarith
  field_simp at h7c ⊢
  linarith

/-- LS, Exercise 27.3: with `α = 0` the markup disappears, `c̄ = 1`: the Friedman rule
`x_{t+1} = β` with no labour tax attains the first best `c = 1`, and by (27.6.14) the
cash-in-advance multiplier is then `μ = c^{γ−1} − 1 = 0`. -/
theorem exercise_27_3_first_best (γ : ℝ) :
    irCbar 0 γ = 1 ∧ (1 : ℝ) ^ (γ - 1) - 1 = 0 := by
  unfold irCbar
  norm_num

/-- LS, Exercise 27.3: if the government pays for its purchases `g` with newly printed money and
the labour tax (`x_tM_t = (1 − τ_t)p_t n_t`, `c_t p_t = M_t`, `n_t = c_t + g`), then the
equilibrium conditions of `exercise_27_3_euler` (with `c_{t+1}p_{t+1} = x_tM_t`) reduce to
`βc_{t+1}^γ = c_t + g` whatever the mix of labour tax and inflation: under this timing the
allocation does not depend on how the revenue is raised. -/
theorem exercise_27_3_invariance {β γ τ g c0 c1 M0 p0 p1 x0 : ℝ} (hβ : 0 < β) (hτ : τ < 1)
    (hc1 : 0 < c1) (hp0 : 0 < p0) (hfoc : c1 ^ (γ - 1) = p1 / (β * p0 * (1 - τ)))
    (hcia1 : c1 * p1 = x0 * M0) (hmoney : x0 * M0 = (1 - τ) * p0 * (c0 + g)) :
    β * c1 ^ γ = c0 + g := by
  rw [Real.rpow_sub_one hc1.ne'] at hfoc
  have hp1' : p1 = (1 - τ) * p0 * (c0 + g) / c1 := by
    field_simp; linarith
  rw [hp1'] at hfoc
  have h1 : 1 - τ ≠ 0 := by linarith
  have : 0 < c1 ^ γ := by positivity
  field_simp at hfoc
  nlinarith

/-! ### Exercise 27.4 -/

/-- LS, Exercise 27.4, p. 1166: with `ℓ = A(m/p)/c^η`, utility `c^α ℓ^{1−α}` is
`A^{1−α} c^{α−η(1−α)} (m/p)^{1−α}`. -/
theorem exercise_27_4_a_utility {α η A c h : ℝ} (hA : 0 < A) (hc : 0 < c) (hh : 0 < h) :
    c ^ α * (A * h / c ^ η) ^ (1 - α) = A ^ (1 - α) * c ^ (α - η * (1 - α)) * h ^ (1 - α) := by
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hA.le hh.le,
    ← Real.rpow_mul hc.le, Real.rpow_sub hc]
  have : 0 < c ^ (η * (1 - α)) := by positivity
  field_simp

/-- LS, Exercise 27.4(a): for `U = K c^κ h^{1−α}` (`κ = α − η(1 − α)`), the partial derivatives
and the marginal rate of substitution `U_h/U_c = (1 − α)c/(κh)`. -/
theorem exercise_27_4_a_mrs {α κ K c h : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c)
    (hh : 0 < h) :
    HasDerivAt (fun h => K * c ^ κ * h ^ (1 - α)) (K * c ^ κ * ((1 - α) * h ^ (1 - α - 1))) h ∧
      HasDerivAt (fun c => K * c ^ κ * h ^ (1 - α)) (K * (κ * c ^ (κ - 1)) * h ^ (1 - α)) c ∧
      K * c ^ κ * ((1 - α) * h ^ (1 - α - 1)) / (K * (κ * c ^ (κ - 1)) * h ^ (1 - α)) =
        (1 - α) * c / (κ * h) := by
  refine ⟨(Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul _,
    ((Real.hasDerivAt_rpow_const (Or.inl hc.ne')).const_mul K).mul_const _, ?_⟩
  rw [Real.rpow_sub_one hh.ne', Real.rpow_sub_one hc.ne']
  have : 0 < c ^ κ := by positivity
  have : 0 < h ^ (1 - α) := by positivity
  field_simp

/-- LS, Exercise 27.4(a): the first-order condition `U_h/U_c = i/(1 + i)` gives the money demand
`m/p = (1 − α)c(1 + i)/(κ i)`, which is strictly decreasing in the nominal rate `i > 0`. -/
theorem exercise_27_4_a {α κ c h i : ℝ} (hα : α < 1) (hκ : 0 < κ) (hc : 0 < c) (hh : 0 < h)
    (hi : 0 < i) (hfoc : (1 - α) * c / (κ * h) = i / (1 + i)) :
    h = (1 - α) * c * (1 + i) / (κ * i) ∧
      StrictAntiOn (fun i => (1 - α) * c * (1 + i) / (κ * i)) (Set.Ioi 0) := by
  refine ⟨?_, fun i1 h1 i2 h2 h12 => ?_⟩
  · have : 1 + i ≠ 0 := by linarith
    field_simp at hfoc ⊢
    linarith
  · simp only [Set.mem_Ioi] at h1 h2
    have hA : 0 < (1 - α) * c := mul_pos (by linarith) hc
    rw [div_lt_div_iff₀ (mul_pos hκ h2) (mul_pos hκ h1)]
    nlinarith [mul_pos hA hκ]

/-- LS, Exercise 27.4(b): if consumption and real balances are constant, the Euler equation
`U_c(t) = βR U_c(t + 1)` gives `R = 1/β`. -/
theorem exercise_27_4_b {β R Uc : ℝ} (hβ : β ≠ 0) (hUc : Uc ≠ 0) (h : Uc = β * R * Uc) :
    R = 1 / β := by
  have : β * R = 1 := by
    have := mul_right_cancel₀ hUc (h.symm.trans (one_mul Uc).symm)
    exact this
  field_simp; linarith

/-- LS, Exercise 27.4(c): with `R = 1/β`, `1 + i = R/R_m = 1/(βR_m)`, so real balances are
`K'/(1 − βR_m)` with `K' = (1 − α)c/κ`, and stationary seigniorage is
`s(R_m) = K'(1 − R_m)/(1 − βR_m)`. -/
theorem exercise_27_4_c_seigniorage {β Rm K' : ℝ} (hβ : 0 < β) (hRm : 0 < Rm)
    (h1 : β * Rm < 1) :
    K' * (1 + (1 / (β * Rm) - 1)) / (1 / (β * Rm) - 1) = K' / (1 - β * Rm) := by
  have : 1 - β * Rm ≠ 0 := by linarith
  have : β * Rm ≠ 0 := by positivity
  field_simp
  ring

/-- LS, Exercise 27.4(c): seigniorage `s(R_m) = K'(1 − R_m)/(1 − βR_m)` is strictly decreasing
on `[0, 1]` (no "bad side" of the Laffer curve), is below `K'` for `R_m ∈ (0, 1]` and tends to
`K'` as `R_m → 0`: the highest deficit that can be financed is (the supremum)
`K' = (1 − α)(y − g)/(α − η(1 − α))`, not attained by any positive return on money. -/
theorem exercise_27_4_c_sup {β K' : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K') :
    StrictAntiOn (fun Rm => K' * (1 - Rm) / (1 - β * Rm)) (Set.Icc 0 1) ∧
      (∀ Rm, 0 < Rm → Rm ≤ 1 → K' * (1 - Rm) / (1 - β * Rm) < K') ∧
      Tendsto (fun Rm => K' * (1 - Rm) / (1 - β * Rm)) (𝓝 0) (𝓝 K') := by
  refine ⟨fun a ha b hb hab => ?_, fun Rm h0 h1 => ?_, ?_⟩
  · simp only [Set.mem_Icc] at ha hb
    have h1a : 0 < 1 - β * a := by nlinarith
    have h1b : 0 < 1 - β * b := by nlinarith
    rw [div_lt_div_iff₀ h1b h1a]
    nlinarith [mul_pos hK (sub_pos.2 hab), mul_pos hK (sub_pos.2 hβ1)]
  · have h1a : 0 < 1 - β * Rm := by nlinarith
    rw [div_lt_iff₀ h1a]
    nlinarith [mul_pos hK h0, mul_pos hK (sub_pos.2 hβ1)]
  · have hc : ContinuousAt (fun Rm : ℝ => K' * (1 - Rm) / (1 - β * Rm)) 0 := by
      refine ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simp))
    simpa using hc.tendsto

/-- LS, Exercise 27.4(c): every deficit `d ∈ [0, K')` is financed by exactly one return on money
in `[0, 1]`, `R_m = (K' − d)/(K' − βd) ∈ (0, 1]`. -/
theorem exercise_27_4_c_root {β K' d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K')
    (hd0 : 0 ≤ d) (hdK : d < K') :
    let Rm := (K' - d) / (K' - β * d)
    0 < Rm ∧ Rm ≤ 1 ∧ K' * (1 - Rm) / (1 - β * Rm) = d ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, K' * (1 - x) / (1 - β * x) = d → x = Rm := by
  intro Rm
  have hden : 0 < K' - β * d := by nlinarith
  have hRm : 0 < Rm := div_pos (by linarith) hden
  have hRm1 : Rm ≤ 1 := by rw [div_le_one hden]; nlinarith
  have hroot : K' * (1 - Rm) / (1 - β * Rm) = d := by
    have hden' := hden.ne'
    have hden'' : K' - d * β ≠ 0 := by rw [mul_comm]; exact hden'
    have h1 : 1 - β * Rm = K' * (1 - β) / (K' - β * d) := by
      simp only [Rm]; field_simp; ring
    have h2 : 1 - Rm = d * (1 - β) / (K' - β * d) := by
      simp only [Rm]; field_simp; ring
    rw [h1, h2]
    have : 1 - β ≠ 0 := by linarith
    field_simp
  refine ⟨hRm, hRm1, hroot, fun x hx hxd => ?_⟩
  have hanti := (exercise_27_4_c_sup hβ0 hβ1 hK).1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti hx ⟨hRm.le, hRm1⟩ h
    simp only at this; linarith
  · have := hanti ⟨hRm.le, hRm1⟩ hx h
    simp only at this; linarith

/-- LS, Exercise 27.4(c), the economist's claim: a larger deficit (with `g` unchanged) lowers the
return on money, i.e. raises inflation, because seigniorage is strictly decreasing in `R_m`. -/
theorem exercise_27_4_c_inflation {β K' d1 d2 x1 x2 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K') (hd : d1 < d2) (hx1 : x1 ∈ Set.Icc (0 : ℝ) 1) (hx2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (h1 : K' * (1 - x1) / (1 - β * x1) = d1) (h2 : K' * (1 - x2) / (1 - β * x2) = d2) :
    x2 < x1 := by
  by_contra h
  push Not at h
  have := (exercise_27_4_c_sup hβ0 hβ1 hK).1.antitoneOn hx1 hx2 h
  linarith

/-- LS, Exercise 27.4(d): with `d = 0`, `R_m = 1` and real balances `K'/(1 − β)`, so
`p = M(1 − β)/K'`; doubling-type increases `M' = (1 + μ)M` (with the deficit kept at zero by the
announced tax cut) raise the price level by the factor `1 + μ`. -/
theorem exercise_27_4_d (β K' M μ : ℝ) :
    K' * (1 - 1) / (1 - β * 1) = 0 ∧
      (1 + μ) * M / (K' / (1 - β)) = (1 + μ) * (M / (K' / (1 - β))) := by
  refine ⟨by ring, by ring⟩

/-- LS, Exercise 27.4(e): the price equation `(M_{t+1}/p_t)(1 − βp_t/p_{t+1}) = K'` is linear in
`q_t = 1/p_t`: `q_t = K'/M_{t+1} + βq_{t+1}`. If the money supply (held at the end of `t`) is
`M` up to `T` and `M' = (1 + μ)M`, `μ > 0`, from `T + 1` on (announced at `0`, `T ≥ 1`), the
bounded solution has `p_t = (1 + μ)p` for `t ≥ T` (`p = M(1 − β)/K'`), inflation between `T − 1`
and `T` equal to `1 + μ(1 − β) < 1 + μ`, and `p_0 > p`: prices rise at the announcement. -/
theorem exercise_27_4_e {β K' M μ B : ℝ} {T : ℕ} {Ms q : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K') (hM : 0 < M) (hμ : 0 < μ) (hT : 1 ≤ T)
    (hMs : ∀ s, Ms s = if s ≤ T then M else (1 + μ) * M) (hqB : ∀ t, |q t| ≤ B)
    (hq : ∀ t, q t = K' / Ms (t + 1) + β * q (t + 1)) :
    (∀ t, T ≤ t → q t = K' / ((1 + μ) * M * (1 - β))) ∧
      q (T - 1) / q T = 1 + μ * (1 - β) ∧ 1 + μ * (1 - β) < 1 + μ ∧
      q 0 < K' / (M * (1 - β)) := by
  have hMpos : ∀ s, 0 < Ms s := fun s => by rw [hMs]; split_ifs <;> positivity
  have hMge : ∀ s, M ≤ Ms s := fun s => by
    rw [hMs]; split_ifs <;> nlinarith
  have ha : ∀ t, |K' / Ms (t + 1)| ≤ K' / M := fun t => by
    rw [abs_of_pos (div_pos hK (hMpos _))]
    exact div_le_div_of_nonneg_left hK.le hM (hMge _)
  have hfw := ir_forward_unique hβ0.le hβ1 hqB ha hq
  have h1b : (0 : ℝ) < 1 - β := by linarith
  have hlate : ∀ t, T ≤ t → q t = K' / ((1 + μ) * M * (1 - β)) := by
    intro t ht
    rw [hfw t]
    have e : ∀ j, K' / Ms (t + j + 1) = K' / ((1 + μ) * M) := fun j => by
      rw [hMs]
      split_ifs with hc
      · omega
      · rfl
    simp_rw [e]
    rw [ir_tsum_const hβ0.le hβ1]
    field_simp
  refine ⟨hlate, ?_, by nlinarith, ?_⟩
  · have e1 := hq (T - 1)
    rw [show T - 1 + 1 = T by omega, hMs] at e1
    simp only [le_refl, ↓reduceIte] at e1
    rw [e1, hlate T le_rfl]
    have : 0 < 1 + μ := by linarith
    field_simp
    ring
  · rw [hfw 0]
    have hs1 : Summable fun j : ℕ => β ^ j * (K' / Ms (0 + j + 1)) := by
      refine ((summable_geometric_of_lt_one hβ0.le hβ1).mul_right (K' / M)).of_nonneg_of_le
        (fun j => mul_nonneg (pow_nonneg hβ0.le j) (div_pos hK (hMpos _)).le) (fun j => ?_)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hK.le hM (hMge _))
        (pow_nonneg hβ0.le j)
    have hlt : ∑' j : ℕ, β ^ j * (K' / Ms (0 + j + 1)) < ∑' j : ℕ, β ^ j * (K' / M) := by
      refine Summable.tsum_lt_tsum (i := T) (fun j => mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hK.le hM (hMge _)) (pow_nonneg hβ0.le j)) ?_ hs1
        ((summable_geometric_of_lt_one hβ0.le hβ1).mul_right _)
      refine mul_lt_mul_of_pos_left ?_ (pow_pos hβ0 T)
      rw [hMs]
      split_ifs with hc
      · omega
      exact div_lt_div_of_pos_left hK hM (by nlinarith)
    rw [ir_tsum_const hβ0.le hβ1] at hlt
    rw [div_div] at hlt
    simpa [mul_comm] using hlt

/-! ### Exercise 27.5 -/

/-- LS, Exercise 27.5, p. 1167. An open market sale at `t = 0` raises `B`; with seigniorage
`s(R_m) = f(R_m)(1 − R_m)` the stationary return `R_m(B)` solves
`s(R_m(B)) = D_0 + B(R − 1)/R` and `M_0/p_0 = V(B) = f(R_m(B)) + B/R − K`. At a root on the good
side (`s'(R_m) < 0`), with `f > 0` and `R_m < R`, `V'(B) = f'R_m' + 1/R` with
`R_m' = ((R − 1)/R)/s'`, and the sale raises the price level (`V' < 0`) iff
`f'(R − R_m) > f`, i.e. iff the elasticity of money demand with respect to `R_m` exceeds
`R_m/(R − R_m) = 1/i`. (The exercise asks about the "income elasticity"; with consumption fixed
the relevant elasticity is the interest elasticity of its title.) -/
theorem exercise_27_5 {R D0 K B f' Rm' : ℝ} {f Rmf : ℝ → ℝ} (hR : 1 < R)
    (hRm : HasDerivAt Rmf Rm' B) (hf : HasDerivAt f f' (Rmf B))
    (hid : ∀ B', f (Rmf B') * (1 - Rmf B') = D0 + B' * (R - 1) / R)
    (hgood : f' * (1 - Rmf B) - f (Rmf B) < 0) (hfpos : 0 < f (Rmf B)) (hRm0 : 0 < Rmf B)
    (hRmR : Rmf B < R) :
    Rm' = (R - 1) / R / (f' * (1 - Rmf B) - f (Rmf B)) ∧
      HasDerivAt (fun B' => f (Rmf B') + B' / R - K) (f' * Rm' + 1 / R) B ∧
      (f' * Rm' + 1 / R < 0 ↔ f (Rmf B) < f' * (R - Rmf B)) ∧
      (f (Rmf B) < f' * (R - Rmf B) ↔ Rmf B / (R - Rmf B) < f' * Rmf B / f (Rmf B)) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hne := hgood.ne
  have hR0' := hR0.ne'
  have hs : HasDerivAt (fun B' => f (Rmf B') * (1 - Rmf B'))
      ((f' * Rm') * (1 - Rmf B) + f (Rmf B) * (-Rm')) B := by
    have := HasDerivAt.mul (c := fun B' => f (Rmf B')) (d := fun B' => 1 - Rmf B')
      (hf.comp B hRm) (hRm.const_sub 1)
    convert this using 1
  have hD : HasDerivAt (fun B' => D0 + B' * (R - 1) / R) ((R - 1) / R) B := by
    have := (((hasDerivAt_id B).mul_const (R - 1)).div_const R).const_add D0
    convert this using 1 <;> simp
  have hfun : (fun B' => f (Rmf B') * (1 - Rmf B')) = fun B' => D0 + B' * (R - 1) / R :=
    funext hid
  rw [hfun] at hs
  have huniq := hs.unique hD
  have hs' : (f' * (1 - Rmf B) - f (Rmf B)) * Rm' = (R - 1) / R := by
    rw [← huniq]; ring
  have hRm'v : Rm' = (R - 1) / R / (f' * (1 - Rmf B) - f (Rmf B)) := by
    rw [← hs']; field_simp
  refine ⟨hRm'v, ?_, ?_, ?_⟩
  · have := ((hf.comp B hRm).add ((hasDerivAt_id B).div_const R)).sub_const K
    simpa using this
  · rw [hRm'v]
    have hneg := hgood
    constructor
    · intro h
      have e : f' * ((R - 1) / R / (f' * (1 - Rmf B) - f (Rmf B))) + 1 / R =
          (f' * (R - 1) + (f' * (1 - Rmf B) - f (Rmf B))) / (R * (f' * (1 - Rmf B) -
            f (Rmf B))) := by
        field_simp
      rw [e, div_neg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · nlinarith
      · exfalso
        have := mul_neg_of_pos_of_neg hR0 hneg
        linarith
    · intro h
      have e : f' * ((R - 1) / R / (f' * (1 - Rmf B) - f (Rmf B))) + 1 / R =
          (f' * (R - 1) + (f' * (1 - Rmf B) - f (Rmf B))) / (R * (f' * (1 - Rmf B) -
            f (Rmf B))) := by
        field_simp
      rw [e]
      exact div_neg_of_pos_of_neg (by nlinarith) (mul_neg_of_pos_of_neg hR0 hneg)
  · have h1 : 0 < R - Rmf B := by linarith
    rw [div_lt_div_iff₀ h1 hfpos]
    constructor
    · intro h
      nlinarith [mul_lt_mul_of_pos_left h hRm0]
    · intro h
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left hc hRm0.le]

/-! ### Exercise 27.6 -/

/-- LS, Exercise 27.6(a), p. 1168. Before dollarization the gross deficit is financed by
seigniorage `s = F(y − g, βR_m)(1 − R_m)`. If the U.S. pays a lump sum `C` at `t = 0`, used to
retire debt, the balanced budget after the switch needs the tax increase `τ' − τ = s − C(R − 1)/R`;
taxes are unchanged iff `C = sR/(R − 1) = ∑_{t ≥ 0} R⁻ᵗ s`, the present value of the lost
seigniorage. -/
theorem exercise_27_6_a {g τ τ' B C R s : ℝ} (hR : 1 < R)
    (hbefore : g - τ + B * (R - 1) / R = s) (hafter : g - τ' + (B - C) * (R - 1) / R = 0) :
    τ' - τ = s - C * (R - 1) / R ∧ (τ' = τ ↔ C = s * R / (R - 1)) ∧
      s * R / (R - 1) = ∑' t : ℕ, (1 / R) ^ t * s := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  have e : τ' - τ = s - C * (R - 1) / R := by
    rw [← hbefore]; field_simp at hafter ⊢; linarith
  refine ⟨e, ?_, ?_⟩
  · constructor
    · intro h
      rw [h, sub_self] at e
      field_simp at e ⊢
      linarith
    · intro h
      rw [h] at e
      field_simp at e
      linarith
  · rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 hR)]
    field_simp

/-- LS, Exercise 27.6(b), p. 1168. Economist 1 (no compensation): the tax rises by the lost
seigniorage `s`. Economist 2: if the U.S. pays the present value `s*R/(R − 1)` of the seigniorage
`s* = F(y − g, βR_m*)(1 − R_m*)` it collects from country A, taxes rise by only `s − s*`, less
than `s` iff `R_m* < 1` (positive U.S. inflation); and on the good side of the Laffer curve
(seigniorage decreasing in `R_m`), `R_m < R_m*` makes `s − s* > 0`. -/
theorem exercise_27_6_b {R s F Rmstar : ℝ} (hR : 1 < R) (hF : 0 < F) {sf : ℝ → ℝ}
    {I : Set ℝ} {Rm : ℝ} (hgood : StrictAntiOn sf I) (hRm : Rm ∈ I) (hRms : Rmstar ∈ I)
    (hlt : Rm < Rmstar) (hs : s = sf Rm) (hss : sf Rmstar = F * (1 - Rmstar)) :
    s - F * (1 - Rmstar) * R / (R - 1) * (R - 1) / R = s - F * (1 - Rmstar) ∧
      (s - F * (1 - Rmstar) < s ↔ Rmstar < 1) ∧ 0 < s - F * (1 - Rmstar) := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  refine ⟨by field_simp, ?_, ?_⟩
  · constructor
    · intro h
      have : 0 < F * (1 - Rmstar) := by linarith
      by_contra hc; push Not at hc
      nlinarith
    · intro h
      have : 0 < F * (1 - Rmstar) := mul_pos hF (by linarith)
      linarith
  · rw [hs, ← hss]
    have := hgood hRm hRms hlt
    linarith

/-! ### Exercise 27.7 -/

/-- LS, Exercise 27.7, p. 1169: under the currency board `M_t = eB*_t`, the budget
`g + B + B*_{t+1}e/(Rp_t) = τ + B/R + B*_t e/p_t + (M_{t+1} − M_t)/p_t` gives
`τ = g + B(R − 1)/R − (M_{t+1}/p_t)(1 − 1/R)`: revenue is the interest on reserves backing
the money stock. -/
theorem exercise_27_7_budget {g τ B R Bs0 Bs1 e p M0 M1 : ℝ} (hR : R ≠ 0) (hp : p ≠ 0)
    (hbc : g + B + Bs1 * e / (R * p) = τ + B / R + Bs0 * e / p + (M1 - M0) / p)
    (hb0 : M0 = e * Bs0) (hb1 : M1 = e * Bs1) :
    τ = g + B * (R - 1) / R - M1 / p * (1 - 1 / R) := by
  subst hb0 hb1
  field_simp at hbc ⊢
  linarith

/-- LS, Exercise 27.7(a): with zero foreign inflation, `R_m = 1` and real balances
`F(y − g, β)`; if money demand is strictly increasing in consumption, a permanent rise in `y`
(with `g` fixed and `R > 1`) permanently lowers the tax. -/
theorem exercise_27_7_a {g B R y1 y2 : ℝ} {Fc : ℝ → ℝ} (hR : 1 < R) (hF : StrictMono Fc)
    (hy : y1 < y2) :
    g + B * (R - 1) / R - Fc (y2 - g) * (1 - 1 / R) <
      g + B * (R - 1) / R - Fc (y1 - g) * (1 - 1 / R) := by
  have h1 : 0 < 1 - 1 / R := by
    have : 1 / R < 1 := (div_lt_one (by linarith)).2 hR
    linarith
  have := hF (show y1 - g < y2 - g by linarith)
  nlinarith

/-- LS, Exercise 27.7(b): with a fixed exchange rate and the law of one price `p_t = ep*_t`,
domestic inflation equals foreign inflation `π*`. -/
theorem exercise_27_7_b_inflation {e πs : ℝ} {p ps : ℕ → ℝ} (hlop : ∀ t, p t = e * ps t)
    (hps : ∀ t, ps (t + 1) = πs * ps t) (t : ℕ) : p (t + 1) = πs * p t := by
  rw [hlop, hlop, hps]; ring

/-- LS, Exercise 27.7(b): with foreign inflation `π*` the dollar bond costs `1/(Rπ*)` and the
budget gives `τ = g + B(R − 1)/R − (M_{t+1}/p_t)(1 − 1/(Rπ*))`, with real balances
`F(y − g, β/π*)`. -/
theorem exercise_27_7_b_tax {g τ B R πs Bs0 Bs1 e p M0 M1 : ℝ} (hR : R ≠ 0) (hπ : πs ≠ 0)
    (hp : p ≠ 0)
    (hbc : g + B + Bs1 * e / (R * πs * p) = τ + B / R + Bs0 * e / p + (M1 - M0) / p)
    (hb0 : M0 = e * Bs0) (hb1 : M1 = e * Bs1) :
    τ = g + B * (R - 1) / R - M1 / p * (1 - 1 / (R * πs)) := by
  subst hb0 hb1
  field_simp at hbc ⊢
  linarith

/-- LS, Exercise 27.7(b): the effect of foreign inflation on taxes combines a lower base
`F(y − g, β/π*)` and a higher rate `1 − 1/(Rπ*)`. If money demand is interest-inelastic
(`F` constant `m > 0`), higher foreign inflation lowers taxes. -/
theorem exercise_27_7_b_inelastic {g B R m π1 π2 : ℝ} (hR : 0 < R) (hm : 0 < m) (hπ1 : 0 < π1)
    (hπ : π1 < π2) :
    g + B * (R - 1) / R - m * (1 - 1 / (R * π2)) <
      g + B * (R - 1) / R - m * (1 - 1 / (R * π1)) := by
  have : 1 / (R * π2) < 1 / (R * π1) :=
    one_div_lt_one_div_of_lt (mul_pos hR hπ1) (mul_lt_mul_of_pos_left hπ hR)
  nlinarith

/-- LS, Exercise 27.7(c): a surprise permanent devaluation from `e` to `e'` at date `t`
revalues the reserves `B*_t`: with `M_t = eB*_t`, `M_{t+1} = e'B*_{t+1}` and the budget valued at
`e'`, the tax at `t` is `g + B(R − 1)/R − (M_{t+1}/p_t)(1 − 1/R) − (e'/e − 1)M_t/p_t`: a one-time
cut by the capital gain on reserves, with no change thereafter. -/
theorem exercise_27_7_c {g τ B R Bs0 Bs1 e e' p M0 M1 : ℝ} (hR : R ≠ 0) (hp : p ≠ 0)
    (he : e ≠ 0)
    (hbc : g + B + Bs1 * e' / (R * p) = τ + B / R + Bs0 * e' / p + (M1 - M0) / p)
    (hb0 : M0 = e * Bs0) (hb1 : M1 = e' * Bs1) :
    τ = g + B * (R - 1) / R - M1 / p * (1 - 1 / R) - (e' / e - 1) * (M0 / p) := by
  subst hb0 hb1
  field_simp at hbc ⊢
  linarith

/-! ### Exercise 27.8 -/

/-- LS, Exercise 27.8, p. 1170: for `u = [c^φℓ^{1−φ}]^{1−σ}/(1 − σ)` the marginal rate of
substitution is `u_c/u_ℓ = φℓ/((1 − φ)c)`. -/
theorem exercise_27_8_mrs {φ σ c l : ℝ} (hc : 0 < c) (hl : 0 < l) (hφ : φ < 1) :
    φ * (c ^ φ * l ^ (1 - φ)) ^ (-σ) * c ^ (φ - 1) * l ^ (1 - φ) /
        ((1 - φ) * (c ^ φ * l ^ (1 - φ)) ^ (-σ) * c ^ φ * l ^ (1 - φ - 1)) =
      φ * l / ((1 - φ) * c) := by
  rw [Real.rpow_sub_one hc.ne', Real.rpow_sub_one hl.ne']
  have : 0 < (c ^ φ * l ^ (1 - φ)) ^ (-σ) := by positivity
  have : 0 < c ^ φ := by positivity
  have : 0 < l ^ (1 - φ) := by positivity
  have : 1 - φ ≠ 0 := by linarith
  field_simp

/-- The left side of (27.2.16) for Exercise 27.8, with `ℓ = 1 − ψc/h`, `H_c = ψ/h`,
`H_m = −ψc/h²`. -/
noncomputable def exG (φ ψ c h ρ : ℝ) : ℝ :=
  (1 - ρ) * (φ * (1 - ψ * c / h) / ((1 - φ) * c) - ψ / h) - ψ * c / h ^ 2

/-- LS, Exercise 27.8(a): the money-demand condition is homogeneous of degree `−1` in `(c, h)`:
`G(γc, γh, ρ) = G(c, h, ρ)/γ`. So if `x` is the demand at consumption `c`, `γx` is the demand at
`γc` (same `ρ = R_m/R`): money demand grows with the economy. -/
theorem exercise_27_8_a {φ ψ c x ρ γ : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (hγ : γ ≠ 0)
    (hφ : 1 - φ ≠ 0) :
    exG φ ψ (γ * c) (γ * x) ρ = exG φ ψ c x ρ / γ ∧
      (exG φ ψ c x ρ = 0 → exG φ ψ (γ * c) (γ * x) ρ = 0) := by
  have e : exG φ ψ (γ * c) (γ * x) ρ = exG φ ψ c x ρ / γ := by
    unfold exG; field_simp
  exact ⟨e, fun h => by rw [e, h, zero_div]⟩

/-- The multiplier `λ = u_c − u_ℓH_c` of (27.2.13) for Exercise 27.8. -/
noncomputable def exLam (φ σ ψ c l h : ℝ) : ℝ :=
  φ * c ^ (φ * (1 - σ) - 1) * l ^ ((1 - φ) * (1 - σ)) -
    (1 - φ) * c ^ (φ * (1 - σ)) * l ^ ((1 - φ) * (1 - σ) - 1) * (ψ / h)

/-- LS, Exercise 27.8(b): with `ℓ` constant and `c`, `h` growing at the rate `γ`,
`λ(γc, ℓ, γh) = γ^{φ(1−σ)−1} λ(c, ℓ, h)`. -/
theorem exercise_27_8_b_lambda {φ σ ψ c l h γ : ℝ} (hc : 0 < c) (hh : 0 < h) (hγ : 0 < γ) :
    exLam φ σ ψ (γ * c) l (γ * h) = γ ^ (φ * (1 - σ) - 1) * exLam φ σ ψ c l h := by
  unfold exLam
  rw [Real.mul_rpow hγ.le hc.le, Real.mul_rpow hγ.le hc.le]
  have e : γ ^ (φ * (1 - σ)) = γ ^ (φ * (1 - σ) - 1) * γ := by
    rw [← Real.rpow_add_one hγ.ne']; ring_nf
  rw [e]
  field_simp

/-- LS, Exercise 27.8(b): by (27.2.14), `R = λ_t/(βλ_{t+1}) = γ^{1−φ(1−σ)}/β`, which depends
on the growth rate; it is strictly increasing in `γ` when `φ(1 − σ) < 1`. -/
theorem exercise_27_8_b {φ σ ψ c l h γ β : ℝ} (hc : 0 < c) (hh : 0 < h) (hγ : 0 < γ)
    (hβ : β ≠ 0) (hlam : exLam φ σ ψ c l h ≠ 0) :
    exLam φ σ ψ c l h / (β * exLam φ σ ψ (γ * c) l (γ * h)) = γ ^ (1 - φ * (1 - σ)) / β ∧
      (φ * (1 - σ) < 1 → ∀ γ1 γ2 : ℝ, 0 < γ1 → γ1 < γ2 →
        γ1 ^ (1 - φ * (1 - σ)) / β < γ2 ^ (1 - φ * (1 - σ)) / β ∨ β < 0) := by
  refine ⟨?_, fun he γ1 γ2 h1 h12 => ?_⟩
  · rw [exercise_27_8_b_lambda hc hh hγ]
    have e : γ ^ (1 - φ * (1 - σ)) = (γ ^ (φ * (1 - σ) - 1))⁻¹ := by
      rw [← Real.rpow_neg hγ.le]; ring_nf
    rw [e]
    have : 0 < γ ^ (φ * (1 - σ) - 1) := by positivity
    field_simp
  · rcases lt_or_gt_of_ne hβ with hb | hb
    · right; exact hb
    · left
      exact div_lt_div_of_pos_right (Real.rpow_lt_rpow h1.le h12 (by linarith)) hb

/-- LS, Exercise 27.8(c): with a constant price level `p`, real balances `h_t = M_{t+1}/p` grow
at `γ > 1`, so seigniorage `(M_{t+1} − M_t)/p = h_t − h_{t−1} = (γ − 1)h_{t−1} > 0`. -/
theorem exercise_27_8_c {γ p h0 h1 M1 M2 : ℝ} (hγ : 1 < γ) (hh0 : 0 < h0)
    (h1d : M1 / p = h0) (h2d : M2 / p = h1) (hgrow : h1 = γ * h0) :
    (M2 - M1) / p = (γ - 1) * h0 ∧ 0 < (M2 - M1) / p := by
  have e : (M2 - M1) / p = (γ - 1) * h0 := by
    rw [sub_div, h1d, h2d, hgrow]; ring
  exact ⟨e, by rw [e]; exact mul_pos (by linarith) hh0⟩

end LS.FiscalMonetaryInflation

set_option linter.style.longLine false
#print axioms LS.FiscalMonetaryInflation.eq_27_2_7
#print axioms LS.FiscalMonetaryInflation.eq_27_2_8
#print axioms LS.FiscalMonetaryInflation.st_budget_bounded_iff
#print axioms LS.FiscalMonetaryInflation.st_lagrangian_deriv_c
#print axioms LS.FiscalMonetaryInflation.st_lagrangian_deriv_l
#print axioms LS.FiscalMonetaryInflation.st_lagrangian_deriv_b
#print axioms LS.FiscalMonetaryInflation.st_lagrangian_deriv_m
#print axioms LS.FiscalMonetaryInflation.eq_27_2_13
#print axioms LS.FiscalMonetaryInflation.eq_27_2_14
#print axioms LS.FiscalMonetaryInflation.eq_27_2_15
#print axioms LS.FiscalMonetaryInflation.eq_27_2_16
#print axioms LS.FiscalMonetaryInflation.stGm
#print axioms LS.FiscalMonetaryInflation.stGc
#print axioms LS.FiscalMonetaryInflation.stGρ
#print axioms LS.FiscalMonetaryInflation.st_Gm_pos
#print axioms LS.FiscalMonetaryInflation.st_Gρ_neg
#print axioms LS.FiscalMonetaryInflation.st_Gc_nonpos
#print axioms LS.FiscalMonetaryInflation.eq_27_2_17_signs
#print axioms LS.FiscalMonetaryInflation.st_zero_mono
#print axioms LS.FiscalMonetaryInflation.eq_27_2_17_mono
#print axioms LS.FiscalMonetaryInflation.st_moneyDemand_instance
#print axioms LS.FiscalMonetaryInflation.eq_27_2_21
#print axioms LS.FiscalMonetaryInflation.stGovBC
#print axioms LS.FiscalMonetaryInflation.st_footnote_5
#print axioms LS.FiscalMonetaryInflation.eq_27_2_22
#print axioms LS.FiscalMonetaryInflation.eq_27_2_23
#print axioms LS.FiscalMonetaryInflation.st_equilibrium_iff
#print axioms LS.FiscalMonetaryInflation.st_footnote_1
#print axioms LS.FiscalMonetaryInflation.doc_paths_scale
#print axioms LS.FiscalMonetaryInflation.doc_quantity_theory
#print axioms LS.FiscalMonetaryInflation.docRoots
#print axioms LS.FiscalMonetaryInflation.doc_high_root_exists
#print axioms LS.FiscalMonetaryInflation.doc_above_high_root
#print axioms LS.FiscalMonetaryInflation.doc_high_root_anti
#print axioms LS.FiscalMonetaryInflation.doc_quad_root_iff
#print axioms LS.FiscalMonetaryInflation.doc_quad_high
#print axioms LS.FiscalMonetaryInflation.doc_quad_low
#print axioms LS.FiscalMonetaryInflation.doc_lower_root_perverse
#print axioms LS.FiscalMonetaryInflation.doc_zero_inflation
#print axioms LS.FiscalMonetaryInflation.doc_uma_Rm
#print axioms LS.FiscalMonetaryInflation.doc_uma_p0_ambiguous
#print axioms LS.FiscalMonetaryInflation.eq_27_3_1
#print axioms LS.FiscalMonetaryInflation.doc_neutral_omo
#print axioms LS.FiscalMonetaryInflation.doc_friedman_satiation
#print axioms LS.FiscalMonetaryInflation.doc_friedman_surplus
#print axioms LS.FiscalMonetaryInflation.doc_legal_restrictions
#print axioms LS.FiscalMonetaryInflation.eq_27_3_2
#print axioms LS.FiscalMonetaryInflation.doc_obomo_first_term_pos
#print axioms LS.FiscalMonetaryInflation.doc_obomo_needs_lending
#print axioms LS.FiscalMonetaryInflation.doc_obomo_example
#print axioms LS.FiscalMonetaryInflation.doc_obomo_limit
#print axioms LS.FiscalMonetaryInflation.eq_27_3_3
#print axioms LS.FiscalMonetaryInflation.eq_27_3_4
#print axioms LS.FiscalMonetaryInflation.eq_27_3_5
#print axioms LS.FiscalMonetaryInflation.doc_ftpl_unique
#print axioms LS.FiscalMonetaryInflation.doc_peg
#print axioms LS.FiscalMonetaryInflation.doc_kw_e_constant
#print axioms LS.FiscalMonetaryInflation.eq_27_3_7
#print axioms LS.FiscalMonetaryInflation.eq_27_3_8
#print axioms LS.FiscalMonetaryInflation.eq_27_3_9
#print axioms LS.FiscalMonetaryInflation.eq_27_3_10
#print axioms LS.FiscalMonetaryInflation.eq_27_3_12
#print axioms LS.FiscalMonetaryInflation.doc_kw_zero_seigniorage
#print axioms LS.FiscalMonetaryInflation.eq_27_4_2
#print axioms LS.FiscalMonetaryInflation.sunEndow
#print axioms LS.FiscalMonetaryInflation.sun_endow_clear
#print axioms LS.FiscalMonetaryInflation.sun_pooling_budget
#print axioms LS.FiscalMonetaryInflation.sun_pooling_optimal
#print axioms LS.FiscalMonetaryInflation.sun_pooling_dominates
#print axioms LS.FiscalMonetaryInflation.sun_ftpl_targets
#print axioms LS.FiscalMonetaryInflation.sun_ftpl_e_one
#print axioms LS.FiscalMonetaryInflation.sun_ftpl_worthless
#print axioms LS.FiscalMonetaryInflation.fr_H_deriv_c
#print axioms LS.FiscalMonetaryInflation.fr_H_deriv_m
#print axioms LS.FiscalMonetaryInflation.eq_27_5_4
#print axioms LS.FiscalMonetaryInflation.eq_27_5_5
#print axioms LS.FiscalMonetaryInflation.fr_flow_consolidate
#print axioms LS.FiscalMonetaryInflation.eq_27_5_6
#print axioms LS.FiscalMonetaryInflation.fr_hh_deriv_c
#print axioms LS.FiscalMonetaryInflation.fr_hh_deriv_l
#print axioms LS.FiscalMonetaryInflation.fr_hh_deriv_m
#print axioms LS.FiscalMonetaryInflation.eq_27_5_9
#print axioms LS.FiscalMonetaryInflation.eq_27_5_10
#print axioms LS.FiscalMonetaryInflation.eq_27_5_11
#print axioms LS.FiscalMonetaryInflation.fr_impl_term
#print axioms LS.FiscalMonetaryInflation.eq_27_5_12
#print axioms LS.FiscalMonetaryInflation.frJ
#print axioms LS.FiscalMonetaryInflation.fr_J_deriv_c
#print axioms LS.FiscalMonetaryInflation.fr_J_deriv_l
#print axioms LS.FiscalMonetaryInflation.fr_J_deriv_m
#print axioms LS.FiscalMonetaryInflation.eq_27_5_14b
#print axioms LS.FiscalMonetaryInflation.fr_eq_27_5_14b_printed_false
#print axioms LS.FiscalMonetaryInflation.fr_printed_14b_theta_neg
#print axioms LS.FiscalMonetaryInflation.fr_bracket_nonneg
#print axioms LS.FiscalMonetaryInflation.fr_theta_pos
#print axioms LS.FiscalMonetaryInflation.eq_27_5_15
#print axioms LS.FiscalMonetaryInflation.fr_case_nu_gt_one
#print axioms LS.FiscalMonetaryInflation.fr_case_nu_eq_one
#print axioms LS.FiscalMonetaryInflation.fr_subst_15
#print axioms LS.FiscalMonetaryInflation.fr_case_nu_lt_one
#print axioms LS.FiscalMonetaryInflation.theorem_27_5_friedman
#print axioms LS.FiscalMonetaryInflation.fr_friedman_instance
#print axioms LS.FiscalMonetaryInflation.eq_27_5_17
#print axioms LS.FiscalMonetaryInflation.irK
#print axioms LS.FiscalMonetaryInflation.irCons
#print axioms LS.FiscalMonetaryInflation.irClo
#print axioms LS.FiscalMonetaryInflation.irCbar
#print axioms LS.FiscalMonetaryInflation.irU
#print axioms LS.FiscalMonetaryInflation.ir_A_pos
#print axioms LS.FiscalMonetaryInflation.ir_A_lt_one
#print axioms LS.FiscalMonetaryInflation.eq_27_6_3
#print axioms LS.FiscalMonetaryInflation.ir_symmetric
#print axioms LS.FiscalMonetaryInflation.ir_wage_deriv
#print axioms LS.FiscalMonetaryInflation.ir_elasticity
#print axioms LS.FiscalMonetaryInflation.eq_27_6_8
#print axioms LS.FiscalMonetaryInflation.eq_27_6_9
#print axioms LS.FiscalMonetaryInflation.ir_mu_pos_iff
#print axioms LS.FiscalMonetaryInflation.eq_27_6_10
#print axioms LS.FiscalMonetaryInflation.ir_log_form
#print axioms LS.FiscalMonetaryInflation.ir_forward_unique
#print axioms LS.FiscalMonetaryInflation.ir_log_abs_le
#print axioms LS.FiscalMonetaryInflation.ir_summable
#print axioms LS.FiscalMonetaryInflation.ir_tsum_const
#print axioms LS.FiscalMonetaryInflation.ir_cons_rec
#print axioms LS.FiscalMonetaryInflation.eq_27_6_11
#print axioms LS.FiscalMonetaryInflation.ir_eq_27_6_11_bounded_not_unique
#print axioms LS.FiscalMonetaryInflation.ir_cons_const
#print axioms LS.FiscalMonetaryInflation.ir_cons_xbar
#print axioms LS.FiscalMonetaryInflation.ir_cons_beta
#print axioms LS.FiscalMonetaryInflation.eq_27_6_12
#print axioms LS.FiscalMonetaryInflation.ir_u_le_one
#print axioms LS.FiscalMonetaryInflation.ir_u_strictMonoOn
#print axioms LS.FiscalMonetaryInflation.ir_u_strictConcave
#print axioms LS.FiscalMonetaryInflation.ir_ramsey
#print axioms LS.FiscalMonetaryInflation.eq_27_6_14
#print axioms LS.FiscalMonetaryInflation.ir_cbar_tendsto
#print axioms LS.FiscalMonetaryInflation.ir_preset_wage
#print axioms LS.FiscalMonetaryInflation.crWset
#print axioms LS.FiscalMonetaryInflation.crR
#print axioms LS.FiscalMonetaryInflation.crIsSPE
#print axioms LS.FiscalMonetaryInflation.cr_W_le
#print axioms LS.FiscalMonetaryInflation.cr_bound
#print axioms LS.FiscalMonetaryInflation.cr_path_const
#print axioms LS.FiscalMonetaryInflation.cr_trigger_cont
#print axioms LS.FiscalMonetaryInflation.cr_trigger_path
#print axioms LS.FiscalMonetaryInflation.crWhat
#print axioms LS.FiscalMonetaryInflation.crWFR
#print axioms LS.FiscalMonetaryInflation.crHat
#print axioms LS.FiscalMonetaryInflation.crFR
#print axioms LS.FiscalMonetaryInflation.cr_cons_values
#print axioms LS.FiscalMonetaryInflation.cr_hat_nash
#print axioms LS.FiscalMonetaryInflation.cr_hat_isSPE
#print axioms LS.FiscalMonetaryInflation.cr_hat_value
#print axioms LS.FiscalMonetaryInflation.cr_hat_worst
#print axioms LS.FiscalMonetaryInflation.cr_credible_iff
#print axioms LS.FiscalMonetaryInflation.cr_16_form
#print axioms LS.FiscalMonetaryInflation.eq_27_6_16
#print axioms LS.FiscalMonetaryInflation.cr_16_sufficient
#print axioms LS.FiscalMonetaryInflation.cr_eq_27_6_16_not_necessary
#print axioms LS.FiscalMonetaryInflation.cr_clo_strictAnti
#print axioms LS.FiscalMonetaryInflation.cr_more_credible_xbar
#print axioms LS.FiscalMonetaryInflation.cr_clo_tendsto
#print axioms LS.FiscalMonetaryInflation.cr_rhs_tendsto
#print axioms LS.FiscalMonetaryInflation.cr_limit_display
#print axioms LS.FiscalMonetaryInflation.cr_u_pos
#print axioms LS.FiscalMonetaryInflation.cr_limit_large_beta
#print axioms LS.FiscalMonetaryInflation.cr_limit_small_alpha
#print axioms LS.FiscalMonetaryInflation.exercise_27_1_budget
#print axioms LS.FiscalMonetaryInflation.exercise_27_1_identity
#print axioms LS.FiscalMonetaryInflation.exercise_27_1_a
#print axioms LS.FiscalMonetaryInflation.exercise_27_1_b
#print axioms LS.FiscalMonetaryInflation.exBrockEq
#print axioms LS.FiscalMonetaryInflation.exercise_27_2_a
#print axioms LS.FiscalMonetaryInflation.exBrockH
#print axioms LS.FiscalMonetaryInflation.exBrockRm
#print axioms LS.FiscalMonetaryInflation.exercise_27_2_b_unique
#print axioms LS.FiscalMonetaryInflation.exercise_27_2_c
#print axioms LS.FiscalMonetaryInflation.exBrockP
#print axioms LS.FiscalMonetaryInflation.exBrockM
#print axioms LS.FiscalMonetaryInflation.exercise_27_2_c_converse
#print axioms LS.FiscalMonetaryInflation.exercise_27_2_d
#print axioms LS.FiscalMonetaryInflation.exercise_27_2_d_continuum
#print axioms LS.FiscalMonetaryInflation.exercise_27_2_b_exists
#print axioms LS.FiscalMonetaryInflation.exercise_27_3_euler
#print axioms LS.FiscalMonetaryInflation.exercise_27_3_first_best
#print axioms LS.FiscalMonetaryInflation.exercise_27_3_invariance
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_a_utility
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_a_mrs
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_a
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_b
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_c_seigniorage
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_c_sup
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_c_root
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_c_inflation
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_d
#print axioms LS.FiscalMonetaryInflation.exercise_27_4_e
#print axioms LS.FiscalMonetaryInflation.exercise_27_5
#print axioms LS.FiscalMonetaryInflation.exercise_27_6_a
#print axioms LS.FiscalMonetaryInflation.exercise_27_6_b
#print axioms LS.FiscalMonetaryInflation.exercise_27_7_budget
#print axioms LS.FiscalMonetaryInflation.exercise_27_7_a
#print axioms LS.FiscalMonetaryInflation.exercise_27_7_b_inflation
#print axioms LS.FiscalMonetaryInflation.exercise_27_7_b_tax
#print axioms LS.FiscalMonetaryInflation.exercise_27_7_b_inelastic
#print axioms LS.FiscalMonetaryInflation.exercise_27_7_c
#print axioms LS.FiscalMonetaryInflation.exercise_27_8_mrs
#print axioms LS.FiscalMonetaryInflation.exG
#print axioms LS.FiscalMonetaryInflation.exercise_27_8_a
#print axioms LS.FiscalMonetaryInflation.exLam
#print axioms LS.FiscalMonetaryInflation.exercise_27_8_b_lambda
#print axioms LS.FiscalMonetaryInflation.exercise_27_8_b
#print axioms LS.FiscalMonetaryInflation.exercise_27_8_c
