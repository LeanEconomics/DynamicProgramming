/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMOLGUncertainty.Shocks
import HMOLGUncertainty.Envelope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# End-of-chapter Problems 11.1–11.5

Heer and Maußner (HM), Problems 11.1–11.5, pp. 721–724: the analytic parts. The computations
(recalibrations, Ginis, impulse responses, second moments) are not formalised.

* **Problem 11.1(4), perfect annuities**: survivors receive `R k/φ^s`; the intermediaries pay out
  exactly the cohort's gross assets (zero profit), and the premium over `R k` paid to survivors
  equals the assets of the deceased, which the government no longer collects
  (`problem_11_1_annuity_zero_profit`, `problem_11_1_annuity_premium`).
* **Problem 11.1(5), bequests**: `ω(beq) = ω₀beq^{1−η}/(1 − η)` has `ω′ = ω₀beq^{−η}`
  (`problem_11_1_bequest_deriv`), and the last-period choice between consumption and bequests
  satisfies `u_c = β(1 + τ^c)ω′(beq)` at an interior optimum (`problem_11_1_bequest_foc`).
* **Problem 11.1(6), Trabandt–Uhlig utility**: the marginal rate of substitution
  `−u_l/u_c = κη(1 + 1/ϕ)c l^{1/ϕ}/(1 − κ(1 − η)l^{1+1/ϕ})` (`problem_11_1_tu_mrs`, from Chapter
  10's `tuUtil_hasDerivAt_c`, `tuUtil_hasDerivAt_l`).
* **Problem 11.3, Krusell–Ohanian–Ríos-Rull–Violante (P.11.3.1)**: constant returns to scale
  (`problem_11_3_crs`); the wages of unskilled and skilled labour (`problem_11_3_wage_low`,
  `problem_11_3_wage_high`) and the skill premium
  `w_H/w_L = ((1 − μ)(1 − α)/µ)X^{σ/ρ−1}H^{ρ−1}/L^{σ−1}`, `X = αK^ρ + (1 − α)H^ρ`
  (`problem_11_3_skill_premium`); for `σ > ρ` the premium strictly increases with capital —
  capital–skill complementarity — and for `σ < ρ` it decreases
  (`problem_11_3_complementarity`, `problem_11_3_substitutability`); the KORV elasticities
  `1/(1 − ρ) = 0.67`, `1/(1 − σ) = 1.67` give `σ > ρ` (`problem_11_3_korv_parameters`); the
  lagged pension indexation of item 2 (`problem_11_3_pension_indexation`).
* **Problem 11.4**: quarterly depreciation `δ_q = 1 − (1 − δ)^{1/4}` and discount factor
  `β_q = β^{1/4}` compound to the annual ones (`problem_11_4_quarterly`).
* **Problem 11.5**: the AR(1) for `ln G̃_t` has stationary mean `ln G̃`
  (`problem_11_5_mean`), and the middle point of a three-point Tauchen grid is that mean
  (`problem_11_5_middle_point`).
* Problem 11.2 (Newton on (11.38) between grid points) is computational; the condition it solves
  is `eq_11_38`.
-/

namespace HM.OLGUncertainty

open Real Filter Topology HM.OLGPerfectForesight

/-! ### Problem 11.1 -/

/-- **HM, Problem 11.1(4), p. 721: zero profits of perfect annuities.** A cohort of mass `N`
holding assets `k` with gross return `R`: the `φN` survivors each receive `Rk/φ`, in total the
cohort's gross assets `NRk`. -/
theorem problem_11_1_annuity_zero_profit {φ N R k : ℝ} (hφ : φ ≠ 0) :
    φ * N * (R * k / φ) = N * (R * k) := by
  field_simp

/-- HM, Problem 11.1(4): the survivors' premium over the market return equals the gross assets
of the deceased, `φN(Rk/φ − Rk) = (1 − φ)NRk`, so accidental bequests vanish (`Beq = 0`). -/
theorem problem_11_1_annuity_premium {φ N R k : ℝ} (hφ : φ ≠ 0) :
    φ * N * (R * k / φ - R * k) = (1 - φ) * N * (R * k) := by
  field_simp

/-- **HM, Problem 11.1(5), p. 721.** The bequest utility `ω(beq) = ω₀beq^{1−η}/(1 − η)` has
marginal utility `ω₀beq^{−η}`. -/
theorem problem_11_1_bequest_deriv {ω0 η beq : ℝ} (hη : η ≠ 1) (hb : 0 < beq) :
    HasDerivAt (fun b => ω0 * b ^ (1 - η) / (1 - η)) (ω0 * beq ^ (-η)) beq := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hb.ne')).const_mul ω0).div_const
    (1 - η)
  refine h.congr_deriv ?_
  rw [show 1 - η - 1 = -η by ring]
  field_simp

/-- HM, Problem 11.1(5): in the last period, with resources `M` split as
`(1 + τ^c)c + beq = M`, an interior optimum of `u(c, 1) + βω(beq)` satisfies
`u_c(c, 1) = β(1 + τ^c)ω₀beq^{−η}`. -/
theorem problem_11_1_bequest_foc {γ η ω0 β τc M c : ℝ} (hη : η ≠ 1) (hc : 0 < c)
    (hb : 0 < M - (1 + τc) * c)
    (hmax : IsLocalMax (fun c => cdUtil γ η c 0 + β * (ω0 * (M - (1 + τc) * c) ^ (1 - η) / (1 - η)))
      c) :
    γ * (c ^ (γ * (1 - η) - 1) * (1 - 0) ^ ((1 - γ) * (1 - η)))
      = β * (1 + τc) * (ω0 * (M - (1 + τc) * c) ^ (-η)) := by
  have hin : HasDerivAt (fun c => M - (1 + τc) * c) (-(1 + τc)) c := by
    simpa using ((hasDerivAt_id c).const_mul (1 + τc)).const_sub M
  have hω := (problem_11_1_bequest_deriv (ω0 := ω0) hη hb).comp c hin
  have hd := (cdUtil_hasDerivAt_c (γ := γ) (l := 0) hη hc (by norm_num)).add (hω.const_mul β)
  have h0 := hmax.hasDerivAt_eq_zero hd
  linarith

/-- **HM, Problem 11.1(6), p. 722: the Trabandt–Uhlig labour condition.** With
`X = 1 − κ(1 − η)l^{1+1/ϕ} > 0`, the ratio of `−u_l` to `u_c` (Chapter 10's derivatives) is
`κη(1 + 1/ϕ)c l^{1/ϕ}/X`. -/
theorem problem_11_1_tu_mrs {κ η ϕ c l : ℝ} (hc : 0 < c)
    (hX : 0 < 1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) :
    (κ * η * (1 + 1 / ϕ) * c ^ (1 - η) * (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) ^ (η - 1)
        * l ^ (1 / ϕ)) / (c ^ (-η) * (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) ^ η)
      = κ * η * (1 + 1 / ϕ) * c * l ^ (1 / ϕ) / (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) := by
  set X := 1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)
  rw [Real.rpow_sub_one hX.ne', Real.rpow_neg hc.le, show (1 : ℝ) - η = 1 + -η by ring,
    Real.rpow_add hc, Real.rpow_one, Real.rpow_neg hc.le]
  have h1 : 0 < c ^ η := Real.rpow_pos_of_pos hc η
  have h2 : 0 < X ^ η := Real.rpow_pos_of_pos hX η
  field_simp

/-! ### Problem 11.3: the nested CES technology of Krusell, Ohanian, Ríos-Rull and Violante -/

/-- HM, (P.11.3.1), p. 723: `Y = Z[µL^σ + (1 − µ)(αK^ρ + (1 − α)H^ρ)^{σ/ρ}]^{1/σ}` with unskilled
labour `L`, capital `K` and skilled labour `H`. -/
noncomputable def korvY (Z μ α σ ρ K L H : ℝ) : ℝ :=
  Z * (μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) ^ (1 / σ)

/-- **HM, Problem 11.3: (P.11.3.1) has constant returns to scale.** -/
theorem problem_11_3_crs {Z μ α σ ρ K L H t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hK : 0 < K) (hL : 0 < L) (hH : 0 < H) (ht : 0 < t) :
    korvY Z μ α σ ρ (t * K) (t * L) (t * H) = t * korvY Z μ α σ ρ K L H := by
  unfold korvY
  have hX : 0 ≤ α * K ^ ρ + (1 - α) * H ^ ρ := by
    have := Real.rpow_pos_of_pos hK ρ; have := Real.rpow_pos_of_pos hH ρ
    nlinarith
  have hQ : 0 ≤ μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ) := by
    have := Real.rpow_pos_of_pos hL σ; have := Real.rpow_nonneg hX (σ / ρ)
    nlinarith
  rw [Real.mul_rpow ht.le hK.le, Real.mul_rpow ht.le hL.le, Real.mul_rpow ht.le hH.le,
    show α * (t ^ ρ * K ^ ρ) + (1 - α) * (t ^ ρ * H ^ ρ)
      = t ^ ρ * (α * K ^ ρ + (1 - α) * H ^ ρ) by ring,
    Real.mul_rpow (Real.rpow_nonneg ht.le _) hX, ← Real.rpow_mul ht.le,
    mul_div_cancel₀ σ hρ,
    show μ * (t ^ σ * L ^ σ) + (1 - μ) * (t ^ σ * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ))
      = t ^ σ * (μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) by ring,
    Real.mul_rpow (Real.rpow_nonneg ht.le _) hQ, ← Real.rpow_mul ht.le, mul_one_div_cancel hσ,
    Real.rpow_one]
  ring

/-- **HM, Problem 11.3: the wage of unskilled labour** `w_L = ∂Y/∂L = Zµ L^{σ−1}Q^{1/σ−1}`,
`Q = µL^σ + (1 − µ)X^{σ/ρ}`. -/
theorem problem_11_3_wage_low {Z μ α σ ρ K L H : ℝ} (hσ : σ ≠ 0) (hL : 0 < L)
    (hQ : 0 < μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) :
    HasDerivAt (fun L => korvY Z μ α σ ρ K L H)
      (Z * (μ * L ^ (σ - 1)) * (μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ))
        ^ (1 / σ - 1)) L := by
  unfold korvY
  have hQd := ((Real.hasDerivAt_rpow_const (p := σ) (Or.inl hL.ne')).const_mul μ).add_const
    ((1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ))
  have h := (hQd.rpow_const (p := 1 / σ) (Or.inl hQ.ne')).const_mul Z
  refine h.congr_deriv ?_
  field_simp

/-- **HM, Problem 11.3: the wage of skilled labour**
`w_H = ∂Y/∂H = ZQ^{1/σ−1}(1 − µ)(1 − α)X^{σ/ρ−1}H^{ρ−1}`, `X = αK^ρ + (1 − α)H^ρ`. -/
theorem problem_11_3_wage_high {Z μ α σ ρ K L H : ℝ} (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hH : 0 < H)
    (hX : 0 < α * K ^ ρ + (1 - α) * H ^ ρ)
    (hQ : 0 < μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) :
    HasDerivAt (fun H => korvY Z μ α σ ρ K L H)
      (Z * (μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) ^ (1 / σ - 1)
        * ((1 - μ) * (1 - α) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1) * H ^ (ρ - 1))) H := by
  unfold korvY
  have hXd := ((Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hH.ne')).const_mul (1 - α)).const_add
    (α * K ^ ρ)
  have hXp := hXd.rpow_const (p := σ / ρ) (Or.inl hX.ne')
  have hQd := (hXp.const_mul (1 - μ)).const_add (μ * L ^ σ)
  have h := (hQd.rpow_const (p := 1 / σ) (Or.inl hQ.ne')).const_mul Z
  refine h.congr_deriv ?_
  field_simp

/-- HM, Problem 11.3: the skill premium `w_H/w_L`. -/
noncomputable def korvPremium (μ α σ ρ K L H : ℝ) : ℝ :=
  (1 - μ) * (1 - α) / μ * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1) * H ^ (ρ - 1) / L ^ (σ - 1)

/-- **HM, Problem 11.3: the skill premium** is the ratio of the two wages,
`w_H/w_L = ((1 − µ)(1 − α)/µ)X^{σ/ρ−1}H^{ρ−1}/L^{σ−1}` (independent of `Z`). -/
theorem problem_11_3_skill_premium {Z μ α σ ρ K L H Q : ℝ} (hZ : Z ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) (hQ : 0 < Q) :
    Z * Q ^ (1 / σ - 1) * ((1 - μ) * (1 - α) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1)
        * H ^ (ρ - 1)) / (Z * (μ * L ^ (σ - 1)) * Q ^ (1 / σ - 1))
      = korvPremium μ α σ ρ K L H := by
  have h1 : 0 < Q ^ (1 / σ - 1) := Real.rpow_pos_of_pos hQ _
  have h2 : 0 < L ^ (σ - 1) := Real.rpow_pos_of_pos hL _
  unfold korvPremium
  field_simp

/-- The derivative of the premium in capital: `C·α(σ − ρ)K^{ρ−1}X^{σ/ρ−2}` with
`C = (1 − µ)(1 − α)H^{ρ−1}/(µL^{σ−1})`. -/
theorem korvPremium_hasDerivAt {μ α σ ρ K L H : ℝ} (hK : 0 < K)
    (hX : 0 < α * K ^ ρ + (1 - α) * H ^ ρ) :
    HasDerivAt (fun K => korvPremium μ α σ ρ K L H)
      ((1 - μ) * (1 - α) / μ * (α * (ρ * K ^ (ρ - 1)) * (σ / ρ - 1)
        * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1 - 1)) * H ^ (ρ - 1) / L ^ (σ - 1)) K := by
  unfold korvPremium
  have hXd := ((Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hK.ne')).const_mul α).add_const
    ((1 - α) * H ^ ρ)
  have hXp := hXd.rpow_const (p := σ / ρ - 1) (Or.inl hX.ne')
  exact ((hXp.const_mul ((1 - μ) * (1 - α) / μ)).mul_const (H ^ (ρ - 1))).div_const
    (L ^ (σ - 1))

/-- **HM, Problem 11.3, p. 723: "If `σ > ρ`, capital is more complementary with skilled labor
than with unskilled labor"**: the skill premium strictly increases with capital. -/
theorem problem_11_3_complementarity {μ α σ ρ L H : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hH : 0 < H) (hρ : ρ ≠ 0) (hσρ : ρ < σ) :
    StrictMonoOn (fun K => korvPremium μ α σ ρ K L H) (Set.Ioi 0) := by
  have hX : ∀ K : ℝ, 0 < K → 0 < α * K ^ ρ + (1 - α) * H ^ ρ := fun K hK => by
    have := Real.rpow_pos_of_pos hK ρ; have := Real.rpow_pos_of_pos hH ρ; nlinarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun K hK =>
    (korvPremium_hasDerivAt hK (hX K hK)).continuousAt.continuousWithinAt) fun K hK => ?_
  rw [interior_Ioi] at hK
  rw [(korvPremium_hasDerivAt hK (hX K hK)).deriv]
  have hsign : α * (ρ * K ^ (ρ - 1)) * (σ / ρ - 1) = α * K ^ (ρ - 1) * (σ - ρ) := by
    field_simp
  rw [hsign]
  have := Real.rpow_pos_of_pos hK (ρ - 1)
  have := Real.rpow_pos_of_pos (hX K hK) (σ / ρ - 1 - 1)
  have := Real.rpow_pos_of_pos hH (ρ - 1)
  have := Real.rpow_pos_of_pos hL (σ - 1)
  have : 0 < (1 - μ) * (1 - α) / μ := by
    apply div_pos (mul_pos (by linarith) (by linarith)) hμ0
  have : 0 < σ - ρ := by linarith
  positivity

/-- HM, Problem 11.3: for `σ < ρ` the premium strictly decreases with capital. -/
theorem problem_11_3_substitutability {μ α σ ρ L H : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hH : 0 < H) (hρ : ρ ≠ 0) (hσρ : σ < ρ) :
    StrictAntiOn (fun K => korvPremium μ α σ ρ K L H) (Set.Ioi 0) := by
  have hX : ∀ K : ℝ, 0 < K → 0 < α * K ^ ρ + (1 - α) * H ^ ρ := fun K hK => by
    have := Real.rpow_pos_of_pos hK ρ; have := Real.rpow_pos_of_pos hH ρ; nlinarith
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun K hK =>
    (korvPremium_hasDerivAt hK (hX K hK)).continuousAt.continuousWithinAt) fun K hK => ?_
  rw [interior_Ioi] at hK
  rw [(korvPremium_hasDerivAt hK (hX K hK)).deriv]
  have hsign : α * (ρ * K ^ (ρ - 1)) * (σ / ρ - 1) = -(α * K ^ (ρ - 1) * (ρ - σ)) := by
    field_simp
    ring
  rw [hsign]
  have h1 := Real.rpow_pos_of_pos hK (ρ - 1)
  have h2 := Real.rpow_pos_of_pos (hX K hK) (σ / ρ - 1 - 1)
  have h3 := Real.rpow_pos_of_pos hH (ρ - 1)
  have h4 := Real.rpow_pos_of_pos hL (σ - 1)
  have h5 : 0 < (1 - μ) * (1 - α) / μ := by
    apply div_pos (mul_pos (by linarith) (by linarith)) hμ0
  have h6 : 0 < ρ - σ := by linarith
  have : 0 < (1 - μ) * (1 - α) / μ * (α * K ^ (ρ - 1) * (ρ - σ)
      * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1 - 1)) * H ^ (ρ - 1) / L ^ (σ - 1) := by
    positivity
  have heq : (1 - μ) * (1 - α) / μ * (-(α * K ^ (ρ - 1) * (ρ - σ))
      * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1 - 1)) * H ^ (ρ - 1) / L ^ (σ - 1)
      = -((1 - μ) * (1 - α) / μ * (α * K ^ (ρ - 1) * (ρ - σ)
      * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1 - 1)) * H ^ (ρ - 1) / L ^ (σ - 1)) := by ring
  rw [heq]
  linarith

/-- HM, Problem 11.3, p. 723: the KORV elasticities `1/(1 − ρ) = 0.67` and `1/(1 − σ) = 1.67`
give `ρ = 1 − 1/0.67 < 0 < σ = 1 − 1/1.67`, so `σ > ρ`: capital–skill complementarity. -/
theorem problem_11_3_korv_parameters :
    1 / (1 - (1 - 1 / 0.67 : ℝ)) = 0.67 ∧ 1 / (1 - (1 - 1 / 1.67 : ℝ)) = 1.67 ∧
      (1 - 1 / 0.67 : ℝ) < 0 ∧ 0 < (1 - 1 / 1.67 : ℝ) ∧ (1 - 1 / 0.67 : ℝ) < 1 - 1 / 1.67 := by
  norm_num

/-- HM, Problem 11.3, item 2: `(p̃en_t − p̃en)/p̃en = (w_{t−1} − w)/w` is
`p̃en_t = p̃en·w_{t−1}/w`. -/
theorem problem_11_3_pension_indexation {pen pent w wlag : ℝ} (hpen : pen ≠ 0) (hw : w ≠ 0) :
    (pent - pen) / pen = (wlag - w) / w ↔ pent = pen * wlag / w := by
  rw [div_eq_div_iff hpen hw]
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp

/-! ### Problems 11.4 and 11.5 -/

/-- **HM, Problem 11.4: recalibration to quarters.** `δ_q = 1 − (1 − δ)^{1/4}` and
`β_q = β^{1/4}` compound to the annual rates: `(1 − δ_q)⁴ = 1 − δ`, `β_q⁴ = β`. -/
theorem problem_11_4_quarterly {δ β : ℝ} (hδ : δ ≤ 1) (hβ : 0 ≤ β) :
    (1 - (1 - (1 - δ) ^ ((1 : ℝ) / 4))) ^ 4 = 1 - δ ∧ (β ^ ((1 : ℝ) / 4)) ^ 4 = β := by
  constructor
  · rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]
    norm_num

/-- **HM, Problem 11.5, p. 724.** The process `ln G̃_t = ρ ln G̃_{t−1} + (1 − ρ)ln G̃ + ε_t` has the
stationary mean `ln G̃`: `m = ρm + (1 − ρ)ln G̃` iff `m = ln G̃` (`ρ ≠ 1`). -/
theorem problem_11_5_mean {ρ m lG : ℝ} (hρ : ρ ≠ 1) : m = ρ * m + (1 - ρ) * lG ↔ m = lG := by
  constructor
  · intro h
    have : (1 - ρ) * (m - lG) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (by linarith : ρ = 1) hρ
    · linarith
  · intro h; rw [h]; ring

/-- **HM, Problem 11.5(3)**: "Let the middle point correspond to the one in the nonstochastic
steady state": the middle point of a three-point Tauchen grid (Algorithm 16.4.1) is the mean
`0` of the (demeaned) process. -/
theorem problem_11_5_middle_point {ρ σ lam : ℝ} {hn : 2 ≤ 3} {hρ : |ρ| < 1} {hσ : 0 < σ}
    {hlam : 0 < lam} : (HM.DifferenceEquations.hmTauchen ρ σ lam 3 hn hρ hσ hlam).x 1 = 0 := by
  have h := (HM.DifferenceEquations.algorithm_16_4_1_grid (ρ := ρ) (σ := σ) (lam := lam) (n := 3)
    (hn := hn) (hρ := hρ) (hσ := hσ) (hlam := hlam)).2.2 1 (by norm_num)
  norm_num at h
  linarith

end HM.OLGUncertainty
