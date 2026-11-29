/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import HMStationaryDistributions.EasyAggregation
import HMStationaryDistributions.PrecautionaryRate

/-!
# Heterogeneous productivity and the income distribution

Heer and Maußner (HM), §8.6, pp. 463–480 (the Heer–Trede model). Proved here:

* the mobility matrices (8.54)–(8.55): the diagonal entries of (8.54) are the row maxima and lie
  in `[0.409, 0.858]` (`eq_8_54_diagonal`); those of (8.55) are row maxima too
  (`eq_8_55_diagonal`); (8.55)'s first row sums to `1.02` and (8.54)'s first column to `1.248`
  (`eq_8_54_8_55_sums`);
* the productivities (8.59) average one (`eq_8_59_mean`); the transition matrix (8.60): rows
  1–4 sum to one but row 5 sums to `1.0001` (`eq_8_60_row_sums`); its re-employment
  probability is `π(ε₂|0) = 0.65 = 1 − π(0|0)` (`eq_8_60_reentry`); every stationary
  distribution has unemployment `8/73 ∈ (10.95%, 10.96%)` (`eq_8_60_unemployment`); the printed
  ergodic vector is stationary up to `10⁻⁴` (`eq_8_60_printed_ergodic`);
* the Gini coefficient of productivities (p. 476): `0.2540…` with equal quartile weights,
  `0.2768…` with the ergodic weights of the employed, `0.3560…` including the unemployed
  (`productivity_gini_values`);
* separable utility (8.64): its derivatives (`eq_8_64_deriv_c`, `eq_8_64_deriv_l`), the labour
  condition (8.65) (`eq_8_65`), its unique interior solution in closed form and the corner
  `l = 0` (`eq_8_65_solution`, `eq_8_65_unique`, `eq_8_65_corner`), the residual `R₁`
  (`residual_R1_zero_iff`), and the balanced-growth claim of p. 474: with constant hours,
  `η = 1` or `g = 0` (`balanced_growth_eta_one`);
* the equilibrium conditions: Walras' law (8.71) from the budgets (8.61)–(8.62), stationarity
  (8.72), the aggregates (8.69) and `G + B = T` (`eq_8_71_walras`); the value function
  solving the Bellman equation (8.70) is increasing in wealth (`value_monotone_in_k`, p. 477);
  Table 8.3's `K/Y = 4.57` gives `r = α Y/K − δ ∈ (3.87%, 3.88%)` (`table_8_3_rate`).

**Corrections.** p. 472 sets "`π(ε′ = ε₂|ε = 0) = 1 − π(ε′ = 0|ε = 0) = 0.35`"; by (8.60)
`π(0|0) = 0.35` and `π(ε₂|0) = 0.65`. The diagonal of (8.54) ranges over `0.409–0.858`
(p. 468), not `0.409–0.885` (p. 472). Row 5 of (8.60) sums to `1.0001`. The unemployment rate
is `8/73 = 10.959%` (printed `10.95%`, ergodic share `0.1095`). p. 476's wage Gini `0.254` is
the Gini of the four productivities with equal weights; with the stated ergodic distribution it
is `0.277` among the employed and `0.356` including the unemployed.
-/

namespace HM.StationaryDistributions

open Finset Matrix

/-! ### Mobility matrices and the productivity chain -/

/-- HM, (8.54), p. 468: US earnings mobility between quintiles, 1984–1989. -/
noncomputable def mobilityUS : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0.858, 0.116, 0.014, 0.006, 0.005; 0.186, 0.409, 0.300, 0.071, 0.034;
    0.071, 0.120, 0.470, 0.262, 0.076; 0.075, 0.068, 0.175, 0.465, 0.217;
    0.058, 0.041, 0.055, 0.183, 0.663]

/-- HM, (8.55), p. 468: German earnings mobility between quintiles, 2003–2007. -/
noncomputable def mobilityDE : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0.61, 0.23, 0.09, 0.04, 0.05; 0.18, 0.46, 0.24, 0.09, 0.02;
    0.08, 0.20, 0.44, 0.20, 0.08; 0.03, 0.07, 0.20, 0.46, 0.23;
    0.03, 0.04, 0.07, 0.22, 0.64]

/-- HM, p. 468: in (8.54) each diagonal entry is the maximum of its row, and the diagonal
ranges over `[0.409, 0.858]` (attained), so `0.885` (p. 472) is a misprint. -/
theorem eq_8_54_diagonal :
    (∀ i j, mobilityUS i j ≤ mobilityUS i i) ∧ (∀ i, 0.409 ≤ mobilityUS i i ∧
      mobilityUS i i ≤ 0.858) ∧ mobilityUS 0 0 = 0.858 ∧ mobilityUS 1 1 = 0.409 := by
  refine ⟨fun i j => ?_, fun i => ?_, by simp [mobilityUS], by simp [mobilityUS]⟩
  · fin_cases i <;> fin_cases j <;> norm_num [mobilityUS]
  · fin_cases i <;> norm_num [mobilityUS]

/-- HM, p. 468: in (8.55) each diagonal entry is the maximum of its row. -/
theorem eq_8_55_diagonal : ∀ i j, mobilityDE i j ≤ mobilityDE i i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [mobilityDE]

/-- HM, (8.54)–(8.55): the printed matrices are not exactly stochastic in the sense a
quintile-to-quintile matrix of a fixed population must be: (8.55)'s first row sums to `1.02`
and (8.54)'s first column to `1.248`. -/
theorem eq_8_54_8_55_sums :
    ∑ j, mobilityDE 0 j = 1.02 ∧ ∑ i, mobilityUS i 0 = 1.248 := by
  constructor <;> simp [Fin.sum_univ_five, mobilityDE, mobilityUS] <;> norm_num

/-- HM, (8.59), p. 471: the four nonzero productivities average one. -/
theorem eq_8_59_mean : ((0.4476 : ℝ) + 0.7851 + 1.0544 + 1.7129) / 4 = 1 := by norm_num

/-- HM, (8.60), p. 472: the productivity transition matrix (states `0, ε₂, …, ε₅`). -/
noncomputable def heerTredeP : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0.35, 0.65, 0, 0, 0; 0.08, 0.6751, 0.1702, 0.0364, 0.0383;
    0.08, 0.1651, 0.5162, 0.2003, 0.0384; 0.08, 0.0422, 0.1995, 0.5224, 0.1559;
    0.08, 0.0371, 0.0345, 0.1606, 0.6879]

/-- HM, (8.60): rows 1–4 sum to one; row 5 sums to `1.0001`. -/
theorem eq_8_60_row_sums :
    (∀ i : Fin 4, ∑ j, heerTredeP i.castSucc j = 1) ∧ ∑ j, heerTredeP 4 j = 1.0001 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_five, heerTredeP] <;> norm_num
  · simp [Fin.sum_univ_five, heerTredeP]; norm_num

/-- HM, p. 472: by (8.60), `π(0|0) = 0.35` and `π(ε₂|0) = 0.65 = 1 − π(0|0)`, not `0.35`;
re-employment is only into `ε₂`. -/
theorem eq_8_60_reentry :
    heerTredeP 0 0 = 0.35 ∧ heerTredeP 0 1 = 0.65 ∧ heerTredeP 0 1 = 1 - heerTredeP 0 0 ∧
      heerTredeP 0 1 ≠ 0.35 ∧ heerTredeP 0 2 = 0 ∧ heerTredeP 0 3 = 0 ∧ heerTredeP 0 4 = 0 := by
  simp [heerTredeP]; norm_num

/-- HM, pp. 472 and 476: every distribution `π` with `Σπ = 1` that is stationary in the
unemployment column of (8.60) has unemployment `π₀ = 8/73 ∈ (0.1095, 0.1096)`, since every
employed state loses its job with probability `0.08`. -/
theorem eq_8_60_unemployment (π : Fin 5 → ℝ) (hs : ∑ i, π i = 1)
    (hst : (π ᵥ* heerTredeP) 0 = π 0) :
    π 0 = 8 / 73 ∧ (0.1095 : ℝ) < 8 / 73 ∧ (8 / 73 : ℝ) < 0.1096 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  simp only [vecMul, dotProduct, Fin.sum_univ_five, heerTredeP] at hst hs
  norm_num at hst
  linarith

/-- HM, p. 476: the printed ergodic distribution `(0.1095, 0.3637, 0.2074, 0.1662, 0.1532)`
sums to one and is stationary for (8.60) up to `10⁻⁴` in every component. -/
theorem eq_8_60_printed_ergodic :
    let π : Fin 5 → ℝ := ![0.1095, 0.3637, 0.2074, 0.1662, 0.1532]
    ∑ i, π i = 1 ∧ ∀ j, |(π ᵥ* heerTredeP) j - π j| < 0.0001 := by
  intro π
  refine ⟨by simp [π, Fin.sum_univ_five]; norm_num, fun j => ?_⟩
  fin_cases j <;> simp [π, vecMul, dotProduct, Fin.sum_univ_five, heerTredeP] <;>
    norm_num [abs_lt]

/-- HM, p. 476: the Gini coefficient (8.16) of the productivities
`(0.4476, 0.7851, 1.0544, 1.7129)`: with equal weights `1/4` it is in `(0.2540, 0.2541)`
(the printed `0.254`); with the ergodic weights of the employed
`(0.3637, 0.2074, 0.1662, 0.1532)/0.8905` it is in `(0.2768, 0.2769)`; including the unemployed
(weight `0.1095`, productivity `0`) it is in `(0.3560, 0.3561)`. -/
theorem productivity_gini_values :
    let x4 : ℕ → ℝ := fun i => if i = 0 then 0.4476 else if i = 1 then 0.7851 else
      if i = 2 then 1.0544 else 1.7129
    let eq4 : ℕ → ℝ := fun _ => 1 / 4
    let emp : ℕ → ℝ := fun i => (if i = 0 then 0.3637 else if i = 1 then 0.2074 else
      if i = 2 then 0.1662 else 0.1532) / 0.8905
    let x5 : ℕ → ℝ := fun i => if i = 0 then 0 else x4 (i - 1)
    let all : ℕ → ℝ := fun i => if i = 0 then 0.1095 else emp (i - 1) * 0.8905
    (0.2540 < weightedGini eq4 x4 4 ∧ weightedGini eq4 x4 4 < 0.2541) ∧
    (0.2768 < weightedGini emp x4 4 ∧ weightedGini emp x4 4 < 0.2769) ∧
    (0.3560 < weightedGini all x5 5 ∧ weightedGini all x5 5 < 0.3561) := by
  intro x4 eq4 emp x5 all
  simp only [weightedGini, cumWealth, sum_range_succ, sum_range_zero, x4, eq4, emp, x5, all]
  norm_num

/-! ### Preferences and the labour condition -/

/-- HM, (8.64), p. 473: `u(c, 1 − l) = c^{1−η}/(1 − η) + γ₀(1 − l)^{1−γ₁}/(1 − γ₁)`. -/
noncomputable def htUtil (η γ0 γ1 c l : ℝ) : ℝ :=
  c ^ (1 - η) / (1 - η) + γ0 * (1 - l) ^ (1 - γ1) / (1 - γ1)

/-- HM, (8.64): `u_c = c^{−η}`. -/
theorem eq_8_64_deriv_c {η γ0 γ1 c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun c' => htUtil η γ0 γ1 c' l) (c ^ (-η)) c := by
  have h1 : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hd := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).div_const (1 - η)).add_const
    (γ0 * (1 - l) ^ (1 - γ1) / (1 - γ1))
  refine hd.congr_deriv ?_
  rw [show 1 - η - 1 = -η by ring]
  field_simp

/-- HM, (8.64): `∂u/∂l = −γ₀(1 − l)^{−γ₁}`. -/
theorem eq_8_64_deriv_l {η γ0 γ1 c l : ℝ} (hγ : γ1 ≠ 1) (hl : l < 1) :
    HasDerivAt (fun l' => htUtil η γ0 γ1 c l') (-(γ0 * (1 - l) ^ (-γ1))) l := by
  have h1 : (1 - γ1) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have hl' : (1 - l) ≠ 0 := by linarith
  have hd := ((((hasDerivAt_id l).const_sub 1).rpow_const (p := 1 - γ1)
    (Or.inl hl')).const_mul γ0).div_const (1 - γ1) |>.const_add (c ^ (1 - η) / (1 - η))
  refine hd.congr_deriv ?_
  simp only [id]
  rw [show 1 - γ1 - 1 = -γ1 by ring]
  field_simp

/-- HM, (8.65), p. 474: from `u_c = λ(1 + τ_c)` and `γ₀(1 − l)^{−γ₁} = λ(1 − τ_y)εw`,
`γ₀(1 − l)^{−γ₁}/c^{−η} = (1 − τ_y)εw/(1 + τ_c)`. -/
theorem eq_8_65 {η γ0 γ1 c l lam τc τy ε w : ℝ} (hc : 0 < c) (hτ : 0 < 1 + τc)
    (hfc : c ^ (-η) = lam * (1 + τc)) (hfl : γ0 * (1 - l) ^ (-γ1) = lam * ((1 - τy) * ε * w)) :
    γ0 * (1 - l) ^ (-γ1) / c ^ (-η) = (1 - τy) * ε * w / (1 + τc) := by
  have hp : 0 < c ^ (-η) := Real.rpow_pos_of_pos hc _
  rw [hfl, hfc]
  have : lam ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hfc
    linarith
  field_simp

/-- HM, (8.65) and Problem 8.6: for `c > 0` and `ω = (1 − τ_y)εw/(1 + τ_c) > 0`, the interior
labour supply `l = 1 − (γ₀c^η/ω)^{1/γ₁}` solves `γ₀(1 − l)^{−γ₁}c^η = ω`. -/
theorem eq_8_65_solution {η γ0 γ1 c ω : ℝ} (hγ0 : 0 < γ0) (hγ1 : 0 < γ1) (hc : 0 < c)
    (hω : 0 < ω) :
    γ0 * (1 - (1 - (γ0 * c ^ η / ω) ^ (1 / γ1))) ^ (-γ1) * c ^ η = ω := by
  have hb : 0 < γ0 * c ^ η / ω := by have := Real.rpow_pos_of_pos hc η; positivity
  rw [sub_sub_cancel, ← Real.rpow_mul hb.le, show 1 / γ1 * -γ1 = (-1 : ℝ) by field_simp,
    Real.rpow_neg_one]
  have := Real.rpow_pos_of_pos hc η
  field_simp

/-- HM, (8.65) and Problem 8.6: the labour condition has at most one solution `l < 1`, because
its left side `γ₀(1 − l)^{−γ₁}c^η` is strictly increasing in `l`. -/
theorem eq_8_65_unique {η γ0 γ1 c ω l₁ l₂ : ℝ} (hγ0 : 0 < γ0) (hγ1 : 0 < γ1) (hc : 0 < c)
    (h₁ : l₁ < 1) (h₂ : l₂ < 1) (e₁ : γ0 * (1 - l₁) ^ (-γ1) * c ^ η = ω)
    (e₂ : γ0 * (1 - l₂) ^ (-γ1) * c ^ η = ω) : l₁ = l₂ := by
  have hk : 0 < γ0 * c ^ η := mul_pos hγ0 (Real.rpow_pos_of_pos hc η)
  have h : (1 - l₁) ^ (-γ1) = (1 - l₂) ^ (-γ1) := by
    have : γ0 * c ^ η * (1 - l₁) ^ (-γ1) = γ0 * c ^ η * (1 - l₂) ^ (-γ1) := by
      linear_combination e₁ - e₂
    exact mul_left_cancel₀ hk.ne' this
  have hne : -γ1 ≠ 0 := by linarith
  have : ((1 - l₁) ^ (-γ1)) ^ (-γ1)⁻¹ = ((1 - l₂) ^ (-γ1)) ^ (-γ1)⁻¹ := by rw [h]
  rw [Real.rpow_rpow_inv (by linarith) hne, Real.rpow_rpow_inv (by linarith) hne] at this
  linarith

/-- HM, Problem 8.6: the interior solution satisfies `0 ≤ l` iff `γ₀c^η ≤ ω`; otherwise the
constraint `l ≥ 0` binds and labour is the corner `l = 0`. -/
theorem eq_8_65_corner {η γ0 γ1 c ω : ℝ} (hγ0 : 0 < γ0) (hγ1 : 0 < γ1) (hc : 0 < c)
    (hω : 0 < ω) : 0 ≤ 1 - (γ0 * c ^ η / ω) ^ (1 / γ1) ↔ γ0 * c ^ η ≤ ω := by
  have hb : 0 < γ0 * c ^ η / ω := by have := Real.rpow_pos_of_pos hc η; positivity
  rw [sub_nonneg]
  constructor
  · intro h
    by_contra hlt
    have h1 : 1 < γ0 * c ^ η / ω := (one_lt_div hω).2 (lt_of_not_ge hlt)
    have := Real.one_lt_rpow h1 (by positivity : 0 < 1 / γ1)
    linarith
  · intro h
    exact Real.rpow_le_one hb.le ((div_le_one hω).2 h) (by positivity)

/-- HM, p. 478: the residual `R₁ = u_l(1 + τ_c)/(u_c(1 − τ_y)wε) − 1` vanishes exactly when the
labour condition (8.65) holds. -/
theorem residual_R1_zero_iff {ul uc τc τy w ε : ℝ} (huc : uc ≠ 0) (hd : (1 - τy) * w * ε ≠ 0)
    (hτ : 1 + τc ≠ 0) :
    ul * (1 + τc) / (uc * ((1 - τy) * w * ε)) - 1 = 0 ↔
      ul / uc = (1 - τy) * w * ε / (1 + τc) := by
  rw [sub_eq_zero, div_eq_one_iff_eq (mul_ne_zero huc hd), div_eq_div_iff huc hτ]
  constructor <;> intro h <;> linarith

/-- HM, p. 474: with exogenous growth `c_{t+1}/c_t = w_{t+1}/w_t = 1 + g > 0` and constant
hours, (8.65) in two consecutive periods forces `(1 + g)^η = 1 + g`, hence `η = 1` or `g = 0`. -/
theorem balanced_growth_eta_one {η g : ℝ} (hg : 0 < 1 + g) (h : (1 + g) ^ η = 1 + g) :
    η = 1 ∨ g = 0 := by
  have hl := congrArg Real.log h
  rw [Real.log_rpow hg] at hl
  by_cases h0 : Real.log (1 + g) = 0
  · right
    rcases Real.log_eq_zero.1 h0 with h1 | h1 | h1 <;> linarith
  · left
    exact (mul_left_inj' h0).1 (by rw [one_mul]; exact hl)

/-! ### Equilibrium -/

/-- HM, (8.71), p. 476 (Walras' law): with a finitely supported stationary distribution (8.72)
over `(ε, k)`, the budgets (8.61)–(8.62)
`k′ = (1 + r)k + wεl − (1 + τ_c)c − τ_y(rk + wεl) + b·1_{ε=ε₁}` (unemployment pay `ub(ε)`),
the aggregates (8.69) `K = Σfk`, `L = Σfεl`, `C = Σfc`, `B = Σf ub`, tax revenue
`T = τ_y(rK + wL) + τ_cC` and the budget `G + B = T` (8.68), and factor payments
`wL + (r + δ)K = Y`, the goods market clears: `Y + (1 − δ)K = C + K + G`. -/
theorem eq_8_71_walras {E : Type*} [Fintype E] {p : E → E → ℝ} {k' c l : E × ℝ → ℝ}
    {ε ub : E → ℝ} {D : Finset (E × ℝ)} {f : E × ℝ → ℝ} {r w τc τy δ G Y : ℝ}
    (hp1 : ∀ e, ∑ e', p e e' = 1) (hst : IsStationaryFin p k' D f)
    (hbud : ∀ x ∈ D, k' x = (1 + r) * x.2 + w * ε x.1 * l x - (1 + τc) * c x -
      τy * (r * x.2 + w * ε x.1 * l x) + ub x.1)
    (hgov : G + ∑ x ∈ D, f x * ub x.1 = τy * (r * ∑ x ∈ D, f x * x.2 +
      w * ∑ x ∈ D, f x * (ε x.1 * l x)) + τc * ∑ x ∈ D, f x * c x)
    (hY : w * ∑ x ∈ D, f x * (ε x.1 * l x) + (r + δ) * ∑ x ∈ D, f x * x.2 = Y) :
    Y + (1 - δ) * ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * c x + ∑ x ∈ D, f x * x.2 + G := by
  have hK : ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * k' x := by
    rw [hst Prod.snd]
    refine sum_congr rfl fun x _ => ?_
    simp only [← sum_mul, hp1, one_mul]
  have e1 : ∀ x ∈ D, f x * k' x = (1 + r - τy * r) * (f x * x.2) +
      (w - τy * w) * (f x * (ε x.1 * l x)) - (1 + τc) * (f x * c x) + f x * ub x.1 :=
    fun x hx => by rw [hbud x hx]; ring
  have hsum : ∑ x ∈ D, f x * k' x = (1 + r - τy * r) * ∑ x ∈ D, f x * x.2 +
      (w - τy * w) * ∑ x ∈ D, f x * (ε x.1 * l x) - (1 + τc) * ∑ x ∈ D, f x * c x +
      ∑ x ∈ D, f x * ub x.1 := by
    rw [sum_congr rfl e1]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [← hY]
  linear_combination (-1 : ℝ) * hK + (-1 : ℝ) * hsum - hgov

/-- HM, p. 477: "the value function is a monotone increasing function of assets": if, for each
choice `ch = (k′, l)`, consumption `c(k, ch)` is nondecreasing in `k`, utility `U` is
nondecreasing, choices are feasible when `c > 0`, and `v(k)` is the maximum of
`U(c(k, ch)) + W(ch)` over feasible choices (`W(ch)` the discounted continuation value, which
does not depend on `k`), then `v` is nondecreasing. -/
theorem value_monotone_in_k {Ch : Type*} {c : ℝ → Ch → ℝ} {U : ℝ → ℝ} {W : Ch → ℝ}
    {v : ℝ → ℝ} (hc : ∀ ch, Monotone fun k => c k ch) (hU : Monotone U)
    (hv : ∀ k, IsGreatest {x | ∃ ch, 0 < c k ch ∧ x = U (c k ch) + W ch} (v k)) :
    Monotone v := by
  intro k₁ k₂ hk
  obtain ⟨⟨ch, hch, hx⟩, -⟩ := hv k₁
  have hc2 : c k₁ ch ≤ c k₂ ch := hc ch hk
  calc v k₁ = U (c k₁ ch) + W ch := hx
    _ ≤ U (c k₂ ch) + W ch := by linarith [hU hc2]
    _ ≤ v k₂ := (hv k₂).2 ⟨ch, lt_of_lt_of_le hch hc2, rfl⟩

/-- HM, Table 8.3 and p. 480: `K/Y = 4.57` with `α = 0.36`, `δ = 0.04` gives
`r = αY/K − δ ∈ (3.877%, 3.878%)` (printed `3.88%`). -/
theorem table_8_3_rate :
    (0.03877 : ℝ) < 0.36 / 4.57 - 0.04 ∧ (0.36 : ℝ) / 4.57 - 0.04 < 0.03878 := by
  constructor <;> norm_num

end HM.StationaryDistributions
