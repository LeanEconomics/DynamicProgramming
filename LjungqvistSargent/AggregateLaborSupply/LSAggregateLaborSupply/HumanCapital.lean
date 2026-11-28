/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAggregateLaborSupply.Basic
import LSAggregateLaborSupply.PowerLog
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ben-Porath human capital

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.6,
pp. 1337-1343. Investing `m ≥ 0` goods once gives human capital `h = m^γ`, `γ ∈ (0, 1)`;
labour income is taxed at `τ ∈ (0, 1)` and a fraction `ε ∈ [0, 1]` of `m` is deductible, so
lifetime income is `I(m, T) = (1 − τ)wm^γT − (1 − τε)m` (31.6.3).

* (31.6.4a): for each `T > 0`, `m*(T)` with `m*^{1−γ} = γ(1−τ)wT/(1 − τε)` maximises `I(·, T)`
  (`eq_31_6_4a`, by the weighted AM-GM inequality), and `I(m*(T), T) = A′T^{1/(1−γ)}`
  (`hc_Ystar`). (31.6.4b) holds at the optimum (`eq_31_6_4b`).
* (31.6.5): `T = 1/((1 − γ)B)` and `m*(T)` maximise `log I(m, T) − BT` (`eq_31_6_5`); with
  `ε = 1` investment does not depend on `τ` (`hc_eps1_invariant`);
  with `ε = 0`, `h = [γ(1 − τ)wT]^{γ/(1−γ)}` (`hc_h_eps0`), whose elasticity with respect to
  `1 − τ` is `γ/(1 − γ)` (`hc_elasticity`).
* Lotteries (31.6.6)-(31.6.8): `m^{1−γ} = γ(1 − τ)w/(1 − τε)` and `ψ = 1/B` (`eq_31_6_8`);
  lottery agents work less and invest more (`hc_lottery_less`, `hc_lottery_invest_more`).
* **Prescott taxation (31.6.9)-(31.6.14).** The `m`-condition is unchanged (`eq_31_6_11`);
  at the budget-balancing transfer (31.6.9), `T*` of (31.6.13) satisfies (31.6.12) and the
  first-order condition (`eq_31_6_12`, `hc_foc_Tstar`). **As with (31.4.9), income is convex in
  `T` and `T*` is an equilibrium iff `BT* ≤ log(k/(k − BT*))`, `k = 1/(1 − γ)`**
  (`eq_31_6_13`); it fails for `ε = 1`, `γ = τ = 1/2`, `B = 2` (`eq_31_6_13_counterexample`)
  and holds for `ε = 1`, `γ = 1/2`, `τ = 1/8`, `B = 2` (`eq_31_6_13_instance`). (31.6.14) at `ε = 1`
  (`eq_31_6_14`); the career is shorter than without rebates (`hc_shorter`).
* The lottery case (31.6.15)-(31.6.16), "left as an exercise": `ψ*` is the planner's optimum
  (`eq_31_6_15`), `ψ* < 1/B` (`hc_psi_lt`), and `ψ* = (1 − τ)/B` at `ε = 1` (`eq_31_6_16`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-- Lifetime income (31.6.3), `I(m, T) = (1 − τ)wm^γT − (1 − τε)m`. -/
noncomputable def hcInc (τ ε w γ m T : ℝ) : ℝ := (1 - τ) * w * m ^ γ * T - (1 - τ * ε) * m

/-- The coefficient `a = γ(1 − τ)w/(1 − τε)` of (31.6.4a). -/
noncomputable def hcA (τ ε w γ : ℝ) : ℝ := γ * (1 - τ) * w / (1 - τ * ε)

/-- The investment `m*(T) = (aT)^{1/(1−γ)}`, i.e. `m*^{1−γ} = aT` (31.6.4a). -/
noncomputable def hcMs (a γ T : ℝ) : ℝ := (a * T) ^ (1 - γ)⁻¹

/-- `A′ = (1 − γ)(1 − τ)wa^{γ/(1−γ)}`, so that `I(m*(T), T) = A′T^{1/(1−γ)}`. -/
noncomputable def hcAp (τ ε w γ : ℝ) : ℝ :=
  (1 - γ) * (1 - τ) * w * hcA τ ε w γ ^ ((1 - γ)⁻¹ * γ)

theorem hc_one_sub_te_pos {τ ε : ℝ} (hτ1 : τ < 1) (hε1 : ε ≤ 1) (hτ0 : 0 ≤ τ) :
    0 < 1 - τ * ε := by nlinarith

theorem hc_A_pos {τ ε w γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) : 0 < hcA τ ε w γ := by
  unfold hcA
  have := hc_one_sub_te_pos hτ1 hε1 hτ0
  have : 0 < 1 - τ := by linarith
  positivity

/-- `m*(T)^{1−γ} = aT`. -/
theorem hc_Ms_pow {a γ T : ℝ} (hγ1 : γ < 1) (h : 0 ≤ a * T) : hcMs a γ T ^ (1 - γ) = a * T := by
  unfold hcMs; exact Real.rpow_inv_rpow h (by linarith)

theorem hc_Ms_pos {a γ T : ℝ} (h : 0 < a * T) : 0 < hcMs a γ T := Real.rpow_pos_of_pos h _

/-- **The weighted AM-GM step**: if `γAm*^{γ−1} = c`, then `m*` maximises `Am^γ − cm` over
`m ≥ 0`. -/
theorem hc_inc_max {A c γ ms : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hms : 0 < ms)
    (hfoc : γ * A * ms ^ (γ - 1) = c) {m : ℝ} (hm : 0 ≤ m) :
    A * m ^ γ - c * m ≤ A * ms ^ γ - c * ms := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hγ0.le (by linarith : 0 ≤ 1 - γ) hm
    hms.le (by ring)
  have hq : 0 < ms ^ (γ - 1) := Real.rpow_pos_of_pos hms _
  have h1 : ms ^ (1 - γ) * ms ^ (γ - 1) = 1 := by
    rw [← Real.rpow_add hms]; simp
  have h2 : ms ^ (γ - 1) * ms = ms ^ γ := by
    rw [← Real.rpow_add_one hms.ne']; ring_nf
  have h3 := mul_le_mul_of_nonneg_left hamgm (mul_pos hA hq).le
  have h4 : A * ms ^ (γ - 1) * (m ^ γ * ms ^ (1 - γ)) = A * m ^ γ := by
    rw [show A * ms ^ (γ - 1) * (m ^ γ * ms ^ (1 - γ)) =
      A * m ^ γ * (ms ^ (1 - γ) * ms ^ (γ - 1)) by ring, h1, mul_one]
  rw [h4] at h3
  have h5 : A * ms ^ (γ - 1) * (γ * m + (1 - γ) * ms) = c * m + (1 - γ) * A * ms ^ γ := by
    rw [← hfoc, ← h2]; ring
  rw [h5] at h3
  have h6 : A * ms ^ γ - c * ms = (1 - γ) * A * ms ^ γ := by
    rw [← hfoc, ← h2]; ring
  linarith

/-- The first-order condition for `m*(T)`: `γ(1 − τ)wT · m*^{γ−1} = 1 − τε`. -/
theorem hc_Ms_foc {τ ε w γ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) :
    γ * ((1 - τ) * w * T) * hcMs (hcA τ ε w γ) γ T ^ (γ - 1) = 1 - τ * ε := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have hp := hc_Ms_pow (T := T) hγ1 (mul_pos ha hT).le
  have hms := hc_Ms_pos (γ := γ) (mul_pos ha hT)
  have : hcMs (hcA τ ε w γ) γ T ^ (γ - 1) = (hcA τ ε w γ * T)⁻¹ := by
    rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg hms.le, hp]
  rw [this]
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have : (1 - τ) ≠ 0 := by linarith
  unfold hcA
  field_simp

/-- **(31.6.4a)**, LS p. 1338: for `T > 0`, `m*(T)` maximises lifetime income `I(·, T)` over
`m ≥ 0`. -/
theorem eq_31_6_4a {τ ε w γ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) {m : ℝ} (hm : 0 ≤ m) :
    hcInc τ ε w γ m T ≤ hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ T) T := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have h := hc_inc_max (A := (1 - τ) * w * T) (c := 1 - τ * ε) (by
    have : 0 < 1 - τ := by linarith
    positivity) hγ0 hγ1 (hc_Ms_pos (mul_pos ha hT))
    (hc_Ms_foc hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT) hm
  unfold hcInc
  linarith

/-- **The maximal income** `I(m*(T), T) = A′T^{1/(1−γ)}` for `T > 0`. -/
theorem hc_Ystar {τ ε w γ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) :
    hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ T) T = hcAp τ ε w γ * T ^ (1 - γ)⁻¹ := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  set ms := hcMs (hcA τ ε w γ) γ T
  have hms : 0 < ms := hc_Ms_pos (mul_pos ha hT)
  have hfoc := hc_Ms_foc hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT
  have h2 : ms ^ (γ - 1) * ms = ms ^ γ := by
    rw [← Real.rpow_add_one hms.ne']; ring_nf
  -- `I(m*) = (1 − γ)(1 − τ)wT m*^γ`
  have hv : hcInc τ ε w γ ms T = (1 - γ) * ((1 - τ) * w * T) * ms ^ γ := by
    unfold hcInc; rw [← hfoc, ← h2]; ring
  -- `m*^γ = a^{kγ}T^{kγ}`
  have hg : ms ^ γ = hcA τ ε w γ ^ ((1 - γ)⁻¹ * γ) * T ^ ((1 - γ)⁻¹ * γ) := by
    simp only [ms, hcMs]
    rw [← Real.rpow_mul (mul_pos ha hT).le, Real.mul_rpow ha.le hT.le]
  have hk : T * T ^ ((1 - γ)⁻¹ * γ) = T ^ (1 - γ)⁻¹ := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    field_simp [show (1 - γ) ≠ 0 by linarith]
    ring
  rw [hv, hg, hcAp, ← hk]; ring

/-- **(31.6.4b)**, LS p. 1338: at `T* = 1/((1 − γ)B)` and `m* = m*(T*)`,
`T* = 1/B + ((1 − τε)/(1 − τ))m*^{1−γ}/w`. -/
theorem eq_31_6_4b {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    1 / ((1 - γ) * B) = 1 / B + (1 - τ * ε) / (1 - τ) *
      hcMs (hcA τ ε w γ) γ (1 / ((1 - γ) * B)) ^ (1 - γ) / w := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have hT : 0 < 1 / ((1 - γ) * B) := by
    have : 0 < 1 - γ := by linarith
    positivity
  rw [hc_Ms_pow hγ1 (mul_pos ha hT).le]
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have : (1 - τ) ≠ 0 := by linarith
  have : (1 - γ) ≠ 0 := by linarith
  unfold hcA
  field_simp
  ring

/-- `log I(m*(T), T) = log A′ + k log T` with `k = 1/(1 − γ)`. -/
theorem hc_log_Ystar {τ ε w γ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) :
    Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ T) T) =
      Real.log (hcAp τ ε w γ) + (1 - γ)⁻¹ * Real.log T := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have hAp : 0 < hcAp τ ε w γ := by
    unfold hcAp
    have : 0 < 1 - γ := by linarith
    have : 0 < 1 - τ := by linarith
    have := Real.rpow_pos_of_pos ha ((1 - γ)⁻¹ * γ)
    positivity
  rw [hc_Ystar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT, Real.log_mul hAp.ne'
    (Real.rpow_pos_of_pos hT _).ne', Real.log_rpow hT]

/-- **(31.6.5)**, LS p. 1339: `T* = 1/((1 − γ)B)` with `m*(T*)` maximises
`log I(m, T) − BT` over all `m ≥ 0`, `T > 0` with positive consumption; the career length is
invariant to the tax. -/
theorem eq_31_6_5 {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) {m T : ℝ} (hm : 0 ≤ m) (hT : 0 < T)
    (hI : 0 < hcInc τ ε w γ m T) :
    Real.log (hcInc τ ε w γ m T) - B * T ≤
      Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ (1 / ((1 - γ) * B)))
        (1 / ((1 - γ) * B))) - B * (1 / ((1 - γ) * B)) := by
  have hγ' : 0 < 1 - γ := by linarith
  have hTs : 0 < 1 / ((1 - γ) * B) := by positivity
  have h1 := Real.log_le_log hI (eq_31_6_4a hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT hm)
  rw [hc_log_Ystar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT] at h1
  rw [hc_log_Ystar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hTs]
  have h2 := basic_logAffine_max (K := (1 - γ)⁻¹) (a := 0) (b := 1) (B := B)
    (Rh := 1 / ((1 - γ) * B)) (by positivity) (by simpa using hTs) (by field_simp; ring)
    (R := T) (by simpa using hT)
  unfold logAffine at h2
  simp only [zero_add, one_mul] at h2
  linarith

/-- LS p. 1339: with full deductibility `ε = 1` the investment rule does not depend on the
tax: `a = γ(1 − τ)w/(1 − τ) = γw`, so `m*(T) = (γwT)^{1/(1−γ)}`. -/
theorem hc_eps1_invariant {τ w γ : ℝ} (hτ1 : τ < 1) : hcA τ 1 w γ = γ * w := by
  unfold hcA
  have : (1 - τ) ≠ 0 := by linarith
  rw [mul_one]
  field_simp

/-- LS p. 1339: with `ε = 0`, `h = m*^γ = [γ(1 − τ)wT]^{γ/(1−γ)}`. -/
theorem hc_h_eps0 {τ w γ T : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hγ0 : 0 < γ) (hT : 0 < T) :
    hcMs (hcA τ 0 w γ) γ T ^ γ = (γ * (1 - τ) * w * T) ^ (γ / (1 - γ)) := by
  unfold hcMs hcA
  have : 0 < γ * (1 - τ) * w / (1 - τ * 0) * T := by
    have : 0 < 1 - τ := by linarith
    simp only [mul_zero, sub_zero, div_one]; positivity
  rw [← Real.rpow_mul this.le]
  simp only [mul_zero, sub_zero, div_one]
  congr 1
  field_simp

/-- **The elasticity `γ/(1 − γ)`** (LS p. 1339): a quantity `K(1 − τ)^e` has elasticity `e`
with respect to `1 − τ`: `d log(K e^{se})/ds = e` with `s = log(1 − τ)`. -/
theorem hc_elasticity {K e : ℝ} (hK : 0 < K) (s : ℝ) :
    HasDerivAt (fun s => Real.log (K * Real.exp s ^ e)) e s := by
  have : (fun s => Real.log (K * Real.exp s ^ e)) = fun s => Real.log K + e * s := by
    funext s
    rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos (Real.exp_pos s) _).ne',
      Real.log_rpow (Real.exp_pos s), Real.log_exp]
  rw [this]
  simpa using ((hasDerivAt_id s).const_mul e).const_add (Real.log K)

/-- With `ε = 0`, `h = (1 − τ)^{γ/(1−γ)} (γwT)^{γ/(1−γ)}`: proportional to
`(1 − τ)^{γ/(1−γ)}`, elasticity `γ/(1 − γ)` (LS p. 1339). -/
theorem hc_h_eps0_factor {τ w γ T : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hγ0 : 0 < γ)
    (hT : 0 < T) :
    hcMs (hcA τ 0 w γ) γ T ^ γ = (γ * w * T) ^ (γ / (1 - γ)) * (1 - τ) ^ (γ / (1 - γ)) := by
  rw [hc_h_eps0 hτ1 hw hγ0 hT, ← Real.mul_rpow (by positivity) (by linarith)]
  congr 1; ring

/-- **(31.6.8)**, LS p. 1340: the lottery planner's `m_L = m*(1)` (31.6.8a) and `ψ = 1/B`
(31.6.8b) maximise `log(ψI(m, 1)) − Bψ` over `m ≥ 0`, `ψ > 0` with positive consumption. -/
theorem eq_31_6_8 {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) {m ψ : ℝ} (hm : 0 ≤ m) (hψ : 0 < ψ)
    (hI : 0 < ψ * hcInc τ ε w γ m 1) :
    Real.log (ψ * hcInc τ ε w γ m 1) - B * ψ ≤
      Real.log (1 / B * hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1) - B * (1 / B) := by
  have hle := eq_31_6_4a hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 one_pos hm
  have hIs : 0 < hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 := by
    have := (pos_iff_pos_of_mul_pos hI).1 hψ; linarith
  have h1 := Real.log_le_log hI (mul_le_mul_of_nonneg_left hle hψ.le)
  have h2 := basic_logAffine_max (K := 1) (a := 0) (b := hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1)
    (B := B) (Rh := 1 / B) zero_le_one (by positivity) (by field_simp; ring) (R := ψ)
    (by positivity)
  unfold logAffine at h2
  simp only [zero_add, one_mul] at h2
  rw [mul_comm (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1) ψ,
    mul_comm (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1) (1 / B)] at h2
  linarith

/-- LS p. 1340: **lottery agents work less**, `1/B < 1/((1 − γ)B)`. -/
theorem hc_lottery_less {γ B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    1 / B < 1 / ((1 - γ) * B) := by
  apply one_div_lt_one_div_of_lt (by nlinarith); nlinarith

/-- LS pp. 1340-1341: **the planner invests more per worker** when the time-averaging career
`T* < 1`: `m*(T*) < m*(1)`. -/
theorem hc_lottery_invest_more {a γ T : ℝ} (ha : 0 < a) (hγ1 : γ < 1) (hT : 0 < T)
    (hT1 : T < 1) : hcMs a γ T < hcMs a γ 1 := by
  unfold hcMs
  exact Real.rpow_lt_rpow (by positivity) (by nlinarith) (inv_pos.2 (by linarith))

/-- **(31.6.11)**, LS p. 1341: with a lump-sum transfer `x` the investment condition is
unchanged: `m*(T)` maximises `log(I(m, T) + x)` over `m ≥ 0`. -/
theorem eq_31_6_11 {τ ε w γ T x : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) {m : ℝ} (hm : 0 ≤ m)
    (hc : 0 < hcInc τ ε w γ m T + x) :
    Real.log (hcInc τ ε w γ m T + x) ≤
      Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ T) T + x) :=
  Real.log_le_log hc (by linarith [eq_31_6_4a hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT hm])

/-- `T*` of (31.6.13). -/
noncomputable def hcTs (τ ε γ B : ℝ) : ℝ := (1 - τ) / ((1 - γ * ((1 - τ) / (1 - τ * ε))) * B)

/-- The balanced-budget transfer (31.6.9), `x = τwh*T* − τεm*`. -/
noncomputable def hcX (τ ε w γ B : ℝ) : ℝ :=
  τ * w * hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B) ^ γ * hcTs τ ε γ B -
    τ * ε * hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B)

theorem hc_denom_pos {τ ε γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε1 : ε ≤ 1)
    (hγ1 : γ < 1) (hγ0 : 0 < γ) : 0 < 1 - γ * ((1 - τ) / (1 - τ * ε)) := by
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have : (1 - τ) / (1 - τ * ε) ≤ 1 := (div_le_one h1).2 (by nlinarith)
  nlinarith

theorem hc_denom_pos' {τ ε γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε1 : ε ≤ 1) (hγ1 : γ < 1) :
    0 < 1 - τ * ε - (1 - τ) * γ := by nlinarith

theorem hc_Ts_pos {τ ε γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) : 0 < hcTs τ ε γ B := by
  unfold hcTs
  have := hc_denom_pos hτ0 hτ1 hε1 hγ1 hγ0
  have : 0 < 1 - τ := by linarith
  positivity

/-- **(31.6.12)**, LS p. 1342: `T* = (1 − τ)/B + m*^{1−γ}/w`. -/
theorem eq_31_6_12 {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    hcTs τ ε γ B = (1 - τ) / B + hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B) ^ (1 - γ) / w := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have hT := hc_Ts_pos hτ0 hτ1 hε0 hε1 hγ0 hγ1 hB
  rw [hc_Ms_pow hγ1 (mul_pos ha hT).le]
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have hd := hc_denom_pos hτ0 hτ1 hε1 hγ1 hγ0
  have hd' := (hc_denom_pos' hτ0 hτ1 hε1 hγ1).ne'
  have hTd : hcTs τ ε γ B * (1 - γ * ((1 - τ) / (1 - τ * ε))) = (1 - τ) / B := by
    unfold hcTs; field_simp
  have haT : hcA τ ε w γ * hcTs τ ε γ B / w =
      γ * ((1 - τ) / (1 - τ * ε)) * hcTs τ ε γ B := by
    unfold hcA; field_simp
  rw [haT, ← hTd]; ring

/-- The transfer is positive: `x = τm*^γT*(w − εa) > 0`. -/
theorem hc_X_pos {τ ε w γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) : 0 < hcX τ ε w γ B := by
  have ha := hc_A_pos hτ0.le hτ1 hε1 hw hγ0
  have hT := hc_Ts_pos hτ0.le hτ1 hε0 hε1 hγ0 hγ1 hB
  set ms := hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B)
  have hms : 0 < ms := hc_Ms_pos (mul_pos ha hT)
  have hp := hc_Ms_pow (T := hcTs τ ε γ B) hγ1 (mul_pos ha hT).le
  -- `m* = m*^γ · aT*`
  have hsplit : ms = ms ^ γ * (hcA τ ε w γ * hcTs τ ε γ B) := by
    rw [← hp, ← Real.rpow_add hms]; simp
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0.le
  have hεa : ε * hcA τ ε w γ < w := by
    unfold hcA
    rw [show ε * (γ * (1 - τ) * w / (1 - τ * ε)) = w * (ε * γ * (1 - τ) / (1 - τ * ε)) by ring]
    have : ε * γ * (1 - τ) / (1 - τ * ε) < 1 := by
      rw [div_lt_one h1]; nlinarith
    nlinarith
  have hg : 0 < ms ^ γ := Real.rpow_pos_of_pos hms _
  unfold hcX
  rw [show τ * ε * ms = τ * ε * (ms ^ γ * (hcA τ ε w γ * hcTs τ ε γ B)) by rw [← hsplit]]
  have : 0 < τ * ms ^ γ * hcTs τ ε γ B * (w - ε * hcA τ ε w γ) := by
    have : 0 < w - ε * hcA τ ε w γ := by linarith
    positivity
  nlinarith

/-- **The first-order condition at `T*`** (LS p. 1342): with `x` of (31.6.9), `T*` of (31.6.13)
satisfies `kA′T*^{k−1} = B(A′T*^k + x)`, `k = 1/(1 − γ)`, i.e. `D(T*) = k/B`. -/
theorem hc_foc_Tstar {τ ε w γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    plD (hcX τ ε w γ B / hcAp τ ε w γ) (1 - γ)⁻¹ (hcTs τ ε γ B) = (1 - γ)⁻¹ / B := by
  have ha := hc_A_pos hτ0.le hτ1 hε1 hw hγ0
  have hT := hc_Ts_pos hτ0.le hτ1 hε0 hε1 hγ0 hγ1 hB
  have hγ' : 0 < 1 - γ := by linarith
  have hτ' : 0 < 1 - τ := by linarith
  have hAp : 0 < hcAp τ ε w γ := by
    unfold hcAp
    have := Real.rpow_pos_of_pos ha ((1 - γ)⁻¹ * γ)
    positivity
  rw [pl_foc_iff hAp hB hT]
  set T := hcTs τ ε γ B with hTdef
  set ms := hcMs (hcA τ ε w γ) γ T
  have hms : 0 < ms := hc_Ms_pos (mul_pos ha hT)
  have hp := hc_Ms_pow (T := T) hγ1 (mul_pos ha hT).le
  have hsplit : ms = ms ^ γ * (hcA τ ε w γ * T) := by
    rw [← hp, ← Real.rpow_add hms]; simp
  -- `A′Tᵏ = (1 − γ)(1 − τ)wT m*^γ`
  have hY := hc_Ystar hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1 hT
  have hfoc := hc_Ms_foc hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1 hT
  have h2 : ms ^ (γ - 1) * ms = ms ^ γ := by
    rw [← Real.rpow_add_one hms.ne']; ring_nf
  have hv : hcAp τ ε w γ * T ^ (1 - γ)⁻¹ = (1 - γ) * ((1 - τ) * w * T) * ms ^ γ := by
    rw [← hY]; unfold hcInc; rw [← hfoc, ← h2]; ring
  have hTk : T ^ (1 - γ)⁻¹ = T ^ ((1 - γ)⁻¹ - 1) * T := by
    rw [← Real.rpow_add_one hT.ne']; ring_nf
  have hv' : hcAp τ ε w γ * T ^ ((1 - γ)⁻¹ - 1) = (1 - γ) * ((1 - τ) * w) * ms ^ γ := by
    have : hcAp τ ε w γ * T ^ ((1 - γ)⁻¹ - 1) * T = (1 - γ) * ((1 - τ) * w) * ms ^ γ * T := by
      rw [mul_assoc, ← hTk, hv]; ring
    exact mul_right_cancel₀ hT.ne' this
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0.le
  have hd' := (hc_denom_pos' hτ0.le hτ1 hε1 hγ1).ne'
  have hTdB : T * (1 - γ * ((1 - τ) / (1 - τ * ε))) * B = 1 - τ := by
    rw [hTdef, hcTs]; field_simp
  have key : (1 - γ) * (1 - τ) * w + τ * w - τ * ε * hcA τ ε w γ =
      w * (1 - γ * ((1 - τ) / (1 - τ * ε))) := by
    unfold hcA; field_simp; ring
  have hx : hcX τ ε w γ B = τ * w * ms ^ γ * T - τ * ε * (ms ^ γ * (hcA τ ε w γ * T)) := by
    rw [← hsplit]; rfl
  rw [hx, show (1 - γ)⁻¹ * hcAp τ ε w γ * T ^ ((1 - γ)⁻¹ - 1) =
      (1 - γ)⁻¹ * (hcAp τ ε w γ * T ^ ((1 - γ)⁻¹ - 1)) by ring, hv', hv]
  have e1 : (1 - γ)⁻¹ * ((1 - γ) * ((1 - τ) * w) * ms ^ γ) = (1 - τ) * w * ms ^ γ := by
    field_simp
  rw [e1]
  linear_combination (-(B * ms ^ γ * T)) * key + (-(ms ^ γ * w)) * hTdB

/-- The reduced objective: for `m ≥ 0` and `T ∈ [0, 1]` with positive consumption,
`log(I(m, T) + x) − BT ≤ log(A′Tᵏ + x) − BT`. -/
theorem hc_reduce {τ ε w γ B x : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) {m T : ℝ} (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hc : 0 < hcInc τ ε w γ m T + x) :
    Real.log (hcInc τ ε w γ m T + x) - B * T ≤ plG (hcAp τ ε w γ) x B (1 - γ)⁻¹ T := by
  unfold plG
  rcases hT.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (inv_pos.2 (by linarith)).ne']
    have : hcInc τ ε w γ m 0 ≤ 0 := by
      unfold hcInc; have := hc_one_sub_te_pos hτ1 hε1 hτ0; nlinarith
    have := Real.log_le_log hc (by linarith : hcInc τ ε w γ m 0 + x ≤ hcAp τ ε w γ * 0 + x)
    linarith
  · have := eq_31_6_11 hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 h hm hc
    rw [hc_Ystar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 h] at this
    linarith

/-- **(31.6.13) corrected**, LS p. 1342. With the transfer (31.6.9) and `T* ≤ 1`, the plan
`(m*(T*), T*)` maximises `log(I(m, T) + x) − BT` over all `m ≥ 0`, `T ∈ [0, 1]` with positive
consumption **iff** `BT* ≤ log(k/(k − BT*))`, `k = 1/(1 − γ)`. -/
theorem eq_31_6_13 {τ ε w γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) (hT1 : hcTs τ ε γ B ≤ 1) :
    (∀ m T, 0 ≤ m → T ∈ Icc (0 : ℝ) 1 → 0 < hcInc τ ε w γ m T + hcX τ ε w γ B →
      Real.log (hcInc τ ε w γ m T + hcX τ ε w γ B) - B * T ≤
        Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B)) (hcTs τ ε γ B) +
          hcX τ ε w γ B) - B * hcTs τ ε γ B) ↔
      B * hcTs τ ε γ B ≤ Real.log ((1 - γ)⁻¹ / ((1 - γ)⁻¹ - B * hcTs τ ε γ B)) := by
  have ha := hc_A_pos hτ0.le hτ1 hε1 hw hγ0
  have hT := hc_Ts_pos hτ0.le hτ1 hε0 hε1 hγ0 hγ1 hB
  have hx := hc_X_pos hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hB
  have hγ' : 0 < 1 - γ := by linarith
  have hk : 1 < (1 - γ)⁻¹ := by rw [lt_inv_comm₀ one_pos hγ']; linarith
  have hAp : 0 < hcAp τ ε w γ := by
    unfold hcAp
    have := Real.rpow_pos_of_pos ha ((1 - γ)⁻¹ * γ)
    have : 0 < 1 - τ := by linarith
    positivity
  have hfoc := hc_foc_Tstar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hB
  obtain ⟨_, _, hval⟩ := pl_value hAp hx hB hT hfoc
  have hstar : Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B)) (hcTs τ ε γ B) +
      hcX τ ε w γ B) - B * hcTs τ ε γ B = plG (hcAp τ ε w γ) (hcX τ ε w γ B) B (1 - γ)⁻¹
        (hcTs τ ε γ B) := by
    unfold plG; rw [hc_Ystar hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1 hT]
  have hzero : plG (hcAp τ ε w γ) (hcX τ ε w γ B) B (1 - γ)⁻¹ 0 =
      Real.log (hcX τ ε w γ B) := by
    unfold plG; rw [Real.zero_rpow (inv_pos.2 hγ').ne']; simp
  rw [hstar]
  constructor
  · intro h
    have h0 := h 0 0 le_rfl ⟨le_rfl, zero_le_one⟩
      (by unfold hcInc; simp [Real.zero_rpow hγ0.ne', hx])
    have e0 : Real.log (hcInc τ ε w γ 0 0 + hcX τ ε w γ B) - B * 0 =
        Real.log (hcX τ ε w γ B) := by unfold hcInc; simp
    rw [e0, hval] at h0
    linarith
  · intro h m T hm hTI hc
    have hiff := (pl_iff hAp hx hB hk hT hT1 hfoc).2 (by rw [hzero, hval]; linarith)
    exact (hc_reduce hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1 hm hTI.1 hc).trans (hiff T hTI)

/-- The value of `T*` in the special case `ε = 1`: `T* = (1 − τ)/((1 − γ)B)`, (31.6.14). -/
theorem eq_31_6_14 {τ γ B : ℝ} (hτ1 : τ < 1) : hcTs τ 1 γ B = (1 - τ) / ((1 - γ) * B) := by
  unfold hcTs
  have : (1 - τ) / (1 - τ * 1) = 1 := by rw [mul_one]; exact div_self (by linarith)
  rw [this, mul_one]

/-- **Counterexample to (31.6.13)**: with `ε = 1`, `γ = τ = 1/2`, `B = 2` (so `(1 − γ)B ≥ 1`
and `T* = 1/2`), `BT* = 1 > log 2 = log(k/(k − BT*))`, so `T*` is not an equilibrium. -/
theorem eq_31_6_13_counterexample :
    ¬ (2 * hcTs (1 / 2) 1 (1 / 2) 2 ≤
      Real.log ((1 - 1 / 2)⁻¹ / ((1 - 1 / 2)⁻¹ - 2 * hcTs (1 / 2) 1 (1 / 2) 2))) := by
  rw [eq_31_6_14 (by norm_num)]
  have := Real.log_two_lt_d9
  norm_num
  norm_num at this
  linarith

/-- **An instance of (31.6.13)**: with `ε = 1`, `γ = 1/2`, `τ = 1/8`, `B = 2`, `T* = 7/8` and
`BT* = 7/4 ≤ log 8`, so `T*` is the equilibrium career length. -/
theorem eq_31_6_13_instance :
    hcTs (1 / 8) 1 (1 / 2) 2 = 7 / 8 ∧ 2 * hcTs (1 / 8) 1 (1 / 2) 2 ≤
      Real.log ((1 - 1 / 2)⁻¹ / ((1 - 1 / 2)⁻¹ - 2 * hcTs (1 / 8) 1 (1 / 2) 2)) := by
  rw [eq_31_6_14 (by norm_num)]
  refine ⟨by norm_num, ?_⟩
  rw [show ((1 : ℝ) - 1 / 2)⁻¹ / ((1 - 1 / 2)⁻¹ - 2 * ((1 - 1 / 8) / ((1 - 1 / 2) * 2))) = 2 ^ 3
    by norm_num, Real.log_pow]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- LS p. 1342: **rebates shorten the career**, `T* < 1/((1 − γ)B)`. -/
theorem hc_shorter {τ ε γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) : hcTs τ ε γ B < 1 / ((1 - γ) * B) := by
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0.le
  have hd := hc_denom_pos hτ0.le hτ1 hε1 hγ1 hγ0
  unfold hcTs
  rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
  -- `(1 − τ)(1 − γ) < 1 − γ(1 − τ)/(1 − τε)`, the gap being `τ(1 − γεr)`, `r = (1−τ)/(1−τε)`
  set r := (1 - τ) / (1 - τ * ε) with hr
  have hr1 : r ≤ 1 := (div_le_one h1).2 (by nlinarith)
  have hr0 : 0 ≤ r := div_nonneg (by linarith) h1.le
  have hrel : r * (1 - τ * ε) = 1 - τ := by rw [hr]; field_simp
  have hγr : γ * r * ε < 1 := by
    have : r * ε ≤ 1 := by nlinarith
    nlinarith
  have gap : 1 - γ * r - (1 - τ) * (1 - γ) = τ * (1 - γ * r * ε) := by
    linear_combination (-γ) * hrel
  have key : (1 - τ) * (1 - γ) < 1 - γ * r := by nlinarith
  have := mul_lt_mul_of_pos_right key hB
  linarith

/-- The lottery employment rate (31.6.15). -/
noncomputable def hcPsi (τ ε w γ B : ℝ) : ℝ :=
  hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 /
    ((w * hcMs (hcA τ ε w γ) γ 1 ^ γ - hcMs (hcA τ ε w γ) γ 1) * B)

/-- The lottery transfer `x = ψ*(τwm_L^γ − τεm_L)`. -/
noncomputable def hcXL (τ ε w γ B : ℝ) : ℝ :=
  hcPsi τ ε w γ B * (τ * w * hcMs (hcA τ ε w γ) γ 1 ^ γ - τ * ε * hcMs (hcA τ ε w γ) γ 1)

/-- Positivity facts for the lottery: `I(m_L, 1) > 0`, `wm_L^γ − m_L > 0` and
`εm_L < wm_L^γ`. -/
theorem hc_lottery_pos {τ ε w γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 ∧
      0 < w * hcMs (hcA τ ε w γ) γ 1 ^ γ - hcMs (hcA τ ε w γ) γ 1 ∧
      ε * hcMs (hcA τ ε w γ) γ 1 < w * hcMs (hcA τ ε w γ) γ 1 ^ γ := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  set ms := hcMs (hcA τ ε w γ) γ 1
  have hms : 0 < ms := hc_Ms_pos (by simpa using ha)
  have hp := hc_Ms_pow (T := 1) hγ1 (by simpa using ha.le)
  have hsplit : ms = ms ^ γ * hcA τ ε w γ := by
    rw [show hcA τ ε w γ = hcA τ ε w γ * 1 by ring, ← hp, ← Real.rpow_add hms]; simp
  have hg : 0 < ms ^ γ := Real.rpow_pos_of_pos hms _
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have hτ' : 0 < 1 - τ := by linarith
  have haw : hcA τ ε w γ < w := by
    unfold hcA; rw [div_lt_iff₀ h1]
    have : γ * (1 - τ) < 1 - τ * ε := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this hw]
  have heaw : ε * hcA τ ε w γ < w := by
    unfold hcA
    rw [show ε * (γ * (1 - τ) * w / (1 - τ * ε)) = w * (ε * γ * (1 - τ) / (1 - τ * ε)) by ring]
    have : ε * γ * (1 - τ) / (1 - τ * ε) < 1 := by rw [div_lt_one h1]; nlinarith
    nlinarith
  have hA1 : hcA τ ε w γ * (1 - τ * ε) = γ * (1 - τ) * w := by unfold hcA; field_simp
  have e1 : (1 - τ * ε) * ms = ms ^ γ * (γ * (1 - τ) * w) := by
    rw [← hA1, show ms ^ γ * (hcA τ ε w γ * (1 - τ * ε)) =
      (1 - τ * ε) * (ms ^ γ * hcA τ ε w γ) by ring, ← hsplit]
  have e3 : ε * ms = ε * (ms ^ γ * hcA τ ε w γ) := by rw [← hsplit]
  refine ⟨?_, ?_, ?_⟩
  · unfold hcInc
    have : 0 < ms ^ γ * ((1 - τ) * w * (1 - γ)) := by
      apply mul_pos hg; have : 0 < 1 - γ := by linarith
      positivity
    nlinarith
  · have : 0 < ms ^ γ * (w - hcA τ ε w γ) := mul_pos hg (by linarith)
    nlinarith
  · have : 0 < ms ^ γ * (w - ε * hcA τ ε w γ) := mul_pos hg (by linarith)
    nlinarith

/-- **(31.6.15)**, LS p. 1342 ("we leave it as an exercise"): with the lump-sum transfer
`x = ψ*(τwm_L^γ − τεm_L)`, the planner's `(m_L, ψ*)` maximises `log(ψI(m, 1) + x) − Bψ` over
`m ≥ 0`, `ψ ≥ 0` with positive consumption. -/
theorem eq_31_6_15 {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) {m ψ : ℝ} (hm : 0 ≤ m) (hψ : 0 ≤ ψ)
    (hc : 0 < ψ * hcInc τ ε w γ m 1 + hcXL τ ε w γ B) :
    Real.log (ψ * hcInc τ ε w γ m 1 + hcXL τ ε w γ B) - B * ψ ≤
      Real.log (hcPsi τ ε w γ B * hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 +
        hcXL τ ε w γ B) - B * hcPsi τ ε w γ B := by
  obtain ⟨hI, hD, _⟩ := hc_lottery_pos hτ0 hτ1 hε0 hε1 hw hγ0 hγ1
  set I := hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1
  set ms := hcMs (hcA τ ε w γ) γ 1
  have hle := eq_31_6_4a hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 one_pos hm
  have h1 := Real.log_le_log hc (by
    have := mul_le_mul_of_nonneg_left hle hψ; linarith :
      ψ * hcInc τ ε w γ m 1 + hcXL τ ε w γ B ≤ ψ * I + hcXL τ ε w γ B)
  -- `x + Iψ* = ψ*(wm^γ − m)`
  have hsum : hcXL τ ε w γ B + I * hcPsi τ ε w γ B =
      hcPsi τ ε w γ B * (w * ms ^ γ - ms) := by
    unfold hcXL; simp only [I, ms, hcInc]; ring
  have hpsi : 0 < hcPsi τ ε w γ B := by unfold hcPsi; positivity
  have hψs : hcPsi τ ε w γ B * (w * ms ^ γ - ms) * B = I := by
    change I / ((w * ms ^ γ - ms) * B) * (w * ms ^ γ - ms) * B = I
    field_simp
  have h2 := basic_logAffine_max (K := 1) (a := hcXL τ ε w γ B) (b := I) (B := B)
    (Rh := hcPsi τ ε w γ B) zero_le_one (by rw [hsum]; positivity)
    (by rw [hsum]; linear_combination (-1 : ℝ) * hψs) (R := ψ)
    (by nlinarith [mul_le_mul_of_nonneg_left hle hψ])
  unfold logAffine at h2
  simp only [one_mul] at h2
  rw [add_comm (ψ * I), mul_comm ψ I] at h1
  rw [add_comm (hcPsi τ ε w γ B * I), mul_comm (hcPsi τ ε w γ B) I]
  linarith

/-- **`ψ* < 1/B`** (LS p. 1343): rebates lower employment in the lottery economy. -/
theorem hc_psi_lt {τ ε w γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) : hcPsi τ ε w γ B < 1 / B := by
  obtain ⟨hI, hD, hε⟩ := hc_lottery_pos hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1
  have hlt : hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 <
      w * hcMs (hcA τ ε w γ) γ 1 ^ γ - hcMs (hcA τ ε w γ) γ 1 := by
    unfold hcInc; nlinarith [mul_pos hτ0 (sub_pos.2 hε)]
  unfold hcPsi
  rw [div_lt_div_iff₀ (mul_pos hD hB) hB]
  nlinarith [mul_lt_mul_of_pos_right hlt hB]

/-- **(31.6.16)**, LS p. 1343: with full deductibility `ε = 1`, `ψ* = (1 − τ)/B`. -/
theorem eq_31_6_16 {τ w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hw : 0 < w) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hB : 0 < B) : hcPsi τ 1 w γ B = (1 - τ) / B := by
  obtain ⟨_, hD, _⟩ := hc_lottery_pos hτ0 hτ1 zero_le_one le_rfl hw hγ0 hγ1
  unfold hcPsi hcInc
  rw [div_eq_div_iff (by positivity) hB.ne']
  ring

end LS.AggregateLaborSupply
