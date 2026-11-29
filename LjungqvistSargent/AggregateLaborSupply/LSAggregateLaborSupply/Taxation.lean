/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAggregateLaborSupply.ContinuousTime
import LSAggregateLaborSupply.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Taxation and social security

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.3,
pp. 1322-1328. Log utility, no discounting: an agent chooses a career length `T ∈ [0, 1]`.

**Prescott taxation (§31.3.1).** The agent maximises `log((1 − τ)wT + x) − BT` (31.3.2)-(31.3.3).
At an interior optimum (31.3.4) holds (`eq_31_3_4`); with the balanced budget `x = τwT*` (31.3.1)
the equilibrium career length is `T* = (1 − τ)/B` (31.3.5): it is optimal given `x`, and it is
the only interior equilibrium (`eq_31_3_5`). Without rebates the tax has no effect
(`tax_no_rebate`). The elasticity with respect to `1 − τ` is one (`tax_elasticity_one`). The
lottery economy of footnote 3 has the same problem with `ψ` for `T`, hence the same consumption
and expected utility (`tax_lottery_equiv`, a "reader can verify" item).

**Social security (§31.3.2).** With official age `R`, tax `τ` and replacement rate
`ρ = τT̃/(1 − max{R, T̃})` (31.3.6)-(31.3.7), the agent maximises
`log[(1 − τ)wT + ρw min{1 − R, 1 − T}] − BT` (31.3.8) (`ssObj`).
* (31.3.6)-(31.3.7): the balanced budget (`eq_31_3_7`).
* (31.3.9)-(31.3.10): an equilibrium with `T̃ < R` has `T̃ = T⁺(τ) = (1 − τ)/B`
  (`eq_31_3_10`); (31.3.11)-(31.3.13): one with `T̃ > R` solves `BT̃² − (1 + B)T̃ + 1 − τ = 0`
  (`eq_31_3_12`, `eq_31_3_13`), whose smaller root is `T⁻(τ)` (31.3.14) (`eq_31_3_14`).
* Footnote 5: `T⁻(0) = 1/B` and the roots at `τ = 0` are `1/B` and `1` (`ss_fn5`); `T⁻`
  decreases strictly to `T⁻(1) = 0` (`ss_Tminus_strictAnti`, `ss_Tminus_tendsto`);
  `T⁺(τ) > T⁻(τ)` (`ss_Tplus_gt_Tminus`).
* **The Proposition** (p. 1326): for `R, τ ∈ (0, 1)` and `B ≥ 1` the equilibrium career length
  is unique and given by the three cases (`ss_proposition`, `ss_proposition_cases`).
* Figure 31.3.1: with `B = 1`, `R = 0.6` the kinks are at `τ = 0.16` and `τ = 0.40`
  (`ss_fig_kinks`). The remark on p. 1328 that the response is stronger when agents retire
  after `R`: the elasticity of `T⁻` with respect to `1 − τ` exceeds one, that of `T⁺`
  (`ss_sensitivity`); the absolute slope need not be larger (`ss_sensitivity_slope`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-! ### Prescott taxation -/

/-- **(31.3.4)**, LS p. 1323: at an interior optimum of `log((1 − τ)wT + x) − BT`,
`(1 − τ)w/((1 − τ)wT + x) = B`. -/
theorem eq_31_3_4 {τ w x B T : ℝ} (h0 : 0 < x + (1 - τ) * w * T)
    (hmax : IsLocalMax (logAffine 1 x ((1 - τ) * w) B) T) :
    (1 - τ) * w / (x + (1 - τ) * w * T) = B := by
  have := basic_logAffine_foc h0 hmax
  rw [div_eq_iff h0.ne']; linarith

/-- **(31.3.5)**, LS p. 1324: with `x = τwT*` (31.3.1), `T* = (1 − τ)/B` maximises the agent's
objective over every career length with positive consumption, and it is the only interior
equilibrium. -/
theorem eq_31_3_5 {τ w B : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hB : 0 < B) :
    (∀ T, 0 < τ * w * ((1 - τ) / B) + (1 - τ) * w * T →
      logAffine 1 (τ * w * ((1 - τ) / B)) ((1 - τ) * w) B T ≤
        logAffine 1 (τ * w * ((1 - τ) / B)) ((1 - τ) * w) B ((1 - τ) / B)) ∧
    ∀ Ts, 0 < Ts → IsLocalMax (logAffine 1 (τ * w * Ts) ((1 - τ) * w) B) Ts →
      Ts = (1 - τ) / B := by
  have hτ : 0 < 1 - τ := by linarith
  refine ⟨fun T hT => basic_logAffine_max zero_le_one ?_ ?_ hT, fun Ts hTs hmax => ?_⟩
  · have : τ * w * ((1 - τ) / B) + (1 - τ) * w * ((1 - τ) / B) = w * ((1 - τ) / B) := by
      ring
    rw [this]; positivity
  · field_simp; ring
  · have hpos : 0 < τ * w * Ts + (1 - τ) * w * Ts := by
      have : τ * w * Ts + (1 - τ) * w * Ts = w * Ts := by ring
      rw [this]; positivity
    have := basic_logAffine_foc hpos hmax
    rw [eq_div_iff hB.ne']
    have h2 : τ * w * Ts + (1 - τ) * w * Ts = w * Ts := by ring
    rw [h2] at this
    nlinarith

/-- LS p. 1323: **without rebates the tax has no effect**: with `x = 0`, `T = 1/B` is optimal
for every `τ < 1`. -/
theorem tax_no_rebate {τ w B : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hB : 0 < B) {T : ℝ}
    (hT : 0 < 0 + (1 - τ) * w * T) :
    logAffine 1 0 ((1 - τ) * w) B T ≤ logAffine 1 0 ((1 - τ) * w) B (1 / B) := by
  have hτ : 0 < 1 - τ := by linarith
  refine basic_logAffine_max zero_le_one (by positivity) ?_ hT
  field_simp; ring

/-- **Elasticity one**, LS p. 1324: a supply proportional to `1 − τ`, `T = k(1 − τ)`, has
elasticity one with respect to the net-of-tax rate: `d log T/d log(1 − τ) = 1`. -/
theorem tax_elasticity_one {k : ℝ} (hk : 0 < k) (s : ℝ) :
    HasDerivAt (fun s => Real.log (k * Real.exp s)) 1 s := by
  have : (fun s => Real.log (k * Real.exp s)) = fun s => Real.log k + s := by
    funext s; rw [Real.log_mul hk.ne' (Real.exp_pos s).ne', Real.log_exp]
  rw [this]
  simpa using (hasDerivAt_id s).const_add (Real.log k)

/-- LS p. 1324, **the lottery version** ("the reader can verify"): a planner who sends a
fraction `ψ` of each cohort to work for life faces `log c̄ − Bψ` subject to
`c̄ ≤ (1 − τ)wψ + x`, the agent's problem with `ψ` for `T`. With `x = τwψ*` the optimum is
`ψ* = T* = (1 − τ)/B`, consumption is `wT* = w(1 − τ)/B` in both economies, and the expected
utility `ψ*(log c̄ − B) + (1 − ψ*)log c̄` equals the time-averaging utility `log c̄ − BT*`. -/
theorem tax_lottery_equiv {τ w B : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hB : 0 < B) :
    (∀ ψ, 0 < τ * w * ((1 - τ) / B) + (1 - τ) * w * ψ →
      logAffine 1 (τ * w * ((1 - τ) / B)) ((1 - τ) * w) B ψ ≤
        logAffine 1 (τ * w * ((1 - τ) / B)) ((1 - τ) * w) B ((1 - τ) / B)) ∧
    τ * w * ((1 - τ) / B) + (1 - τ) * w * ((1 - τ) / B) = w * ((1 - τ) / B) ∧
    (1 - τ) / B * (Real.log (w * ((1 - τ) / B)) - B * 1) +
        (1 - (1 - τ) / B) * (Real.log (w * ((1 - τ) / B)) - B * 0) =
      Real.log (w * ((1 - τ) / B)) - B * ((1 - τ) / B) :=
  ⟨(eq_31_3_5 hτ1 hw hB).1, by ring, eq_31_2_14 Real.log B _ _⟩

/-! ### Social security -/

/-- The balanced-budget replacement rate (31.3.7), `ρ = τT̃/(1 − max{R, T̃})`. -/
noncomputable def ssRho (τ R T : ℝ) : ℝ := τ * T / (1 - max R T)

/-- Lifetime income `(1 − τ)wT + ρw min{1 − R, 1 − T}` in (31.3.8). -/
noncomputable def ssArg (τ w R ρ T : ℝ) : ℝ := (1 - τ) * w * T + ρ * w * min (1 - R) (1 - T)

/-- The objective (31.3.8). -/
noncomputable def ssObj (τ w B R ρ T : ℝ) : ℝ := Real.log (ssArg τ w R ρ T) - B * T

/-- An **equilibrium career length**: `T̃ ∈ (0, 1)` maximises (31.3.8) on `[0, 1]` at the
replacement rate (31.3.7) that `T̃` itself implies. -/
def ssEq (τ w B R T : ℝ) : Prop :=
  T ∈ Ioo (0 : ℝ) 1 ∧ ∀ T' ∈ Icc (0 : ℝ) 1, ssObj τ w B R (ssRho τ R T) T' ≤
    ssObj τ w B R (ssRho τ R T) T

/-- `T⁺(τ) = (1 − τ)/B` (31.3.10). -/
noncomputable def Tplus (τ B : ℝ) : ℝ := (1 - τ) / B

/-- The discriminant `(1 + B)² − 4B(1 − τ)` of (31.3.13). -/
noncomputable def ssDisc (τ B : ℝ) : ℝ := (1 + B) ^ 2 - 4 * B * (1 - τ)

/-- `T⁻(τ)`, the smaller root (31.3.14). -/
noncomputable def Tminus (τ B : ℝ) : ℝ := (1 + B - √(ssDisc τ B)) / (2 * B)

/-- The larger root of (31.3.13). -/
noncomputable def Thigh (τ B : ℝ) : ℝ := (1 + B + √(ssDisc τ B)) / (2 * B)

/-- The equilibrium career length of the Proposition. -/
noncomputable def ssTilde (R τ B : ℝ) : ℝ :=
  if R ≤ Tminus τ B then Tminus τ B else if Tplus τ B ≤ R then Tplus τ B else R

/-- **(31.3.6)-(31.3.7)**, LS pp. 1324-1325: the budget `τwT̃ = (1 − max{R, T̃})ρw` holds iff
`ρ = τT̃/(1 − max{R, T̃})` (`w > 0`, `max{R, T̃} < 1`). -/
theorem eq_31_3_7 {τ w R T ρ : ℝ} (hw : 0 < w) (hm : max R T < 1) :
    τ * w * T = (1 - max R T) * ρ * w ↔ ρ = ssRho τ R T := by
  unfold ssRho
  have h : 0 < 1 - max R T := by linarith
  rw [eq_div_iff h.ne']
  constructor
  · intro h1; have := mul_right_cancel₀ hw.ne' (by linarith : τ * T * w = ρ * (1 - max R T) * w)
    exact this.symm
  · intro h1; linear_combination (-w) * h1

theorem ss_disc_eq (τ B : ℝ) : ssDisc τ B = (1 - B) ^ 2 + 4 * B * τ := by
  unfold ssDisc; ring

theorem ss_disc_nonneg {τ B : ℝ} (hτ : 0 ≤ τ) (hB : 0 < B) : 0 ≤ ssDisc τ B := by
  rw [ss_disc_eq]; positivity

/-- `BT² − (1 + B)T + 1 − τ = B(T − T⁻)(T − T_high)`. -/
theorem ss_factor {τ B : ℝ} (hτ : 0 ≤ τ) (hB : 0 < B) (T : ℝ) :
    B * T ^ 2 - (1 + B) * T + 1 - τ = B * (T - Tminus τ B) * (T - Thigh τ B) := by
  unfold Tminus Thigh
  have hs := Real.sq_sqrt (ss_disc_nonneg hτ hB)
  set q := √(ssDisc τ B)
  have : B * (T - (1 + B - q) / (2 * B)) * (T - (1 + B + q) / (2 * B)) =
      B * T ^ 2 - (1 + B) * T + ((1 + B) ^ 2 - q ^ 2) / (4 * B) := by
    field_simp; ring
  rw [this, hs]
  unfold ssDisc
  field_simp
  ring

/-- `T_high ≥ 1`, with `T_high > 1` when `τ > 0`. -/
theorem ss_one_lt_Thigh {τ B : ℝ} (hτ : 0 < τ) (hB : 0 < B) : 1 < Thigh τ B := by
  have h1 := ss_factor hτ.le hB 1
  have h2 : (B - 1) ≤ √(ssDisc τ B) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [ss_disc_eq]; nlinarith
  have h3 : 1 ≤ Thigh τ B := by
    unfold Thigh; rw [le_div_iff₀ (by linarith)]; linarith
  rcases h3.eq_or_lt with h | h
  · rw [← h] at h1; nlinarith
  · exact h

/-- `T⁻(τ) < 1` for `τ ∈ (0, 1)`. -/
theorem ss_Tminus_lt_one {τ B : ℝ} (hτ : 0 < τ) (hB : 0 < B) : Tminus τ B < 1 := by
  have h1 := ss_factor hτ.le hB 1
  have h2 := ss_one_lt_Thigh hτ hB
  by_contra h
  push Not at h
  have : 0 ≤ B * (1 - Tminus τ B) * (1 - Thigh τ B) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB.le (by linarith))
      (by linarith)
  nlinarith

/-- `T⁻(τ) > 0` for `τ < 1`. -/
theorem ss_Tminus_pos {τ B : ℝ} (hτ1 : τ < 1) (hB : 0 < B) : 0 < Tminus τ B := by
  unfold Tminus
  apply div_pos _ (by linarith)
  have : √(ssDisc τ B) < 1 + B := by
    rw [Real.sqrt_lt' (by linarith)]
    unfold ssDisc; nlinarith
  linarith

/-- `T⁺(τ) ∈ (0, 1)` for `τ ∈ (0, 1)` and `B ≥ 1`. -/
theorem ss_Tplus_mem {τ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) :
    Tplus τ B ∈ Ioo (0 : ℝ) 1 := by
  unfold Tplus
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- **`T⁺(τ) > T⁻(τ)`**, LS p. 1326, for `τ ∈ (0, 1)` and `B ≥ 1`. -/
theorem ss_Tplus_gt_Tminus {τ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) :
    Tminus τ B < Tplus τ B := by
  have hB0 : 0 < B := by linarith
  have h1 := ss_factor hτ0.le hB0 (Tplus τ B)
  have hq : B * Tplus τ B ^ 2 - (1 + B) * Tplus τ B + 1 - τ = -(τ * (1 - τ)) / B := by
    unfold Tplus; field_simp; ring
  have hneg : -(τ * (1 - τ)) / B < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) hB0
  have h2 := (ss_Tplus_mem hτ0 hτ1 hB).2
  have h3 := ss_one_lt_Thigh hτ0 hB0
  by_contra h
  push Not at h
  have : 0 ≤ B * (Tplus τ B - Tminus τ B) * (Tplus τ B - Thigh τ B) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB0.le (by linarith))
      (by linarith)
  linarith

/-- On `T ≤ 1`, `BT² − (1 + B)T + 1 − τ ≤ 0` iff `T ≥ T⁻(τ)` (`τ ∈ (0, 1)`). -/
theorem ss_q_nonpos_iff {τ B T : ℝ} (hτ0 : 0 < τ) (hB : 0 < B) (hT : T ≤ 1) :
    B * T ^ 2 - (1 + B) * T + 1 - τ ≤ 0 ↔ Tminus τ B ≤ T := by
  rw [ss_factor hτ0.le hB]
  have h3 := ss_one_lt_Thigh hτ0 hB
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : 0 < B * (T - Tminus τ B) * (T - Thigh τ B) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hB (by linarith)) (by linarith)
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hB.le (by linarith)) (by linarith)

/-- **(31.3.12) ⇔ (31.3.13)**, LS p. 1326: for `T̃ ∈ (0, 1)`,
`T̃ = (1 − τ/(1 − T̃))/B` iff `BT̃² − (1 + B)T̃ + 1 − τ = 0`. -/
theorem eq_31_3_13 {τ B T : ℝ} (hB : 0 < B) (hT1 : T < 1) :
    T = (1 - τ / (1 - T)) / B ↔ B * T ^ 2 - (1 + B) * T + 1 - τ = 0 := by
  have h : 0 < 1 - T := by linarith
  rw [eq_div_iff hB.ne']
  have key : 1 - τ / (1 - T) = ((1 - T) - τ) / (1 - T) := by field_simp
  rw [key, eq_div_iff h.ne']
  constructor <;> intro h' <;> linear_combination (-1 : ℝ) * h'

/-- **(31.3.14)**, LS p. 1326: a root of (31.3.13) below `1` is the smaller root `T⁻(τ)`. -/
theorem eq_31_3_14 {τ B T : ℝ} (hτ0 : 0 < τ) (hB : 0 < B) (hT1 : T < 1)
    (hq : B * T ^ 2 - (1 + B) * T + 1 - τ = 0) : T = Tminus τ B := by
  rw [ss_factor hτ0.le hB] at hq
  have h3 := ss_one_lt_Thigh hτ0 hB
  rcases mul_eq_zero.1 hq with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hB.ne'
    · linarith
  · linarith

/-- **Footnote 5**, LS p. 1326: at `τ = 0` the roots of (31.3.13) are `1/B` and `1`
(`B ≥ 1`), so `T⁻(0) = 1/B`, the career length (31.2.11). -/
theorem ss_fn5 {B : ℝ} (hB : 1 ≤ B) : Tminus 0 B = 1 / B ∧ Thigh 0 B = 1 := by
  have hB0 : 0 < B := by linarith
  have hs : √(ssDisc 0 B) = B - 1 := by
    rw [ss_disc_eq, mul_zero, add_zero, show (1 - B) ^ 2 = (B - 1) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  unfold Tminus Thigh
  rw [hs]
  constructor <;> field_simp <;> ring

/-- **`T⁻` decreases strictly** in `τ` on `[0, 1]` (LS p. 1326). -/
theorem ss_Tminus_strictAnti {B : ℝ} (hB : 0 < B) :
    StrictAntiOn (fun τ => Tminus τ B) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  simp only [Tminus]
  apply div_lt_div_of_pos_right _ (by linarith)
  have : √(ssDisc a B) < √(ssDisc b B) := by
    apply Real.sqrt_lt_sqrt (ss_disc_nonneg ha.1 hB)
    unfold ssDisc; nlinarith
  linarith

/-- `T⁻(1) = 0`. -/
theorem ss_Tminus_one {B : ℝ} (hB : 0 < B) : Tminus 1 B = 0 := by
  unfold Tminus ssDisc
  rw [show (1 + B) ^ 2 - 4 * B * (1 - 1) = (1 + B) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  simp

/-- **`T⁻(τ) → 0` as `τ → 1`** (LS p. 1326). -/
theorem ss_Tminus_tendsto {B : ℝ} (hB : 0 < B) :
    Tendsto (fun τ => Tminus τ B) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous fun τ => Tminus τ B := by
    unfold Tminus ssDisc
    fun_prop
  have := hc.tendsto 1
  rw [ss_Tminus_one hB] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The replacement rate is positive at `T̃ ∈ (0, 1)`, `R < 1`, `τ > 0`. -/
theorem ss_rho_pos {τ R T : ℝ} (hτ : 0 < τ) (hR : R < 1) (hT : T ∈ Ioo (0 : ℝ) 1) :
    0 < ssRho τ R T := by
  unfold ssRho
  have : max R T < 1 := max_lt hR hT.2
  exact div_pos (mul_pos hτ hT.1) (by linarith)

/-- Lifetime income is positive on `[0, 1]` when `ρ > 0`, `τ < 1`, `R < 1`. -/
theorem ss_arg_pos {τ w R ρ T : ℝ} (hτ : τ < 1) (hw : 0 < w) (hR : R < 1) (hρ : 0 < ρ)
    (hT : T ∈ Icc (0 : ℝ) 1) : 0 < ssArg τ w R ρ T := by
  unfold ssArg
  rcases hT.1.eq_or_lt with h | h
  · rw [← h]
    have : 0 < min (1 - R) (1 - 0) := lt_min (by linarith) (by norm_num)
    simp only [mul_zero, zero_add]; positivity
  · have h1 : 0 < (1 - τ) * w * T := by
      have : 0 < 1 - τ := by linarith
      positivity
    have h2 : 0 ≤ min (1 - R) (1 - T) := le_min (by linarith) (by linarith [hT.2])
    have := mul_nonneg (mul_nonneg hρ.le hw.le) h2
    linarith

/-- **Sufficiency by a supergradient.** If `s` is a supergradient of lifetime income at `T̃` on
`[0, 1]` and `s = B · income(T̃)`, then `T̃` maximises (31.3.8) on `[0, 1]`. -/
theorem ss_max_of_supergrad {τ w B R ρ T s : ℝ} (hτ : τ < 1) (hw : 0 < w) (hR : R < 1)
    (hρ : 0 < ρ) (hT : T ∈ Icc (0 : ℝ) 1)
    (hsup : ∀ T' ∈ Icc (0 : ℝ) 1, ssArg τ w R ρ T' ≤ ssArg τ w R ρ T + s * (T' - T))
    (hs : s = B * ssArg τ w R ρ T) :
    ∀ T' ∈ Icc (0 : ℝ) 1, ssObj τ w B R ρ T' ≤ ssObj τ w B R ρ T := by
  intro T' hT'
  have hA := ss_arg_pos hτ hw hR hρ hT
  have hA' := ss_arg_pos hτ hw hR hρ hT'
  have hpos : 0 < (ssArg τ w R ρ T - s * T) + s * T' := by linarith [hsup T' hT']
  have h1 : Real.log (ssArg τ w R ρ T') ≤ Real.log ((ssArg τ w R ρ T - s * T) + s * T') :=
    Real.log_le_log hA' (by linarith [hsup T' hT'])
  have h2 := basic_logAffine_max (K := 1) (a := ssArg τ w R ρ T - s * T) (b := s) (B := B)
    (Rh := T) zero_le_one (by linarith) (by rw [hs]; ring) hpos
  unfold logAffine at h2
  unfold ssObj
  simp only [one_mul, sub_add_cancel] at h2
  linarith

/-- Case (i) existence: if `R ≤ T⁻(τ)`, then `T⁻(τ)` is an equilibrium. -/
theorem ss_eq_Tminus {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 0 < B) (hw : 0 < w)
    (hR : R ≤ Tminus τ B) : ssEq τ w B R (Tminus τ B) := by
  set T := Tminus τ B with hTdef
  have hT : T ∈ Ioo (0 : ℝ) 1 := ⟨ss_Tminus_pos hτ1 hB, ss_Tminus_lt_one hτ0 hB⟩
  have hR1 : R < 1 := hR.trans_lt hT.2
  refine ⟨hT, ?_⟩
  set ρ := ssRho τ R T with hρ
  have hρT : ρ * (1 - T) = τ * T := by
    rw [hρ, ssRho, max_eq_right hR]; field_simp [show (1 - T) ≠ 0 by linarith [hT.2]]
  -- the quadratic gives `1 − τ − ρ = BT`
  have hq : B * T ^ 2 - (1 + B) * T + 1 - τ = 0 := by
    rw [ss_factor hτ0.le hB, ← hTdef]; ring
  have hfoc : 1 - τ - ρ = B * T := by
    have h1T : 0 < 1 - T := by linarith [hT.2]
    have : ρ = τ * T / (1 - T) := by rw [eq_div_iff h1T.ne']; exact hρT
    rw [this]
    field_simp
    nlinarith
  have hargT : ssArg τ w R ρ T = w * T := by
    unfold ssArg; rw [min_eq_right (by linarith)]; linear_combination w * hρT
  refine ss_max_of_supergrad hτ1 hw hR1 (ss_rho_pos hτ0 hR1 hT) ⟨hT.1.le, hT.2.le⟩
    (s := (1 - τ - ρ) * w) (fun T' _ => ?_) (by rw [hargT, hfoc]; ring)
  unfold ssArg
  have := min_le_right (1 - R) (1 - T')
  have hρ0 := (ss_rho_pos hτ0 hR1 hT).le
  rw [min_eq_right (by linarith : 1 - T ≤ 1 - R)]
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hρ0 hw.le)]

/-- Case (ii) existence: if `T⁺(τ) ≤ R < 1`, then `T⁺(τ)` is an equilibrium. -/
theorem ss_eq_Tplus {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) (hw : 0 < w)
    (hR : Tplus τ B ≤ R) (hR1 : R < 1) : ssEq τ w B R (Tplus τ B) := by
  have hB0 : 0 < B := by linarith
  set T := Tplus τ B with hTdef
  have hT := ss_Tplus_mem hτ0 hτ1 hB
  refine ⟨hT, ?_⟩
  set ρ := ssRho τ R T with hρ
  have hρT : ρ * (1 - R) = τ * T := by
    rw [hρ, ssRho, max_eq_left hR]; field_simp [show (1 - R) ≠ 0 by linarith]
  have hargT : ssArg τ w R ρ T = w * T := by
    unfold ssArg; rw [min_eq_left (by linarith)]; linear_combination w * hρT
  refine ss_max_of_supergrad hτ1 hw hR1 (ss_rho_pos hτ0 hR1 hT) ⟨hT.1.le, hT.2.le⟩
    (s := (1 - τ) * w) (fun T' _ => ?_) ?_
  · unfold ssArg
    have := min_le_left (1 - R) (1 - T')
    have hρ0 := (ss_rho_pos hτ0 hR1 hT).le
    rw [min_eq_left (by linarith : 1 - R ≤ 1 - T)]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hρ0 hw.le)]
  · rw [hargT, hTdef, Tplus]; field_simp

/-- Case (iii) existence: if `T⁻(τ) ≤ R ≤ T⁺(τ)` and `0 < R`, then `R` is an equilibrium. -/
theorem ss_eq_R {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) (hw : 0 < w)
    (hR0 : 0 < R) (hRm : Tminus τ B ≤ R) (hRp : R ≤ Tplus τ B) : ssEq τ w B R R := by
  have hB0 : 0 < B := by linarith
  have hR1 : R < 1 := hRp.trans_lt (ss_Tplus_mem hτ0 hτ1 hB).2
  have hT : R ∈ Ioo (0 : ℝ) 1 := ⟨hR0, hR1⟩
  refine ⟨hT, ?_⟩
  set ρ := ssRho τ R R with hρ
  have h1R : 0 < 1 - R := by linarith
  have hρR : ρ * (1 - R) = τ * R := by
    rw [hρ, ssRho, max_self]; field_simp
  have hargR : ssArg τ w R ρ R = w * R := by
    unfold ssArg; rw [min_self]; linear_combination w * hρR
  -- the two slope conditions
  have hup : B * R ≤ 1 - τ := by
    unfold Tplus at hRp; rwa [le_div_iff₀ hB0, mul_comm] at hRp
  have hlo : 1 - τ - ρ ≤ B * R := by
    have hq := (ss_q_nonpos_iff hτ0 hB0 hR1.le).2 hRm
    have : ρ = τ * R / (1 - R) := by rw [eq_div_iff h1R.ne']; exact hρR
    have h3 : 1 - τ - B * R ≤ τ * R / (1 - R) := by
      rw [le_div_iff₀ h1R]; nlinarith
    linarith
  have hρ0 := (ss_rho_pos hτ0 hR1 hT).le
  refine ss_max_of_supergrad hτ1 hw hR1 (ss_rho_pos hτ0 hR1 hT) ⟨hR0.le, hR1.le⟩
    (s := B * (w * R)) (fun T' hT' => ?_) (by rw [hargR])
  rw [hargR]
  unfold ssArg
  rcases le_total T' R with h | h
  · have := min_le_left (1 - R) (1 - T')
    have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hρ0 hw.le)
    have h3 : (1 - τ) * w * (T' - R) ≤ B * (w * R) * (T' - R) := by
      have := mul_le_mul_of_nonneg_left hup hw.le
      nlinarith
    nlinarith
  · have := min_le_right (1 - R) (1 - T')
    have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hρ0 hw.le)
    have h3 : (1 - τ - ρ) * w * (T' - R) ≤ B * (w * R) * (T' - R) := by
      have := mul_le_mul_of_nonneg_left hlo hw.le
      nlinarith
    nlinarith

/-- **(31.3.9)-(31.3.10)**, LS p. 1325: an equilibrium with `T̃ < R` has `T̃ = T⁺(τ)`. -/
theorem eq_31_3_10 {τ w B R T : ℝ} (hB : 0 < B) (hw : 0 < w)
    (heq : ssEq τ w B R T) (hTR : T < R) (hR1 : R < 1) : T = Tplus τ B := by
  obtain ⟨hT, hmax⟩ := heq
  set ρ := ssRho τ R T with hρ
  have hρT : ρ * (1 - R) = τ * T := by
    rw [hρ, ssRho, max_eq_left hTR.le]; field_simp [show (1 - R) ≠ 0 by linarith]
  have hloc : IsLocalMax (logAffine 1 (ρ * w * (1 - R)) ((1 - τ) * w) B) T := by
    filter_upwards [Ioo_mem_nhds hT.1 hTR] with T' hT'
    have e : ∀ y, y ≤ R → logAffine 1 (ρ * w * (1 - R)) ((1 - τ) * w) B y =
        ssObj τ w B R ρ y := fun y hy => by
      unfold logAffine ssObj ssArg; rw [min_eq_left (by linarith)]; ring_nf
    rw [e T' hT'.2.le, e T hTR.le]
    exact hmax T' ⟨hT'.1.le, hT'.2.le.trans hR1.le⟩
  have hpos : 0 < ρ * w * (1 - R) + (1 - τ) * w * T := by
    have : ρ * w * (1 - R) + (1 - τ) * w * T = w * T := by linear_combination w * hρT
    rw [this]; exact mul_pos hw hT.1
  have hf := basic_logAffine_foc hpos hloc
  have : ρ * w * (1 - R) + (1 - τ) * w * T = w * T := by linear_combination w * hρT
  rw [this] at hf
  unfold Tplus
  rw [eq_div_iff hB.ne']
  nlinarith

/-- **(31.3.11)-(31.3.12)**, LS pp. 1325-1326: an equilibrium with `T̃ > R` satisfies
`T̃ = (1 − τ − ρ)/B` with `ρ = τT̃/(1 − T̃)`, i.e. `T̃ = (1 − τ/(1 − T̃))/B`. -/
theorem eq_31_3_12 {τ w B R T : ℝ} (hB : 0 < B) (hw : 0 < w)
    (heq : ssEq τ w B R T) (hTR : R < T) :
    T = (1 - τ - ssRho τ R T) / B ∧ T = (1 - τ / (1 - T)) / B := by
  obtain ⟨hT, hmax⟩ := heq
  set ρ := ssRho τ R T with hρ
  have h1T : 0 < 1 - T := by linarith [hT.2]
  have hρT : ρ * (1 - T) = τ * T := by
    rw [hρ, ssRho, max_eq_right hTR.le]; field_simp
  have hloc : IsLocalMax (logAffine 1 (ρ * w) ((1 - τ - ρ) * w) B) T := by
    filter_upwards [Ioo_mem_nhds (max_lt hTR hT.1) hT.2] with T' hT'
    have hT'R : R ≤ T' := (le_max_left R 0).trans hT'.1.le
    have hT'0 : 0 ≤ T' := (le_max_right R 0).trans hT'.1.le
    have e : ∀ y, R ≤ y → logAffine 1 (ρ * w) ((1 - τ - ρ) * w) B y =
        ssObj τ w B R ρ y := fun y hy => by
      unfold logAffine ssObj ssArg; rw [min_eq_right (by linarith)]; ring_nf
    rw [e T' hT'R, e T hTR.le]
    exact hmax T' ⟨hT'0, hT'.2.le⟩
  have hsum : ρ * w + (1 - τ - ρ) * w * T = w * T := by linear_combination w * hρT
  have hpos : 0 < ρ * w + (1 - τ - ρ) * w * T := by rw [hsum]; exact mul_pos hw hT.1
  have hf := basic_logAffine_foc hpos hloc
  rw [hsum] at hf
  have h1 : T = (1 - τ - ρ) / B := by
    rw [eq_div_iff hB.ne']; nlinarith
  refine ⟨h1, ?_⟩
  have hr : ρ = τ * T / (1 - T) := by rw [eq_div_iff h1T.ne']; exact hρT
  have key : 1 - τ - ρ = 1 - τ / (1 - T) := by
    rw [hr]; field_simp; ring
  calc T = (1 - τ - ρ) / B := h1
    _ = (1 - τ / (1 - T)) / B := by rw [key]

/-- An equilibrium at the kink `T̃ = R` satisfies `T⁻(τ) ≤ R ≤ T⁺(τ)`: the right derivative is
`≤ 0` and the left derivative `≥ 0`. -/
theorem ss_eq_R_bounds {τ w B R : ℝ} (hτ0 : 0 < τ) (hB : 0 < B) (hw : 0 < w)
    (heq : ssEq τ w B R R) : Tminus τ B ≤ R ∧ R ≤ Tplus τ B := by
  obtain ⟨hT, hmax⟩ := heq
  set ρ := ssRho τ R R with hρ
  have h1R : 0 < 1 - R := by linarith [hT.2]
  have hρR : ρ * (1 - R) = τ * R := by rw [hρ, ssRho, max_self]; field_simp
  have hsum2 : ρ * w + (1 - τ - ρ) * w * R = w * R := by linear_combination w * hρR
  have hsum1 : ρ * w * (1 - R) + (1 - τ) * w * R = w * R := by linear_combination w * hρR
  have hwR : 0 < w * R := mul_pos hw hT.1
  constructor
  · -- right derivative `≤ 0`
    have hd := basic_logAffine_hasDerivAt (K := 1) (a := ρ * w) (b := (1 - τ - ρ) * w) (B := B)
      (R := R) (by rw [hsum2]; exact hwR)
    have := basic_deriv_nonpos_of_right_max hd (ε := 1 - R) h1R fun y hy => by
      have e : ∀ y, R ≤ y → logAffine 1 (ρ * w) ((1 - τ - ρ) * w) B y =
          ssObj τ w B R ρ y := fun y hy => by
        unfold logAffine ssObj ssArg; rw [min_eq_right (by linarith)]; ring_nf
      rw [e y hy.1.le, e R le_rfl]
      exact hmax y ⟨hT.1.le.trans hy.1.le, by linarith [hy.2]⟩
    rw [hsum2, sub_nonpos, div_le_iff₀ hwR] at this
    have hlo : 1 - τ - ρ ≤ B * R := by nlinarith
    have : ρ = τ * R / (1 - R) := by rw [eq_div_iff h1R.ne']; exact hρR
    have h3 : 1 - τ - B * R ≤ τ * R / (1 - R) := by rw [← this]; linarith
    rw [le_div_iff₀ h1R] at h3
    exact (ss_q_nonpos_iff hτ0 hB hT.2.le).1 (by nlinarith)
  · -- left derivative `≥ 0`
    have hd := basic_logAffine_hasDerivAt (K := 1) (a := ρ * w * (1 - R)) (b := (1 - τ) * w)
      (B := B) (R := R) (by rw [hsum1]; exact hwR)
    have := basic_deriv_nonneg_of_left_max hd (ε := R) hT.1 fun y hy => by
      have e : ∀ y, y ≤ R → logAffine 1 (ρ * w * (1 - R)) ((1 - τ) * w) B y =
          ssObj τ w B R ρ y := fun y hy => by
        unfold logAffine ssObj ssArg; rw [min_eq_left (by linarith)]; ring_nf
      rw [e y hy.2.le, e R le_rfl]
      exact hmax y ⟨by linarith [hy.1], hy.2.le.trans hT.2.le⟩
    rw [hsum1, sub_nonneg, le_div_iff₀ hwR] at this
    unfold Tplus
    rw [le_div_iff₀ hB]
    nlinarith

/-- **The Proposition**, LS pp. 1326-1327: for `R, τ ∈ (0, 1)` and `B ≥ 1`, the equilibrium
career length is unique: `T̃` is an equilibrium iff `T̃ = T̃(R, τ)`. -/
theorem ss_proposition {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) (hw : 0 < w)
    (hR0 : 0 < R) (hR1 : R < 1) (T : ℝ) : ssEq τ w B R T ↔ T = ssTilde R τ B := by
  have hB0 : 0 < B := by linarith
  have hmp := ss_Tplus_gt_Tminus hτ0 hτ1 hB
  constructor
  · intro heq
    rcases lt_trichotomy T R with h | h | h
    · have hT := eq_31_3_10 hB0 hw heq h hR1
      have hn : ¬ R ≤ Tminus τ B := not_le.2 (by linarith)
      have hp : Tplus τ B ≤ R := by linarith
      simp only [ssTilde, hn, hp, ↓reduceIte]
      exact hT
    · subst h
      obtain ⟨h1, h2⟩ := ss_eq_R_bounds hτ0 hB0 hw heq
      unfold ssTilde
      split_ifs with ha hb
      · linarith
      · linarith
      · rfl
    · have hT1 := heq.1.2
      have hq := (eq_31_3_13 hB0 hT1).1 (eq_31_3_12 hB0 hw heq h).2
      have hT := eq_31_3_14 hτ0 hB0 hT1 hq
      have hp : R ≤ Tminus τ B := by linarith
      simp only [ssTilde, hp, ↓reduceIte]
      exact hT
  · intro hT
    subst hT
    unfold ssTilde
    split_ifs with ha hb
    · exact ss_eq_Tminus hτ0 hτ1 hB0 hw ha
    · exact ss_eq_Tplus hτ0 hτ1 hB hw hb hR1
    · push Not at ha hb
      exact ss_eq_R hτ0 hτ1 hB hw hR0 ha.le hb.le

/-- **The three cases of the Proposition**, LS p. 1327: (i) if `R ≤ T⁻(τ)` the agent retires
at `T⁻(τ)`; (ii) if `R ≥ T⁺(τ)` at `T⁺(τ)`; (iii) otherwise at `R`. In each case this is the
unique equilibrium. -/
theorem ss_proposition_cases {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B)
    (hw : 0 < w) (hR0 : 0 < R) (hR1 : R < 1) :
    (R ≤ Tminus τ B → ∀ T, ssEq τ w B R T ↔ T = Tminus τ B) ∧
    (Tplus τ B ≤ R → ∀ T, ssEq τ w B R T ↔ T = Tplus τ B) ∧
    (Tminus τ B < R → R < Tplus τ B → ∀ T, ssEq τ w B R T ↔ T = R) := by
  have hmp := ss_Tplus_gt_Tminus hτ0 hτ1 hB
  refine ⟨fun h T => ?_, fun h T => ?_, fun h1 h2 T => ?_⟩
  · rw [ss_proposition hτ0 hτ1 hB hw hR0 hR1]
    simp only [ssTilde, h, ↓reduceIte]
  · have hn : ¬ R ≤ Tminus τ B := not_le.2 (by linarith)
    rw [ss_proposition hτ0 hτ1 hB hw hR0 hR1]
    simp only [ssTilde, hn, h, ↓reduceIte]
  · have hn : ¬ R ≤ Tminus τ B := not_le.2 h1
    have hn' : ¬ Tplus τ B ≤ R := not_le.2 h2
    rw [ss_proposition hτ0 hτ1 hB hw hR0 hR1]
    simp only [ssTilde, hn, hn', ↓reduceIte]

/-- **Figure 31.3.1**, LS p. 1327: with `B = 1` and `R = 0.6` the kinks are at `τ = 0.16`
(`T⁻(0.16) = 0.6`) and `τ = 0.40` (`T⁺(0.40) = 0.6`). -/
theorem ss_fig_kinks : Tminus 0.16 1 = 0.6 ∧ Tplus 0.4 1 = 0.6 := by
  constructor
  · unfold Tminus ssDisc
    rw [show ((1 : ℝ) + 1) ^ 2 - 4 * 1 * (1 - 0.16) = 0.8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · unfold Tplus; norm_num

/-- **Sensitivity** (LS p. 1328): `dT⁻/dτ = −1/√Δ`, and the elasticity of `T⁻` with respect to
the net-of-tax rate, `(1 − τ)/(√Δ T⁻)`, exceeds one, the elasticity of `T⁺`. -/
theorem ss_sensitivity {τ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 0 < B) :
    HasDerivAt (fun τ => Tminus τ B) (-1 / √(ssDisc τ B)) τ ∧
      1 < (1 - τ) / (√(ssDisc τ B) * Tminus τ B) ∧
      (1 - τ) / Tplus τ B * (1 / B) = 1 := by
  have hΔ : 0 < ssDisc τ B := by rw [ss_disc_eq]; positivity
  have hs : 0 < √(ssDisc τ B) := Real.sqrt_pos.2 hΔ
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun τ => ssDisc τ B) (4 * B) τ := by
      have h := (((hasDerivAt_id τ).const_sub 1).const_mul (4 * B)).const_sub ((1 + B) ^ 2)
      have e : (fun τ => ssDisc τ B) = fun x => (1 + B) ^ 2 - 4 * B * (1 - id x) := by
        funext x; simp [ssDisc]
      rw [e]; convert h using 1; ring
    have h2 := ((h1.sqrt hΔ.ne').const_sub (1 + B)).div_const (2 * B)
    have hs' := hs.ne'
    convert h2 using 1
    · rfl
    · field_simp; norm_num
  · have hTm := ss_Tminus_pos hτ1 hB
    rw [lt_div_iff₀ (mul_pos hs hTm), one_mul]
    have hlt : √(ssDisc τ B) < 1 + B := by
      rw [Real.sqrt_lt' (by linarith)]; unfold ssDisc; nlinarith
    have hsq := Real.sq_sqrt hΔ.le
    unfold Tminus
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    unfold ssDisc at hsq hlt ⊢
    nlinarith [sq_pos_of_pos (by linarith : 0 < 1 + B - √((1 + B) ^ 2 - 4 * B * (1 - τ)))]
  · have h1τ : 1 - τ ≠ 0 := by linarith
    unfold Tplus; field_simp

/-- **The remark on p. 1328 holds for elasticities, not slopes**: with `B = 1`, `τ = 1/2`,
`|dT⁻/dτ| = 1/√Δ = 1/√2 < 1 = |dT⁺/dτ|`, so the absolute response of `T⁻` is smaller than that
of `T⁺`, although its elasticity is larger (`ss_sensitivity`). -/
theorem ss_sensitivity_slope : 1 / √(ssDisc (1 / 2) 1) < 1 / 1 := by
  unfold ssDisc
  rw [show ((1 : ℝ) + 1) ^ 2 - 4 * 1 * (1 - 1 / 2) = 2 by norm_num]
  have : 1 < √(2 : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) one_pos]
  linarith

end LS.AggregateLaborSupply
