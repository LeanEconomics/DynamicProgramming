/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAggregateLaborSupply.Basic
import LSAggregateLaborSupply.PowerLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Earnings-experience profiles

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.4,
pp. 1328-1332. The wage is `w_t = Wh_t^φ`, `h_t = ∫₀ᵗ n_s ds`, `φ ∈ [0, 1]`; no discounting,
log utility.

* (31.4.2): `∫₀ᵀ Wt^φ dt = WT^{φ+1}/(φ + 1)` (`eq_31_4_2`).
* Time averaging (31.4.3)-(31.4.5): `T = (φ + 1)/B` is optimal (`eq_31_4_5`).
* Lotteries (31.4.6)-(31.4.8): extremal assignments dominate, `∫WT_j^{φ+1}/(φ+1) ≤ ψW/(φ+1)`
  with `ψ = ∫T_j` (`exp_whole_life`), and `ψ = 1/B` (`eq_31_4_8`); lottery agents work less
  for `φ > 0` and the two economies coincide for `φ = 0` (`exp_lotteries_work_less`,
  `exp_phi_zero`).
* **Prescott taxation (31.4.9)-(31.4.10)**, "we invite the readers to verify". The lottery
  outcome `ψ* = (1 − τ)/B` is an equilibrium (`eq_31_4_10`). For time averaging,
  `T* = (1 − τ)(φ + 1)/B` is the only interior critical point compatible with the government
  budget (`eq_31_4_9_foc`), but **lifetime income is convex in `T` and it is an equilibrium
  iff `(1 − τ)(1 + φ) ≤ log(1/τ)`** (`eq_31_4_9`): otherwise the agent prefers not to work and
  to live on the transfer. For `φ = 1`, `τ = 1/2`, `B = 2` it fails
  (`eq_31_4_9_counterexample`); for `φ = 1`, `τ = 1/8`, `B = 2` it holds
  (`eq_31_4_9_instance`).
* §31.4.4, "no discounting now matters": with `ρ = r > 0` and `φ > 0`, for every front-loaded
  career `[0, L]` and every longer career `[b, b + M]` with the same discounted disutility
  (such `b > 0` exists for every `M > L`), the later career earns strictly more
  (`exp_backload`); with `φ = 0` the two earn the same (`exp_backload_flat`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology MeasureTheory intervalIntegral

/-- **(31.4.2)**, LS p. 1329: `∫₀ᵀ Wt^φ dt = WT^{φ+1}/(φ + 1)` for `φ ≥ 0`, `T ≥ 0`. -/
theorem eq_31_4_2 {W φ T : ℝ} (hφ : 0 ≤ φ) :
    ∫ t in (0 : ℝ)..T, W * t ^ φ = W * T ^ (φ + 1) / (φ + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith)]
  ring

/-- The log of lifetime income: `log(WT^{φ+1}/(φ + 1)) = log(W/(φ + 1)) + (φ + 1)log T`. -/
theorem exp_log_income {W φ T : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hT : 0 < T) :
    Real.log (W * T ^ (φ + 1) / (φ + 1)) = Real.log (W / (φ + 1)) + (φ + 1) * Real.log T := by
  rw [show W * T ^ (φ + 1) / (φ + 1) = W / (φ + 1) * T ^ (φ + 1) by ring,
    Real.log_mul (div_pos hW (by linarith)).ne' (Real.rpow_pos_of_pos hT _).ne',
    Real.log_rpow hT]

/-- **(31.4.5)**, LS p. 1329: the time-averaging career length `T = (φ + 1)/B` maximises
`log(WT^{φ+1}/(φ + 1)) − BT` over `T > 0` (it is interior when `B ≥ φ + 1`). -/
theorem eq_31_4_5 {W φ B : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) {T : ℝ} (hT : 0 < T) :
    Real.log (W * T ^ (φ + 1) / (φ + 1)) - B * T ≤
      Real.log (W * ((φ + 1) / B) ^ (φ + 1) / (φ + 1)) - B * ((φ + 1) / B) := by
  have hT' : 0 < (φ + 1) / B := div_pos (by linarith) hB
  rw [exp_log_income hW hφ hT, exp_log_income hW hφ hT']
  have := basic_logAffine_max (K := φ + 1) (a := 0) (b := 1) (B := B) (Rh := (φ + 1) / B)
    (by linarith) (by simpa using hT') (by field_simp; ring) (R := T) (by simpa using hT)
  unfold logAffine at this
  simp only [zero_add, one_mul] at this
  linarith

/-- **(31.4.8)**, LS p. 1330: the lottery planner's `ψ = 1/B` maximises
`log(ψW/(φ + 1)) − Bψ` over `ψ > 0`. -/
theorem eq_31_4_8 {W φ B : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) {ψ : ℝ} (hψ : 0 < ψ) :
    logAffine 1 0 (W / (φ + 1)) B ψ ≤ logAffine 1 0 (W / (φ + 1)) B (1 / B) := by
  have hb : 0 < W / (φ + 1) := div_pos hW (by linarith)
  refine basic_logAffine_max zero_le_one (by positivity) ?_ (by positivity)
  field_simp; ring

/-- **Whole-life assignments dominate** (LS p. 1330): for careers `T_j ∈ [0, 1]` over any
probability space of agents, total earnings `∫ WT_j^{φ+1}/(φ + 1)` are at most `ψW/(φ + 1)`
with `ψ = ∫ T_j`, which a lottery assigning a fraction `ψ` to work for life attains. -/
theorem exp_whole_life {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W φ : ℝ}
    (hW : 0 < W) (hφ : 0 ≤ φ) {T : Ω → ℝ} (hT : ∀ j, T j ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun j => W * T j ^ (φ + 1) / (φ + 1)) P) (hiT : Integrable T P) :
    ∫ j, W * T j ^ (φ + 1) / (φ + 1) ∂P ≤ (∫ j, T j ∂P) * (W / (φ + 1)) := by
  rw [← MeasureTheory.integral_mul_const]
  refine integral_mono hi (hiT.mul_const _) fun j => ?_
  have h1 : T j ^ (φ + 1) ≤ T j := by
    rw [Real.rpow_add_one' (hT j).1 (by linarith)]
    rcases (hT j).1.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_one (hT j).1 (hT j).2 hφ
      nlinarith
  simp only
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
  nlinarith

/-- LS p. 1330: **lottery agents work less**, `1/B < (φ + 1)/B` for `φ > 0`. -/
theorem exp_lotteries_work_less {φ B : ℝ} (hφ : 0 < φ) (hB : 0 < B) : 1 / B < (φ + 1) / B :=
  div_lt_div_of_pos_right (by linarith) hB

/-- LS pp. 1330-1331: with `φ = 0` the career length, the employment rate and the utilities of
the two economies coincide: `T = ψ = 1/B` and `log(WT) − BT = log(ψW) − Bψ`. -/
theorem exp_phi_zero {W B : ℝ} :
    (0 + 1) / B = 1 / B ∧
      Real.log (W * (1 / B) ^ ((0 : ℝ) + 1) / (0 + 1)) - B * (1 / B) =
        logAffine 1 0 (W / (0 + 1)) B (1 / B) := by
  refine ⟨by ring, ?_⟩
  unfold logAffine
  simp only [zero_add, Real.rpow_one, div_one, one_mul]

/-- **(31.4.10)**, LS p. 1331 ("the reader can verify"): with lump-sum rebates
`x = τψ*W/(φ + 1)`, the lottery planner's `ψ* = (1 − τ)/B` maximises
`log((1 − τ)ψW/(φ + 1) + x) − Bψ` over all `ψ` with positive consumption. -/
theorem eq_31_4_10 {W φ B τ : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) (hτ1 : τ < 1)
    {ψ : ℝ} (hψ : 0 < τ * ((1 - τ) / B) * W / (φ + 1) + (1 - τ) * W / (φ + 1) * ψ) :
    logAffine 1 (τ * ((1 - τ) / B) * W / (φ + 1)) ((1 - τ) * W / (φ + 1)) B ψ ≤
      logAffine 1 (τ * ((1 - τ) / B) * W / (φ + 1)) ((1 - τ) * W / (φ + 1)) B
        ((1 - τ) / B) := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  refine basic_logAffine_max zero_le_one ?_ ?_ hψ
  · have : τ * ((1 - τ) / B) * W / (φ + 1) + (1 - τ) * W / (φ + 1) * ((1 - τ) / B) =
        (1 - τ) / B * W / (φ + 1) := by ring
    rw [this]; positivity
  · field_simp; ring

/-- The agent's Prescott-tax objective (31.4.9) is `plG` with `A = (1 − τ)W/(φ + 1)`,
`k = φ + 1`, and the first-order condition at `T* = (1 − τ)(φ + 1)/B` holds with the
balanced-budget transfer `x = τWT*^{φ+1}/(φ + 1)`. -/
theorem exp_foc_Tstar {W φ B τ : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) :
    plD ((τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) / ((1 - τ) * W / (φ + 1)))
      (φ + 1) ((1 - τ) * (φ + 1) / B) = (φ + 1) / B := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  set Ts := (1 - τ) * (φ + 1) / B with hTs
  have hTs0 : 0 < Ts := by positivity
  have hA : 0 < (1 - τ) * W / (φ + 1) := by positivity
  have hx : 0 < τ * W * Ts ^ (φ + 1) / (φ + 1) := by
    have := Real.rpow_pos_of_pos hTs0 (φ + 1); positivity
  rw [pl_foc_iff hA hB hTs0]
  have hk : Ts ^ (φ + 1) = Ts ^ (φ + 1 - 1) * Ts := by
    rw [← Real.rpow_add_one hTs0.ne']; ring_nf
  rw [hk]
  have hp : 0 < Ts ^ (φ + 1 - 1) := Real.rpow_pos_of_pos hTs0 _
  rw [hTs]
  field_simp
  ring

/-- **(31.4.9)**, LS p. 1331, the first-order condition: an interior local maximum `T > 0` of
the agent's objective, at the transfer `x = τWT^{φ+1}/(φ + 1)` that `T` implies, is
`T = (1 − τ)(φ + 1)/B`. -/
theorem eq_31_4_9_foc {W φ B τ T : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hT : 0 < T)
    (hmax : IsLocalMax (plG ((1 - τ) * W / (φ + 1)) (τ * W * T ^ (φ + 1) / (φ + 1)) B (φ + 1))
      T) : T = (1 - τ) * (φ + 1) / B := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  have hA : 0 < (1 - τ) * W / (φ + 1) := by positivity
  have hx : 0 < τ * W * T ^ (φ + 1) / (φ + 1) := by
    have := Real.rpow_pos_of_pos hT (φ + 1); positivity
  have h0 := hmax.hasDerivAt_eq_zero (pl_deriv (B := B) hA hx hT)
  have hD : plD (τ * W * T ^ (φ + 1) / (φ + 1) / ((1 - τ) * W / (φ + 1))) (φ + 1) T =
      (φ + 1) / B := by
    have hDp := pl_D_pos (k := φ + 1) (div_pos hx hA).le hT
    rw [sub_eq_zero, div_eq_iff hDp.ne'] at h0
    rw [eq_div_iff hB.ne']; linarith
  have hf := (pl_foc_iff hA hB hT).1 hD
  have hk : T ^ (φ + 1) = T ^ (φ + 1 - 1) * T := by
    rw [← Real.rpow_add_one hT.ne']; ring_nf
  rw [hk] at hf
  have hp : 0 < T ^ (φ + 1 - 1) := Real.rpow_pos_of_pos hT _
  rw [eq_div_iff hB.ne']
  field_simp at hf
  have : T ^ (φ + 1 - 1) * ((1 - τ) * (φ + 1)) = T ^ (φ + 1 - 1) * (T * B) := by
    nlinarith
  have := mul_left_cancel₀ hp.ne' this
  linarith

/-- The value at `T*` against not working: `g(T*) − g(0) = log(1/τ) − (1 − τ)(φ + 1)`. -/
theorem exp_value_gap {W φ B τ : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) :
    plG ((1 - τ) * W / (φ + 1)) (τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) B
        (φ + 1) ((1 - τ) * (φ + 1) / B) -
      plG ((1 - τ) * W / (φ + 1)) (τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) B
        (φ + 1) 0 = Real.log (1 / τ) - (1 - τ) * (φ + 1) := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  set Ts := (1 - τ) * (φ + 1) / B with hTs
  have hTs0 : 0 < Ts := by positivity
  set P := Ts ^ (φ + 1) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hTs0 _
  unfold plG
  rw [Real.zero_rpow (by linarith)]
  have e1 : (1 - τ) * W / (φ + 1) * P + τ * W * P / (φ + 1) = (τ * W * P / (φ + 1)) * (1 / τ) := by
    field_simp; ring
  rw [e1, Real.log_mul (by positivity) (by positivity)]
  simp only [mul_zero, zero_add, sub_zero]
  rw [hTs]; field_simp; ring

/-- **(31.4.9) corrected**, LS p. 1331: for `φ > 0`, `τ ∈ (0, 1)` and `T* ≤ 1`, the career
length `T* = (1 − τ)(φ + 1)/B` maximises the agent's objective on `[0, 1]` (at the transfer it
implies) **iff** `(1 − τ)(1 + φ) ≤ log(1/τ)`. -/
theorem eq_31_4_9 {W φ B τ : ℝ} (hW : 0 < W) (hφ : 0 < φ) (hB : 0 < B) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hT1 : (1 - τ) * (φ + 1) / B ≤ 1) :
    (∀ T ∈ Icc (0 : ℝ) 1,
      plG ((1 - τ) * W / (φ + 1)) (τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) B
          (φ + 1) T ≤
        plG ((1 - τ) * W / (φ + 1)) (τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) B
          (φ + 1) ((1 - τ) * (φ + 1) / B)) ↔
      (1 - τ) * (1 + φ) ≤ Real.log (1 / τ) := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  have hTs0 : 0 < (1 - τ) * (φ + 1) / B := by positivity
  have hA : 0 < (1 - τ) * W / (φ + 1) := by positivity
  have hx : 0 < τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1) := by
    have := Real.rpow_pos_of_pos hTs0 (φ + 1); positivity
  rw [pl_iff hA hx hB (by linarith) hTs0 hT1 (exp_foc_Tstar hW hφ.le hB hτ0 hτ1)]
  have := exp_value_gap hW hφ.le hB hτ0 hτ1
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Counterexample to (31.4.9)**: with `φ = 1`, `τ = 1/2`, `B = 2` (so `B ≥ φ + 1` and
`T* = 1/2`), not working (`T = 0`) beats `T*`, since `log 2 < 1`. -/
theorem eq_31_4_9_counterexample {W : ℝ} (hW : 0 < W) :
    plG ((1 - 1 / 2) * W / (1 + 1)) (1 / 2 * W * ((1 - 1 / 2) * (1 + 1) / 2) ^ ((1 : ℝ) + 1) /
        (1 + 1)) 2 (1 + 1) ((1 - 1 / 2) * (1 + 1) / 2) <
      plG ((1 - 1 / 2) * W / (1 + 1)) (1 / 2 * W * ((1 - 1 / 2) * (1 + 1) / 2) ^ ((1 : ℝ) + 1) /
        (1 + 1)) 2 (1 + 1) 0 := by
  have := exp_value_gap (φ := 1) (B := 2) (τ := 1 / 2) hW zero_le_one two_pos (by norm_num)
    (by norm_num)
  have hl : Real.log (1 / (1 / 2 : ℝ)) < (1 - 1 / 2) * (1 + 1) := by
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  linarith

/-- **An instance of (31.4.9)**: with `φ = 1`, `τ = 1/8`, `B = 2` (so `T* = 7/8`), `T*` is the
equilibrium career length, since `log 8 = 3 log 2 > 7/4`. -/
theorem eq_31_4_9_instance {W : ℝ} (hW : 0 < W) :
    ∀ T ∈ Icc (0 : ℝ) 1,
      plG ((1 - 1 / 8) * W / (1 + 1)) (1 / 8 * W * ((1 - 1 / 8) * (1 + 1) / 2) ^ ((1 : ℝ) + 1) /
          (1 + 1)) 2 (1 + 1) T ≤
        plG ((1 - 1 / 8) * W / (1 + 1)) (1 / 8 * W * ((1 - 1 / 8) * (1 + 1) / 2) ^
          ((1 : ℝ) + 1) / (1 + 1)) 2 (1 + 1) ((1 - 1 / 8) * (1 + 1) / 2) := by
  refine (eq_31_4_9 (φ := 1) (B := 2) (τ := 1 / 8) hW one_pos two_pos (by norm_num)
    (by norm_num) (by norm_num)).2 ?_
  rw [show (1 : ℝ) / (1 / 8) = 2 ^ 3 by norm_num, Real.log_pow]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- The discounted length `G(M) = ∫₀ᴹ e^{−ρu} du`. -/
noncomputable def expG (ρ M : ℝ) : ℝ := ∫ u in (0 : ℝ)..M, Real.exp (-ρ * u)

/-- The discounted experience earnings `F(M) = ∫₀ᴹ e^{−ρu}u^φ du` (per unit of `W`). -/
noncomputable def expF (ρ φ M : ℝ) : ℝ := ∫ u in (0 : ℝ)..M, Real.exp (-ρ * u) * u ^ φ

theorem exp_cont_F (ρ φ : ℝ) (hφ : 0 ≤ φ) :
    Continuous fun u : ℝ => Real.exp (-ρ * u) * u ^ φ :=
  (by fun_prop : Continuous fun u : ℝ => Real.exp (-ρ * u)).mul
    (Real.continuous_rpow_const hφ)

/-- The present value of earnings of a career `[b, b + M]` is `e^{−ρb}WF(M)`. -/
theorem exp_shift {ρ φ W b M : ℝ} :
    ∫ t in b..b + M, Real.exp (-ρ * t) * (W * (t - b) ^ φ) =
      Real.exp (-ρ * b) * W * expF ρ φ M := by
  have := intervalIntegral.integral_comp_add_right
    (fun t => Real.exp (-ρ * t) * (W * (t - b) ^ φ)) (a := 0) (b := M) b
  simp only [zero_add, add_sub_cancel_right] at this
  rw [add_comm b M, ← this, expF, ← intervalIntegral.integral_const_mul]
  congr 1; funext u
  rw [show -ρ * (u + b) = -ρ * b + -ρ * u by ring, Real.exp_add]; ring

/-- The discounted disutility of a career `[b, b + M]` is `Be^{−ρb}G(M)`. -/
theorem exp_shift_G {ρ B b M : ℝ} :
    ∫ t in b..b + M, B * Real.exp (-ρ * t) = B * Real.exp (-ρ * b) * expG ρ M := by
  have := intervalIntegral.integral_comp_add_right (fun t => B * Real.exp (-ρ * t))
    (a := 0) (b := M) b
  simp only [zero_add] at this
  rw [add_comm b M, ← this, expG, ← intervalIntegral.integral_const_mul]
  congr 1; funext u
  rw [show -ρ * (u + b) = -ρ * b + -ρ * u by ring, Real.exp_add]; ring

/-- `F(M)G(L) > F(L)G(M)` for `0 < L < M`, `φ > 0`: the `e^{−ρu}`-weighted mean of `u^φ` over
`[0, M]` rises with `M`. -/
theorem exp_ratio_mono {ρ φ L M : ℝ} (hφ : 0 < φ) (hL : 0 < L) (hLM : L < M) :
    expF ρ φ L * expG ρ M < expF ρ φ M * expG ρ L := by
  have hcE : Continuous fun u : ℝ => Real.exp (-ρ * u) := by fun_prop
  have hcF := exp_cont_F ρ φ hφ.le
  have hiE : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.exp (-ρ * u)) volume a b :=
    fun a b => hcE.intervalIntegrable a b
  have hiF : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.exp (-ρ * u) * u ^ φ) volume a b :=
    fun a b => hcF.intervalIntegrable a b
  have hGsplit : expG ρ M = expG ρ L + ∫ u in L..M, Real.exp (-ρ * u) := by
    unfold expG; rw [integral_add_adjacent_intervals (hiE 0 L) (hiE L M)]
  have hFsplit : expF ρ φ M = expF ρ φ L + ∫ u in L..M, Real.exp (-ρ * u) * u ^ φ := by
    unfold expF; rw [integral_add_adjacent_intervals (hiF 0 L) (hiF L M)]
  -- `F(L) ≤ L^φ G(L)`
  have h1 : expF ρ φ L ≤ L ^ φ * expG ρ L := by
    unfold expF expG
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hL.le (hiF 0 L) ((hiE 0 L).const_mul _) fun u hu => ?_
    have := Real.rpow_le_rpow hu.1 hu.2 hφ.le
    nlinarith [Real.exp_pos (-ρ * u)]
  -- `ΔF > L^φ ΔG`
  have h2 : L ^ φ * ∫ u in L..M, Real.exp (-ρ * u) <
      ∫ u in L..M, Real.exp (-ρ * u) * u ^ φ := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hLM
      (hcE.const_smul (L ^ φ) |>.continuousOn) hcF.continuousOn (fun u hu => ?_)
      ⟨M, ⟨hLM.le, le_rfl⟩, ?_⟩
    · have := Real.rpow_le_rpow hL.le hu.1.le hφ.le
      nlinarith [Real.exp_pos (-ρ * u)]
    · have := Real.rpow_lt_rpow hL.le hLM hφ
      nlinarith [Real.exp_pos (-ρ * M)]
  have hG : 0 < expG ρ L :=
    intervalIntegral_pos_of_pos_on (hiE 0 L) (fun _ _ => Real.exp_pos _) hL
  have hΔG : 0 < ∫ u in L..M, Real.exp (-ρ * u) :=
    intervalIntegral_pos_of_pos_on (hiE L M) (fun _ _ => Real.exp_pos _) hLM
  rw [hGsplit, hFsplit]
  nlinarith

/-- **§31.4.4, back-loading is strictly better**, LS pp. 1331-1332. Let `ρ = r > 0`, `φ > 0`,
`W > 0` and `0 < L < M`. There is a start date `b > 0` at which the career `[b, b + M]` has the
same discounted disutility as the front-loaded career `[0, L]`, and for every such `b` the later,
longer career has strictly larger present value of earnings. -/
theorem exp_backload {ρ φ W B L M : ℝ} (hρ : 0 < ρ) (hφ : 0 < φ) (hW : 0 < W) (hL : 0 < L)
    (hLM : L < M) :
    (∃ b > 0, ∫ t in b..b + M, B * Real.exp (-ρ * t) = ∫ t in (0 : ℝ)..L,
      B * Real.exp (-ρ * t)) ∧
    ∀ b, Real.exp (-ρ * b) * expG ρ M = expG ρ L →
      ∫ t in (0 : ℝ)..L, Real.exp (-ρ * t) * (W * t ^ φ) <
        ∫ t in b..b + M, Real.exp (-ρ * t) * (W * (t - b) ^ φ) := by
  have hcE : Continuous fun u : ℝ => Real.exp (-ρ * u) := by fun_prop
  have hG : 0 < expG ρ L :=
    intervalIntegral_pos_of_pos_on (hcE.intervalIntegrable 0 L) (fun _ _ => Real.exp_pos _) hL
  have hGM : expG ρ L < expG ρ M := by
    have hsplit : expG ρ M = expG ρ L + ∫ u in L..M, Real.exp (-ρ * u) := by
      unfold expG
      rw [integral_add_adjacent_intervals (hcE.intervalIntegrable 0 L)
        (hcE.intervalIntegrable L M)]
    have := intervalIntegral_pos_of_pos_on (hcE.intervalIntegrable L M)
      (fun _ _ => Real.exp_pos _) hLM
    linarith
  have hGM0 : 0 < expG ρ M := hG.trans hGM
  refine ⟨⟨-Real.log (expG ρ L / expG ρ M) / ρ, ?_, ?_⟩, fun b hb => ?_⟩
  · apply div_pos _ hρ
    rw [neg_pos]
    exact Real.log_neg (div_pos hG hGM0) ((div_lt_one hGM0).2 hGM)
  · have he : Real.exp (-ρ * (-Real.log (expG ρ L / expG ρ M) / ρ)) = expG ρ L / expG ρ M := by
      rw [show -ρ * (-Real.log (expG ρ L / expG ρ M) / ρ) = Real.log (expG ρ L / expG ρ M) by
        field_simp]
      exact Real.exp_log (div_pos hG hGM0)
    rw [exp_shift_G, he]
    have h0 := exp_shift_G (ρ := ρ) (B := B) (b := 0) (M := L)
    simp only [zero_add, mul_zero, Real.exp_zero, mul_one] at h0
    rw [h0]; field_simp
  · rw [exp_shift]
    have h0 := exp_shift (ρ := ρ) (φ := φ) (W := W) (b := 0) (M := L)
    simp only [zero_add, sub_zero, mul_zero, Real.exp_zero, one_mul] at h0
    rw [h0]
    have hr := exp_ratio_mono (ρ := ρ) hφ hL hLM
    have hF : 0 ≤ expF ρ φ M := integral_nonneg (by linarith) fun u hu =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1 _)
    -- `e^{−ρb} F(M) = F(M) G(L)/G(M) > F(L)`
    have : expF ρ φ L < Real.exp (-ρ * b) * expF ρ φ M := by
      have hb' : Real.exp (-ρ * b) = expG ρ L / expG ρ M := by
        rw [eq_div_iff hGM0.ne']; exact hb
      rw [hb', div_mul_eq_mul_div, lt_div_iff₀ hGM0]
      linarith
    nlinarith

/-- With a flat profile (`φ = 0`) the two careers of `exp_backload` earn the same
(LS p. 1331, the indifference of §31.2). -/
theorem exp_backload_flat {ρ W L M b : ℝ} (hb : Real.exp (-ρ * b) * expG ρ M = expG ρ L) :
    ∫ t in (0 : ℝ)..L, Real.exp (-ρ * t) * (W * t ^ (0 : ℝ)) =
      ∫ t in b..b + M, Real.exp (-ρ * t) * (W * (t - b) ^ (0 : ℝ)) := by
  rw [exp_shift]
  have h0 := exp_shift (ρ := ρ) (φ := 0) (W := W) (b := 0) (M := L)
  simp only [zero_add, sub_zero, mul_zero, Real.exp_zero, one_mul] at h0
  rw [h0]
  have hF : ∀ M, expF ρ 0 M = expG ρ M := fun M => by
    unfold expF expG; simp
  rw [hF, hF, ← hb]; ring

end LS.AggregateLaborSupply
