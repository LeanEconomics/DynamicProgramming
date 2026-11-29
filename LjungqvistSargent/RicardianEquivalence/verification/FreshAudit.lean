import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import EulerTransversality.GrowthModel
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Budget constraints, the natural debt limit and the government budget

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2 and §10.3,
pp. 380–385.

All present values discount at the gross rate `R` (`R⁻¹ ^ j` for `R^{-j}`). For a sequence `x`,
`fwdPV R x t = ∑ⱼ R⁻¹ʲ x_{t+j}` is the forward present value from date `t`. We prove:

* the forward solution of a flow constraint `b_t = a_t + R⁻¹ b_{t+1}` under the transversality
  condition (10.2.4) is the forward sum (`forward_solution`); conversely the forward sum solves the
  flow constraint and satisfies (10.2.4) (`fwdPV_succ`, `fwdPV_tvc`);
* the inequality version: a flow budget `a_t + R⁻¹ b_{t+1} ≤ b_t` with asymptotically nonnegative
  discounted assets bounds `b_t` below by the forward sum (`forward_le`, `partial_le`);
* the natural debt limit (10.2.3)/(10.3.5) is the forward solution of the budget with zero
  consumption, footnote 2 (no plan with `c ≥ 0` can carry more debt), and it is nonpositive for a
  nonnegative endowment, so the no-borrowing constraint is the tighter one;
* (10.3.4) (household) and (10.3.1) ⇔ (10.3.2) (government) under the no-Ponzi condition, with a
  counterexample showing the no-Ponzi condition cannot be dropped;
* the backward solution of footnote 6.
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- The forward present value `∑ⱼ R⁻¹ʲ x_{t+j}` of a sequence `x` from date `t`. -/
noncomputable def fwdPV (R : ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ := ∑' j, R⁻¹ ^ j * x (t + j)

/-- LS, (10.3.5), p. 383 (and (10.2.3), p. 380, when `τ = 0`): the natural debt limit
`b̃_t = ∑ⱼ R^{-j}(τ_{t+j} − y_{t+j})`. -/
noncomputable def natDebtLimit (R : ℝ) (y τ : ℕ → ℝ) (t : ℕ) : ℝ :=
  fwdPV R (fun s => τ s - y s) t

/-- Discounted summability is preserved by a shift of the starting date. -/
theorem basic_summable_shift {R : ℝ} (hR : R ≠ 0) {x : ℕ → ℝ}
    (hx : Summable fun s => R⁻¹ ^ s * x s) (t : ℕ) :
    Summable fun j => R⁻¹ ^ j * x (t + j) := by
  have h := ((summable_nat_add_iff t).2 hx).mul_left (R ^ t)
  refine h.congr fun j => ?_
  rw [pow_add, add_comm j t, show R ^ t * (R⁻¹ ^ j * R⁻¹ ^ t * x (t + j)) =
    (R * R⁻¹) ^ t * (R⁻¹ ^ j * x (t + j)) by ring, mul_inv_cancel₀ hR, one_pow, one_mul]

/-- The present value from date `0` is the plain discounted sum. -/
theorem fwdPV_zero (R : ℝ) (x : ℕ → ℝ) : fwdPV R x 0 = ∑' s, R⁻¹ ^ s * x s := by
  simp [fwdPV]

/-- The forward present value is additive. -/
theorem fwdPV_add {R : ℝ} (hR : R ≠ 0) {x z : ℕ → ℝ} (hx : Summable fun s => R⁻¹ ^ s * x s)
    (hz : Summable fun s => R⁻¹ ^ s * z s) (t : ℕ) :
    fwdPV R (fun s => x s + z s) t = fwdPV R x t + fwdPV R z t := by
  unfold fwdPV
  rw [← (basic_summable_shift hR hx t).tsum_add (basic_summable_shift hR hz t)]
  congr 1
  funext j
  ring

/-- The forward present value is subtractive. -/
theorem fwdPV_sub {R : ℝ} (hR : R ≠ 0) {x z : ℕ → ℝ} (hx : Summable fun s => R⁻¹ ^ s * x s)
    (hz : Summable fun s => R⁻¹ ^ s * z s) (t : ℕ) :
    fwdPV R (fun s => x s - z s) t = fwdPV R x t - fwdPV R z t := by
  unfold fwdPV
  rw [← (basic_summable_shift hR hx t).tsum_sub (basic_summable_shift hR hz t)]
  congr 1
  funext j
  ring

/-- The forward present value of a nonnegative sequence is nonnegative. -/
theorem fwdPV_nonneg {R : ℝ} (hR : 0 < R) {x : ℕ → ℝ} (hx : ∀ s, 0 ≤ x s) (t : ℕ) :
    0 ≤ fwdPV R x t :=
  tsum_nonneg fun _ => mul_nonneg (pow_nonneg (inv_nonneg.2 hR.le) _) (hx _)

/-- The forward present value solves the flow equation `F_t = x_t + R⁻¹ F_{t+1}`. -/
theorem fwdPV_succ {R : ℝ} (hR : R ≠ 0) {x : ℕ → ℝ} (hx : Summable fun s => R⁻¹ ^ s * x s)
    (t : ℕ) : fwdPV R x t = x t + R⁻¹ * fwdPV R x (t + 1) := by
  unfold fwdPV
  rw [(basic_summable_shift hR hx t).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  congr 1
  funext j
  rw [pow_succ, show t + (j + 1) = t + 1 + j by ring]
  ring

/-- The discounted forward present value is the tail of the discounted sum:
`R⁻ᵗ F_t = ∑ⱼ R^{-(t+j)} x_{t+j}`. -/
theorem fwdPV_scaled {R : ℝ} (x : ℕ → ℝ) (t : ℕ) :
    R⁻¹ ^ t * fwdPV R x t = ∑' j, R⁻¹ ^ (j + t) * x (j + t) := by
  unfold fwdPV
  rw [← tsum_mul_left]
  congr 1
  funext j
  rw [pow_add, add_comm t j]
  ring

/-- LS, (10.2.4), p. 380: the forward present value satisfies the transversality condition
`lim_T R^{-T} F_{t+T} = 0`. -/
theorem fwdPV_tvc {R : ℝ} (hR : R ≠ 0) (x : ℕ → ℝ) (t : ℕ) :
    Tendsto (fun T => R⁻¹ ^ T * fwdPV R x (t + T)) atTop (𝓝 0) := by
  have h := ((tendsto_sum_nat_add fun s => R⁻¹ ^ s * x s).comp
    (tendsto_add_atTop_nat t)).const_mul (R ^ t)
  rw [mul_zero] at h
  refine h.congr fun T => ?_
  simp only [Function.comp_apply]
  rw [show T + t = t + T by ring, ← fwdPV_scaled x (t + T), pow_add,
    show R ^ t * (R⁻¹ ^ t * R⁻¹ ^ T * fwdPV R x (t + T)) =
      (R * R⁻¹) ^ t * (R⁻¹ ^ T * fwdPV R x (t + T)) by ring, mul_inv_cancel₀ hR, one_pow,
    one_mul]

/-- Iterating `b_s = a_s + R⁻¹ b_{s+1}` forward `T` periods. -/
theorem basic_iterate_eq {R : ℝ} {a b : ℕ → ℝ} (hb : ∀ s, b s = a s + R⁻¹ * b (s + 1))
    (t T : ℕ) :
    b t = ∑ j ∈ Finset.range T, R⁻¹ ^ j * a (t + j) + R⁻¹ ^ T * b (t + T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ih, Finset.sum_range_succ, hb (t + T), pow_succ, show t + (T + 1) = t + T + 1 by ring]
    ring

/-- **Forward solution** (LS, pp. 380, 383): if `b_s = a_s + R⁻¹ b_{s+1}` for all `s` and the
transversality condition (10.2.4) holds, then `b_t = ∑ⱼ R^{-j} a_{t+j}`. -/
theorem forward_solution {R : ℝ} (hR : R ≠ 0) {a b : ℕ → ℝ}
    (ha : Summable fun s => R⁻¹ ^ s * a s) (hb : ∀ s, b s = a s + R⁻¹ * b (s + 1)) (t : ℕ)
    (htvc : Tendsto (fun T => R⁻¹ ^ T * b (t + T)) atTop (𝓝 0)) : b t = fwdPV R a t := by
  have hS := ((basic_summable_shift hR ha t).hasSum.tendsto_sum_nat).add htvc
  rw [add_zero] at hS
  have hc : Tendsto (fun T => ∑ j ∈ Finset.range T, R⁻¹ ^ j * a (t + j) +
      R⁻¹ ^ T * b (t + T)) atTop (𝓝 (b t)) :=
    tendsto_const_nhds.congr fun T => basic_iterate_eq hb t T
  exact tendsto_nhds_unique hc hS

/-- Iterating the inequality `a_s + R⁻¹ b_{s+1} ≤ b_s` forward `T` periods. -/
theorem partial_le {R : ℝ} (hR : 0 < R) {a b : ℕ → ℝ} (hb : ∀ s, a s + R⁻¹ * b (s + 1) ≤ b s)
    (t T : ℕ) :
    ∑ j ∈ Finset.range T, R⁻¹ ^ j * a (t + j) + R⁻¹ ^ T * b (t + T) ≤ b t := by
  induction T with
  | zero => simp
  | succ T ih =>
    refine le_trans ?_ ih
    rw [Finset.sum_range_succ, show t + (T + 1) = t + T + 1 by ring, add_assoc]
    have h := mul_le_mul_of_nonneg_left (hb (t + T)) (pow_nonneg (inv_nonneg.2 hR.le) T)
    rw [pow_succ]
    nlinarith

/-- The inequality version of the forward solution: if `a_s + R⁻¹ b_{s+1} ≤ b_s` and the
discounted assets `R^{-T} b_{t+T}` are eventually above a sequence tending to `0`, then
`∑ⱼ R^{-j} a_{t+j} ≤ b_t`. -/
theorem forward_le {R : ℝ} (hR : 0 < R) {a b : ℕ → ℝ}
    (ha : Summable fun s => R⁻¹ ^ s * a s) (hb : ∀ s, a s + R⁻¹ * b (s + 1) ≤ b s) (t : ℕ)
    {L : ℕ → ℝ} (hL : Tendsto L atTop (𝓝 0)) (hLb : ∀ᶠ T in atTop, L T ≤ R⁻¹ ^ T * b (t + T)) :
    fwdPV R a t ≤ b t := by
  have hS := ((basic_summable_shift hR.ne' ha t).hasSum.tendsto_sum_nat).add hL
  rw [add_zero] at hS
  refine le_of_tendsto hS ?_
  filter_upwards [hLb] with T hT
  exact le_trans (by linarith) (partial_le hR hb t T)

/-- LS, (10.2.3), p. 380: setting `c_t = 0` in the budget (10.2.2) and solving forward under the
transversality condition (10.2.4) gives `b̃_t = −∑ⱼ R^{-j} y_{t+j}`. -/
theorem eq_10_2_3 {R : ℝ} (hR : R ≠ 0) {y b : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hb : ∀ s, 0 + R⁻¹ * b (s + 1) = y s + b s) (t : ℕ)
    (htvc : Tendsto (fun T => R⁻¹ ^ T * b (t + T)) atTop (𝓝 0)) :
    b t = natDebtLimit R y 0 t ∧ natDebtLimit R y 0 t = -∑' j, R⁻¹ ^ j * y (t + j) := by
  have hy' : Summable fun s => R⁻¹ ^ s * (0 - y s) := by
    simpa [mul_neg] using hy.neg
  refine ⟨forward_solution hR hy' (fun s => by linarith [hb s]) t htvc, ?_⟩
  unfold natDebtLimit fwdPV
  rw [← tsum_neg]
  congr 1
  funext j
  simp

/-- The natural debt limit solves the budget with zero consumption, at equality:
`0 + R⁻¹ b̃_{t+1} = y_t − τ_t + b̃_t`, and it satisfies the transversality condition. -/
theorem natDebtLimit_budget {R : ℝ} (hR : R ≠ 0) {y τ : ℕ → ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s) (t : ℕ) :
    0 + R⁻¹ * natDebtLimit R y τ (t + 1) = y t - τ t + natDebtLimit R y τ t ∧
      Tendsto (fun T => R⁻¹ ^ T * natDebtLimit R y τ (t + T)) atTop (𝓝 0) := by
  have h : Summable fun s => R⁻¹ ^ s * (τ s - y s) := by
    simpa [mul_sub] using hτ.sub hy
  refine ⟨?_, fwdPV_tvc hR _ t⟩
  unfold natDebtLimit
  rw [fwdPV_succ hR h t]
  ring

/-- LS, footnote 2, p. 380: "Even with `c_t = 0`, the consumer cannot repay more than `b̃_t`".
Any plan with `c ≥ 0` satisfying the budget (10.3.3) and the transversality condition (10.2.4)
has `b_t ≥ b̃_t`. -/
theorem footnote_2 {R : ℝ} (hR : 0 < R) {y τ c b : ℕ → ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (hc : ∀ s, 0 ≤ c s) (hb : ∀ s, c s + R⁻¹ * b (s + 1) ≤ y s - τ s + b s) (t : ℕ)
    (htvc : Tendsto (fun T => R⁻¹ ^ T * b (t + T)) atTop (𝓝 0)) :
    natDebtLimit R y τ t ≤ b t := by
  have h : Summable fun s => R⁻¹ ^ s * (τ s - y s) := by
    simpa [mul_sub] using hτ.sub hy
  exact forward_le hR h (fun s => by linarith [hb s, hc s]) t htvc
    (Eventually.of_forall fun _ => le_rfl)

/-- LS, p. 380: "`b̃_t` is typically negative": for a nonnegative endowment and no taxes the
natural debt limit is nonpositive, so `b_t ≥ 0` implies `b_t ≥ b̃_t` ((10.2.5) is weaker than the
no-borrowing constraint). -/
theorem natDebtLimit_nonpos {R : ℝ} (hR : 0 < R) {y : ℕ → ℝ} (hy0 : ∀ s, 0 ≤ y s) (t : ℕ) :
    natDebtLimit R y 0 t ≤ 0 ∧ ∀ b : ℝ, 0 ≤ b → natDebtLimit R y 0 t ≤ b := by
  have h : natDebtLimit R y 0 t ≤ 0 := by
    unfold natDebtLimit fwdPV
    refine tsum_nonpos fun j => ?_
    have := hy0 (t + j)
    have := pow_nonneg (inv_nonneg.2 hR.le) j
    simp only [Pi.zero_apply, zero_sub, mul_neg, neg_nonpos]
    positivity
  exact ⟨h, fun b hb => h.trans hb⟩

/-- LS, (10.3.4), p. 383: solving the tax-adjusted budget (10.3.3), at equality, forward under
(10.2.4) gives `b_t = ∑ⱼ R^{-j}(c_{t+j} + τ_{t+j} − y_{t+j})`. -/
theorem eq_10_3_4 {R : ℝ} (hR : R ≠ 0) {y τ c b : ℕ → ℝ}
    (ha : Summable fun s => R⁻¹ ^ s * (c s + τ s - y s))
    (hb : ∀ s, c s + R⁻¹ * b (s + 1) = y s - τ s + b s) (t : ℕ)
    (htvc : Tendsto (fun T => R⁻¹ ^ T * b (t + T)) atTop (𝓝 0)) :
    b t = fwdPV R (fun s => c s + τ s - y s) t :=
  forward_solution hR ha (fun s => by linarith [hb s]) t htvc

/-- LS, (10.3.1), p. 383: the government budget constraint `B_t + g_t = τ_t + R⁻¹ B_{t+1}`. -/
def GovBudget (R : ℝ) (g τ B : ℕ → ℝ) : Prop := ∀ t, B t + g t = τ t + R⁻¹ * B (t + 1)

/-- LS, (10.3.1) ⇒ (10.3.2), p. 383: under the no-Ponzi condition `lim R^{-T} B_{t+T} = 0`, the
government budget solved forward is `B_t = ∑ⱼ R^{-j}(τ_{t+j} − g_{t+j})`. -/
theorem eq_10_3_2 {R : ℝ} (hR : R ≠ 0) {g τ B : ℕ → ℝ}
    (ha : Summable fun s => R⁻¹ ^ s * (τ s - g s)) (hB : GovBudget R g τ B) (t : ℕ)
    (htvc : Tendsto (fun T => R⁻¹ ^ T * B (t + T)) atTop (𝓝 0)) :
    B t = fwdPV R (fun s => τ s - g s) t :=
  forward_solution hR ha (fun s => by linarith [hB s]) t htvc

/-- LS, (10.3.2) ⇒ (10.3.1), p. 383: the forward sum `B_t = ∑ⱼ R^{-j}(τ_{t+j} − g_{t+j})` satisfies
the budget constraint (10.3.1) and the no-Ponzi condition. -/
theorem eq_10_3_2_converse {R : ℝ} (hR : R ≠ 0) {g τ : ℕ → ℝ}
    (ha : Summable fun s => R⁻¹ ^ s * (τ s - g s)) :
    GovBudget R g τ (fwdPV R fun s => τ s - g s) ∧ ∀ t,
      Tendsto (fun T => R⁻¹ ^ T * fwdPV R (fun s => τ s - g s) (t + T)) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, fwdPV_tvc hR _⟩
  rw [fwdPV_succ hR ha t]
  ring

/-- The no-Ponzi condition cannot be dropped from (10.3.1) ⇒ (10.3.2): with `g = τ = 0`, the
Ponzi path `B_t = Rᵗ` satisfies (10.3.1) with `B₀ = 1`, but the forward sum (10.3.2) is `0`. -/
theorem govBudget_ponzi {R : ℝ} (hR : 1 < R) :
    GovBudget R 0 0 (fun t => R ^ t) ∧ (fun t : ℕ => R ^ t) 0 = 1 ∧
      fwdPV R (fun s => (0 : ℕ → ℝ) s - (0 : ℕ → ℝ) s) 0 = 0 ∧
      ¬ Tendsto (fun T => R⁻¹ ^ T * R ^ (0 + T)) atTop (𝓝 0) := by
  have hR0 : R ≠ 0 := by positivity
  refine ⟨fun t => ?_, by simp, by simp [fwdPV], ?_⟩
  · simp only [Pi.zero_apply, add_zero, zero_add, pow_succ]
    field_simp
  · have h : (fun T : ℕ => R⁻¹ ^ T * R ^ (0 + T)) = fun _ => 1 := by
      funext T
      rw [zero_add, ← mul_pow, inv_mul_cancel₀ hR0, one_pow]
    rw [h]
    intro hc
    have := tendsto_nhds_unique hc tendsto_const_nhds
    norm_num at this

/-- LS, footnote 6, p. 385: solving the budget (10.3.3), at equality, backward gives
`b_k = ∑_{j=1}^{k} Rʲ (y_{k−j} − τ_{k−j} − c_{k−j}) + Rᵏ b₀`. -/
theorem footnote_6_backward {R : ℝ} (hR : R ≠ 0) {y τ c b : ℕ → ℝ}
    (hb : ∀ s, c s + R⁻¹ * b (s + 1) = y s - τ s + b s) (k : ℕ) :
    b k = ∑ j ∈ Finset.Icc 1 k, R ^ j * (y (k - j) - τ (k - j) - c (k - j)) + R ^ k * b 0 := by
  have hrec : ∀ s, b (s + 1) = R * (y s - τ s - c s) + R * b s := by
    intro s
    have h := hb s
    field_simp at h
    linarith
  have hrange : b k = ∑ s ∈ Finset.range k, R ^ (k - s) * (y s - τ s - c s) + R ^ k * b 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hrec k, ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have h1 : ∀ s ∈ Finset.range k, R * (R ^ (k - s) * (y s - τ s - c s)) =
          R ^ (k + 1 - s) * (y s - τ s - c s) := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [show k + 1 - s = k - s + 1 by omega, pow_succ]
        ring
      rw [Finset.sum_congr rfl h1, Nat.add_sub_cancel_left, pow_one, pow_succ]
      ring
  rw [hrange, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  rw [show k - (k - 1 - s) = 1 + s by omega, show k - (1 + s) = k - 1 - s by omega]

/-- LS, footnote 6, p. 385: two plans with the same consumption and initial assets that satisfy
the budget (10.3.3) at equality under taxes `τ̄` and `τ̂` differ by
`b̄_k − b̂_k = ∑_{j=1}^{k} Rʲ (τ̂_{k−j} − τ̄_{k−j})`, and multiplying by `R^{1−k}`,
`R^{1−k}(b̄_k − b̂_k) = R ∑_{t<k} R^{-t}(τ̂_t − τ̄_t)`. -/
theorem footnote_6_difference {R : ℝ} (hR : R ≠ 0) {y τb τh c bb bh : ℕ → ℝ}
    (hbb : ∀ s, c s + R⁻¹ * bb (s + 1) = y s - τb s + bb s)
    (hbh : ∀ s, c s + R⁻¹ * bh (s + 1) = y s - τh s + bh s) (h0 : bb 0 = bh 0) (k : ℕ) :
    bb k - bh k = ∑ j ∈ Finset.Icc 1 k, R ^ j * (τh (k - j) - τb (k - j)) ∧
      R * R⁻¹ ^ k * (bb k - bh k) =
        R * ∑ t ∈ Finset.range k, R⁻¹ ^ t * (τh t - τb t) := by
  have hd : bb k - bh k = ∑ j ∈ Finset.Icc 1 k, R ^ j * (τh (k - j) - τb (k - j)) := by
    rw [footnote_6_backward hR hbb k, footnote_6_backward hR hbh k, h0]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨hd, ?_⟩
  rw [hd, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← Finset.sum_range_reflect, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  have hk : R⁻¹ ^ k = R⁻¹ ^ (k - s) * R⁻¹ ^ s := by
    rw [← pow_add]
    congr 1
    omega
  rw [show 1 + (k - 1 - s) = k - s by omega, show k - (k - s) = s by omega, hk]
  have h1 : R⁻¹ ^ (k - s) * R ^ (k - s) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR, one_pow]
  linear_combination (R * R⁻¹ ^ s * (τh s - τb s)) * h1

/-- LS, footnote 6, p. 385: if the initial borrowing plan satisfies the transversality condition
(10.2.4) and the new taxes have the same present value (10.3.6), the adjusted borrowing plan
satisfies (10.2.4) too. -/
theorem footnote_6_tvc {R : ℝ} (hR : R ≠ 0) {y τb τh c bb bh : ℕ → ℝ}
    (hτb : Summable fun s => R⁻¹ ^ s * τb s) (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s)
    (hbb : ∀ s, c s + R⁻¹ * bb (s + 1) = y s - τb s + bb s)
    (hbh : ∀ s, c s + R⁻¹ * bh (s + 1) = y s - τh s + bh s) (h0 : bb 0 = bh 0)
    (htvc : Tendsto (fun k => R⁻¹ ^ k * bb k) atTop (𝓝 0)) :
    Tendsto (fun k => R⁻¹ ^ k * bh k) atTop (𝓝 0) := by
  have hsum : Summable fun s => R⁻¹ ^ s * (τh s - τb s) := by
    simpa [mul_sub] using hτh.sub hτb
  have hlim : Tendsto (fun k => ∑ t ∈ Finset.range k, R⁻¹ ^ t * (τh t - τb t)) atTop (𝓝 0) := by
    have h := hsum.hasSum.tendsto_sum_nat
    have h0' : ∑' s, R⁻¹ ^ s * (τh s - τb s) = 0 := by
      simp only [mul_sub]
      rw [hτh.tsum_sub hτb, hpv, sub_self]
    rwa [h0'] at h
  have hdiff : Tendsto (fun k => R⁻¹ ^ k * (bb k - bh k)) atTop (𝓝 0) := by
    have h := hlim.const_mul (1 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    have h2 := (footnote_6_difference hR hbb hbh h0 k).2
    rw [one_mul]
    have h3 : R * (R⁻¹ ^ k * (bb k - bh k)) =
        R * ∑ t ∈ Finset.range k, R⁻¹ ^ t * (τh t - τb t) := by
      rw [← h2]; ring
    exact (mul_left_cancel₀ hR h3).symm
  have h := htvc.sub hdiff
  rw [sub_zero] at h
  refine h.congr fun k => ?_
  ring

end LS.RicardianEquivalence

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The natural debt limit and Proposition 1 (Ricardian equivalence)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2.2 and §10.3,
pp. 382–385.

A household plan `(c, b)` is feasible under the natural debt limit when `b₀` is the given initial
asset, `c ≥ 0`, the tax-adjusted budget (10.3.3) holds and `b_t ≥ b̃_t` (10.2.5)/(10.3.5) for every
`t`. We prove:

* `natFeasible_iff`: a consumption plan is feasible under the natural debt limit iff it is
  nonnegative and satisfies the single present-value budget `∑ R^{-t} c_t ≤ b₀ + ∑
  R^{-t}(y_t − τ_t)`
  (the inequality form of (10.3.4); "the household in effect faces a single intertemporal budget
  constraint", p. 384). Summability of the discounted consumption is part of the conclusion;
* `natConsSet_eq`: the set of feasible consumption plans depends on taxes only through their present
  value;
* **Proposition 1** (`proposition_1`): for ANY objective `U` on consumption sequences, an
  equilibrium survives a tax change with the same present value (10.3.6), with the household's
  borrowing given by (10.3.7) for `t ≥ 1` and the government's debt by (10.3.8); the adjusted plan
  satisfies the transversality condition (`proposition_1_tvc`, footnote 6).

The equilibrium definition (p. 384) requires the government policy to satisfy (10.3.1); we also
require the no-Ponzi condition under which the text solves (10.3.1) forward to (10.3.2). Without it
(10.3.8) need not start at the given `B₀` (`govBudget_ponzi`).
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- A household plan `(c, b)` feasible under the natural debt limit (LS, (10.3.3), (10.3.5)):
initial assets `b₀`, nonnegative consumption, the budget `c_t + R⁻¹ b_{t+1} ≤ y_t − τ_t + b_t`
and `b_t ≥ b̃_t` for all `t`. -/
def NatFeasible (R : ℝ) (y τ : ℕ → ℝ) (b0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  b 0 = b0 ∧ (∀ t, 0 ≤ c t) ∧ (∀ t, c t + R⁻¹ * b (t + 1) ≤ y t - τ t + b t) ∧
    ∀ t, natDebtLimit R y τ t ≤ b t

/-- Under the natural debt limit, every partial discounted consumption sum is bounded by initial
assets plus the present value of the net endowment. -/
theorem natural_partial_le {R : ℝ} (hR : 0 < R) {y τ c b : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (h : NatFeasible R y τ b0 c b) (T : ℕ) :
    ∑ j ∈ Finset.range T, R⁻¹ ^ j * c j ≤ b0 + ∑' s, R⁻¹ ^ s * (y s - τ s) := by
  obtain ⟨h0, -, hb, hnat⟩ := h
  have hp := partial_le hR (a := fun s => c s + τ s - y s) (b := b)
    (fun s => by linarith [hb s]) 0 T
  simp only [zero_add] at hp
  have he : Summable fun s => R⁻¹ ^ s * (τ s - y s) := by
    simpa [mul_sub] using hτ.sub hy
  have hlow : R⁻¹ ^ T * natDebtLimit R y τ T ≤ R⁻¹ ^ T * b T :=
    mul_le_mul_of_nonneg_left (hnat T) (pow_nonneg (inv_nonneg.2 hR.le) T)
  have htail : R⁻¹ ^ T * natDebtLimit R y τ T =
      ∑' s, R⁻¹ ^ s * (τ s - y s) - ∑ j ∈ Finset.range T, R⁻¹ ^ j * (τ j - y j) := by
    unfold natDebtLimit
    rw [fwdPV_scaled, ← he.sum_add_tsum_nat_add T]
    ring
  have hneg : ∑' s, R⁻¹ ^ s * (y s - τ s) = -∑' s, R⁻¹ ^ s * (τ s - y s) := by
    rw [← tsum_neg]
    congr 1
    funext s
    ring
  have hsplit : ∑ j ∈ Finset.range T, R⁻¹ ^ j * c j =
      ∑ j ∈ Finset.range T, R⁻¹ ^ j * (c j + τ j - y j) -
        ∑ j ∈ Finset.range T, R⁻¹ ^ j * (τ j - y j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h0] at hp
  linarith

/-- The discounted sum of a summable sequence splits over `c + τ − y`. -/
theorem natural_pv_split {R : ℝ} (hR : R ≠ 0) {y τ c : ℕ → ℝ}
    (hc : Summable fun s => R⁻¹ ^ s * c s) (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (t : ℕ) :
    fwdPV R (fun s => c s + τ s - y s) t = fwdPV R c t + fwdPV R (fun s => τ s - y s) t := by
  have he : Summable fun s => R⁻¹ ^ s * (τ s - y s) := by
    simpa [mul_sub] using hτ.sub hy
  rw [← fwdPV_add hR hc he]
  congr 1
  funext s
  ring

/-- The household's adjusted borrowing plan of Proposition 1: `b̂₀ = b₀` and (10.3.7) for
`t ≥ 1`. -/
noncomputable def adjustedAssets (R : ℝ) (y τ c : ℕ → ℝ) (b0 : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then b0 else fwdPV R (fun s => c s + τ s - y s) t

/-- Constructing a natural-limit plan from a consumption plan satisfying the present-value
budget: `b₀` is given and `b_t = ∑ⱼ R^{-j}(c_{t+j} + τ_{t+j} − y_{t+j})` for `t ≥ 1`. -/
theorem natFeasible_of_pv {R : ℝ} (hR : 0 < R) {y τ c : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (hc0 : ∀ t, 0 ≤ c t) (hc : Summable fun s => R⁻¹ ^ s * c s)
    (hpv : ∑' s, R⁻¹ ^ s * c s ≤ b0 + ∑' s, R⁻¹ ^ s * (y s - τ s)) :
    NatFeasible R y τ b0 c (adjustedAssets R y τ c b0) := by
  have hR0 : R ≠ 0 := hR.ne'
  have ha : Summable fun s => R⁻¹ ^ s * (c s + τ s - y s) := by
    simpa [mul_add, mul_sub] using (hc.add hτ).sub hy
  have hF0 : fwdPV R (fun s => c s + τ s - y s) 0 ≤ b0 := by
    have h1 : ∑' s, R⁻¹ ^ s * (y s - τ s) = ∑' s, R⁻¹ ^ s * y s - ∑' s, R⁻¹ ^ s * τ s := by
      rw [← hy.tsum_sub hτ]
      congr 1
      funext s
      ring
    have h2 : fwdPV R (fun s => c s + τ s - y s) 0 =
        ∑' s, R⁻¹ ^ s * c s + ∑' s, R⁻¹ ^ s * τ s - ∑' s, R⁻¹ ^ s * y s := by
      rw [fwdPV_zero, ← hc.tsum_add hτ, ← (hc.add hτ).tsum_sub hy]
      congr 1
      funext s
      ring
    linarith
  have hlim : ∀ t, natDebtLimit R y τ t ≤ fwdPV R (fun s => c s + τ s - y s) t := by
    intro t
    rw [natural_pv_split hR0 hc hy hτ t]
    unfold natDebtLimit
    linarith [fwdPV_nonneg hR hc0 t]
  unfold adjustedAssets
  refine ⟨by simp, hc0, fun t => ?_, fun t => ?_⟩
  · have hs := fwdPV_succ hR0 ha t
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp only [↓reduceIte]
      linarith
    · simp only [Nat.pos_iff_ne_zero.1 h, ↓reduceIte]
      linarith
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp only [↓reduceIte]
      exact (hlim 0).trans hF0
    · simp only [Nat.pos_iff_ne_zero.1 h, ↓reduceIte]
      exact hlim t

/-- LS, (10.3.4), p. 383, and p. 384: under the natural debt limit, a consumption plan is
feasible iff it is nonnegative and satisfies the single intertemporal budget constraint
`∑ R^{-t} c_t ≤ b₀ + ∑ R^{-t}(y_t − τ_t)` (with summable discounted consumption). -/
theorem natFeasible_iff {R : ℝ} (hR : 0 < R) {y τ c : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s) :
    (∃ b, NatFeasible R y τ b0 c b) ↔ (∀ t, 0 ≤ c t) ∧ (Summable fun s => R⁻¹ ^ s * c s) ∧
      ∑' s, R⁻¹ ^ s * c s ≤ b0 + ∑' s, R⁻¹ ^ s * (y s - τ s) := by
  constructor
  · rintro ⟨b, h⟩
    have hc0 := h.2.1
    have hnn : ∀ s, 0 ≤ R⁻¹ ^ s * c s := fun s =>
      mul_nonneg (pow_nonneg (inv_nonneg.2 hR.le) s) (hc0 s)
    have hsum := summable_of_sum_range_le hnn (natural_partial_le hR hy hτ h)
    exact ⟨hc0, hsum, hsum.tsum_le_of_sum_range_le (natural_partial_le hR hy hτ h)⟩
  · rintro ⟨hc0, hc, hpv⟩
    exact ⟨_, natFeasible_of_pv hR hy hτ hc0 hc hpv⟩

/-- LS, p. 384: "the household's budget set ... does not depend on the timing of taxes, only their
present value". -/
theorem natConsSet_eq {R : ℝ} (hR : 0 < R) {y τb τh : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτb : Summable fun s => R⁻¹ ^ s * τb s)
    (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s) :
    {c | ∃ b, NatFeasible R y τb b0 c b} = {c | ∃ b, NatFeasible R y τh b0 c b} := by
  have key : ∀ τ : ℕ → ℝ, (Summable fun s => R⁻¹ ^ s * τ s) →
      ∑' s, R⁻¹ ^ s * (y s - τ s) = ∑' s, R⁻¹ ^ s * y s - ∑' s, R⁻¹ ^ s * τ s := by
    intro τ hτ
    rw [← hy.tsum_sub hτ]
    congr 1
    funext s
    ring
  ext c
  simp only [Set.mem_ofPred_eq, natFeasible_iff hR hy hτb, natFeasible_iff hR hy hτh,
    key τb hτb, key τh hτh, hpv]

/-- An optimal household plan under the natural debt limit, for an objective `U` on consumption
sequences (LS, p. 384, condition (b) of the equilibrium definition). -/
def NatOptimal (U : (ℕ → ℝ) → ℝ) (R : ℝ) (y τ : ℕ → ℝ) (b0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  NatFeasible R y τ b0 c b ∧ ∀ c' b', NatFeasible R y τ b0 c' b' → U c' ≤ U c

/-- A government policy `(g, τ, B)` from initial debt `B₀`: the budget constraint (10.3.1) and the
no-Ponzi condition `lim R^{-T} B_T = 0` (LS, p. 383). -/
def GovFeasible (R B0 : ℝ) (g τ B : ℕ → ℝ) : Prop :=
  B 0 = B0 ∧ GovBudget R g τ B ∧ Tendsto (fun T => R⁻¹ ^ T * B T) atTop (𝓝 0)

/-- **Definition** (LS, p. 384): given `(b₀, B₀)`, an equilibrium under the natural debt limit is a
household plan and a government policy such that (a) the policy satisfies the government budget
(with the no-Ponzi condition) and (b) given the taxes, the household plan is optimal. -/
def NatEquilibrium (U : (ℕ → ℝ) → ℝ) (R : ℝ) (y : ℕ → ℝ) (b0 B0 : ℝ) (c b g τ B : ℕ → ℝ) :
    Prop :=
  GovFeasible R B0 g τ B ∧ NatOptimal U R y τ b0 c b

/-- **Proposition 1** (LS, p. 384): under the natural debt limit, let `(c̄, b̄)` and `(ḡ,
τ̄, B̄)` be
an equilibrium and let `τ̂` have the same present value as `τ̄` (10.3.6). Then `(c̄, b̂)` and
`(ḡ, τ̂, B̂)` are an equilibrium, where `b̂_t` is (10.3.7) for `t ≥ 1` and `B̂_t` is (10.3.8). This
holds for every objective `U` on consumption sequences. -/
theorem proposition_1 {U : (ℕ → ℝ) → ℝ} {R : ℝ} (hR : 0 < R) {y g τb τh c b B : ℕ → ℝ}
    {b0 B0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hg : Summable fun s => R⁻¹ ^ s * g s) (hτb : Summable fun s => R⁻¹ ^ s * τb s)
    (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s)
    (heq : NatEquilibrium U R y b0 B0 c b g τb B) :
    NatEquilibrium U R y b0 B0 c (adjustedAssets R y τh c b0) g τh
      (fwdPV R fun s => τh s - g s) := by
  have hR0 : R ≠ 0 := hR.ne'
  obtain ⟨⟨hB0, hBud, hBtvc⟩, ⟨hfeas, hopt⟩⟩ := heq
  have hset := natConsSet_eq (b0 := b0) hR hy hτb hτh hpv
  -- government
  have hgb : Summable fun s => R⁻¹ ^ s * (τb s - g s) := by
    simpa [mul_sub] using hτb.sub hg
  have hgh : Summable fun s => R⁻¹ ^ s * (τh s - g s) := by
    simpa [mul_sub] using hτh.sub hg
  have hB : B 0 = fwdPV R (fun s => τb s - g s) 0 :=
    eq_10_3_2 hR0 hgb hBud 0 (by simpa using hBtvc)
  have hgov : GovFeasible R B0 g τh (fwdPV R fun s => τh s - g s) := by
    obtain ⟨hbud, htvc⟩ := eq_10_3_2_converse hR0 hgh
    refine ⟨?_, hbud, by simpa using htvc 0⟩
    rw [← hB0, hB, fwdPV_zero, fwdPV_zero]
    simp only [mul_sub]
    rw [hτh.tsum_sub hg, hτb.tsum_sub hg, hpv]
  -- household
  have hc : c ∈ {c | ∃ b, NatFeasible R y τh b0 c b} := hset ▸ ⟨b, hfeas⟩
  obtain ⟨hc0, hcs, hcpv⟩ := (natFeasible_iff hR hy hτh).1 hc
  refine ⟨hgov, natFeasible_of_pv hR hy hτh hc0 hcs hcpv, fun c' b' h' => ?_⟩
  have h'' : c' ∈ {c | ∃ b, NatFeasible R y τb b0 c b} := hset.symm ▸ ⟨b', h'⟩
  obtain ⟨b'', hb''⟩ := h''
  exact hopt c' b'' hb''

/-- LS, p. 385 and footnote 6: the adjusted borrowing plan of Proposition 1 satisfies the
transversality condition (10.2.4) (whatever the initial plan). -/
theorem proposition_1_tvc {R : ℝ} (hR : 0 < R) {y τ c : ℕ → ℝ} {b0 : ℝ} :
    Tendsto (fun T => R⁻¹ ^ T * adjustedAssets R y τ c b0 T) atTop (𝓝 0) := by
  refine (by simpa using fwdPV_tvc hR.ne' (fun s => c s + τ s - y s) 0 :
    Tendsto (fun T => R⁻¹ ^ T * fwdPV R (fun s => c s + τ s - y s) T) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  simp [adjustedAssets, hT]

end LS.RicardianEquivalence

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Preferences: the period utility function and lifetime utility

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2, p. 380.

The household orders consumption streams by `∑ βᵗ u(c_t)` (10.2.1), with `u` strictly increasing,
strictly concave and differentiable, and the Inada condition `lim_{c↓0} u'(c) = +∞`. The book also
assumes `u` twice differentiable; nothing here needs the second derivative. The structure
`Utility` records these assumptions on `[0, ∞)`, with derivative `du` on `(0, ∞)`; `sqrtUtility`
(`u = √·`) is an instance. We prove:

* tangent-line inequalities (weak and strict), `u' > 0`, and `u'` strictly decreasing;
* summability of `βᵗ u(c_t)` whenever `c ≥ 0` has summable discounted value, so lifetime utility is
  a genuine sum on every budget set of the chapter;
* the effect on lifetime utility of changing consumption at one date;
* optimality of a constant consumption stream `κ > 0` among all streams with present value at most
  `κ/(1 − β)`, uniquely (the argument behind Examples 1, 4 and 5).

The tangent inequality is `DPExtensions.EulerTransversality.concave_tangent`.
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- LS, p. 380: a period utility function, strictly increasing and strictly concave on
`[0, ∞)`, differentiable on `(0, ∞)` with derivative `du`, satisfying the Inada condition
`lim_{c↓0} u'(c) = +∞`. -/
structure Utility where
  /-- The period utility function. -/
  u : ℝ → ℝ
  /-- Its derivative on `(0, ∞)`. -/
  du : ℝ → ℝ
  strictMono : StrictMonoOn u (Set.Ici 0)
  strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u
  hasDeriv : ∀ c, 0 < c → HasDerivAt u (du c) c
  inada : Tendsto du (𝓝[>] 0) atTop

/-- The square-root utility `u(c) = √c` satisfies all of the chapter's assumptions. -/
noncomputable def sqrtUtility : Utility where
  u := fun c => √c
  du := fun c => 1 / (2 * √c)
  strictMono := fun _ ha _ _ hab => Real.sqrt_lt_sqrt ha hab
  strictConcave := Real.strictConcaveOn_sqrt
  hasDeriv := fun _ hc => Real.hasDerivAt_sqrt hc.ne'
  inada := by
    have h : Tendsto (fun c : ℝ => 2 * √c) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun c hc => ?_⟩
      · have := ((Real.continuous_sqrt.tendsto 0).const_mul 2).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      · have : 0 < √c := Real.sqrt_pos.2 hc
        simp only [Set.mem_Ioi]
        positivity
    exact h.inv_tendsto_nhdsGT_zero.congr fun c => by simp only [Pi.inv_apply, one_div]

namespace Utility

variable (U : Utility)

/-- The tangent-line inequality `u(c') ≤ u(c) + u'(c)(c' − c)` for `c > 0`, `c' ≥ 0`. -/
theorem tangent {c c' : ℝ} (hc : 0 < c) (hc' : 0 ≤ c') : U.u c' ≤ U.u c + U.du c * (c' - c) :=
  DPExtensions.EulerTransversality.concave_tangent U.strictConcave.concaveOn
    (Set.mem_Ici.2 hc.le) (Set.mem_Ici.2 hc') (U.hasDeriv c hc)

/-- The strict tangent-line inequality for `c' ≠ c`. -/
theorem tangent_strict {c c' : ℝ} (hc : 0 < c) (hc' : 0 ≤ c') (hne : c' ≠ c) :
    U.u c' < U.u c + U.du c * (c' - c) := by
  have hm := U.strictConcave.2 (Set.mem_Ici.2 hc.le) (Set.mem_Ici.2 hc') hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  have ht := U.tangent hc (by positivity : 0 ≤ 1 / 2 * c + 1 / 2 * c')
  nlinarith

/-- Marginal utility is positive. -/
theorem du_pos {c : ℝ} (hc : 0 < c) : 0 < U.du c := by
  have h1 := U.tangent hc (by linarith : 0 ≤ c + 1)
  have h2 := U.strictMono (Set.mem_Ici.2 hc.le) (Set.mem_Ici.2 (by linarith : 0 ≤ c + 1))
    (by linarith : c < c + 1)
  nlinarith

/-- Marginal utility is strictly decreasing on `(0, ∞)`. -/
theorem du_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) : U.du b < U.du a := by
  have h1 := U.tangent_strict ha (by linarith) hab.ne'
  have h2 := U.tangent_strict (ha.trans hab) ha.le hab.ne
  nlinarith

/-- Marginal utility is decreasing on `(0, ∞)`. -/
theorem du_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : U.du b ≤ U.du a := by
  rcases hab.lt_or_eq with h | h
  · exact (U.du_strictAnti ha h).le
  · rw [h]

/-- Marginal utility is injective on `(0, ∞)`. -/
theorem du_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : U.du a = U.du b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (U.du_strictAnti ha hab).ne'
  · exact hab
  · exact absurd h (U.du_strictAnti hb hab).ne

/-- The affine bounds `u(0) ≤ u(c) ≤ u(1) + u'(1)(c − 1)` for `c ≥ 0`. -/
theorem u_bounds {c : ℝ} (hc : 0 ≤ c) : U.u 0 ≤ U.u c ∧ U.u c ≤ U.u 1 + U.du 1 * (c - 1) :=
  ⟨U.strictMono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc) hc,
    U.tangent one_pos hc⟩

/-- LS, (10.2.1), p. 380: lifetime utility `∑ βᵗ u(c_t)`. -/
noncomputable def lifetime (β : ℝ) (c : ℕ → ℝ) : ℝ := ∑' t, β ^ t * U.u (c t)

/-- Lifetime utility is a genuine (summable) sum whenever `c ≥ 0` has summable discounted
value. -/
theorem summable_utility {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c : ℕ → ℝ} (hc0 : ∀ t, 0 ≤ c t)
    (hc : Summable fun t => β ^ t * c t) : Summable fun t => β ^ t * U.u (c t) := by
  have hg : Summable fun t => β ^ t * (|U.u 0| + |U.u 1|) + U.du 1 * (β ^ t * c t) :=
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _).add (hc.mul_left _)
  refine Summable.of_norm_bounded hg fun t => ?_
  obtain ⟨h1, h2⟩ := U.u_bounds (hc0 t)
  have hd := U.du_pos one_pos
  have hp : 0 ≤ β ^ t := pow_nonneg hβ0 t
  have hct := hc0 t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have habs : |U.u (c t)| ≤ |U.u 0| + |U.u 1| + U.du 1 * c t := by
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le (U.u 0), abs_nonneg (U.u 1)]
    · nlinarith [le_abs_self (U.u 1), abs_nonneg (U.u 0)]
  nlinarith

/-- Lifetime utility of a constant stream: `∑ βᵗ u(κ) = u(κ)/(1 − β)`. -/
theorem lifetime_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (κ : ℝ) :
    U.lifetime β (fun _ => κ) = U.u κ / (1 - β) := by
  unfold lifetime
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]

/-- Changing consumption at the single date `t` to `x` changes lifetime utility by
`βᵗ(u(x) − u(c_t))`, and keeps the utility sum summable. -/
theorem lifetime_update {β : ℝ} {c : ℕ → ℝ} (hs : Summable fun s => β ^ s * U.u (c s)) (t : ℕ)
    (x : ℝ) :
    (Summable fun s => β ^ s * U.u (Function.update c t x s)) ∧
      U.lifetime β (Function.update c t x) =
        U.lifetime β c + β ^ t * (U.u x - U.u (c t)) := by
  have hf : (fun s => β ^ s * U.u (Function.update c t x s)) =
      fun s => β ^ s * U.u (c s) +
        (Pi.single t (β ^ t * (U.u x - U.u (c t))) : ℕ → ℝ) s := by
    funext s
    by_cases h : s = t
    · subst h
      simp only [Function.update_self, Pi.single_eq_same]
      ring
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  have hsingle := (hasSum_pi_single (α := ℝ) t (β ^ t * (U.u x - U.u (c t)))).summable
  refine ⟨hf ▸ hs.add hsingle, ?_⟩
  unfold lifetime
  rw [hf, hs.tsum_add hsingle, tsum_pi_single]

/-- Raising consumption at one date strictly raises lifetime utility. -/
theorem lifetime_update_lt {β : ℝ} (hβ : 0 < β) {c : ℕ → ℝ}
    (hs : Summable fun s => β ^ s * U.u (c s)) {t : ℕ} (hct : 0 ≤ c t) {x : ℝ} (hx : c t < x) :
    U.lifetime β c < U.lifetime β (Function.update c t x) := by
  rw [(U.lifetime_update hs t x).2]
  have := U.strictMono (Set.mem_Ici.2 hct) (Set.mem_Ici.2 (hct.trans hx.le)) hx
  have := pow_pos hβ t
  nlinarith

/-- **Optimality of constant consumption.** If `κ > 0` and `c' ≥ 0` has present value
`∑ βᵗ c'_t ≤ κ/(1 − β)`, then `∑ βᵗ u(c'_t) ≤ ∑ βᵗ u(κ)`, strictly unless `c' ≡ κ`. -/
theorem constant_optimal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {κ : ℝ} (hκ : 0 < κ)
    {c' : ℕ → ℝ} (hc0 : ∀ t, 0 ≤ c' t) (hc : Summable fun t => β ^ t * c' t)
    (hpv : ∑' t, β ^ t * c' t ≤ κ / (1 - β)) :
    U.lifetime β c' ≤ U.lifetime β (fun _ => κ) ∧
      (c' ≠ (fun _ => κ) → U.lifetime β c' < U.lifetime β (fun _ => κ)) := by
  have hgeo := summable_geometric_of_lt_one hβ0.le hβ1
  have hg : Summable fun t => β ^ t * (U.u κ - U.du κ * κ) + U.du κ * (β ^ t * c' t) :=
    (hgeo.mul_right _).add (hc.mul_left _)
  have hf := U.summable_utility hβ0.le hβ1 hc0 hc
  have hpt : ∀ t, β ^ t * U.u (c' t) ≤
      β ^ t * (U.u κ - U.du κ * κ) + U.du κ * (β ^ t * c' t) := by
    intro t
    have := U.tangent hκ (hc0 t)
    have := pow_pos hβ0 t
    nlinarith
  have hsum : ∑' t, (β ^ t * (U.u κ - U.du κ * κ) + U.du κ * (β ^ t * c' t)) ≤
      U.lifetime β (fun _ => κ) := by
    rw [(hgeo.mul_right _).tsum_add (hc.mul_left _), tsum_mul_right, tsum_mul_left,
      tsum_geometric_of_lt_one hβ0.le hβ1, U.lifetime_const hβ0.le hβ1]
    have hd := U.du_pos hκ
    have h1 : (0 : ℝ) < 1 - β := by linarith
    have h2 : U.du κ * ∑' t, β ^ t * c' t ≤ U.du κ * (κ / (1 - β)) :=
      mul_le_mul_of_nonneg_left hpv hd.le
    rw [div_eq_mul_inv] at h2 ⊢
    have h3 : U.du κ * (κ * (1 - β)⁻¹) = U.du κ * κ * (1 - β)⁻¹ := by ring
    nlinarith
  refine ⟨le_trans (hf.tsum_le_tsum hpt hg) hsum, fun hne => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, c' t ≠ κ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hlt : β ^ t * U.u (c' t) < β ^ t * (U.u κ - U.du κ * κ) + U.du κ * (β ^ t * c' t) := by
    have := U.tangent_strict hκ (hc0 t) ht
    have := pow_pos hβ0 t
    nlinarith
  exact lt_of_lt_of_le (hf.tsum_lt_tsum hpt hlt hg) hsum

end Utility

end LS.RicardianEquivalence

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The consumption–saving problem with no borrowing

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2.1, p. 381.

The household chooses `{c_t, b_{t+1}}` to maximise `∑ βᵗ u(c_t)` subject to the budget (10.2.2)
(or (10.3.3) with taxes) and `b_{t+1} ≥ 0`, with `βR = 1`. We prove:

* `nb_pv_le`: every feasible plan has summable discounted consumption and satisfies the
  present-value budget; hence (`nbFeasible_natFeasible`) the no-borrowing set lies inside the
  natural-limit set;
* `kkt_sufficient`: the first-order conditions (10.2.6a), (10.2.6b), the budget at equality and a
  transversality condition `β^{T+1} u'(c_T) b_{T+1} → 0` are SUFFICIENT for optimality;
* `eq_10_2_6_consequences`: with `βR = 1` they imply `c_{t+1} = c_t` when `b_{t+1} > 0`, and
  `b_{t+1} = 0`, `c_t = y_t − τ_t + b_t < c_{t+1}` when the household is borrowing constrained;
* NECESSITY, by two-period perturbations of an optimal plan: (10.2.6a) whenever `c_t, c_{t+1} > 0`
  (`eq_10_2_6a_necessary`), the Euler equation at an interior `b_{t+1} > 0`
  (`euler_interior`), and so (10.2.6b) (`eq_10_2_6b_necessary`);
* the Inada condition at work (p. 380, "important because ... `c ≥ 0`"): along an optimal plan
  positive consumption stays positive (`inada_forward`), and positive consumption at `t + 1` with
  `b_{t+1} > 0` forces positive consumption at `t` (`inada_backward`).
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- A household plan feasible under the no-borrowing constraint (LS, p. 381): initial assets `b₀`,
`c ≥ 0`, the budget `c_t + R⁻¹ b_{t+1} ≤ y_t − τ_t + b_t` and `b_{t+1} ≥ 0`. -/
def NBFeasible (R : ℝ) (y τ : ℕ → ℝ) (b0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  b 0 = b0 ∧ (∀ t, 0 ≤ c t) ∧ (∀ t, c t + R⁻¹ * b (t + 1) ≤ y t - τ t + b t) ∧
    ∀ t, 0 ≤ b (t + 1)

/-- An optimal plan under the no-borrowing constraint for an objective `U`. -/
def NBOptimal (U : (ℕ → ℝ) → ℝ) (R : ℝ) (y τ : ℕ → ℝ) (b0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  NBFeasible R y τ b0 c b ∧ ∀ c' b', NBFeasible R y τ b0 c' b' → U c' ≤ U c

/-- Under no borrowing, discounted consumption is summable and satisfies the present-value budget
`∑ R^{-t} c_t ≤ b₀ + ∑ R^{-t}(y_t − τ_t)`. -/
theorem nb_pv_le {R : ℝ} (hR : 0 < R) {y τ c b : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (h : NBFeasible R y τ b0 c b) :
    (Summable fun s => R⁻¹ ^ s * c s) ∧
      ∑' s, R⁻¹ ^ s * c s ≤ b0 + ∑' s, R⁻¹ ^ s * (y s - τ s) := by
  obtain ⟨h0, hc0, hb, hnb⟩ := h
  have he : Summable fun s => R⁻¹ ^ s * (y s - τ s) := by
    simpa [mul_sub] using hy.sub hτ
  have hq : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
  have hpart : ∀ T, 1 ≤ T → ∑ j ∈ Finset.range T, R⁻¹ ^ j * c j ≤
      b0 + ∑ j ∈ Finset.range T, R⁻¹ ^ j * (y j - τ j) := by
    intro T hT
    have hp := partial_le hR (a := fun s => c s + τ s - y s) (b := b)
      (fun s => by linarith [hb s]) 0 T
    simp only [zero_add] at hp
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    have hbT : 0 ≤ R⁻¹ ^ (n + 1) * b (n + 1) := mul_nonneg (pow_nonneg hq _) (hnb n)
    have hsplit : ∑ j ∈ Finset.range (n + 1), R⁻¹ ^ j * c j =
        ∑ j ∈ Finset.range (n + 1), R⁻¹ ^ j * (c j + τ j - y j) +
          ∑ j ∈ Finset.range (n + 1), R⁻¹ ^ j * (y j - τ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h0] at hp
    linarith
  have habs : Summable fun s => |R⁻¹ ^ s * (y s - τ s)| := he.abs
  have hbound : ∀ T, ∑ j ∈ Finset.range T, R⁻¹ ^ j * c j ≤
      |b0| + ∑' s, |R⁻¹ ^ s * (y s - τ s)| := by
    intro T
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT
      simp only [Finset.range_zero, Finset.sum_empty]
      exact add_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
    · refine (hpart T hT).trans (add_le_add (le_abs_self _) ?_)
      refine le_trans (Finset.sum_le_sum fun j _ => le_abs_self _) ?_
      exact habs.sum_le_tsum _ fun _ _ => abs_nonneg _
  have hnn : ∀ s, 0 ≤ R⁻¹ ^ s * c s := fun s => mul_nonneg (pow_nonneg hq s) (hc0 s)
  have hsum := summable_of_sum_range_le hnn hbound
  refine ⟨hsum, ?_⟩
  have hlim := (hsum.hasSum.tendsto_sum_nat).sub he.hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hsum.hasSum.tendsto_sum_nat
    (tendsto_const_nhds.add he.hasSum.tendsto_sum_nat) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact hpart T hT

/-- LS, p. 380: the no-borrowing constraint is tighter than the natural debt limit: every plan
feasible under no borrowing is feasible under the natural debt limit. -/
theorem nbFeasible_natFeasible {R : ℝ} (hR : 0 < R) {y τ c b : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (h : NBFeasible R y τ b0 c b) : NatFeasible R y τ b0 c b := by
  have hc := (nb_pv_le hR hy hτ h).1
  obtain ⟨h0, hc0, hb, hnb⟩ := h
  refine ⟨h0, hc0, hb, fun t => ?_⟩
  have ha : Summable fun s => R⁻¹ ^ s * (c s + τ s - y s) := by
    simpa [mul_add, mul_sub] using (hc.add hτ).sub hy
  have hF := forward_le hR ha (b := b) (fun s => by linarith [hb s]) t tendsto_const_nhds
    (by
      filter_upwards [eventually_ge_atTop 1] with T hT
      obtain ⟨n, hn⟩ : ∃ n, t + T = n + 1 := ⟨t + T - 1, by omega⟩
      rw [hn]
      exact mul_nonneg (pow_nonneg (inv_nonneg.2 hR.le) _) (hnb n))
  rw [natural_pv_split hR.ne' hc hy hτ t] at hF
  unfold natDebtLimit
  linarith [fwdPV_nonneg hR hc0 t]

/-- **KKT sufficiency** (LS, (10.2.6a), (10.2.6b), p. 381). Let `βR = 1`. A plan with positive
consumption, the budget at equality, `b_{t+1} ≥ 0`, the first-order conditions
`u'(c_t) ≥ βR u'(c_{t+1})` (10.2.6a) and `u'(c_t) > βR u'(c_{t+1}) ⇒ b_{t+1} = 0` (10.2.6b), and the
transversality condition `β^{T+1} u'(c_T) b_{T+1} → 0`, is optimal under the no-borrowing
constraint. -/
theorem kkt_sufficient (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hcpos : ∀ t, 0 < c t) (h0 : b 0 = b0)
    (hbud : ∀ t, c t + R⁻¹ * b (t + 1) = y t - τ t + b t) (hnb : ∀ t, 0 ≤ b (t + 1))
    (ha : ∀ t, β * R * U.du (c (t + 1)) ≤ U.du (c t))
    (hb : ∀ t, β * R * U.du (c (t + 1)) < U.du (c t) → b (t + 1) = 0)
    (htvc : Tendsto (fun T => β ^ (T + 1) * U.du (c T) * b (T + 1)) atTop (𝓝 0)) :
    NBOptimal (U.lifetime β) R y τ b0 c b := by
  have hR : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  have hRβ : R⁻¹ = β := (eq_inv_of_mul_eq_one_left hβR).symm
  have hfeas : NBFeasible R y τ b0 c b :=
    ⟨h0, fun t => (hcpos t).le, fun t => (hbud t).le, hnb⟩
  refine ⟨hfeas, fun c' b' h' => ?_⟩
  have hcs := (nb_pv_le hR hy hτ hfeas).1
  have hcs' := (nb_pv_le hR hy hτ h').1
  rw [hRβ] at hcs hcs'
  have hf := U.summable_utility hβ0.le hβ1 (fun t => (hcpos t).le) hcs
  have hf' := U.summable_utility hβ0.le hβ1 h'.2.1 hcs'
  obtain ⟨h0', hc0', hb', hnb'⟩ := h'
  simp only [hβR, one_mul] at ha hb
  rw [hRβ] at hbud hb'
  -- the key finite-horizon bound
  have key : ∀ n, ∑ t ∈ Finset.range (n + 1), (β ^ t * U.u (c' t) - β ^ t * U.u (c t)) ≤
      β ^ (n + 1) * U.du (c n) * (b (n + 1) - b' (n + 1)) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
      have ht := U.tangent (hcpos 0) (hc0' 0)
      have hd := U.du_pos (hcpos 0)
      have e1 := hbud 0
      have e2 := hb' 0
      rw [h0] at e1
      rw [h0'] at e2
      have hdiff : c' 0 - c 0 ≤ β * (b 1 - b' 1) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hdiff hd.le]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have ht := U.tangent (hcpos (n + 1)) (hc0' (n + 1))
      have hd := U.du_pos (hcpos (n + 1))
      have hdiff : c' (n + 1) - c (n + 1) ≤
          (b' (n + 1) - b (n + 1)) + β * (b (n + 1 + 1) - b' (n + 1 + 1)) := by
        linarith [hbud (n + 1), hb' (n + 1)]
      have hp : 0 < β ^ (n + 1) := pow_pos hβ0 _
      have h1 : β ^ (n + 1) * (U.u (c' (n + 1)) - U.u (c (n + 1))) ≤
          β ^ (n + 1) * (U.du (c (n + 1)) *
            ((b' (n + 1) - b (n + 1)) + β * (b (n + 1 + 1) - b' (n + 1 + 1)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hp.le
        nlinarith [mul_le_mul_of_nonneg_left hdiff hd.le]
      have h2 : (U.du (c n) - U.du (c (n + 1))) * (b (n + 1) - b' (n + 1)) ≤ 0 := by
        rcases (ha n).lt_or_eq with hlt | heq
        · rw [hb n hlt]
          have := hnb' n
          nlinarith
        · rw [heq, sub_self, zero_mul]
      have h3 : β ^ (n + 1) * ((U.du (c n) - U.du (c (n + 1))) * (b (n + 1) - b' (n + 1))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.le h2
      rw [pow_succ β (n + 1)]
      nlinarith
  -- pass to the limit
  have hD : Tendsto (fun n => ∑ t ∈ Finset.range (n + 1),
      (β ^ t * U.u (c' t) - β ^ t * U.u (c t))) atTop
      (𝓝 (U.lifetime β c' - U.lifetime β c)) := by
    have h := (hf'.sub hf).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    unfold Utility.lifetime
    rw [← hf'.tsum_sub hf]
    exact h
  have hle : ∀ n, ∑ t ∈ Finset.range (n + 1), (β ^ t * U.u (c' t) - β ^ t * U.u (c t)) ≤
      β ^ (n + 1) * U.du (c n) * b (n + 1) := by
    intro n
    refine (key n).trans ?_
    have := hnb' n
    have := U.du_pos (hcpos n)
    have := pow_pos hβ0 (n + 1)
    have : 0 ≤ β ^ (n + 1) * U.du (c n) := by positivity
    nlinarith
  have := le_of_tendsto_of_tendsto hD htvc (Eventually.of_forall hle)
  linarith

/-- LS, p. 381: with `βR = 1`, conditions (10.2.6a), (10.2.6b) and the budget at equality imply
`c_{t+1} = c_t` when `b_{t+1} > 0`, while a borrowing-constrained household
(`u'(c_t) > βR u'(c_{t+1})`) has `b_{t+1} = 0` and `y_t − τ_t + b_t = c_t < c_{t+1}`. -/
theorem eq_10_2_6_consequences (U : Utility) {β R : ℝ} (hβR : β * R = 1) {y τ c b : ℕ → ℝ}
    (hcpos : ∀ t, 0 < c t) (hbud : ∀ t, c t + R⁻¹ * b (t + 1) = y t - τ t + b t)
    (ha : ∀ t, β * R * U.du (c (t + 1)) ≤ U.du (c t))
    (hb : ∀ t, β * R * U.du (c (t + 1)) < U.du (c t) → b (t + 1) = 0) (t : ℕ) :
    (0 < b (t + 1) → c (t + 1) = c t) ∧
      (β * R * U.du (c (t + 1)) < U.du (c t) →
        b (t + 1) = 0 ∧ c t = y t - τ t + b t ∧ c t < c (t + 1)) := by
  simp only [hβR, one_mul] at ha hb ⊢
  constructor
  · intro hpos
    rcases (ha t).lt_or_eq with hlt | heq
    · exact absurd (hb t hlt) hpos.ne'
    · exact U.du_inj (hcpos _) (hcpos _) heq
  · intro hlt
    have h0 := hb t hlt
    refine ⟨h0, by linarith [hbud t, show R⁻¹ * b (t + 1) = 0 by rw [h0, mul_zero]], ?_⟩
    by_contra hle
    push Not at hle
    exact absurd (U.du_anti (hcpos _) hle) (not_le.2 hlt)

/-- The two-period perturbation of consumption: `c_t + R⁻¹δ` at `t` and `c_{t+1} − δ` at `t+1`. -/
noncomputable def perturbC (R : ℝ) (c : ℕ → ℝ) (t : ℕ) (δ : ℝ) : ℕ → ℝ :=
  Function.update (Function.update c t (c t + R⁻¹ * δ)) (t + 1) (c (t + 1) - δ)

/-- The matching perturbation of assets: `b_{t+1} − δ`. -/
noncomputable def perturbB (b : ℕ → ℝ) (t : ℕ) (δ : ℝ) : ℕ → ℝ :=
  Function.update b (t + 1) (b (t + 1) - δ)

/-- The two-period perturbation preserves feasibility under no borrowing as long as the new
consumptions and `b_{t+1} − δ` stay nonnegative. -/
theorem perturb_feasible {R : ℝ} {y τ c b : ℕ → ℝ} {b0 : ℝ} (h : NBFeasible R y τ b0 c b)
    {t : ℕ} {δ : ℝ} (h1 : 0 ≤ c t + R⁻¹ * δ) (h2 : 0 ≤ c (t + 1) - δ)
    (h3 : 0 ≤ b (t + 1) - δ) : NBFeasible R y τ b0 (perturbC R c t δ) (perturbB b t δ) := by
  obtain ⟨h0, hc0, hb, hnb⟩ := h
  have hpc : ∀ s, perturbC R c t δ s =
      if s = t + 1 then c (t + 1) - δ else if s = t then c t + R⁻¹ * δ else c s := by
    intro s
    simp only [perturbC, Function.update_apply]
  have hpb : ∀ s, perturbB b t δ s = if s = t + 1 then b (t + 1) - δ else b s := by
    intro s
    simp only [perturbB, Function.update_apply]
  refine ⟨?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [hpb]
    simpa using h0
  · rw [hpc]
    split_ifs
    · exact h2
    · exact h1
    · exact hc0 s
  · rw [hpc, hpb, hpb]
    by_cases hs : s = t
    · subst hs
      simp only [show s ≠ s + 1 by omega, ↓reduceIte]
      linarith [hb s]
    · by_cases hs' : s = t + 1
      · subst hs'
        simp only [show t + 1 + 1 ≠ t + 1 by omega, ↓reduceIte]
        linarith [hb (t + 1)]
      · simp only [hs, hs', show s + 1 ≠ t + 1 by omega, ↓reduceIte]
        exact hb s
  · rw [hpb]
    split_ifs
    · exact h3
    · exact hnb s

/-- The change in lifetime utility from the two-period perturbation. -/
theorem perturb_lifetime (U : Utility) {β R : ℝ} {c : ℕ → ℝ}
    (hs : Summable fun s => β ^ s * U.u (c s)) (t : ℕ) (δ : ℝ) :
    U.lifetime β (perturbC R c t δ) = U.lifetime β c +
      (β ^ t * (U.u (c t + R⁻¹ * δ) - U.u (c t)) +
        β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1)))) := by
  obtain ⟨hs1, he1⟩ := U.lifetime_update hs t (c t + R⁻¹ * δ)
  have he2 := (U.lifetime_update hs1 (t + 1) (c (t + 1) - δ)).2
  rw [Function.update_of_ne (by omega : t + 1 ≠ t)] at he2
  unfold perturbC
  rw [he2, he1]
  ring

/-- The two-period perturbation cannot raise the utility of an optimal plan. -/
theorem perturb_le (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} {δ : ℝ} (h1 : 0 ≤ c t + β * δ) (h2 : 0 ≤ c (t + 1) - δ) (h3 : 0 ≤ b (t + 1) - δ) :
    β ^ t * (U.u (c t + β * δ) - U.u (c t)) +
      β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1))) ≤ 0 := by
  have hR : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  have hRβ : R⁻¹ = β := (eq_inv_of_mul_eq_one_left hβR).symm
  have hcs := (nb_pv_le hR hy hτ hopt.1).1
  rw [hRβ] at hcs
  have hf := U.summable_utility hβ0.le hβ1 hopt.1.2.1 hcs
  have hle := hopt.2 _ _ (perturb_feasible hopt.1 (by rwa [hRβ]) h2 h3)
  rw [perturb_lifetime U hf t δ, hRβ] at hle
  linarith

/-- The perturbation gain `g(δ)` has derivative `β^{t+1}(u'(c_t) − u'(c_{t+1}))` at `δ = 0`. -/
theorem perturb_hasDerivAt (U : Utility) {β : ℝ} {c : ℕ → ℝ} {t : ℕ} (hc : 0 < c t)
    (hc' : 0 < c (t + 1)) :
    HasDerivAt (fun δ => β ^ t * (U.u (c t + β * δ) - U.u (c t)) +
      β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1))))
      (β ^ (t + 1) * (U.du (c t) - U.du (c (t + 1)))) 0 := by
  have h1 : HasDerivAt (fun δ => U.u (c t + β * δ)) (U.du (c t) * β) 0 := by
    have hu : HasDerivAt U.u (U.du (c t)) (c t + β * 0) := by
      simpa using U.hasDeriv (c t) hc
    have hl : HasDerivAt (fun δ : ℝ => c t + β * δ) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).const_add (c t)
    exact hu.comp 0 hl
  have h2 : HasDerivAt (fun δ => U.u (c (t + 1) - δ)) (U.du (c (t + 1)) * (-1)) 0 := by
    have hu : HasDerivAt U.u (U.du (c (t + 1))) (c (t + 1) - 0) := by
      simpa using U.hasDeriv (c (t + 1)) hc'
    have hl : HasDerivAt (fun δ : ℝ => c (t + 1) - δ) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (c (t + 1))
    exact hu.comp 0 hl
  have h := ((h1.sub_const (U.u (c t))).const_mul (β ^ t)).add
    ((h2.sub_const (U.u (c (t + 1)))).const_mul (β ^ (t + 1)))
  convert h using 1
  ring

/-- LS, (10.2.6a), p. 381, necessity: along an optimal plan with `c_t, c_{t+1} > 0`,
`u'(c_t) ≥ βR u'(c_{t+1})`. -/
theorem eq_10_2_6a_necessary (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hc : 0 < c t) (hc' : 0 < c (t + 1)) :
    β * R * U.du (c (t + 1)) ≤ U.du (c t) := by
  rw [hβR, one_mul]
  set g := fun δ => β ^ t * (U.u (c t + β * δ) - U.u (c t)) +
    β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1))) with hg
  have hd := perturb_hasDerivAt U hc hc' (β := β)
  have hsub : Set.Iio (0 : ℝ) ⊆ {0}ᶜ := fun x (hx : x < 0) => (ne_of_lt hx : x ≠ 0)
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ hsub)
  have hev : ∀ᶠ δ in 𝓝[<] (0 : ℝ), 0 ≤ slope g 0 δ := by
    have hmem : Set.Ioo (-(c t / β)) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (by have := div_pos hc hβ0; linarith)
    filter_upwards [hmem] with δ hδ
    obtain ⟨hδ1, hδ2⟩ := hδ
    have h1 : 0 ≤ c t + β * δ := by
      have : -(c t / β) * β = -c t := by field_simp
      nlinarith
    have hle := perturb_le U hβ0 hβ1 hβR hy hτ hopt h1 (by linarith)
      (by linarith [hopt.1.2.2.2 t])
    have hg0 : g 0 = 0 := by simp [hg]
    rw [slope_def_field, hg0, sub_zero, sub_zero]
    exact div_nonneg_of_nonpos hle hδ2.le
  have h := ge_of_tendsto hslope hev
  have hp := pow_pos hβ0 (t + 1)
  nlinarith

/-- LS, p. 381, the Euler equation at an interior asset choice: along an optimal plan with
`c_t, c_{t+1} > 0` and `b_{t+1} > 0`, `u'(c_t) = βR u'(c_{t+1})`. -/
theorem euler_interior (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hc : 0 < c t) (hc' : 0 < c (t + 1)) (hb : 0 < b (t + 1)) :
    U.du (c t) = β * R * U.du (c (t + 1)) := by
  rw [hβR, one_mul]
  have hd := perturb_hasDerivAt U hc hc' (β := β)
  have hmax : IsLocalMax (fun δ => β ^ t * (U.u (c t + β * δ) - U.u (c t)) +
      β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1)))) 0 := by
    have hmem : Set.Ioo (-(c t / β)) (min (c (t + 1)) (b (t + 1))) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by have := div_pos hc hβ0; linarith) (lt_min hc' hb)
    filter_upwards [hmem] with δ hδ
    obtain ⟨hδ1, hδ2⟩ := hδ
    have h1 : 0 ≤ c t + β * δ := by
      have : -(c t / β) * β = -c t := by field_simp
      nlinarith
    have hle := perturb_le U hβ0 hβ1 hβR hy hτ hopt h1
      (by linarith [min_le_left (c (t + 1)) (b (t + 1))])
      (by linarith [min_le_right (c (t + 1)) (b (t + 1))])
    simpa using hle
  have h := hmax.hasDerivAt_eq_zero hd
  have hp := pow_pos hβ0 (t + 1)
  have : U.du (c t) - U.du (c (t + 1)) = 0 := by
    rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hp.ne'
    · exact h'
  linarith

/-- LS, (10.2.6b), p. 381, necessity: along an optimal plan with `c_t, c_{t+1} > 0`, if
`u'(c_t) > βR u'(c_{t+1})` then `b_{t+1} = 0`. -/
theorem eq_10_2_6b_necessary (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hc : 0 < c t) (hc' : 0 < c (t + 1))
    (hlt : β * R * U.du (c (t + 1)) < U.du (c t)) : b (t + 1) = 0 := by
  rcases (hopt.1.2.2.2 t).lt_or_eq with hpos | hzero
  · exact absurd (euler_interior U hβ0 hβ1 hβR hy hτ hopt hc hc' hpos) hlt.ne'
  · exact hzero.symm

/-- The Inada condition (LS, p. 380): along an optimal plan, positive consumption at `t` implies
positive consumption at `t + 1`. -/
theorem inada_forward (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hc : 0 < c t) : 0 < c (t + 1) := by
  by_contra hzero
  have hz : c (t + 1) = 0 := le_antisymm (not_lt.1 hzero) (hopt.1.2.1 _)
  have hct2 : 0 < c t / 2 := by linarith
  have hev := U.inada.eventually (eventually_gt_atTop (U.du (c t / 2)))
  have hmem : Set.Ioo 0 (c t / (2 * β)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨η, hη1, ⟨hη0, hη2⟩⟩ := (hev.and hmem).exists
  have hβη : β * η < c t / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hη2
    linarith
  have hle := perturb_le U hβ0 hβ1 hβR hy hτ hopt (t := t) (δ := -η)
    (by nlinarith) (by rw [hz]; linarith) (by linarith [hopt.1.2.2.2 t])
  rw [hz, show c t + β * -η = c t - β * η by ring, show (0 : ℝ) - -η = η by ring,
    pow_succ] at hle
  have hpos1 : 0 < c t - β * η := by linarith
  have ht1 := U.tangent hpos1 hc.le
  have ht2 := U.tangent hη0 (le_refl (0 : ℝ))
  have hdu := U.du_anti hct2 (by linarith : c t / 2 ≤ c t - β * η)
  have hp := pow_pos hβ0 t
  have hβη0 : 0 ≤ β * η := by positivity
  have hA : -(U.du (c t / 2) * (β * η)) ≤ U.u (c t - β * η) - U.u (c t) := by
    nlinarith [mul_le_mul_of_nonneg_right hdu hβη0]
  have hB : U.du η * η ≤ U.u η - U.u 0 := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA hp.le
  have hB' := mul_le_mul_of_nonneg_left hB (mul_pos hp hβ0).le
  have hgain : 0 < β ^ t * (β * η) * (U.du η - U.du (c t / 2)) := by
    have := mul_pos hβ0 hη0
    have : 0 < U.du η - U.du (c t / 2) := by linarith
    positivity
  nlinarith

/-- The Inada condition (LS, p. 380): along an optimal plan with `b_{t+1} > 0`, positive
consumption at `t + 1` implies positive consumption at `t`. -/
theorem inada_backward (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hb : 0 < b (t + 1)) (hc' : 0 < c (t + 1)) : 0 < c t := by
  by_contra hzero
  have hz : c t = 0 := le_antisymm (not_lt.1 hzero) (hopt.1.2.1 _)
  set m := min (c (t + 1) / 2) (b (t + 1)) with hm
  have hm0 : 0 < m := lt_min (by linarith) hb
  have hev := U.inada.eventually (eventually_gt_atTop (U.du (c (t + 1) / 2)))
  have hmem : Set.Ioo 0 (β * m) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨η, hη1, ⟨hη0, hη2⟩⟩ := (hev.and hmem).exists
  -- perturb by δ = η / β
  set δ := η / β with hδ
  have hδ0 : 0 < δ := div_pos hη0 hβ0
  have hβδ : β * δ = η := by rw [hδ]; field_simp
  have hδm : δ < m := by
    rw [hδ, div_lt_iff₀ hβ0]
    linarith
  have hδc : δ ≤ c (t + 1) / 2 := (hδm.trans_le (min_le_left _ _)).le
  have hδb : δ ≤ b (t + 1) := (hδm.trans_le (min_le_right _ _)).le
  have hle := perturb_le U hβ0 hβ1 hβR hy hτ hopt (δ := δ) (by rw [hz]; positivity)
    (by linarith) (by linarith)
  rw [hz, zero_add, hβδ, pow_succ] at hle
  have hpos1 : 0 < c (t + 1) - δ := by linarith
  have ht1 := U.tangent hpos1 hc'.le
  have ht2 := U.tangent hη0 (le_refl (0 : ℝ))
  have hdu := U.du_anti (by linarith : 0 < c (t + 1) / 2) (by linarith :
    c (t + 1) / 2 ≤ c (t + 1) - δ)
  have hp := pow_pos hβ0 t
  have hA : -(U.du (c (t + 1) / 2) * δ) ≤ U.u (c (t + 1) - δ) - U.u (c (t + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right hdu hδ0.le]
  have hB : U.du η * η ≤ U.u η - U.u 0 := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA (mul_pos hp hβ0).le
  have hB' := mul_le_mul_of_nonneg_left hB hp.le
  have hgain : 0 < β ^ t * η * (U.du η - U.du (c (t + 1) / 2)) := by
    have : 0 < U.du η - U.du (c (t + 1) / 2) := by linarith
    positivity
  have hsub : β ^ t * β * (U.du (c (t + 1) / 2) * δ) = β ^ t * (U.du (c (t + 1) / 2) * η) := by
    rw [← hβδ]
    ring
  nlinarith

end LS.RicardianEquivalence

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Examples 1–5 and the failure of Proposition 1 under no borrowing

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2.1–§10.2.2 and §10.3,
pp. 381–386. Throughout `βR = 1`, `0 < β < 1`, `b₀ = 0`, no taxes, and `U` is any utility
satisfying the chapter's assumptions.

* Example 1 (`example_1`): endowments `y_h, y_l, y_h, …`; the unique optimum under no borrowing is
  `c̄ = (y_h + βy_l)/(1 + β)`, with savings `(y_h − y_l)/(1 + β)` after even dates and `0` after odd
  dates; the multiplier is always zero (`example_1_unconstrained`, footnote 4).
* Example 2 (`example_2`): endowments `y_l, y_h, …`; `c₀ = y_l`, `b₁ = 0`, then Example 1; the
  household is constrained exactly at `t = 0` (`example_2_constrained`).
* Example 3 (`example_3`): `y_t = λᵗ` with `1 < λ < R`; `c_t = λᵗ`, `b_t = 0`, always constrained.
* Example 4 (`example_4`, `eq_10_2_7`): natural debt limit, `ĉ = (1 − β)/(1 − λβ)` and
  `b_t = (1 − λᵗ)/(1 − βλ) > b̃_t = −λᵗ/(1 − βλ)`; for `λ > 1` debt grows and `ĉ` violates no
  borrowing.
* Example 5 (`example_5`): `λ < 1`, the same plan is optimal under no borrowing.
* `prop_1_fails_no_borrowing` (p. 386): a present-value-preserving tax change that makes the
  no-borrowing constraint bind leaves the old consumption plan infeasible, although it stays
  feasible under the natural debt limit.

The multiplier on `b_{t+1} ≥ 0` (footnote 4) is `u'(c_t) − βR u'(c_{t+1})`.
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- LS, footnote 4, p. 381: the Lagrange multiplier on `b_{t+1} ≥ 0`, `u'(c_t) − βR u'(c_{t+1})`;
the household is borrowing constrained at `t` when it is nonzero. -/
noncomputable def multiplier (U : Utility) (β R : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  U.du (c t) - β * R * U.du (c (t + 1))

/-- The present value of an alternating stream `a, b, a, b, …`:
`∑ βᵗ y_t = (a + βb)/(1 − β²)`. -/
theorem examples_alt_hasSum {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a b : ℝ) :
    HasSum (fun t => β ^ t * (if t % 2 = 0 then a else b)) ((a + β * b) / (1 - β ^ 2)) := by
  have hβ2 : β ^ 2 < 1 := by nlinarith
  have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ β ^ 2) hβ2
  have he : HasSum (fun k => β ^ (2 * k) * (if 2 * k % 2 = 0 then a else b))
      ((1 - β ^ 2)⁻¹ * a) := by
    refine (hg.mul_right a).congr_fun fun k => ?_
    simp only [Nat.mul_mod_right, ↓reduceIte, pow_mul]
  have ho : HasSum (fun k => β ^ (2 * k + 1) * (if (2 * k + 1) % 2 = 0 then a else b))
      ((1 - β ^ 2)⁻¹ * (β * b)) := by
    refine (hg.mul_right (β * b)).congr_fun fun k => ?_
    have hk : (2 * k + 1) % 2 = 1 := by omega
    simp only [hk, one_ne_zero, ↓reduceIte]
    rw [pow_succ, pow_mul]
    ring
  have h := HasSum.even_add_odd (f := fun t => β ^ t * (if t % 2 = 0 then a else b)) he ho
  convert h using 1
  rw [div_eq_inv_mul]
  ring

/-- `R⁻¹ = β` from `βR = 1`. -/
theorem examples_inv {β R : ℝ} (hβR : β * R = 1) : R⁻¹ = β :=
  (eq_inv_of_mul_eq_one_left hβR).symm

/-- `R > 0` from `βR = 1` and `β > 0`. -/
theorem examples_R_pos {β R : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) : 0 < R := by
  by_contra h
  push Not at h
  nlinarith

/-- Example 1's endowment `y_h, y_l, y_h, y_l, …` (LS, p. 381). -/
def ex1y (yh yl : ℝ) (t : ℕ) : ℝ := if t % 2 = 0 then yh else yl

/-- Example 1's savings: `(y_h − y_l)/(1 + β)` at odd dates (chosen at even dates), else `0`. -/
noncomputable def ex1b (β yh yl : ℝ) (t : ℕ) : ℝ := if t % 2 = 1 then (yh - yl) / (1 + β) else 0

/-- LS, p. 381, Example 1: the present value of the endowment is `(y_h + βy_l)/(1 − β²)`, and its
annuity value is `c̄ = (y_h + βy_l)/(1 + β)`: `c̄/(1 − β) = (y_h + βy_l)/(1 − β²)`. -/
theorem example_1_pv {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (yh yl : ℝ) :
    ∑' t, β ^ t * ex1y yh yl t = (yh + β * yl) / (1 - β ^ 2) ∧
      (yh + β * yl) / (1 + β) / (1 - β) = (yh + β * yl) / (1 - β ^ 2) := by
  refine ⟨(examples_alt_hasSum hβ0 hβ1 yh yl).tsum_eq, ?_⟩
  have h1 : (1 : ℝ) - β ≠ 0 := by linarith
  have h2 : (1 : ℝ) + β ≠ 0 := by linarith
  have h3 : (1 : ℝ) - β ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **Example 1** (LS, p. 381). With `b₀ = 0` and endowments `y_h, y_l, …` (`y_h > y_l > 0`), the
constant plan `c_t = c̄ = (y_h + βy_l)/(1 + β)` with `b_{t+1} = (y_h − y_l)/(1 + β)` for
even `t` and
`b_{t+1} = 0` for odd `t` is optimal under no borrowing, and every other feasible consumption plan
is strictly worse. -/
theorem example_1 (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {yh yl : ℝ} (hyl : 0 < yl) (hyh : yl < yh) :
    NBOptimal (U.lifetime β) R (ex1y yh yl) 0 0 (fun _ => (yh + β * yl) / (1 + β))
      (ex1b β yh yl) ∧
    ∀ c' b', NBFeasible R (ex1y yh yl) 0 0 c' b' → c' ≠ (fun _ => (yh + β * yl) / (1 + β)) →
      U.lifetime β c' < U.lifetime β (fun _ => (yh + β * yl) / (1 + β)) := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hκ : 0 < (yh + β * yl) / (1 + β) := div_pos (by nlinarith) h1β
  have hy : Summable fun s => R⁻¹ ^ s * ex1y yh yl s := by
    rw [hRβ]
    exact (examples_alt_hasSum hβ0 hβ1 yh yl).summable
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hfeas : NBFeasible R (ex1y yh yl) 0 0 (fun _ => (yh + β * yl) / (1 + β))
      (ex1b β yh yl) := by
    refine ⟨by simp [ex1b], fun _ => hκ.le, fun t => ?_, fun t => ?_⟩
    · rw [hRβ]
      simp only [ex1y, ex1b, Pi.zero_apply, sub_zero]
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · have h' : (t + 1) % 2 = 1 := by omega
        simp only [h, h', ↓reduceIte, zero_ne_one]
        field_simp
        ring_nf
        linarith
      · have h' : (t + 1) % 2 = 0 := by omega
        simp only [h, h', ↓reduceIte, one_ne_zero, zero_ne_one]
        field_simp
        ring_nf
        linarith
    · simp only [ex1b]
      split_ifs
      · exact div_nonneg (by linarith) h1β.le
      · exact le_rfl
  have hcomp : ∀ c' b', NBFeasible R (ex1y yh yl) 0 0 c' b' →
      (Summable fun t => β ^ t * c' t) ∧
        ∑' t, β ^ t * c' t ≤ (yh + β * yl) / (1 + β) / (1 - β) := by
    intro c' b' h'
    obtain ⟨hs, hpv⟩ := nb_pv_le hR hy hτ h'
    rw [hRβ] at hs hpv
    refine ⟨hs, ?_⟩
    rw [(example_1_pv hβ0 hβ1 yh yl).2]
    simp only [Pi.zero_apply, sub_zero, zero_add] at hpv
    rwa [(example_1_pv hβ0 hβ1 yh yl).1] at hpv
  refine ⟨⟨hfeas, fun c' b' h' => ?_⟩, fun c' b' h' hne => ?_⟩
  · obtain ⟨hs, hpv⟩ := hcomp c' b' h'
    exact (U.constant_optimal hβ0 hβ1 hκ h'.2.1 hs hpv).1
  · obtain ⟨hs, hpv⟩ := hcomp c' b' h'
    exact (U.constant_optimal hβ0 hβ1 hκ h'.2.1 hs hpv).2 hne

/-- LS, p. 381 and footnote 4: in Example 1 "the consumer is never borrowing constrained": the
multiplier is zero at every date, although `b_{t+1} = 0` at odd dates. -/
theorem example_1_unconstrained (U : Utility) {β R : ℝ} (hβR : β * R = 1) (yh yl : ℝ) (t : ℕ) :
    multiplier U β R (fun _ => (yh + β * yl) / (1 + β)) t = 0 ∧
      (t % 2 = 1 → ex1b β yh yl (t + 1) = 0) := by
  refine ⟨by simp [multiplier, hβR], fun h => ?_⟩
  simp only [ex1b, show (t + 1) % 2 ≠ 1 by omega, ↓reduceIte]

/-- Example 2's endowment `y_l, y_h, y_l, y_h, …` (LS, p. 381). -/
def ex2y (yh yl : ℝ) (t : ℕ) : ℝ := if t % 2 = 0 then yl else yh

/-- Example 2's consumption: `c₀ = y_l`, then `c̄`. -/
noncomputable def ex2c (β yh yl : ℝ) (t : ℕ) : ℝ := if t = 0 then yl else (yh + β * yl) / (1 + β)

/-- Example 2's savings: `b₁ = 0`, then Example 1's savings from period 1 on. -/
noncomputable def ex2b (β yh yl : ℝ) (t : ℕ) : ℝ :=
  if t % 2 = 0 ∧ t ≠ 0 then (yh - yl) / (1 + β) else 0

/-- **Example 2** (LS, p. 381). With `b₀ = 0` and endowments `y_l, y_h, …` (`y_h > y_l > 0`), the
plan `c₀ = y_l`, `b₁ = 0`, followed by Example 1's plan from period 1 on, is optimal under no
borrowing. -/
theorem example_2 (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {yh yl : ℝ} (hyl : 0 < yl) (hyh : yl < yh) :
    NBOptimal (U.lifetime β) R (ex2y yh yl) 0 0 (ex2c β yh yl) (ex2b β yh yl) ∧
      ex2c β yh yl 0 = yl ∧ ex2b β yh yl 1 = 0 ∧
      ∀ t, ex2c β yh yl (t + 1) = (yh + β * yl) / (1 + β) ∧
        ex2b β yh yl (t + 1) = ex1b β yh yl t ∧ ex2y yh yl (t + 1) = ex1y yh yl t := by
  have hRβ := examples_inv hβR
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hκ : 0 < (yh + β * yl) / (1 + β) := div_pos (by nlinarith) h1β
  have hylc : yl < (yh + β * yl) / (1 + β) := by
    rw [lt_div_iff₀ h1β]
    linarith
  have hy : Summable fun s => R⁻¹ ^ s * ex2y yh yl s := by
    rw [hRβ]
    exact (examples_alt_hasSum hβ0 hβ1 yl yh).summable
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hcpos : ∀ t, 0 < ex2c β yh yl t := by
    intro t
    simp only [ex2c]
    split_ifs
    · exact hyl
    · exact hκ
  have hdu := U.du_anti hyl hylc.le
  have hD : 0 ≤ (yh - yl) / (1 + β) := div_nonneg (by linarith) h1β.le
  have hopt : NBOptimal (U.lifetime β) R (ex2y yh yl) 0 0 (ex2c β yh yl) (ex2b β yh yl) := by
    refine kkt_sufficient U hβ0 hβ1 hβR hy hτ hcpos (by simp [ex2b]) (fun t => ?_)
      (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_
    · rw [hRβ]
      simp only [ex2c, ex2b, ex2y, Pi.zero_apply, sub_zero, Nat.add_one_ne_zero, ne_eq,
        not_false_eq_true, and_true]
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        simp
      · have ht : t ≠ 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one t with h | h
        · have h' : (t + 1) % 2 = 1 := by omega
          simp only [ht, h, h', ↓reduceIte, one_ne_zero, not_false_eq_true, and_self]
          field_simp
          ring
        · have h' : (t + 1) % 2 = 0 := by omega
          simp only [ht, h, h', ↓reduceIte, one_ne_zero, false_and, not_false_eq_true]
          field_simp
          ring
    · simp only [ex2b]
      split_ifs
      · exact hD
      · exact le_rfl
    · simp only [hβR, one_mul, ex2c, Nat.add_one_ne_zero, ↓reduceIte]
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        simpa using hdu
      · simp only [Nat.pos_iff_ne_zero.1 hpos, ↓reduceIte, le_refl]
    · intro hlt
      simp only [hβR, one_mul, ex2c, Nat.add_one_ne_zero, ↓reduceIte] at hlt
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        simp [ex2b]
      · simp only [Nat.pos_iff_ne_zero.1 hpos, ↓reduceIte, lt_self_iff_false] at hlt
    · have hlim : Tendsto (fun T : ℕ => β ^ (T + 1) * (U.du ((yh + β * yl) / (1 + β)) *
          ((yh - yl) / (1 + β)))) atTop (𝓝 0) := by
        have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp
          (tendsto_add_atTop_nat 1)).mul_const (U.du ((yh + β * yl) / (1 + β)) *
            ((yh - yl) / (1 + β)))
        rw [zero_mul] at h
        exact h
      refine squeeze_zero (fun T => ?_) (fun T => ?_) hlim
      · have := hcpos T
        have := U.du_pos (hcpos T)
        have : 0 ≤ ex2b β yh yl (T + 1) := by
          simp only [ex2b]
          split_ifs
          · exact hD
          · exact le_rfl
        positivity
      · have hp := pow_pos hβ0 (T + 1)
        rcases Nat.eq_zero_or_pos T with h0 | hpos
        · subst h0
          simp only [ex2b, zero_add, show (1 : ℕ) % 2 = 1 by norm_num, one_ne_zero, false_and,
            ↓reduceIte, mul_zero]
          have := U.du_pos hκ
          positivity
        · simp only [ex2c, Nat.pos_iff_ne_zero.1 hpos, ↓reduceIte]
          have hd := U.du_pos hκ
          have hb : ex2b β yh yl (T + 1) ≤ (yh - yl) / (1 + β) := by
            simp only [ex2b]
            split_ifs
            · exact le_rfl
            · exact hD
          have := mul_le_mul_of_nonneg_left hb (mul_pos hp hd).le
          linarith
  refine ⟨hopt, by simp [ex2c], by simp [ex2b], fun t => ⟨by simp [ex2c], ?_, ?_⟩⟩
  · simp only [ex2b, ex1b, Nat.add_one_ne_zero, ne_eq, not_false_eq_true, and_true]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · simp [h, show (t + 1) % 2 = 1 by omega]
    · simp [h, show (t + 1) % 2 = 0 by omega]
  · simp only [ex2y, ex1y]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · simp [h, show (t + 1) % 2 = 1 by omega]
    · simp [h, show (t + 1) % 2 = 0 by omega]

/-- LS, p. 381, Example 2: "the consumer is borrowing constrained the first period": the
multiplier is positive at `t = 0` and zero afterwards. -/
theorem example_2_constrained (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1)
    {yh yl : ℝ} (hyl : 0 < yl) (hyh : yl < yh) :
    0 < multiplier U β R (ex2c β yh yl) 0 ∧ ∀ t, multiplier U β R (ex2c β yh yl) (t + 1) = 0 := by
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hylc : yl < (yh + β * yl) / (1 + β) := by
    rw [lt_div_iff₀ h1β]
    linarith
  refine ⟨?_, fun t => by simp [multiplier, ex2c, hβR]⟩
  simp only [multiplier, ex2c, hβR, one_mul, zero_add, one_ne_zero, ↓reduceIte, sub_pos]
  exact U.du_strictAnti hyl hylc

/-- LS, p. 382, Example 3: `1 < λ < R` implies `λβ < 1`. -/
theorem example_3_lam_beta {β R lam : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hlam : lam < R) :
    lam * β < 1 := by
  rw [← hβR, mul_comm β R]
  exact mul_lt_mul_of_pos_right hlam hβ0

/-- **Example 3** (LS, p. 382). With `b₀ = 0`, `y_t = λᵗ` and `1 < λ < R`, the plan `c_t = λᵗ`,
`b_t = 0` is optimal under no borrowing, and the consumer is borrowing constrained at every date. -/
theorem example_3 (U : Utility) {β R lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    (hlam1 : 1 < lam) (hlamR : lam < R) :
    NBOptimal (U.lifetime β) R (fun t => lam ^ t) 0 0 (fun t => lam ^ t) 0 ∧
      ∀ t, 0 < multiplier U β R (fun t => lam ^ t) t := by
  have hRβ := examples_inv hβR
  have hlb := example_3_lam_beta hβ0 hβR hlamR
  have hlam0 : 0 < lam := by linarith
  have hy : Summable fun s => R⁻¹ ^ s * (fun t => lam ^ t) s := by
    rw [hRβ]
    refine (summable_geometric_of_lt_one (by positivity) (by linarith : β * lam < 1)).congr
      fun s => ?_
    simp [mul_pow]
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hstep : ∀ t : ℕ, lam ^ t < lam ^ (t + 1) := fun t => pow_lt_pow_right₀ hlam1 (by omega)
  refine ⟨kkt_sufficient U hβ0 hβ1 hβR hy hτ (fun t => by positivity) rfl (fun t => by simp)
    (fun t => le_rfl) (fun t => ?_) (fun t _ => rfl) (by simp), fun t => ?_⟩
  · rw [hβR, one_mul]
    exact U.du_anti (by positivity) (hstep t).le
  · simp only [multiplier, hβR, one_mul, sub_pos]
    exact U.du_strictAnti (by positivity) (hstep t)

/-- Example 4's consumption `ĉ = (1 − β)/(1 − λβ)` (LS, p. 382). -/
noncomputable def ex4c (β lam : ℝ) : ℝ := (1 - β) / (1 - lam * β)

/-- LS, (10.2.7), p. 382: Example 4's assets `b_t = (1 − λᵗ)/(1 − βλ)`. -/
noncomputable def ex4b (β lam : ℝ) (t : ℕ) : ℝ := (1 - lam ^ t) / (1 - β * lam)

/-- LS, p. 382, Example 4: the endowment `λᵗ` has present value `1/(1 − λβ)`, and the constant
consumption with the same present value is `ĉ = (1 − β)/(1 − λβ)`. -/
theorem example_4_pv {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam)
    (hlb : lam * β < 1) :
    HasSum (fun t => β ^ t * lam ^ t) (1 / (1 - lam * β)) ∧
      ex4c β lam / (1 - β) = 1 / (1 - lam * β) := by
  refine ⟨?_, ?_⟩
  · have h := hasSum_geometric_of_lt_one (by positivity : 0 ≤ lam * β) hlb
    rw [one_div]
    exact h.congr_fun fun t => by rw [mul_pow, mul_comm]
  · have h1 : (1 : ℝ) - β ≠ 0 := by linarith
    have h2 : (1 : ℝ) - lam * β ≠ 0 := by linarith
    unfold ex4c
    field_simp

/-- LS, p. 382, Example 4: the natural debt limit for `y_t = λᵗ` is `b̃_t = −λᵗ/(1 − βλ)`. -/
theorem example_4_natDebtLimit {β R lam : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hlam : 0 < lam)
    (hlb : lam * β < 1) (t : ℕ) :
    natDebtLimit R (fun s => lam ^ s) 0 t = -(lam ^ t / (1 - β * lam)) := by
  have hRβ := examples_inv hβR
  have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ β * lam)
    (by linarith : β * lam < 1)).mul_left (-lam ^ t)
  unfold natDebtLimit fwdPV
  rw [(h.congr_fun fun j => ?_).tsum_eq]
  · rw [div_eq_mul_inv]
    ring
  · rw [hRβ]
    simp only [Pi.zero_apply, zero_sub]
    rw [pow_add, mul_pow]
    ring

/-- The discounted endowment `R^{-s} λˢ = (βλ)ˢ` is summable when `λβ < 1`. -/
theorem examples_lam_summable {β R lam : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hlam : 0 < lam)
    (hlb : lam * β < 1) : Summable fun s => R⁻¹ ^ s * (fun t => lam ^ t) s := by
  rw [examples_inv hβR]
  refine (summable_geometric_of_lt_one (by positivity) (by linarith : β * lam < 1)).congr
    fun s => ?_
  simp [mul_pow]

/-- LS, (10.2.7), p. 382: in Example 4, `b_t = (1 − λᵗ)/(1 − βλ)` starts at `b₀ = 0`, satisfies the
budget (10.2.2) at equality with `c_t = ĉ`, and is the forward solution (10.3.4) of that budget. -/
theorem eq_10_2_7 {β R lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    (hlam : 0 < lam) (hlb : lam * β < 1) :
    ex4b β lam 0 = 0 ∧
      (∀ t, ex4c β lam + R⁻¹ * ex4b β lam (t + 1) = lam ^ t - (0 : ℕ → ℝ) t + ex4b β lam t) ∧
      ∀ t, ex4b β lam t = fwdPV R (fun s => ex4c β lam + (0 : ℕ → ℝ) s - lam ^ s) t := by
  have hRβ := examples_inv hβR
  have h1 : (1 : ℝ) - β * lam ≠ 0 := by linarith
  have h2 : (1 : ℝ) - lam * β ≠ 0 := by linarith
  have hbud : ∀ t, ex4c β lam + R⁻¹ * ex4b β lam (t + 1) = lam ^ t - (0 : ℕ → ℝ) t +
      ex4b β lam t := by
    intro t
    rw [hRβ, Pi.zero_apply, sub_zero]
    unfold ex4c ex4b
    rw [pow_succ]
    field_simp
    ring
  refine ⟨by simp [ex4b], hbud, fun t => ?_⟩
  have hsum : Summable fun s => R⁻¹ ^ s * (ex4c β lam + (0 : ℕ → ℝ) s - lam ^ s) := by
    have hg := summable_geometric_of_lt_one hβ0.le hβ1
    have hl := examples_lam_summable hβ0 hβR hlam hlb
    rw [hRβ] at hl ⊢
    refine ((hg.mul_right (ex4c β lam)).sub hl).congr fun s => ?_
    simp only [Pi.zero_apply, add_zero]
    ring
  refine eq_10_3_4 (examples_R_pos hβ0 hβR).ne' hsum hbud t ?_
  -- transversality: `β^T (1 − λ^{t+T})/(1 − βλ) → 0`
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ β * lam)
    (by linarith : β * lam < 1)
  have h := (hg.sub (hl.const_mul (lam ^ t))).div_const (1 - β * lam)
  rw [mul_zero, sub_zero, zero_div] at h
  refine h.congr fun T => ?_
  rw [hRβ]
  unfold ex4b
  rw [pow_add, mul_pow]
  ring

/-- **Example 4** (LS, p. 382). Under the natural debt limit, with `b₀ = 0`, `y_t = λᵗ`, `λ > 0` and
`λβ < 1`, the constant plan `ĉ = (1 − β)/(1 − λβ)` with `b_t` from (10.2.7) is optimal, every other
feasible consumption plan is strictly worse, and `b_t > b̃_t = −λᵗ/(1 − βλ)` at every date. -/
theorem example_4 (U : Utility) {β R lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    (hlam : 0 < lam) (hlb : lam * β < 1) :
    NatOptimal (U.lifetime β) R (fun t => lam ^ t) 0 0 (fun _ => ex4c β lam) (ex4b β lam) ∧
      (∀ c' b', NatFeasible R (fun t => lam ^ t) 0 0 c' b' → c' ≠ (fun _ => ex4c β lam) →
        U.lifetime β c' < U.lifetime β (fun _ => ex4c β lam)) ∧
      ∀ t, natDebtLimit R (fun s => lam ^ s) 0 t < ex4b β lam t := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have h1 : (0 : ℝ) < 1 - β * lam := by linarith
  have hc : 0 < ex4c β lam := div_pos (by linarith) (by linarith)
  have hy := examples_lam_summable hβ0 hβR hlam hlb
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hlim : ∀ t, natDebtLimit R (fun s => lam ^ s) 0 t < ex4b β lam t := by
    intro t
    rw [example_4_natDebtLimit hβ0 hβR hlam hlb t]
    unfold ex4b
    rw [← sub_pos, sub_neg_eq_add, ← add_div]
    exact div_pos (by linarith) h1
  obtain ⟨hb0, hbud, -⟩ := eq_10_2_7 hβ0 hβ1 hβR hlam hlb
  have hcomp : ∀ c' b', NatFeasible R (fun t => lam ^ t) 0 0 c' b' →
      (Summable fun t => β ^ t * c' t) ∧ ∑' t, β ^ t * c' t ≤ ex4c β lam / (1 - β) := by
    intro c' b' h'
    obtain ⟨-, hs, hpv⟩ := (natFeasible_iff hR hy hτ).1 ⟨b', h'⟩
    rw [hRβ] at hs hpv
    refine ⟨hs, ?_⟩
    rw [(example_4_pv hβ0 hβ1 hlam hlb).2, ← (example_4_pv hβ0 hβ1 hlam hlb).1.tsum_eq]
    simpa using hpv
  refine ⟨⟨⟨hb0, fun _ => hc.le, fun t => (hbud t).le, fun t => (hlim t).le⟩,
    fun c' b' h' => ?_⟩, fun c' b' h' hne => ?_, hlim⟩
  · obtain ⟨hs, hpv⟩ := hcomp c' b' h'
    exact (U.constant_optimal hβ0 hβ1 hc h'.2.1 hs hpv).1
  · obtain ⟨hs, hpv⟩ := hcomp c' b' h'
    exact (U.constant_optimal hβ0 hβ1 hc h'.2.1 hs hpv).2 hne

/-- LS, p. 382, Example 4 with `1 < λ`: "the consumer issues more and more debt as time passes"
(`b_t` strictly decreasing and negative after date 0), and the plan violates no borrowing: no
asset path finances `c_t = ĉ` with `b_{t+1} ≥ 0`. -/
theorem example_4_debt {β R lam : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hlam : 1 < lam)
    (hlb : lam * β < 1) :
    StrictAnti (ex4b β lam) ∧ (∀ t, ex4b β lam (t + 1) < 0) ∧
      ¬ ∃ b, NBFeasible R (fun t => lam ^ t) 0 0 (fun _ => ex4c β lam) b := by
  have h1 : (0 : ℝ) < 1 - β * lam := by linarith
  refine ⟨strictAnti_nat_of_succ_lt fun t => ?_, fun t => ?_, ?_⟩
  · unfold ex4b
    rw [div_lt_div_iff_of_pos_right h1]
    have := pow_lt_pow_right₀ hlam (by omega : t < t + 1)
    linarith
  · unfold ex4b
    refine div_neg_of_neg_of_pos ?_ h1
    have := one_lt_pow₀ hlam (by omega : t + 1 ≠ 0)
    linarith
  · rintro ⟨b, h0, -, hb, hnb⟩
    have hb0 := hb 0
    rw [h0] at hb0
    have hRβ := examples_inv hβR
    rw [hRβ] at hb0
    have := mul_nonneg hβ0.le (hnb 0)
    simp only [pow_zero, Pi.zero_apply, sub_zero, add_zero] at hb0
    have hc1 : 1 < ex4c β lam := by
      unfold ex4c
      rw [one_lt_div (by linarith)]
      nlinarith
    linarith

/-- **Example 5** (LS, p. 382). With `0 < λ < 1`, the plan of Example 4 has `b_t ≥ 0`, so the
constant plan `ĉ` is optimal even when the borrowing constraint `b_t ≥ 0` is imposed. -/
theorem example_5 (U : Utility) {β R lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∀ t, 0 ≤ ex4b β lam t) ∧
      NBOptimal (U.lifetime β) R (fun t => lam ^ t) 0 0 (fun _ => ex4c β lam) (ex4b β lam) := by
  have hlb : lam * β < 1 := by nlinarith
  have hR := examples_R_pos hβ0 hβR
  have hy := examples_lam_summable hβ0 hβR hlam0 hlb
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hnn : ∀ t, 0 ≤ ex4b β lam t := by
    intro t
    unfold ex4b
    refine div_nonneg ?_ (by nlinarith)
    have := pow_le_one₀ hlam0.le hlam1.le (n := t)
    linarith
  obtain ⟨⟨hfeas, hopt⟩, -, -⟩ := example_4 U hβ0 hβ1 hβR hlam0 hlb
  refine ⟨hnn, ⟨⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun t => hnn (t + 1)⟩, fun c' b' h' => ?_⟩⟩
  exact hopt c' b' (nbFeasible_natFeasible hR hy hτ h')

/-- The tax change of `prop_1_fails_no_borrowing`: a tax of `1` at `t = 0` repaid by a transfer
of `R` at `t = 1`. -/
noncomputable def cexTax (R : ℝ) (t : ℕ) : ℝ := if t = 0 then 1 else if t = 1 then -R else 0

/-- LS, p. 386: Proposition 1 fails under the no-borrowing constraint. With `y_t = 1`, `b₀ = 0` and
no taxes, `c_t = 1`, `b_t = 0` is optimal under no borrowing. The tax change `cexTax` has the same
present value (zero) as no taxes, and under it the plan `c_t = 1` is still feasible under the
natural debt limit, but no asset path finances it under no borrowing. -/
theorem prop_1_fails_no_borrowing (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) :
    NBOptimal (U.lifetime β) R (fun _ => 1) 0 0 (fun _ => 1) 0 ∧
      ∑' t, R⁻¹ ^ t * cexTax R t = ∑' t, R⁻¹ ^ t * (0 : ℕ → ℝ) t ∧
      (∃ b, NatFeasible R (fun _ => 1) (cexTax R) 0 (fun _ => 1) b) ∧
      ¬ ∃ b, NBFeasible R (fun _ => 1) (cexTax R) 0 (fun _ => 1) b := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have hg := summable_geometric_of_lt_one hβ0.le hβ1
  have hy : Summable fun s => R⁻¹ ^ s * (fun _ : ℕ => (1 : ℝ)) s := by
    rw [hRβ]
    simpa using hg
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hfin : ∀ t ∉ Finset.range 2, R⁻¹ ^ t * cexTax R t = 0 := by
    intro t ht
    rw [Finset.mem_range, not_lt] at ht
    simp [cexTax, show t ≠ 0 by omega, show t ≠ 1 by omega]
  have hpv : ∑' t, R⁻¹ ^ t * cexTax R t = 0 := by
    rw [tsum_eq_sum hfin]
    simp [Finset.sum_range_succ, cexTax, hR.ne']
  have hτh : Summable fun s => R⁻¹ ^ s * cexTax R s := summable_of_ne_finset_zero hfin
  have hgeo : ∑' t, β ^ t * (1 : ℝ) = 1 / (1 - β) := by
    simp [tsum_geometric_of_lt_one hβ0.le hβ1]
  refine ⟨⟨⟨rfl, fun _ => zero_le_one, fun t => by simp, fun t => le_rfl⟩, fun c' b' h' => ?_⟩,
    by rw [hpv]; simp, ?_, ?_⟩
  · obtain ⟨hs, hpv'⟩ := nb_pv_le hR hy hτ h'
    rw [hRβ] at hs hpv'
    simp only [Pi.zero_apply, sub_zero, zero_add] at hpv'
    rw [hgeo] at hpv'
    exact (U.constant_optimal hβ0 hβ1 one_pos h'.2.1 hs hpv').1
  · refine (natFeasible_iff hR hy hτh).2 ⟨fun _ => zero_le_one, ?_, ?_⟩
    · simpa using hy
    · have hy' : Summable fun s => R⁻¹ ^ s * (1 : ℝ) := by simpa using hy
      have : ∑' s, R⁻¹ ^ s * (1 - cexTax R s) =
          ∑' s, R⁻¹ ^ s * (1 : ℝ) - ∑' s, R⁻¹ ^ s * cexTax R s := by
        rw [← hy'.tsum_sub hτh]
        congr 1
        funext s
        ring
      rw [this, hpv]
      simp
  · rintro ⟨b, h0, -, hb, hnb⟩
    have hb0 := hb 0
    rw [h0] at hb0
    have := mul_nonneg (inv_nonneg.2 hR.le) (hnb 0)
    simp [cexTax] at hb0
    linarith

end LS.RicardianEquivalence

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 2: restricted Ricardian equivalence under no borrowing

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.3.1, p. 386. The book
leaves the proof to the reader.

**The printed statement is false.** It requires only that the new taxes `τ̂` keep
`b̂_t = ∑ⱼ R^{-j}(c̄_{t+j} + τ̂_{t+j} − y_{t+j}) ≥ 0`; it omits the present-value condition
(10.3.6).
`proposition_2_printed_false` gives an initial equilibrium with `b̄_{t+1} > 0` for all `t` and a
tax cut at `t = 0` for which every `b̂_t ≥ 0`, yet `c̄` is not optimal under the new taxes (the
household is richer).

**Corrected statement** (`proposition_2`): add (10.3.6), and assume, as footnote 6 does for the
equilibrium borrowing plan, that the initial plan satisfies the transversality condition (10.2.4).
Then `c̄`, financed by `b̂`, is optimal under `τ̂`. The proof:

1. at an optimum the budget binds (`nb_budget_binds`), so by (10.2.4) `b₀` equals the present value
   (10.3.4) of `c̄ + τ̄ − y`;
2. by the Inada condition consumption is either positive at every date or zero at every date
   (`inada_forward`, `inada_backward`); in the first case the Euler equation at the interior
   `b̄_{t+1} > 0` and strict concavity make `c̄` constant (`euler_interior`), so in both cases `c̄`
   is constant (`nb_interior_constant`);
3. by (10.3.6) `b̂₀ = b₀`, `b̂` finances `c̄` under `τ̂` with `b̂ ≥ 0`, and every plan
feasible under
   `τ̂` has present value at most that of `c̄`, so `c̄` is optimal (`Utility.constant_optimal`).
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- At an optimum under no borrowing the budget binds at every date (`u` is strictly
increasing). -/
theorem nb_budget_binds (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    (t : ℕ) : c t + R⁻¹ * b (t + 1) = y t - τ t + b t := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  obtain ⟨⟨h0, hc0, hb, hnb⟩, hmax⟩ := hopt
  by_contra hne
  have hslack : 0 < y t - τ t + b t - (c t + R⁻¹ * b (t + 1)) := by
    have := hb t
    rcases this.lt_or_eq with h | h
    · linarith
    · exact absurd h hne
  set x := c t + (y t - τ t + b t - (c t + R⁻¹ * b (t + 1))) with hx
  have hfeas : NBFeasible R y τ b0 (Function.update c t x) b := by
    refine ⟨h0, fun s => ?_, fun s => ?_, hnb⟩
    · by_cases hs : s = t
      · subst hs
        simp only [Function.update_self]
        linarith [hc0 s]
      · rw [Function.update_of_ne hs]
        exact hc0 s
    · by_cases hs : s = t
      · subst hs
        simp only [Function.update_self, hx]
        linarith
      · rw [Function.update_of_ne hs]
        exact hb s
  have hcs := (nb_pv_le hR hy hτ ⟨h0, hc0, hb, hnb⟩).1
  rw [hRβ] at hcs
  have hf := U.summable_utility hβ0.le hβ1 hc0 hcs
  have hlt := U.lifetime_update_lt hβ0 hf (hc0 t) (by linarith : c t < x)
  exact absurd (hmax _ _ hfeas) (not_le.2 hlt)

/-- Along an optimal no-borrowing plan with `b_{t+1} > 0` for every `t`, consumption is constant
(the Inada condition, the interior Euler equation and strict concavity). -/
theorem nb_interior_constant (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    (hpos : ∀ t, 0 < b (t + 1)) : ∀ t, c t = c 0 := by
  rcases (hopt.1.2.1 0).lt_or_eq with h0 | h0
  · -- consumption is positive at every date
    have hall : ∀ t, 0 < c t := by
      intro t
      induction t with
      | zero => exact h0
      | succ t ih => exact inada_forward U hβ0 hβ1 hβR hy hτ hopt ih
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have he := euler_interior U hβ0 hβ1 hβR hy hτ hopt (hall t) (hall (t + 1)) (hpos t)
      rw [hβR, one_mul] at he
      rw [← ih]
      exact (U.du_inj (hall t) (hall (t + 1)) he).symm
  · -- consumption is zero at every date
    have hback : ∀ t, 0 < c t → 0 < c 0 := by
      intro t
      induction t with
      | zero => exact id
      | succ t ih => exact fun h => ih (inada_backward U hβ0 hβ1 hβR hy hτ hopt (hpos t) h)
    intro t
    rw [← h0]
    rcases (hopt.1.2.1 t).lt_or_eq with ht | ht
    · exact absurd (hback t ht) (by rw [← h0]; exact lt_irrefl 0)
    · exact ht.symm

/-- **Proposition 2, corrected** (LS, p. 386). Consider an initial equilibrium under no borrowing
with consumption `c̄` and taxes `τ̄` in which `b̄_{t+1} > 0` for all `t` and the borrowing plan
satisfies the transversality condition (10.2.4). Let `τ̂` have the same present value as `τ̄`
(10.3.6) and satisfy `b̂_t = ∑ⱼ R^{-j}(c̄_{t+j} + τ̂_{t+j} − y_{t+j}) ≥ 0` for all `t`. Then `c̄`,
financed by `b̂`, is optimal under `τ̂` (and `b̂₀ = b₀`). -/
theorem proposition_2 (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τb τh c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτb : Summable fun s => R⁻¹ ^ s * τb s) (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (hopt : NBOptimal (U.lifetime β) R y τb b0 c b) (hpos : ∀ t, 0 < b (t + 1))
    (htvc : Tendsto (fun T => R⁻¹ ^ T * b T) atTop (𝓝 0))
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s)
    (hbh : ∀ t, 0 ≤ fwdPV R (fun s => c s + τh s - y s) t) :
    NBOptimal (U.lifetime β) R y τh b0 c (fwdPV R fun s => c s + τh s - y s) := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have hR0 : R ≠ 0 := hR.ne'
  have hcs := (nb_pv_le hR hy hτb hopt.1).1
  have hc0 := hopt.1.2.1
  -- step 1: `b₀` is the present value of `c̄ + τ̄ − y`
  have hab : Summable fun s => R⁻¹ ^ s * (c s + τb s - y s) := by
    simpa [mul_add, mul_sub] using (hcs.add hτb).sub hy
  have hah : Summable fun s => R⁻¹ ^ s * (c s + τh s - y s) := by
    simpa [mul_add, mul_sub] using (hcs.add hτh).sub hy
  have hb0 : b0 = fwdPV R (fun s => c s + τb s - y s) 0 := by
    rw [← hopt.1.1]
    exact eq_10_3_4 hR0 hab (nb_budget_binds U hβ0 hβ1 hβR hy hτb hopt) 0 (by simpa using htvc)
  have hsplit : ∀ τ : ℕ → ℝ, (Summable fun s => R⁻¹ ^ s * τ s) →
      fwdPV R (fun s => c s + τ s - y s) 0 =
        ∑' s, R⁻¹ ^ s * c s + ∑' s, R⁻¹ ^ s * τ s - ∑' s, R⁻¹ ^ s * y s := by
    intro τ hτ
    rw [fwdPV_zero, ← hcs.tsum_add hτ, ← (hcs.add hτ).tsum_sub hy]
    congr 1
    funext s
    ring
  have hb0h : fwdPV R (fun s => c s + τh s - y s) 0 = b0 := by
    rw [hb0, hsplit τh hτh, hsplit τb hτb, hpv]
  -- step 2: consumption is constant
  have hconst := nb_interior_constant U hβ0 hβ1 hβR hy hτb hopt hpos
  set κ := c 0 with hκ
  have hcfun : c = fun _ => κ := funext hconst
  -- feasibility of `(c̄, b̂)` under `τ̂`
  have hfeas : NBFeasible R y τh b0 c (fwdPV R fun s => c s + τh s - y s) := by
    refine ⟨hb0h, hc0, fun t => ?_, fun t => hbh (t + 1)⟩
    have := fwdPV_succ hR0 hah t
    linarith
  refine ⟨hfeas, fun c' b' h' => ?_⟩
  -- step 3: every competitor has present value at most that of `c̄`
  obtain ⟨hs', hpv'⟩ := nb_pv_le hR hy hτh h'
  have hpvc : ∑' s, R⁻¹ ^ s * c s = b0 + ∑' s, R⁻¹ ^ s * (y s - τh s) := by
    have h1 : ∑' s, R⁻¹ ^ s * (y s - τh s) = ∑' s, R⁻¹ ^ s * y s - ∑' s, R⁻¹ ^ s * τh s := by
      rw [← hy.tsum_sub hτh]
      congr 1
      funext s
      ring
    rw [h1, ← hb0h, hsplit τh hτh]
    ring
  have hle : ∑' s, β ^ s * c' s ≤ κ / (1 - β) := by
    have hk : ∑' s, R⁻¹ ^ s * c s = κ / (1 - β) := by
      rw [hcfun, hRβ, tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1, div_eq_inv_mul]
    rw [hRβ] at hpv' hpvc
    rw [hRβ] at hk
    linarith
  rw [hRβ] at hs'
  rcases (hc0 0).lt_or_eq with hκpos | hκzero
  · rw [hcfun]
    exact (U.constant_optimal hβ0 hβ1 hκpos h'.2.1 hs' hle).1
  · -- zero consumption: the only feasible plan consumes nothing
    rw [hκ, ← hκzero, zero_div] at hle
    have hnn : ∀ s, 0 ≤ β ^ s * c' s := fun s => mul_nonneg (pow_nonneg hβ0.le s) (h'.2.1 s)
    have hzero : ∑' s, β ^ s * c' s = 0 := le_antisymm hle (tsum_nonneg hnn)
    have hall : ∀ s, β ^ s * c' s = 0 := by
      have h0 := (hasSum_zero_iff_of_nonneg hnn).1 (hzero ▸ hs'.hasSum)
      exact fun s => congrFun h0 s
    have hc'0 : c' = c := by
      funext s
      have := hall s
      rw [hcfun]
      simp only
      rw [hκ, ← hκzero]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (pow_pos hβ0 s).ne'
      · exact h
    rw [hc'0]

/-- The tax change of `proposition_2_printed_false`: a transfer of `1/2` at `t = 0`. -/
noncomputable def cexTransfer (t : ℕ) : ℝ := if t = 0 then -(1 / 2) else 0

/-- **Proposition 2 as printed is false** (LS, p. 386). Take any utility, `y_t = 1`, `b₀ = 1` and
no taxes. The plan `c̄_t = 2 − β`, `b̄_t = 1` is optimal under no borrowing, with `b̄_{t+1} > 0`
for all `t` and the transversality condition. The tax change `τ̂ = cexTransfer` (a transfer of
`1/2` at `t = 0`) gives `b̂_t ≥ 0` for all `t`, as the printed statement requires, but `c̄`
is not an
equilibrium allocation under `τ̂`: the present-value condition (10.3.6) fails. -/
theorem proposition_2_printed_false (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) :
    NBOptimal (U.lifetime β) R (fun _ => 1) 0 1 (fun _ => 2 - β) (fun _ => 1) ∧
      (∀ t, (0 : ℝ) < (fun _ => (1 : ℝ)) (t + 1)) ∧
      Tendsto (fun T => R⁻¹ ^ T * (fun _ => (1 : ℝ)) T) atTop (𝓝 0) ∧
      (∀ t, 0 ≤ fwdPV R (fun s => (fun _ => 2 - β) s + cexTransfer s - (fun _ => (1 : ℝ)) s) t) ∧
      ∑' s, R⁻¹ ^ s * cexTransfer s ≠ ∑' s, R⁻¹ ^ s * (0 : ℕ → ℝ) s ∧
      ¬ ∃ b, NBOptimal (U.lifetime β) R (fun _ => 1) cexTransfer 1 (fun _ => 2 - β) b := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have hR0 : R ≠ 0 := hR.ne'
  have hg := summable_geometric_of_lt_one hβ0.le hβ1
  have hy : Summable fun s => R⁻¹ ^ s * (fun _ : ℕ => (1 : ℝ)) s := by
    rw [hRβ]
    simpa using hg
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hκ : 0 < 2 - β := by linarith
  have hfin : ∀ s ∉ Finset.range 1, R⁻¹ ^ s * cexTransfer s = 0 := by
    intro s hs
    rw [Finset.mem_range, not_lt] at hs
    simp [cexTransfer, show s ≠ 0 by omega]
  have hτh : Summable fun s => R⁻¹ ^ s * cexTransfer s := summable_of_ne_finset_zero hfin
  have hpvh : ∑' s, R⁻¹ ^ s * cexTransfer s = -(1 / 2) := by
    rw [tsum_eq_sum hfin]
    simp [cexTransfer]
  have hgeo : ∑' t, β ^ t * (1 : ℝ) = 1 / (1 - β) := by
    simp [tsum_geometric_of_lt_one hβ0.le hβ1]
  have hbud : ∀ t, (2 - β) + R⁻¹ * 1 ≤ 1 - (0 : ℕ → ℝ) t + 1 := by
    intro t
    rw [hRβ]
    norm_num
  refine ⟨⟨⟨rfl, fun _ => hκ.le, hbud, fun _ => zero_le_one⟩, fun c' b' h' => ?_⟩,
    fun _ => one_pos, ?_, fun t => ?_, ?_, ?_⟩
  · obtain ⟨hs, hpv'⟩ := nb_pv_le hR hy hτ h'
    rw [hRβ] at hs hpv'
    simp only [Pi.zero_apply, sub_zero] at hpv'
    rw [hgeo] at hpv'
    refine (U.constant_optimal hβ0 hβ1 hκ h'.2.1 hs (le_trans hpv' (le_of_eq ?_))).1
    have : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
    ring
  · simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hR.le)
      (by rw [hRβ]; exact hβ1)
  · -- `b̂_t = 1 + fwdPV(τ̂) t ≥ 1/2`
    have hconst : Summable fun s => R⁻¹ ^ s * (fun _ : ℕ => 1 - β) s := by
      rw [hRβ]
      simpa using hg.mul_right (1 - β)
    have heq : (fun s => (fun _ => 2 - β) s + cexTransfer s - (fun _ => (1 : ℝ)) s) =
        fun s => (fun _ : ℕ => 1 - β) s + cexTransfer s := by
      funext s
      simp only
      ring
    rw [heq, fwdPV_add hR0 hconst hτh]
    have h1 : fwdPV R (fun _ => 1 - β) t = 1 := by
      unfold fwdPV
      rw [hRβ, tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1]
      have : (1 : ℝ) - β ≠ 0 := by linarith
      field_simp
    have h2 : -(1 / 2) ≤ fwdPV R cexTransfer t := by
      unfold fwdPV
      have hfin' : ∀ j ∉ Finset.range 1, R⁻¹ ^ j * cexTransfer (t + j) = 0 := by
        intro j hj
        rw [Finset.mem_range, not_lt] at hj
        have htj : t + j ≠ 0 := by omega
        simp only [cexTransfer, htj, ↓reduceIte, mul_zero]
      rw [tsum_eq_sum hfin']
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero,
        cexTransfer]
      split_ifs <;> norm_num
    linarith
  · rw [hpvh]
    simp
  · rintro ⟨b, ⟨-, hmax⟩⟩
    -- a richer plan: consume the transfer at `t = 0`
    have hfeas : NBFeasible R (fun _ => 1) cexTransfer 1
        (Function.update (fun _ => 2 - β) 0 (2 - β + 1 / 2)) (fun _ => 1) := by
      refine ⟨rfl, fun s => ?_, fun s => ?_, fun _ => zero_le_one⟩
      · by_cases hs : s = 0
        · subst hs
          simp only [Function.update_self]
          linarith
        · rw [Function.update_of_ne hs]
          exact hκ.le
      · rw [hRβ]
        by_cases hs : s = 0
        · subst hs
          simp [cexTransfer]
          linarith
        · rw [Function.update_of_ne hs]
          norm_num [cexTransfer, hs]
    have hcs : Summable fun t => β ^ t * (fun _ : ℕ => 2 - β) t := by
      simpa using hg.mul_right (2 - β)
    have hf := U.summable_utility hβ0.le hβ1 (fun _ => hκ.le) hcs
    have hlt := U.lifetime_update_lt hβ0 hf (t := 0) hκ.le (by linarith : 2 - β < 2 - β + 1 / 2)
    exact absurd (hmax _ _ hfeas) (not_le.2 hlt)

end LS.RicardianEquivalence

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linked-generations interpretation

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.4, p. 387.

A one-period-lived agent born at `t` with bequest `b_t` maximises `u(c_t) + βV_{t+1}(b_{t+1})`
subject to (10.4.2) `c_t + R⁻¹ b_{t+1} ≤ y_t − τ_t + b_t` and `b_{t+1} ≥ 0`. We define the
dynasty's value `V_t(b)` as the supremum of lifetime utility over continuation plans from `t`
feasible under the no-borrowing constraint (bequests play the role of savings), and prove, for a
nonnegative net endowment `y − τ ≥ 0`:

* `eq_10_4_1`: `V_t` satisfies the recursion (10.4.1)–(10.4.2);
* `linked_generations_optimal`: along an optimal plan of the infinitely lived household with no
  borrowing, every generation's choice `(c_t, b_{t+1})` attains the maximum in (10.4.1), and the
  continuation from every date is optimal;
* `linked_generations_converse`: conversely, if every generation's choice attains the maximum in
  (10.4.1) and the bequests satisfy `βᵀ b_T → 0`, the dynasty's plan is optimal. Together these
  are the book's claim that "in consumption outcomes, this model is equivalent to the previous
  model with a no-borrowing constraint";
* `linked_generations_ricardian`: the restricted Ricardian proposition with an operative bequest
  motive `b_{t+1} > 0`, qualified as in the corrected Proposition 2.
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- The continuation plans of the generation born at `t` with bequest `bq`: plans indexed from
`0`, feasible under no borrowing for the endowment and taxes from date `t` on. -/
def DynastyFeasible (R : ℝ) (y τ : ℕ → ℝ) (t : ℕ) (bq : ℝ) (c b : ℕ → ℝ) : Prop :=
  NBFeasible R (fun s => y (t + s)) (fun s => τ (t + s)) bq c b

/-- The dynasty's value `V_t(b)`: the supremum of lifetime utility over continuation plans from
date `t` with bequest `b` (LS, p. 387). -/
noncomputable def dynastyValue (U : Utility) (β R : ℝ) (y τ : ℕ → ℝ) (t : ℕ) (bq : ℝ) : ℝ :=
  sSup {v | ∃ c b, DynastyFeasible R y τ t bq c b ∧ v = U.lifetime β c}

/-- The bound `K_t(b) = (u(1) − u'(1))/(1 − β) + u'(1)(b + ∑ βˢ(y_{t+s} − τ_{t+s}))` on lifetime
utility from date `t` with bequest `b`. -/
noncomputable def dynastyBound (U : Utility) (β : ℝ) (y τ : ℕ → ℝ) (t : ℕ) (bq : ℝ) : ℝ :=
  (U.u 1 - U.du 1) / (1 - β) + U.du 1 * (bq + ∑' s, β ^ s * (y (t + s) - τ (t + s)))

/-- Lifetime utility splits as `u(c₀) + β ∑ βˢ u(c_{s+1})`. -/
theorem lifetime_split (U : Utility) {β : ℝ} {c : ℕ → ℝ}
    (hs : Summable fun s => β ^ s * U.u (c s)) :
    U.lifetime β c = U.u (c 0) + β * U.lifetime β (fun s => c (s + 1)) := by
  unfold Utility.lifetime
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul]
  congr 1
  congr 1
  funext s
  ring

/-- Every continuation plan has summable discounted consumption and utility. -/
theorem dynasty_summable (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) {t : ℕ} {bq : ℝ} {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ t bq c b) :
    (Summable fun s => β ^ s * c s) ∧ (Summable fun s => β ^ s * U.u (c s)) ∧
      ∑' s, β ^ s * c s ≤ bq + ∑' s, β ^ s * (y (t + s) - τ (t + s)) := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  obtain ⟨hs, hpv⟩ := nb_pv_le hR (basic_summable_shift hR.ne' hy t)
    (basic_summable_shift hR.ne' hτ t) h
  rw [hRβ] at hs hpv
  exact ⟨hs, U.summable_utility hβ0.le hβ1 h.2.1 hs, hpv⟩

/-- Lifetime utility of any continuation plan from `t` with bequest `b` is at most `K_t(b)`. -/
theorem dynasty_le_bound (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) {t : ℕ} {bq : ℝ} {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ t bq c b) : U.lifetime β c ≤ dynastyBound U β y τ t bq := by
  obtain ⟨hs, hf, hpv⟩ := dynasty_summable U hβ0 hβ1 hβR hy hτ h
  have hgeo := summable_geometric_of_lt_one hβ0.le hβ1
  have hg : Summable fun s => β ^ s * (U.u 1 - U.du 1) + U.du 1 * (β ^ s * c s) :=
    (hgeo.mul_right _).add (hs.mul_left _)
  have hpt : ∀ s, β ^ s * U.u (c s) ≤ β ^ s * (U.u 1 - U.du 1) + U.du 1 * (β ^ s * c s) := by
    intro s
    have := (U.u_bounds (h.2.1 s)).2
    have := pow_pos hβ0 s
    nlinarith
  refine (hf.tsum_le_tsum hpt hg).trans ?_
  rw [(hgeo.mul_right _).tsum_add (hs.mul_left _), tsum_mul_right, tsum_mul_left,
    tsum_geometric_of_lt_one hβ0.le hβ1]
  unfold dynastyBound
  have hd := U.du_pos one_pos
  have := mul_le_mul_of_nonneg_left hpv hd.le
  rw [div_eq_inv_mul]
  linarith

/-- With a nonnegative net endowment and `b ≥ 0`, the generation can consume its resources
`y_t − τ_t + b` now and endowments thereafter: the set of continuation plans is nonempty. -/
theorem dynasty_nonempty {R : ℝ} {y τ : ℕ → ℝ} (he : ∀ s, 0 ≤ y s - τ s) (t : ℕ) {bq : ℝ}
    (hbq : 0 ≤ bq) :
    DynastyFeasible R y τ t bq (fun s => if s = 0 then y t - τ t + bq else y (t + s) - τ (t + s))
      (fun s => if s = 0 then bq else 0) := by
  refine ⟨by simp, fun s => ?_, fun s => ?_, fun s => by simp⟩
  · dsimp only
    split_ifs
    · linarith [he t]
    · exact he _
  · rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp
    · simp [Nat.pos_iff_ne_zero.1 h]

/-- The tail of a continuation plan from `t` is a continuation plan from `t + 1` with bequest
`b₁`. -/
theorem dynasty_tail {R : ℝ} {y τ : ℕ → ℝ} {t : ℕ} {bq : ℝ} {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ t bq c b) :
    DynastyFeasible R y τ (t + 1) (b 1) (fun s => c (s + 1)) (fun s => b (s + 1)) := by
  obtain ⟨-, hc0, hb, hnb⟩ := h
  refine ⟨rfl, fun s => hc0 _, fun s => ?_, fun s => hnb _⟩
  have := hb (s + 1)
  simp only [show t + (s + 1) = t + 1 + s by ring] at this
  exact this

/-- Concatenating a first-period choice with a continuation plan from `t + 1`. -/
theorem dynasty_cons (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) {t : ℕ} {bq c0 bq' : ℝ} (hc0 : 0 ≤ c0)
    (hbq' : 0 ≤ bq') (hbud : c0 + R⁻¹ * bq' ≤ y t - τ t + bq) {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ (t + 1) bq' c b) :
    DynastyFeasible R y τ t bq (fun s => if s = 0 then c0 else c (s - 1))
        (fun s => if s = 0 then bq else b (s - 1)) ∧
      U.lifetime β (fun s => if s = 0 then c0 else c (s - 1)) =
        U.u c0 + β * U.lifetime β c := by
  obtain ⟨h0, hc, hb, hnb⟩ := h
  have hfeas : DynastyFeasible R y τ t bq (fun s => if s = 0 then c0 else c (s - 1))
      (fun s => if s = 0 then bq else b (s - 1)) := by
    refine ⟨by simp, fun s => ?_, fun s => ?_, fun s => ?_⟩
    · dsimp only
      split_ifs
      · exact hc0
      · exact hc _
    · rcases Nat.eq_zero_or_pos s with hs | hs
      · subst hs
        simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, h0, add_zero]
        exact hbud
      · obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have := hb n
        simp only [show t + 1 + n = t + (n + 1) by ring] at this
        exact this
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos s with hs | hs
      · subst hs
        rw [h0]
        exact hbq'
      · obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
        exact hnb n
  refine ⟨hfeas, ?_⟩
  rw [lifetime_split U (dynasty_summable U hβ0 hβ1 hβR hy hτ hfeas).2.1]
  simp

/-- The plan-value set from `t` with bequest `b` is bounded above by `K_t(b)`. -/
theorem dynasty_bddAbove (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (t : ℕ) (bq : ℝ) :
    BddAbove {v | ∃ c b, DynastyFeasible R y τ t bq c b ∧ v = U.lifetime β c} := by
  refine ⟨dynastyBound U β y τ t bq, ?_⟩
  rintro v ⟨c, b, h, rfl⟩
  exact dynasty_le_bound U hβ0 hβ1 hβR hy hτ h

/-- `V_t(b) ≤ K_t(b)` for `b ≥ 0`. -/
theorem dynastyValue_le_bound (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (he : ∀ s, 0 ≤ y s - τ s) (t : ℕ) {bq : ℝ}
    (hbq : 0 ≤ bq) : dynastyValue U β R y τ t bq ≤ dynastyBound U β y τ t bq :=
  csSup_le ⟨_, _, _, dynasty_nonempty he t hbq, rfl⟩ fun _ ⟨_, _, hf, hv⟩ =>
    hv ▸ dynasty_le_bound U hβ0 hβ1 hβR hy hτ hf

/-- The right side of (10.4.1) is a bounded-above set. -/
theorem dynasty_rhs_bddAbove (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (he : ∀ s, 0 ≤ y s - τ s) (t : ℕ) {bq : ℝ}
    (hbq : 0 ≤ bq) :
    BddAbove {v | ∃ c bq', 0 ≤ c ∧ 0 ≤ bq' ∧ c + R⁻¹ * bq' ≤ y t - τ t + bq ∧
      v = U.u c + β * dynastyValue U β R y τ (t + 1) bq'} := by
  have hR := examples_R_pos hβ0 hβR
  have hW0 : 0 ≤ y t - τ t + bq := by linarith [he t]
  refine ⟨U.u (y t - τ t + bq) + β * dynastyBound U β y τ (t + 1) (R * (y t - τ t + bq)), ?_⟩
  rintro v ⟨c, bq', hc, hbq', hbud, rfl⟩
  have hcW : c ≤ y t - τ t + bq := by
    have := mul_nonneg (inv_nonneg.2 hR.le) hbq'
    linarith
  have hbW : bq' ≤ R * (y t - τ t + bq) := by
    have h1 : R⁻¹ * bq' ≤ y t - τ t + bq := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hR.le
    rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h2
  have hu := U.strictMono.monotoneOn (Set.mem_Ici.2 hc) (Set.mem_Ici.2 hW0) hcW
  have hV := dynastyValue_le_bound U hβ0 hβ1 hβR hy hτ he (t + 1) hbq'
  have hK : dynastyBound U β y τ (t + 1) bq' ≤
      dynastyBound U β y τ (t + 1) (R * (y t - τ t + bq)) := by
    unfold dynastyBound
    have := U.du_pos one_pos
    nlinarith
  nlinarith

/-- **The dynasty's recursion** (LS, (10.4.1)–(10.4.2), p. 387). With a nonnegative net endowment
and `b ≥ 0`, `V_t(b) = max {u(c) + βV_{t+1}(b') : c ≥ 0, b' ≥ 0, c + R⁻¹b' ≤ y_t − τ_t + b}`. -/
theorem eq_10_4_1 (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (he : ∀ s, 0 ≤ y s - τ s) (t : ℕ) {bq : ℝ} (hbq : 0 ≤ bq) :
    dynastyValue U β R y τ t bq = sSup {v | ∃ c bq', 0 ≤ c ∧ 0 ≤ bq' ∧
      c + R⁻¹ * bq' ≤ y t - τ t + bq ∧ v = U.u c + β * dynastyValue U β R y τ (t + 1) bq'} := by
  have hR := examples_R_pos hβ0 hβR
  -- the plan-value sets are nonempty and bounded above
  have hne : ∀ t' bq', 0 ≤ bq' →
      {v | ∃ c b, DynastyFeasible R y τ t' bq' c b ∧ v = U.lifetime β c}.Nonempty :=
    fun t' bq' h => ⟨_, _, _, dynasty_nonempty he t' h, rfl⟩
  have hbdd := dynasty_bddAbove U hβ0 hβ1 hβR hy hτ
  set W := y t - τ t + bq with hW
  have hW0 : 0 ≤ W := by linarith [he t]
  have hRne : {v | ∃ c bq', 0 ≤ c ∧ 0 ≤ bq' ∧ c + R⁻¹ * bq' ≤ W ∧
      v = U.u c + β * dynastyValue U β R y τ (t + 1) bq'}.Nonempty :=
    ⟨_, W, 0, hW0, le_rfl, by simp, rfl⟩
  have hRbdd := dynasty_rhs_bddAbove U hβ0 hβ1 hβR hy hτ he t hbq
  apply le_antisymm
  · -- `V_t(b) ≤` the right side: split any plan into its first period and its tail
    refine csSup_le (hne t bq hbq) ?_
    rintro v ⟨c, b, hf, rfl⟩
    have hsplit := lifetime_split U (dynasty_summable U hβ0 hβ1 hβR hy hτ hf).2.1
    have htail := dynasty_tail hf
    have hle1 : U.lifetime β (fun s => c (s + 1)) ≤ dynastyValue U β R y τ (t + 1) (b 1) :=
      le_csSup (hbdd _ _) ⟨_, _, htail, rfl⟩
    obtain ⟨h0, hc0, hbud, hnb⟩ := hf
    have hmem : U.u (c 0) + β * dynastyValue U β R y τ (t + 1) (b 1) ∈
        {v | ∃ c bq', 0 ≤ c ∧ 0 ≤ bq' ∧ c + R⁻¹ * bq' ≤ W ∧
          v = U.u c + β * dynastyValue U β R y τ (t + 1) bq'} := by
      refine ⟨c 0, b 1, hc0 0, hnb 0, ?_, rfl⟩
      have := hbud 0
      simp only [add_zero, h0] at this
      exact this
    rw [hsplit]
    exact le_trans (by nlinarith) (le_csSup hRbdd hmem)
  · -- the right side `≤ V_t(b)`: concatenate a first-period choice with any continuation
    refine csSup_le hRne ?_
    rintro v ⟨c0, bq', hc0, hbq', hbud, rfl⟩
    have hle : dynastyValue U β R y τ (t + 1) bq' ≤
        (dynastyValue U β R y τ t bq - U.u c0) / β := by
      refine csSup_le (hne (t + 1) bq' hbq') ?_
      rintro w ⟨c, b, hf, rfl⟩
      obtain ⟨hcons, hval⟩ := dynasty_cons U hβ0 hβ1 hβR hy hτ hc0 hbq' hbud hf
      have : U.lifetime β (fun s => if s = 0 then c0 else c (s - 1)) ≤
          dynastyValue U β R y τ t bq := le_csSup (hbdd t bq) ⟨_, _, hcons, rfl⟩
      rw [hval] at this
      rw [le_div_iff₀ hβ0]
      linarith
    rw [le_div_iff₀ hβ0] at hle
    linarith

/-- An optimal plan of the infinitely lived household from date `0` is a continuation plan from
date `0`. -/
theorem dynasty_shift {R : ℝ} {y τ c b : ℕ → ℝ} {b0 : ℝ} (h : NBFeasible R y τ b0 c b) (t : ℕ) :
    DynastyFeasible R y τ t (b t) (fun s => c (t + s)) (fun s => b (t + s)) := by
  obtain ⟨-, hc0, hb, hnb⟩ := h
  refine ⟨by simp, fun s => hc0 _, fun s => ?_, fun s => ?_⟩
  · have := hb (t + s)
    simp only [show t + s + 1 = t + (s + 1) by ring] at this
    exact this
  · have := hnb (t + s)
    simp only [show t + s + 1 = t + (s + 1) by ring] at this
    exact this

/-- **Linked generations, consumption outcomes** (LS, p. 387). Along an optimal no-borrowing plan
`(c, b)` with `b₀ ≥ 0` (and `y − τ ≥ 0`), every generation's choice `(c_t, b_{t+1})` attains the
maximum in (10.4.1): `V_t(b_t) = u(c_t) + βV_{t+1}(b_{t+1})`, and the continuation from every date
attains `V_t(b_t)`. -/
theorem linked_generations_optimal (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (he : ∀ s, 0 ≤ y s - τ s) (hb0 : 0 ≤ b0)
    (hopt : NBOptimal (U.lifetime β) R y τ b0 c b) (t : ℕ) :
    U.lifetime β (fun s => c (t + s)) = dynastyValue U β R y τ t (b t) ∧
      dynastyValue U β R y τ t (b t) =
        U.u (c t) + β * dynastyValue U β R y τ (t + 1) (b (t + 1)) := by
  have hbt : ∀ t, 0 ≤ b t := by
    intro t
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      rw [hopt.1.1]
      exact hb0
    · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
      exact hopt.1.2.2.2 n
  have hbdd := dynasty_bddAbove U hβ0 hβ1 hβR hy hτ
  -- the continuation from `t` attains `V_t(b_t)`, by induction on `t`
  have hstep : ∀ t, U.lifetime β (fun s => c (t + s)) = dynastyValue U β R y τ t (b t) →
      U.lifetime β (fun s => c (t + 1 + s)) = dynastyValue U β R y τ (t + 1) (b (t + 1)) ∧
        dynastyValue U β R y τ t (b t) =
          U.u (c t) + β * dynastyValue U β R y τ (t + 1) (b (t + 1)) := by
    intro t ht
    have hf := dynasty_shift hopt.1 t
    have hsplit := lifetime_split U (dynasty_summable U hβ0 hβ1 hβR hy hτ hf).2.1
    have hcongr : (fun s => c (t + (s + 1))) = fun s => c (t + 1 + s) := by
      funext s
      congr 1
      ring
    simp only [add_zero, hcongr] at hsplit
    have hle1 : U.lifetime β (fun s => c (t + 1 + s)) ≤
        dynastyValue U β R y τ (t + 1) (b (t + 1)) :=
      le_csSup (hbdd _ _) ⟨_, _, dynasty_shift hopt.1 (t + 1), rfl⟩
    have hbell := eq_10_4_1 U hβ0 hβ1 hβR hy hτ he t (hbt t)
    have hle2 : U.u (c t) + β * dynastyValue U β R y τ (t + 1) (b (t + 1)) ≤
        dynastyValue U β R y τ t (b t) := by
      rw [hbell]
      exact le_csSup (dynasty_rhs_bddAbove U hβ0 hβ1 hβR hy hτ he t (hbt t))
        ⟨c t, b (t + 1), hopt.1.2.1 t, hopt.1.2.2.2 t, hopt.1.2.2.1 t, rfl⟩
    constructor
    · by_contra hne
      have hlt := lt_of_le_of_ne hle1 hne
      have : U.lifetime β (fun s => c (t + s)) < dynastyValue U β R y τ t (b t) := by
        rw [hsplit]
        nlinarith
      exact absurd ht this.ne
    · apply le_antisymm _ hle2
      rw [← ht, hsplit]
      nlinarith
  have hall : ∀ t, U.lifetime β (fun s => c (t + s)) = dynastyValue U β R y τ t (b t) := by
    intro t
    induction t with
    | zero =>
      simp only [zero_add]
      apply le_antisymm
      · exact le_csSup (hbdd _ _) ⟨_, _, by simpa using dynasty_shift hopt.1 0, by simp⟩
      · refine csSup_le ⟨_, _, _, dynasty_nonempty he 0 (hbt 0), rfl⟩ ?_
        rintro v ⟨c', b', hf, rfl⟩
        have hf' : NBFeasible R y τ b0 c' b' := by
          have h0 := hopt.1.1
          simp only [DynastyFeasible, zero_add] at hf
          exact ⟨hf.1.trans h0, hf.2⟩
        exact hopt.2 c' b' hf'
    | succ t ih => exact (hstep t ih).1
  exact ⟨hall t, (hstep t (hall t)).2⟩

/-- Lifetime utility of any continuation plan is at least `u(0)/(1 − β)`. -/
theorem dynasty_ge_bound (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) {t : ℕ} {bq : ℝ} {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ t bq c b) : U.u 0 / (1 - β) ≤ U.lifetime β c := by
  have hf := (dynasty_summable U hβ0 hβ1 hβR hy hτ h).2.1
  have hgeo := summable_geometric_of_lt_one hβ0.le hβ1
  have hle : ∑' s, β ^ s * U.u 0 ≤ U.lifetime β c :=
    (hgeo.mul_right _).tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left
      (U.u_bounds (h.2.1 s)).1 (pow_nonneg hβ0.le s)) hf
  rwa [tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1, ← div_eq_inv_mul] at hle

/-- **Linked generations, converse** (LS, p. 387). If every generation's choice `(c_t, b_{t+1})`
of a feasible plan attains the maximum in (10.4.1), `V_t(b_t) = u(c_t) + βV_{t+1}(b_{t+1})`, and
bequests satisfy `βᵀ b_T → 0`, then the dynasty's plan is optimal for the infinitely lived
household under no borrowing. -/
theorem linked_generations_converse (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (he : ∀ s, 0 ≤ y s - τ s) (hb0 : 0 ≤ b0)
    (hfeas : NBFeasible R y τ b0 c b)
    (hbell : ∀ t, dynastyValue U β R y τ t (b t) =
      U.u (c t) + β * dynastyValue U β R y τ (t + 1) (b (t + 1)))
    (htvc : Tendsto (fun T => β ^ T * b T) atTop (𝓝 0)) :
    NBOptimal (U.lifetime β) R y τ b0 c b := by
  have hRβ := examples_inv hβR
  have hbt : ∀ t, 0 ≤ b t := by
    intro t
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      rw [hfeas.1]
      exact hb0
    · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
      exact hfeas.2.2.2 n
  set V := fun t => dynastyValue U β R y τ t (b t) with hV
  -- iterate the recursion
  have hiter : ∀ T, V 0 = ∑ t ∈ Finset.range T, β ^ t * U.u (c t) + β ^ T * V T := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [ih, Finset.sum_range_succ]
      simp only [hV]
      rw [hbell T, pow_succ]
      ring
  -- bounds on `V_T(b_T)`
  have hlow : ∀ T, U.u 0 / (1 - β) ≤ V T := fun T =>
    (dynasty_ge_bound U hβ0 hβ1 hβR hy hτ (dynasty_nonempty he T (hbt T))).trans
      (le_csSup (dynasty_bddAbove U hβ0 hβ1 hβR hy hτ T (b T)) ⟨_, _,
        dynasty_nonempty he T (hbt T), rfl⟩)
  have hupp : ∀ T, V T ≤ dynastyBound U β y τ T (b T) := fun T =>
    dynastyValue_le_bound U hβ0 hβ1 hβR hy hτ he T (hbt T)
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have hes : Summable fun s => β ^ s * (y s - τ s) := by
    have := (hy.sub hτ)
    rw [hRβ] at this
    simpa [mul_sub] using this
  have htail : Tendsto (fun T => β ^ T * ∑' s, β ^ s * (y (T + s) - τ (T + s))) atTop (𝓝 0) := by
    refine (tendsto_sum_nat_add fun s => β ^ s * (y s - τ s)).congr fun T => ?_
    rw [← tsum_mul_left]
    congr 1
    funext s
    rw [add_comm s T, pow_add]
    ring
  have hlowT : Tendsto (fun T => β ^ T * (U.u 0 / (1 - β))) atTop (𝓝 0) := by
    simpa using hgeo.mul_const (U.u 0 / (1 - β))
  have huppT : Tendsto (fun T => β ^ T * dynastyBound U β y τ T (b T)) atTop (𝓝 0) := by
    have h := ((hgeo.mul_const ((U.u 1 - U.du 1) / (1 - β))).add
      ((htvc.add htail).const_mul (U.du 1)))
    simp only [zero_mul, add_zero, mul_zero] at h
    refine h.congr fun T => ?_
    unfold dynastyBound
    ring
  have hVT : Tendsto (fun T => β ^ T * V T) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlowT huppT
      (fun T => mul_le_mul_of_nonneg_left (hlow T) (pow_nonneg hβ0.le T))
      (fun T => mul_le_mul_of_nonneg_left (hupp T) (pow_nonneg hβ0.le T))
  -- the plan attains `V_0(b₀)`
  have hf0 : DynastyFeasible R y τ 0 b0 c b := by
    simpa [DynastyFeasible] using hfeas
  have hfs := (dynasty_summable U hβ0 hβ1 hβR hy hτ hf0).2.1
  have hlim : Tendsto (fun T => ∑ t ∈ Finset.range T, β ^ t * U.u (c t)) atTop (𝓝 (V 0)) := by
    have h := (tendsto_const_nhds (x := V 0)).sub hVT
    rw [sub_zero] at h
    refine h.congr fun T => ?_
    rw [hiter T]
    ring
  have hval : U.lifetime β c = V 0 := tendsto_nhds_unique hfs.hasSum.tendsto_sum_nat hlim
  refine ⟨hfeas, fun c' b' h' => ?_⟩
  have h0' : DynastyFeasible R y τ 0 (b 0) c' b' := by
    rw [hfeas.1]
    simpa [DynastyFeasible] using h'
  rw [hval]
  exact le_csSup (dynasty_bddAbove U hβ0 hβ1 hβR hy hτ 0 (b 0)) ⟨_, _, h0', rfl⟩

/-- **Restricted Ricardian equivalence with an operative bequest motive** (LS, p. 387). Under the
hypotheses of the corrected Proposition 2 (bequests `b̄_{t+1} > 0` at every date in the initial
equilibrium, (10.2.4), (10.3.6), and `b̂_t ≥ 0`), with nonnegative net endowments under the new
taxes and `b₀ ≥ 0`, each generation's choice `(c̄_t, b̂_{t+1})` solves its problem
(10.4.1)–(10.4.2) under the new taxes. -/
theorem linked_generations_ricardian (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τb τh c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτb : Summable fun s => R⁻¹ ^ s * τb s) (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (heh : ∀ s, 0 ≤ y s - τh s) (hb0 : 0 ≤ b0)
    (hopt : NBOptimal (U.lifetime β) R y τb b0 c b) (hpos : ∀ t, 0 < b (t + 1))
    (htvc : Tendsto (fun T => R⁻¹ ^ T * b T) atTop (𝓝 0))
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s)
    (hbh : ∀ t, 0 ≤ fwdPV R (fun s => c s + τh s - y s) t) (t : ℕ) :
    dynastyValue U β R y τh t (fwdPV R (fun s => c s + τh s - y s) t) =
      U.u (c t) + β * dynastyValue U β R y τh (t + 1) (fwdPV R (fun s => c s + τh s - y s) (t + 1))
    := (linked_generations_optimal U hβ0 hβ1 hβR hy hτh heh hb0
      (proposition_2 U hβ0 hβ1 hβR hy hτb hτh hopt hpos htvc hpv hbh) t).2

end LS.RicardianEquivalence

set_option linter.style.longLine false
#print axioms LS.RicardianEquivalence.fwdPV
#print axioms LS.RicardianEquivalence.natDebtLimit
#print axioms LS.RicardianEquivalence.basic_summable_shift
#print axioms LS.RicardianEquivalence.fwdPV_zero
#print axioms LS.RicardianEquivalence.fwdPV_add
#print axioms LS.RicardianEquivalence.fwdPV_sub
#print axioms LS.RicardianEquivalence.fwdPV_nonneg
#print axioms LS.RicardianEquivalence.fwdPV_succ
#print axioms LS.RicardianEquivalence.fwdPV_scaled
#print axioms LS.RicardianEquivalence.fwdPV_tvc
#print axioms LS.RicardianEquivalence.basic_iterate_eq
#print axioms LS.RicardianEquivalence.forward_solution
#print axioms LS.RicardianEquivalence.partial_le
#print axioms LS.RicardianEquivalence.forward_le
#print axioms LS.RicardianEquivalence.eq_10_2_3
#print axioms LS.RicardianEquivalence.natDebtLimit_budget
#print axioms LS.RicardianEquivalence.footnote_2
#print axioms LS.RicardianEquivalence.natDebtLimit_nonpos
#print axioms LS.RicardianEquivalence.eq_10_3_4
#print axioms LS.RicardianEquivalence.GovBudget
#print axioms LS.RicardianEquivalence.eq_10_3_2
#print axioms LS.RicardianEquivalence.eq_10_3_2_converse
#print axioms LS.RicardianEquivalence.govBudget_ponzi
#print axioms LS.RicardianEquivalence.footnote_6_backward
#print axioms LS.RicardianEquivalence.footnote_6_difference
#print axioms LS.RicardianEquivalence.footnote_6_tvc
#print axioms LS.RicardianEquivalence.NatFeasible
#print axioms LS.RicardianEquivalence.natural_partial_le
#print axioms LS.RicardianEquivalence.natural_pv_split
#print axioms LS.RicardianEquivalence.adjustedAssets
#print axioms LS.RicardianEquivalence.natFeasible_of_pv
#print axioms LS.RicardianEquivalence.natFeasible_iff
#print axioms LS.RicardianEquivalence.natConsSet_eq
#print axioms LS.RicardianEquivalence.NatOptimal
#print axioms LS.RicardianEquivalence.GovFeasible
#print axioms LS.RicardianEquivalence.NatEquilibrium
#print axioms LS.RicardianEquivalence.proposition_1
#print axioms LS.RicardianEquivalence.proposition_1_tvc
#print axioms LS.RicardianEquivalence.Utility
#print axioms LS.RicardianEquivalence.Utility.mk
#print axioms LS.RicardianEquivalence.Utility.u
#print axioms LS.RicardianEquivalence.Utility.du
#print axioms LS.RicardianEquivalence.Utility.strictMono
#print axioms LS.RicardianEquivalence.Utility.strictConcave
#print axioms LS.RicardianEquivalence.Utility.hasDeriv
#print axioms LS.RicardianEquivalence.Utility.inada
#print axioms LS.RicardianEquivalence.sqrtUtility
#print axioms LS.RicardianEquivalence.Utility.tangent
#print axioms LS.RicardianEquivalence.Utility.tangent_strict
#print axioms LS.RicardianEquivalence.Utility.du_pos
#print axioms LS.RicardianEquivalence.Utility.du_strictAnti
#print axioms LS.RicardianEquivalence.Utility.du_anti
#print axioms LS.RicardianEquivalence.Utility.du_inj
#print axioms LS.RicardianEquivalence.Utility.u_bounds
#print axioms LS.RicardianEquivalence.Utility.lifetime
#print axioms LS.RicardianEquivalence.Utility.summable_utility
#print axioms LS.RicardianEquivalence.Utility.lifetime_const
#print axioms LS.RicardianEquivalence.Utility.lifetime_update
#print axioms LS.RicardianEquivalence.Utility.lifetime_update_lt
#print axioms LS.RicardianEquivalence.Utility.constant_optimal
#print axioms LS.RicardianEquivalence.NBFeasible
#print axioms LS.RicardianEquivalence.NBOptimal
#print axioms LS.RicardianEquivalence.nb_pv_le
#print axioms LS.RicardianEquivalence.nbFeasible_natFeasible
#print axioms LS.RicardianEquivalence.kkt_sufficient
#print axioms LS.RicardianEquivalence.eq_10_2_6_consequences
#print axioms LS.RicardianEquivalence.perturbC
#print axioms LS.RicardianEquivalence.perturbB
#print axioms LS.RicardianEquivalence.perturb_feasible
#print axioms LS.RicardianEquivalence.perturb_lifetime
#print axioms LS.RicardianEquivalence.perturb_le
#print axioms LS.RicardianEquivalence.perturb_hasDerivAt
#print axioms LS.RicardianEquivalence.eq_10_2_6a_necessary
#print axioms LS.RicardianEquivalence.euler_interior
#print axioms LS.RicardianEquivalence.eq_10_2_6b_necessary
#print axioms LS.RicardianEquivalence.inada_forward
#print axioms LS.RicardianEquivalence.inada_backward
#print axioms LS.RicardianEquivalence.multiplier
#print axioms LS.RicardianEquivalence.examples_alt_hasSum
#print axioms LS.RicardianEquivalence.examples_inv
#print axioms LS.RicardianEquivalence.examples_R_pos
#print axioms LS.RicardianEquivalence.ex1y
#print axioms LS.RicardianEquivalence.ex1b
#print axioms LS.RicardianEquivalence.example_1_pv
#print axioms LS.RicardianEquivalence.example_1
#print axioms LS.RicardianEquivalence.example_1_unconstrained
#print axioms LS.RicardianEquivalence.ex2y
#print axioms LS.RicardianEquivalence.ex2c
#print axioms LS.RicardianEquivalence.ex2b
#print axioms LS.RicardianEquivalence.example_2
#print axioms LS.RicardianEquivalence.example_2_constrained
#print axioms LS.RicardianEquivalence.example_3_lam_beta
#print axioms LS.RicardianEquivalence.example_3
#print axioms LS.RicardianEquivalence.ex4c
#print axioms LS.RicardianEquivalence.ex4b
#print axioms LS.RicardianEquivalence.example_4_pv
#print axioms LS.RicardianEquivalence.example_4_natDebtLimit
#print axioms LS.RicardianEquivalence.examples_lam_summable
#print axioms LS.RicardianEquivalence.eq_10_2_7
#print axioms LS.RicardianEquivalence.example_4
#print axioms LS.RicardianEquivalence.example_4_debt
#print axioms LS.RicardianEquivalence.example_5
#print axioms LS.RicardianEquivalence.cexTax
#print axioms LS.RicardianEquivalence.prop_1_fails_no_borrowing
#print axioms LS.RicardianEquivalence.nb_budget_binds
#print axioms LS.RicardianEquivalence.nb_interior_constant
#print axioms LS.RicardianEquivalence.proposition_2
#print axioms LS.RicardianEquivalence.cexTransfer
#print axioms LS.RicardianEquivalence.proposition_2_printed_false
#print axioms LS.RicardianEquivalence.DynastyFeasible
#print axioms LS.RicardianEquivalence.dynastyValue
#print axioms LS.RicardianEquivalence.dynastyBound
#print axioms LS.RicardianEquivalence.lifetime_split
#print axioms LS.RicardianEquivalence.dynasty_summable
#print axioms LS.RicardianEquivalence.dynasty_le_bound
#print axioms LS.RicardianEquivalence.dynasty_nonempty
#print axioms LS.RicardianEquivalence.dynasty_tail
#print axioms LS.RicardianEquivalence.dynasty_cons
#print axioms LS.RicardianEquivalence.dynasty_bddAbove
#print axioms LS.RicardianEquivalence.dynastyValue_le_bound
#print axioms LS.RicardianEquivalence.dynasty_rhs_bddAbove
#print axioms LS.RicardianEquivalence.eq_10_4_1
#print axioms LS.RicardianEquivalence.dynasty_shift
#print axioms LS.RicardianEquivalence.linked_generations_optimal
#print axioms LS.RicardianEquivalence.dynasty_ge_bound
#print axioms LS.RicardianEquivalence.linked_generations_converse
#print axioms LS.RicardianEquivalence.linked_generations_ricardian
