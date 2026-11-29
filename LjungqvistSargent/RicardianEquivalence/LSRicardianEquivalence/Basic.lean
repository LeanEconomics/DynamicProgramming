/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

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
