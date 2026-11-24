import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import HMWeightedResiduals.AdjustmentCosts
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import HMWeightedResiduals.Residuals
import HMWeightedResiduals.Bases
import HMDifferenceEquations.SampleMoments
import HMNonlinearEquations.Genetic
import NumericalMethods.NIInterpolation
import LimitTheorems.HarrisLLN
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The finite-horizon Ramsey model behind the extended path method

HM, §6.2.1, pp. 312–316. The farmer chooses `K_1, …, K_N` to maximise
`Σ_{s=0}^{N} βˢ u(f_s(K_s) − K_{s+1})` with `K_0` given and a FIXED terminal stock `K_{N+1}`.
The book's model (6.1)–(6.3) is the case `K_{T+1} = 0` with `u` CRRA (6.2a) and
`f(K) = (1 − δ)K + K^α` (6.2b); the infinite-horizon trick (p. 315) and the stochastic system
(6.7) replace the terminal value by the stationary stock `K̄` (6.4) and `f` by a time-varying
technology.

* `fh_euler_optimal`, `fh_euler_unique`: if `u` is strictly concave (tangent inequality) with
  positive marginal utility, every `f_s` is concave, and a path with positive consumption and
  positive capital satisfies the Euler equations `u'(C_s) = β u'(C_{s+1}) f_{s+1}'(K_{s+1})`,
  then it maximises the objective among all paths with positive consumption, and it is the only
  such maximiser; hence the Euler system has at most one solution. The proof is the
  tangent-plane/telescoping argument; it needs no Lagrange multipliers.
* `fh_crra_tangent_strict`, `fh_cd_tangent`: the instance (6.2) satisfies the hypotheses, for
  every `η > 0`, `η ≠ 1` (Bernoulli's inequality), and every `α ∈ (0, 1)`, `Z ≥ 0`, `δ ≤ 1`.
* `eq_6_3_unique`, `eq_6_7_unique`: the system (6.3) (terminal value `0`) and the extended
  path system (6.7) (terminal value `K̄`) each characterise the unique optimum.
* `eq_6_1b_iff`: the marginal-rate form (6.1b) of the Euler equation is (6.3).
* `eq_6_4`: the stationary stock (6.4) solves `1 = β f'(K̄)` and is its only positive solution.
* The starting vector `K_t = φR₀` (p. 313): `fh_initial_C0`, `fh_initial_CT` give `C_0, C_T > 0`
  but, for `1 ≤ t < T`, `C_t > 0` iff `δ(φR₀)^{1−α} < 1` (`fh_initial_Ct_iff`); the book's
  unconditional claim is false (`fh_initial_counterexample`).
* `fh_small_K0_C0_neg`, `fh_small_K0_CT_neg` (p. 315): for small `K₀` the starting values
  `K_t = K̄` give `C_0 < 0`, and `K_t = φR₀` with terminal `K̄` give `C_T < 0`.

The book does not claim existence of a solution of (6.3); neither do we. The turnpike property
(solutions with terminal value `K̄` approach the infinite-horizon saddle path as `T → ∞`) is
beyond the text and deferred.
-/

namespace HM.SimulationMethods

open Finset

/-! ### The finite-horizon problem with a fixed terminal stock -/

/-- Consumption along a capital path, `C_s = f_s(K_s) − K_{s+1}` (the resource constraint
(6.1a) with equality). -/
def fhCons (f : ℕ → ℝ → ℝ) (K : ℕ → ℝ) (s : ℕ) : ℝ := f s (K s) - K (s + 1)

/-- The objective `Σ_{s=0}^{N} βˢ u(C_s)` of (6.2a) (up to the additive constant). -/
noncomputable def fhObj (β : ℝ) (u : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (N : ℕ) (K : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range (N + 1), β ^ s * u (fhCons f K s)

/-- Telescoping step of the sufficiency argument: under the Euler equations and the tangent
inequalities for `f`, the first-order change of the objective is nonpositive. -/
theorem fh_first_order_le {β : ℝ} (hβ : 0 < β) {u' : ℝ → ℝ} {f f' : ℕ → ℝ → ℝ} {N : ℕ}
    {K Ks : ℕ → ℝ} (hu'0 : ∀ s ≤ N, 0 < u' (fhCons f Ks s))
    (hf : ∀ s, 1 ≤ s → s ≤ N → f s (K s) ≤ f s (Ks s) + f' s (Ks s) * (K s - Ks s))
    (h0 : K 0 = Ks 0) (hN : K (N + 1) = Ks (N + 1))
    (heul : ∀ s < N, u' (fhCons f Ks s) =
      β * u' (fhCons f Ks (s + 1)) * f' (s + 1) (Ks (s + 1))) :
    ∑ s ∈ range (N + 1), β ^ s * u' (fhCons f Ks s) * (fhCons f K s - fhCons f Ks s) ≤ 0 := by
  set d : ℕ → ℝ := fun s => K s - Ks s with hd
  set g : ℕ → ℝ := fun s => β ^ s * u' (fhCons f Ks s) with hg
  have hgpos : ∀ s ≤ N, 0 < g s := fun s hs => mul_pos (pow_pos hβ s) (hu'0 s hs)
  have hterm : ∀ s ∈ range (N + 1), g s * (fhCons f K s - fhCons f Ks s) ≤
      g s * (f' s (Ks s) * d s) - g s * d (s + 1) := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hle : f s (K s) - f s (Ks s) ≤ f' s (Ks s) * d s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp [hd, h0]
      · have := hf s h hsN; simp only [hd]; linarith
    have := mul_le_mul_of_nonneg_left hle (hgpos s hsN).le
    simp only [fhCons, hd] at this ⊢
    nlinarith [this]
  calc ∑ s ∈ range (N + 1), β ^ s * u' (fhCons f Ks s) * (fhCons f K s - fhCons f Ks s)
      = ∑ s ∈ range (N + 1), g s * (fhCons f K s - fhCons f Ks s) := by
        refine sum_congr rfl fun s _ => ?_; simp only [hg]
    _ ≤ ∑ s ∈ range (N + 1), (g s * (f' s (Ks s) * d s) - g s * d (s + 1)) := sum_le_sum hterm
    _ = 0 := by
      rw [sum_sub_distrib, sum_range_succ', sum_range_succ]
      have hd0 : d 0 = 0 := by simp [hd, h0]
      have hdN : d (N + 1) = 0 := by simp [hd, hN]
      rw [hd0, hdN, mul_zero, mul_zero, mul_zero, add_zero, add_zero, ← sum_sub_distrib]
      refine sum_eq_zero fun s hs => ?_
      have hs' := mem_range.mp hs
      simp only [hg]
      rw [heul s hs', pow_succ]
      ring

/-- **Sufficiency of the Euler equations** (HM, §6.2.1, pp. 312–313; the concavity argument
behind "(6.3) determines the optimal path"). Let `u` satisfy the tangent inequality
`u(y) ≤ u(x) + u'(x)(y − x)` (`x, y > 0`) with `u' > 0`, and every `f_s` the tangent inequality
on `[0, ∞)`. If `K*` has positive consumption, positive capital `K*_s` (`1 ≤ s ≤ N`), the given
`K*_0` and terminal `K*_{N+1}`, and satisfies the Euler equations
`u'(C*_s) = β u'(C*_{s+1}) f'_{s+1}(K*_{s+1})`, `s < N`, then every path `K` with the same end
points, nonnegative capital and positive consumption has `W(K) ≤ W(K*)`. -/
theorem fh_euler_optimal {β : ℝ} (hβ : 0 < β) {u u' : ℝ → ℝ} {f f' : ℕ → ℝ → ℝ} {N : ℕ}
    (hu : ∀ x y, 0 < x → 0 < y → u y ≤ u x + u' x * (y - x)) (hu'0 : ∀ x, 0 < x → 0 < u' x)
    (hf : ∀ s x y, 0 < x → 0 ≤ y → f s y ≤ f s x + f' s x * (y - x))
    {Ks : ℕ → ℝ} (hCs : ∀ s ≤ N, 0 < fhCons f Ks s) (hKs : ∀ s, 1 ≤ s → s ≤ N → 0 < Ks s)
    (heul : ∀ s < N, u' (fhCons f Ks s) =
      β * u' (fhCons f Ks (s + 1)) * f' (s + 1) (Ks (s + 1)))
    {K : ℕ → ℝ} (h0 : K 0 = Ks 0) (hN : K (N + 1) = Ks (N + 1))
    (hC : ∀ s ≤ N, 0 < fhCons f K s) (hK : ∀ s, 1 ≤ s → s ≤ N → 0 ≤ K s) :
    fhObj β u f N K ≤ fhObj β u f N Ks := by
  have h1 := fh_first_order_le hβ (fun s hs => hu'0 _ (hCs s hs))
    (fun s h1 h2 => hf s _ _ (hKs s h1 h2) (hK s h1 h2)) h0 hN heul
  have h2 : ∑ s ∈ range (N + 1), β ^ s * u (fhCons f K s) ≤
      ∑ s ∈ range (N + 1), (β ^ s * u (fhCons f Ks s) +
        β ^ s * u' (fhCons f Ks s) * (fhCons f K s - fhCons f Ks s)) := by
    refine sum_le_sum fun s hs => ?_
    have hsN := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have := mul_le_mul_of_nonneg_left (hu _ _ (hCs s hsN) (hC s hsN)) (pow_pos hβ s).le
    linarith
  rw [sum_add_distrib] at h2
  unfold fhObj
  linarith

/-- **Uniqueness of the optimal path** (HM, §6.2.1, pp. 312–313). Under the hypotheses of
`fh_euler_optimal`, with the STRICT tangent inequality for `u`, any path with the same end
points, nonnegative capital, positive consumption and `W(K) = W(K*)` coincides with `K*` on
`0, …, N + 1`. -/
theorem fh_euler_unique {β : ℝ} (hβ : 0 < β) {u u' : ℝ → ℝ} {f f' : ℕ → ℝ → ℝ} {N : ℕ}
    (hus : ∀ x y, 0 < x → 0 < y → y ≠ x → u y < u x + u' x * (y - x))
    (hu'0 : ∀ x, 0 < x → 0 < u' x)
    (hf : ∀ s x y, 0 < x → 0 ≤ y → f s y ≤ f s x + f' s x * (y - x))
    {Ks : ℕ → ℝ} (hCs : ∀ s ≤ N, 0 < fhCons f Ks s) (hKs : ∀ s, 1 ≤ s → s ≤ N → 0 < Ks s)
    (heul : ∀ s < N, u' (fhCons f Ks s) =
      β * u' (fhCons f Ks (s + 1)) * f' (s + 1) (Ks (s + 1)))
    {K : ℕ → ℝ} (h0 : K 0 = Ks 0) (hN : K (N + 1) = Ks (N + 1))
    (hC : ∀ s ≤ N, 0 < fhCons f K s) (hK : ∀ s, 1 ≤ s → s ≤ N → 0 ≤ K s)
    (heq : fhObj β u f N K = fhObj β u f N Ks) : ∀ s ≤ N + 1, K s = Ks s := by
  have h1 := fh_first_order_le hβ (fun s hs => hu'0 _ (hCs s hs))
    (fun s h1 h2 => hf s _ _ (hKs s h1 h2) (hK s h1 h2)) h0 hN heul
  set a : ℕ → ℝ := fun s => β ^ s * u' (fhCons f Ks s) * (fhCons f K s - fhCons f Ks s) -
    (β ^ s * u (fhCons f K s) - β ^ s * u (fhCons f Ks s)) with ha
  have hu : ∀ x y, 0 < x → 0 < y → u y ≤ u x + u' x * (y - x) := fun x y hx hy => by
    rcases eq_or_ne y x with h | h
    · subst h; simp
    · exact (hus x y hx hy h).le
  have ha0 : ∀ s ∈ range (N + 1), 0 ≤ a s := fun s hs => by
    have hsN := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have := mul_le_mul_of_nonneg_left (hu _ _ (hCs s hsN) (hC s hsN)) (pow_pos hβ s).le
    simp only [ha]; nlinarith [this]
  have hsum : ∑ s ∈ range (N + 1), a s ≤ 0 := by
    simp only [ha, sum_sub_distrib]
    unfold fhObj at heq
    linarith
  have hall : ∀ s ∈ range (N + 1), a s = 0 :=
    (sum_eq_zero_iff_of_nonneg ha0).mp (le_antisymm hsum (sum_nonneg ha0))
  have hc : ∀ s ≤ N, fhCons f K s = fhCons f Ks s := fun s hs => by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (hus _ _ (hCs s hs) (hC s hs) hne) (pow_pos hβ s)
    have := hall s (mem_range.mpr (Nat.lt_succ_of_le hs))
    simp only [ha] at this
    nlinarith [this]
  intro s hs
  induction s with
  | zero => exact h0
  | succ n ih =>
    have hn : n ≤ N := Nat.le_of_succ_le_succ hs
    have := hc n hn
    simp only [fhCons, ih (Nat.le_succ_of_le hn)] at this
    linarith

/-! ### The instance (6.2): CRRA utility and Cobb–Douglas technology -/

/-- HM, (6.2a), p. 313: the CRRA period utility `u(C) = (C^{1−η} − 1)/(1 − η)`. -/
noncomputable def crraU (η C : ℝ) : ℝ := (C ^ (1 - η) - 1) / (1 - η)

/-- Marginal utility of (6.2a): `u'(C) = C^{−η}`. -/
noncomputable def crraU' (η C : ℝ) : ℝ := C ^ (-η)

/-- HM, (6.2b), p. 313, with a TFP level `Z` (the stochastic version (6.5), (6.7a)):
`f(K) = (1 − δ)K + Z K^α`. -/
noncomputable def cdF (α δ Z K : ℝ) : ℝ := (1 - δ) * K + Z * K ^ α

/-- The derivative `f'(K) = 1 − δ + αZK^{α−1}` of (6.2b). -/
noncomputable def cdF' (α δ Z K : ℝ) : ℝ := 1 - δ + α * Z * K ^ (α - 1)

/-- The derivative of the CRRA utility (6.2a) is `C^{−η}` (for `η ≠ 1`, `C > 0`). -/
theorem fh_crra_hasDerivAt {η C : ℝ} (hη1 : η ≠ 1) (hC : 0 < C) :
    HasDerivAt (crraU η) (crraU' η C) C := by
  have h1 : (1 - η) ≠ 0 := sub_ne_zero.mpr (Ne.symm hη1)
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).sub_const 1).div_const
    (1 - η)
  convert h using 1
  · funext x; rfl
  · unfold crraU'
    rw [show (1 - η - 1) = -η by ring]
    field_simp

/-- The derivative of the technology (6.2b) is `1 − δ + αZK^{α−1}` (for `K > 0`). -/
theorem fh_cd_hasDerivAt {α δ Z K : ℝ} (hK : 0 < K) :
    HasDerivAt (cdF α δ Z) (cdF' α δ Z K) K := by
  have h := ((hasDerivAt_id K).const_mul (1 - δ)).add
    ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul Z)
  convert h using 1
  · funext x; simp [cdF]
  · simp only [cdF', mul_one]; ring

/-- Bernoulli-type inequality used for (6.2a): for `t > 0`, `t ≠ 1`, `p < 1`, `p ≠ 0`,
`(t^p − 1)/p < t − 1`. -/
theorem fh_bernoulli {p t : ℝ} (hp0 : p ≠ 0) (hp1 : p < 1) (ht : 0 < t) (ht1 : t ≠ 1) :
    (t ^ p - 1) / p < t - 1 := by
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · -- `p < 0`: Bernoulli with exponent `q = 1 − p > 1` at `1/t`
    have hs : (-1 : ℝ) ≤ t⁻¹ - 1 := by have := inv_pos.mpr ht; linarith
    have hs' : t⁻¹ - 1 ≠ 0 := by
      intro h; apply ht1; have : t⁻¹ = 1 := by linarith
      exact inv_eq_one.mp this
    have hb := one_add_mul_self_lt_rpow_one_add hs hs' (p := 1 - p) (by linarith)
    rw [add_sub_cancel, Real.inv_rpow ht.le] at hb
    have hq : t ^ (1 - p) * t ^ p = t := by
      rw [← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
    have htq : 0 < t ^ (1 - p) := Real.rpow_pos_of_pos ht _
    have hkey : 1 + p * (t - 1) < t ^ p := by
      have h4 : (1 + (1 - p) * (t⁻¹ - 1)) * t < (t ^ (1 - p))⁻¹ * t :=
        mul_lt_mul_of_pos_right hb ht
      have e1 : (1 + (1 - p) * (t⁻¹ - 1)) * t = 1 + p * (t - 1) := by field_simp; ring
      have e2 : (t ^ (1 - p))⁻¹ * t = t ^ p := by
        rw [eq_comm, eq_inv_mul_iff_mul_eq₀ htq.ne', hq]
      rwa [e1, e2] at h4
    rw [div_lt_iff_of_neg hneg]
    linarith
  · have hs : (-1 : ℝ) ≤ t - 1 := by linarith
    have hs' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    have hb := rpow_one_add_lt_one_add_mul_self hs hs' hpos hp1
    rw [add_sub_cancel] at hb
    rw [div_lt_iff₀ hpos]
    linarith

/-- **The CRRA utility (6.2a) is strictly concave** (HM, p. 313, `η > 0`): the strict tangent
inequality `u(y) < u(x) + x^{−η}(y − x)` for `x, y > 0`, `y ≠ x`, `η ≠ 1`. -/
theorem fh_crra_tangent_strict {η x y : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) (hx : 0 < x)
    (hy : 0 < y) (hxy : y ≠ x) : crraU η y < crraU η x + crraU' η x * (y - x) := by
  set p := 1 - η with hp
  have hp0 : p ≠ 0 := sub_ne_zero.mpr (Ne.symm hη1)
  have hp1 : p < 1 := by linarith
  have ht : 0 < y / x := div_pos hy hx
  have ht1 : y / x ≠ 1 := by
    intro h; apply hxy; field_simp at h; linarith
  have hb := fh_bernoulli hp0 hp1 ht ht1
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hyp : y ^ p = x ^ p * (y / x) ^ p := by
    rw [Real.div_rpow hy.le hx.le]; field_simp
  have hxe : x ^ (-η) = x ^ p / x := by
    rw [hp, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
    field_simp
  unfold crraU crraU'
  rw [hxe, ← hp]
  have key : (y ^ p - x ^ p) / p < x ^ p / x * (y - x) := by
    have e1 : (y ^ p - x ^ p) / p = x ^ p * (((y / x) ^ p - 1) / p) := by
      rw [hyp]; field_simp
    have e2 : x ^ p / x * (y - x) = x ^ p * (y / x - 1) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left hb hxp
  have e3 : (y ^ p - 1) / p = (x ^ p - 1) / p + (y ^ p - x ^ p) / p := by
    field_simp; ring
  rw [e3]
  linarith

/-- The CRRA marginal utility is positive. -/
theorem fh_crra_u'_pos {η x : ℝ} (hx : 0 < x) : 0 < crraU' η x := Real.rpow_pos_of_pos hx _

/-- **The technology (6.2b) is concave** (HM, p. 313, `α ∈ (0,1)`): the tangent inequality
`f(y) ≤ f(x) + f'(x)(y − x)` for `x > 0`, `y ≥ 0` (any `Z ≥ 0`, `δ`). -/
theorem fh_cd_tangent {α δ Z x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hZ : 0 ≤ Z) (hx : 0 < x)
    (hy : 0 ≤ y) : cdF α δ Z y ≤ cdF α δ Z x + cdF' α δ Z x * (y - x) := by
  unfold cdF cdF'
  have hxa : x ^ (α - 1) = x ^ α / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have hkey : y ^ α ≤ x ^ α + α * (x ^ α / x) * (y - x) := by
    rcases hy.lt_or_eq with hy' | hy'
    · have hs : (-1 : ℝ) ≤ y / x - 1 := by have := div_pos hy' hx; linarith
      have hb := rpow_one_add_le_one_add_mul_self hs hα0.le hα1.le
      rw [add_sub_cancel, Real.div_rpow hy'.le hx.le] at hb
      have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx α
      have := mul_le_mul_of_nonneg_left hb hxp.le
      have e1 : x ^ α * (y ^ α / x ^ α) = y ^ α := by field_simp
      have e2 : x ^ α * (1 + α * (y / x - 1)) = x ^ α + α * (x ^ α / x) * (y - x) := by
        field_simp
      linarith
    · subst hy'
      rw [Real.zero_rpow hα0.ne']
      have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx α
      have e : x ^ α + α * (x ^ α / x) * (0 - x) = (1 - α) * x ^ α := by field_simp; ring
      rw [e]; exact mul_nonneg (by linarith) hxp.le
  rw [hxa]
  nlinarith [mul_le_mul_of_nonneg_left hkey hZ]

/-- HM, (6.1b), p. 312: for `U = Σ βᵗ u(Cₜ)` the marginal-rate condition
`(∂U/∂Cₜ)/(∂U/∂C_{t+1}) = f'(K_{t+1})`, i.e. `βᵗ u'(Cₜ)/(β^{t+1} u'(C_{t+1})) = f'(K_{t+1})`, is
the Euler equation `u'(Cₜ) = β u'(C_{t+1}) f'(K_{t+1})` of (6.3). -/
theorem eq_6_1b_iff {β m m' fk : ℝ} (hβ : 0 < β) (hm' : 0 < m') (t : ℕ) :
    β ^ t * m / (β ^ (t + 1) * m') = fk ↔ m = β * m' * fk := by
  have hb : 0 < β ^ t := pow_pos hβ t
  rw [div_eq_iff (by positivity), pow_succ]
  constructor
  · intro h
    have : β ^ t * (m - β * m' * fk) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hb.ne'
    · linarith
  · intro h; rw [h]; ring

/-- **(6.3) characterises the unique optimum** (HM, (6.3), p. 313). In the model (6.1)–(6.2)
(`β ∈ (0,1)`, `η > 0`, `η ≠ 1`, `α ∈ (0,1)`, `δ ≤ 1`) let `K*` with `K*_0 = K₀`, `K*_{T+1} = 0`,
`K*_t > 0` (`1 ≤ t ≤ T`) and positive consumption solve
`0 = C_t^{−η} − β C_{t+1}^{−η}(1 − δ + αK_{t+1}^{α−1})`, `t = 0, …, T − 1`. Then `K*` maximises
`Σ_{t=0}^{T} βᵗ u(C_t)` among paths from `K₀` with `K_{T+1} = 0`, nonnegative capital and positive
consumption, and every other maximiser equals `K*`. -/
theorem eq_6_3_unique {α β δ η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hη0 : 0 < η)
    (hη1 : η ≠ 1) {T : ℕ} {Ks : ℕ → ℝ} (hT : Ks (T + 1) = 0)
    (hCs : ∀ t ≤ T, 0 < fhCons (fun _ => cdF α δ 1) Ks t) (hKs : ∀ t, 1 ≤ t → t ≤ T → 0 < Ks t)
    (h63 : ∀ t < T, 0 = (cdF α δ 1 (Ks t) - Ks (t + 1)) ^ (-η) -
      β * (cdF α δ 1 (Ks (t + 1)) - Ks (t + 2)) ^ (-η) * cdF' α δ 1 (Ks (t + 1)))
    {K : ℕ → ℝ} (h0 : K 0 = Ks 0) (hKT : K (T + 1) = 0)
    (hC : ∀ t ≤ T, 0 < fhCons (fun _ => cdF α δ 1) K t) (hK : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ K t) :
    fhObj β (crraU η) (fun _ => cdF α δ 1) T K ≤ fhObj β (crraU η) (fun _ => cdF α δ 1) T Ks ∧
    (fhObj β (crraU η) (fun _ => cdF α δ 1) T K =
      fhObj β (crraU η) (fun _ => cdF α δ 1) T Ks → ∀ t ≤ T + 1, K t = Ks t) := by
  have hus : ∀ x y, 0 < x → 0 < y → y ≠ x → crraU η y < crraU η x + crraU' η x * (y - x) :=
    fun x y hx hy h => fh_crra_tangent_strict hη0 hη1 hx hy h
  have hu : ∀ x y, 0 < x → 0 < y → crraU η y ≤ crraU η x + crraU' η x * (y - x) :=
    fun x y hx hy => by
      rcases eq_or_ne y x with h | h
      · subst h; simp
      · exact (hus x y hx hy h).le
  have hf : ∀ (s : ℕ) x y, 0 < x → 0 ≤ y →
      (fun _ => cdF α δ 1) s y ≤ (fun _ => cdF α δ 1) s x + (fun _ => cdF' α δ 1) s x * (y - x) :=
    fun _ x y hx hy => fh_cd_tangent hα0 hα1 zero_le_one hx hy
  have heul : ∀ s < T, crraU' η (fhCons (fun _ => cdF α δ 1) Ks s) =
      β * crraU' η (fhCons (fun _ => cdF α δ 1) Ks (s + 1)) *
        (fun _ => cdF' α δ 1) (s + 1) (Ks (s + 1)) := fun s hs => by
    have := h63 s hs
    simp only [crraU', fhCons]
    linarith
  have hN : K (T + 1) = Ks (T + 1) := by rw [hT, hKT]
  exact ⟨fh_euler_optimal hβ hu (fun x hx => fh_crra_u'_pos hx) hf hCs hKs heul h0 hN hC hK,
    fun he => fh_euler_unique hβ hus (fun x hx => fh_crra_u'_pos hx) hf hCs hKs heul h0 hN hC
      hK he⟩

/-- **The extended path system (6.7) characterises the unique optimum** (HM, (6.7a)–(6.7b),
p. 317, corrected; the deterministic case is p. 315). With TFP path `Z_s = e^{ρˢz_t}` (any
positive `Z_s`), terminal condition `K_{t+T} = K̄` (6.7b), and the Euler equations (6.7a) for
`s = 0, …, T − 2` (the `T − 1` equations which, with (6.7b), form the `T` equations in
`K_{t+1}, …, K_{t+T}`), a solution with positive consumption and capital is the unique maximiser
of `Σ_{s=0}^{T−1} βˢ u(C_{t+s})` given `K_t` and `K_{t+T} = K̄`. Here `T = N + 1`. -/
theorem eq_6_7_unique {α β δ η Kbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hη0 : 0 < η) (hη1 : η ≠ 1) {Z : ℕ → ℝ} (hZ : ∀ s, 0 ≤ Z s) {N : ℕ} {Ks : ℕ → ℝ}
    (h67b : Ks (N + 1) = Kbar)
    (hCs : ∀ s ≤ N, 0 < fhCons (fun s => cdF α δ (Z s)) Ks s)
    (hKs : ∀ s, 1 ≤ s → s ≤ N → 0 < Ks s)
    (h67a : ∀ s < N, 0 = (cdF α δ (Z s) (Ks s) - Ks (s + 1)) ^ (-η) -
      β * (cdF α δ (Z (s + 1)) (Ks (s + 1)) - Ks (s + 2)) ^ (-η) *
        cdF' α δ (Z (s + 1)) (Ks (s + 1)))
    {K : ℕ → ℝ} (h0 : K 0 = Ks 0) (hKN : K (N + 1) = Kbar)
    (hC : ∀ s ≤ N, 0 < fhCons (fun s => cdF α δ (Z s)) K s)
    (hK : ∀ s, 1 ≤ s → s ≤ N → 0 ≤ K s) :
    fhObj β (crraU η) (fun s => cdF α δ (Z s)) N K ≤
      fhObj β (crraU η) (fun s => cdF α δ (Z s)) N Ks ∧
    (fhObj β (crraU η) (fun s => cdF α δ (Z s)) N K =
      fhObj β (crraU η) (fun s => cdF α δ (Z s)) N Ks → ∀ s ≤ N + 1, K s = Ks s) := by
  have hus : ∀ x y, 0 < x → 0 < y → y ≠ x → crraU η y < crraU η x + crraU' η x * (y - x) :=
    fun x y hx hy h => fh_crra_tangent_strict hη0 hη1 hx hy h
  have hu : ∀ x y, 0 < x → 0 < y → crraU η y ≤ crraU η x + crraU' η x * (y - x) :=
    fun x y hx hy => by
      rcases eq_or_ne y x with h | h
      · subst h; simp
      · exact (hus x y hx hy h).le
  have hf : ∀ (s : ℕ) x y, 0 < x → 0 ≤ y → (fun s => cdF α δ (Z s)) s y ≤
      (fun s => cdF α δ (Z s)) s x + (fun s => cdF' α δ (Z s)) s x * (y - x) :=
    fun s x y hx hy => fh_cd_tangent hα0 hα1 (hZ s) hx hy
  have heul : ∀ s < N, crraU' η (fhCons (fun s => cdF α δ (Z s)) Ks s) =
      β * crraU' η (fhCons (fun s => cdF α δ (Z s)) Ks (s + 1)) *
        (fun s => cdF' α δ (Z s)) (s + 1) (Ks (s + 1)) := fun s hs => by
    have := h67a s hs
    simp only [crraU', fhCons]
    linarith
  have hN : K (N + 1) = Ks (N + 1) := by rw [h67b, hKN]
  exact ⟨fh_euler_optimal hβ hu (fun x hx => fh_crra_u'_pos hx) hf hCs hKs heul h0 hN hC hK,
    fun he => fh_euler_unique hβ hus (fun x hx => fh_crra_u'_pos hx) hf hCs hKs heul h0 hN hC
      hK he⟩

/-! ### The stationary capital stock (6.4) -/

/-- HM, (6.4), p. 315: the stationary capital stock `K̄ = ((1 − β(1 − δ))/(αβ))^{1/(α−1)}`. -/
noncomputable def kBar (α β δ : ℝ) : ℝ := ((1 - β * (1 - δ)) / (α * β)) ^ (1 / (α - 1))

/-- **HM, (6.4)**, p. 315: (6.1b) at constant consumption and capital, `1 = βf'(K̄)`, holds at
`K̄`, and `K̄` is its only positive solution (`α ∈ (0,1)`, `β ∈ (0,1)`, `δ ≥ 0`). -/
theorem eq_6_4 {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) :
    0 < kBar α β δ ∧ β * cdF' α δ 1 (kBar α β δ) = 1 ∧
      ∀ K, 0 < K → β * cdF' α δ 1 K = 1 → K = kBar α β δ := by
  have hc : 0 < (1 - β * (1 - δ)) / (α * β) := by
    apply div_pos _ (mul_pos hα0 hβ0); nlinarith
  have hpos : 0 < kBar α β δ := Real.rpow_pos_of_pos hc _
  have hne : α - 1 ≠ 0 := by linarith
  have hpow : kBar α β δ ^ (α - 1) = (1 - β * (1 - δ)) / (α * β) := by
    unfold kBar
    rw [← Real.rpow_mul hc.le, one_div, inv_mul_cancel₀ hne, Real.rpow_one]
  refine ⟨hpos, ?_, fun K hK h => ?_⟩
  · unfold cdF'; rw [hpow]; field_simp; ring
  · unfold cdF' at h
    have hK' : K ^ (α - 1) = (1 - β * (1 - δ)) / (α * β) := by
      field_simp; linarith
    unfold kBar
    rw [← hK', ← Real.rpow_mul hK.le, one_div, mul_inv_cancel₀ hne, Real.rpow_one]

/-! ### Starting values (pp. 313, 315) -/

/-- HM, p. 313: with `R₀ = K₀^α + (1 − δ)K₀` and `K_t = φR₀` (`1 ≤ t ≤ T`), `C_0 = (1 − φ)R₀`,
which is positive for `φ < 1`, `R₀ > 0`. -/
theorem fh_initial_C0 {α δ φ R0 K0 : ℝ} (hR : R0 = cdF α δ 1 K0) (hφ : φ < 1) (hR0 : 0 < R0) :
    cdF α δ 1 K0 - φ * R0 = (1 - φ) * R0 ∧ 0 < cdF α δ 1 K0 - φ * R0 := by
  rw [← hR]; exact ⟨by ring, by nlinarith⟩

/-- HM, p. 313: at the starting vector, `C_T = f(φR₀) − K_{T+1} = f(φR₀) > 0` (`φR₀ > 0`,
`δ ≤ 1`). -/
theorem fh_initial_CT {α δ x : ℝ} (hδ : δ ≤ 1) (hx : 0 < x) : 0 < cdF α δ 1 x - 0 := by
  unfold cdF
  have := Real.rpow_pos_of_pos hx α
  nlinarith

/-- **Corrected claim, HM p. 313**: at the starting vector `K_t = K_{t+1} = x = φR₀ > 0`,
consumption `C_t = f(x) − x = x^α − δx` (`1 ≤ t < T`) is positive iff `δx^{1−α} < 1`. -/
theorem fh_initial_Ct_iff {α δ x : ℝ} (hx : 0 < x) :
    0 < cdF α δ 1 x - x ↔ δ * x ^ (1 - α) < 1 := by
  unfold cdF
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hx1 : x ^ (1 - α) * x ^ α = x := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  constructor
  · intro h
    have e : δ * x ^ (1 - α) * x ^ α = δ * x := by rw [mul_assoc, hx1]
    have h2 : δ * x ^ (1 - α) * x ^ α < 1 * x ^ α := by rw [e]; linarith
    exact lt_of_mul_lt_mul_right h2 hxa.le
  · intro h
    have := mul_lt_mul_of_pos_right h hxa
    rw [mul_assoc, hx1, one_mul] at this
    linarith

/-- **The printed claim on p. 313 is false**: "To ensure positive consumption at the initial
vector, we choose … `K_t = φ(K₀^α + (1 − δ)K₀)`". With `α = 1/2`, `δ = 1`, `K₀ = 16`,
`φ = 1/2` (so `R₀ = 4`, `K_t = 2`), every `C_t`, `1 ≤ t < T`, equals `√2 − 2 < 0`. -/
theorem fh_initial_counterexample :
    cdF (1 / 2) 1 1 16 = 4 ∧ cdF (1 / 2) 1 1 ((1 / 2) * 4) - (1 / 2) * 4 < 0 := by
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) < 2 := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold cdF
  refine ⟨by rw [h16]; ring, ?_⟩
  norm_num
  linarith

/-- HM, p. 315: "if we set all initial values equal to `K̄`, and `K₀` is small, we obtain
`C₀ < 0`": for every `K̄ > 0` there is `ε > 0` such that `f(K₀) − K̄ < 0` whenever
`0 ≤ K₀ < ε` (`α > 0`). -/
theorem fh_small_K0_C0_neg {α δ Kbar : ℝ} (hα0 : 0 < α) (hK : 0 < Kbar) :
    ∃ ε > 0, ∀ K0, 0 ≤ K0 → K0 < ε → cdF α δ 1 K0 - Kbar < 0 := by
  have hcont : ContinuousAt (cdF α δ 1) 0 := by
    unfold cdF
    exact (continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα0.le)))
  have h0 : cdF α δ 1 0 = 0 := by simp [cdF, Real.zero_rpow hα0.ne']
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.mp hcont Kbar hK
  refine ⟨ε, hε, fun K0 hK0 hlt => ?_⟩
  have := h (show dist K0 0 < ε by rw [Real.dist_eq, sub_zero, abs_of_nonneg hK0]; exact hlt)
  rw [h0, Real.dist_eq, sub_zero] at this
  linarith [le_abs_self (cdF α δ 1 K0)]

/-- HM, p. 315: "the strategy that was successful in the latter model does not work if `K₀` is
small relative to `K̄` because it implies `C_T < 0`": with terminal value `K̄`, the starting vector
`K_t = φf(K₀)` gives `C_T = f(φf(K₀)) − K̄ < 0` for all small `K₀ ≥ 0` (`φ ∈ [0,1]`, `δ ≤ 1`). -/
theorem fh_small_K0_CT_neg {α δ φ Kbar : ℝ} (hα0 : 0 < α) (hδ : δ ≤ 1) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (hK : 0 < Kbar) :
    ∃ ε > 0, ∀ K0, 0 ≤ K0 → K0 < ε → cdF α δ 1 (φ * cdF α δ 1 K0) - Kbar < 0 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := fh_small_K0_C0_neg (δ := δ) hα0 hK
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → cdF α δ 1 x ≤ cdF α δ 1 y := fun x y hx hxy => by
    unfold cdF
    have := Real.rpow_le_rpow hx hxy hα0.le
    nlinarith
  have hnn : ∀ x, 0 ≤ x → 0 ≤ cdF α δ 1 x := fun x hx => by
    have := hmono 0 x le_rfl hx
    simpa [cdF, Real.zero_rpow hα0.ne'] using this
  obtain ⟨ε₂, hε₂, h₂⟩ := fh_small_K0_C0_neg (δ := δ) hα0 hε₁
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun K0 hK0 hlt => ?_⟩
  have hf0 := hnn K0 hK0
  have hsmall : cdF α δ 1 K0 < ε₁ := by
    have := h₂ K0 hK0 (lt_of_lt_of_le hlt (min_le_right _ _)); linarith
  have hx : φ * cdF α δ 1 K0 < ε₁ := by nlinarith
  exact h₁ _ (mul_nonneg hφ0 hf0) hx

end HM.SimulationMethods

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The extended path method

HM, §6.2.1–6.2.3, pp. 316–323.

* AR(1) forecasts (p. 317): iterating (6.6) gives `z_{t+s} = ρˢz_t + Σ_{i<s} ρⁱε_{t+s−i}`
  (`ep_ar1_iterate`), and if the innovations are conditionally mean zero given the period-`t`
  information, `E_t z_{t+s} = ρˢz_t` (`ep_ar1_condexp`). The book prints both formulas without
  the factor `z_t` (`ep_printed_forecast_false`); (6.7a) has the same slip in its last factor
  and is stated correctly in `eq_6_7_unique` (module `FiniteHorizon`).
* The VAR(1) (6.8b): `z_{t+s} = Rˢz_t + σ Σ_{i<s} RⁱΩε_{t+s−i}` (`ep_var_iterate`); the
  expected path of Step 2.1 of Algorithm 6.2.1 is `Rˢz_t` for EVERY `σ` and `Ω`
  (`ep_certainty_equivalence`): this is the certainty equivalence of the extended path (p. 319).
* Equation and unknown counts. Algorithm 6.2.1, Step 2.2 (p. 321) has
  `T(n(x) + n(y)) + n(x)` equations (with `x_{t+T} = x̄`) in `Tn(x) + (T + 1)n(y)` unknowns;
  it is square iff `n(x) = n(y)` (`algorithm_6_2_1_count`); imposing `y_{t+T} = ȳ` as well always
  gives more equations than unknowns (`algorithm_6_2_1_more_equations`), as the book says. (6.7a)
  for `s = 0, …, T − 1` with (6.7b) gives `T + 1` equations in the `T` unknowns
  `K_{t+1}, …, K_{t+T}` (`eq_6_7_count`); (6.11) is square, `2T = 2T` (`eq_6_11_count`).
* The reduction (6.10) → (6.11) (p. 322): eliminating `c_t` through the resource constraint
  (6.10c) and `λ_t` through (6.10a), the static condition (6.10b) is (6.11a) and the Euler
  equation (6.10d) (perfect foresight) is (6.11b) (`eq_6_11a_iff`, `eq_6_11b_iff`).
-/

namespace HM.SimulationMethods

open Finset MeasureTheory

/-! ### AR(1) forecasts -/

/-- HM, p. 317, corrected: iterating `z_{n+1} = ρz_n + ε_{n+1}` (6.6) forward `s` periods gives
`z_{t+s} = ρˢz_t + Σ_{i=0}^{s−1} ρⁱε_{t+s−i}`. -/
theorem ep_ar1_iterate {ρ : ℝ} {z ε : ℕ → ℝ} (hz : ∀ n, z (n + 1) = ρ * z n + ε (n + 1))
    (t s : ℕ) : z (t + s) = ρ ^ s * z t + ∑ i ∈ range s, ρ ^ i * ε (t + s - i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, hz, ih, sum_range_succ', pow_succ]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    have : ∀ i ∈ range s, ρ ^ (i + 1) * ε (t + s + 1 - (i + 1)) = ρ * (ρ ^ i * ε (t + s - i)) :=
      fun i _ => by rw [show t + s + 1 - (i + 1) = t + s - i by omega, pow_succ]; ring
    rw [sum_congr rfl this, ← mul_sum]
    ring

/-- **HM, p. 317, corrected**: `E_t z_{t+s} = ρˢz_t`. Let `z_t` be `𝓕_t`-measurable and
integrable, `z_{n+1} = ρz_n + ε_{n+1}`, and let every future innovation `ε_{t+j}`, `j ≥ 1`, be
integrable with `E[ε_{t+j} | 𝓕_t] = 0` (true for iid mean-zero innovations independent of
`𝓕_t`). Then `E[z_{t+s} | 𝓕_t] = ρˢz_t` almost surely. -/
theorem ep_ar1_condexp {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {ρ : ℝ} {z ε : ℕ → Ω → ℝ}
    (hz : ∀ n, z (n + 1) = fun ω => ρ * z n ω + ε (n + 1) ω) {t : ℕ}
    (hzt : StronglyMeasurable[m] (z t)) (hzi : Integrable (z t) μ)
    (hεi : ∀ j, Integrable (ε (t + j + 1)) μ) (hε0 : ∀ j, μ[ε (t + j + 1) | m] =ᵐ[μ] 0)
    (s : ℕ) : μ[z (t + s) | m] =ᵐ[μ] fun ω => ρ ^ s * z t ω := by
  have key : ∀ s, Integrable (z (t + s)) μ ∧ μ[z (t + s) | m] =ᵐ[μ] fun ω => ρ ^ s * z t ω := by
    intro s
    induction s with
    | zero =>
      refine ⟨hzi, ?_⟩
      rw [add_zero, condExp_of_stronglyMeasurable hm hzt hzi]
      exact Filter.Eventually.of_forall fun ω => by simp
    | succ s ih =>
      have hrw : z (t + (s + 1)) = ρ • z (t + s) + ε (t + s + 1) := by
        rw [← add_assoc, hz]; rfl
      refine ⟨by rw [hrw]; exact (ih.1.smul ρ).add (hεi s), ?_⟩
      rw [hrw]
      filter_upwards [condExp_add (ih.1.smul ρ) (hεi s) m, condExp_smul (μ := μ) ρ (z (t + s)) m,
        ih.2, hε0 s] with ω h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, pow_succ]
      simp only [Pi.zero_apply, add_zero]
      ring
  exact (key s).2

/-- **The forecast formula printed on p. 317 is false**: "`E_t z_{t+s} = ρ_zˢ`". The correct
forecast is `ρ_zˢ z_t` (`ep_ar1_condexp`); they differ for instance at `z_t = 0`, `ρ_z = 1/2`,
`s = 1`. -/
theorem ep_printed_forecast_false : ∃ ρ zt : ℝ, ∃ s : ℕ, ρ ^ s * zt ≠ ρ ^ s :=
  ⟨1 / 2, 0, 1, by norm_num⟩

/-! ### The VAR(1) and certainty equivalence -/

/-- HM, (6.8b), p. 320, and Step 2.1 of Algorithm 6.2.1: iterating
`z_{n+1} = Rz_n + σΩε_{n+1}` gives `z_{t+s} = Rˢz_t + σ Σ_{i<s} RⁱΩε_{t+s−i}`. -/
theorem ep_var_iterate {k : ℕ} {R Ωm : Matrix (Fin k) (Fin k) ℝ} {σ : ℝ}
    {z e : ℕ → Fin k → ℝ} (hz : ∀ n, z (n + 1) = R.mulVec (z n) + σ • Ωm.mulVec (e (n + 1)))
    (t s : ℕ) : z (t + s) = (R ^ s).mulVec (z t) +
      σ • ∑ i ∈ range s, (R ^ i * Ωm).mulVec (e (t + s - i)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, hz, ih, sum_range_succ', pow_succ', Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, Matrix.mulVec_mulVec, smul_add]
    have : ∀ i ∈ range s, (R ^ (i + 1) * Ωm).mulVec (e (t + s + 1 - (i + 1))) =
        (R * (R ^ i * Ωm)).mulVec (e (t + s - i)) := fun i _ => by
      rw [show t + s + 1 - (i + 1) = t + s - i by omega, pow_succ', Matrix.mul_assoc]
    rw [sum_congr rfl this]
    abel

/-- **Certainty equivalence of the extended path method** (HM, p. 319 and Step 2.1 of
Algorithm 6.2.1, p. 321). Along the path with no future innovations (`ε_{t+j} = 0`, the
unconditional mean), the shocks follow `z_{t+s} = Rˢz_t` whatever the scale `σ` and the loading
`Ω`: the system solved in Step 2.2 depends on the shock process only through `R` and `z_t`. -/
theorem ep_certainty_equivalence {k : ℕ} {R Ωm Ωm' : Matrix (Fin k) (Fin k) ℝ} {σ σ' : ℝ}
    {z z' e : ℕ → Fin k → ℝ}
    (hz : ∀ n, z (n + 1) = R.mulVec (z n) + σ • Ωm.mulVec (e (n + 1)))
    (hz' : ∀ n, z' (n + 1) = R.mulVec (z' n) + σ' • Ωm'.mulVec (e (n + 1)))
    {t : ℕ} (he : ∀ j, e (t + j + 1) = 0) (h0 : z t = z' t) (s : ℕ) :
    z (t + s) = (R ^ s).mulVec (z t) ∧ z' (t + s) = z (t + s) := by
  have hzero : ∀ (W : Matrix (Fin k) (Fin k) ℝ), ∑ i ∈ range s, (R ^ i * W).mulVec
      (e (t + s - i)) = 0 := fun W => sum_eq_zero fun i hi => by
    have hi' := mem_range.mp hi
    rw [show t + s - i = t + (s - i - 1) + 1 by omega, he, Matrix.mulVec_zero]
  have h1 := ep_var_iterate hz t s
  have h2 := ep_var_iterate hz' t s
  rw [hzero, smul_zero, add_zero] at h1 h2
  exact ⟨h1, by rw [h1, h2, h0]⟩

/-! ### Equation counts -/

/-- **HM, Algorithm 6.2.1, Step 2.2** (p. 321), corrected count. The equations
`0 = gᵢ(x_{t+s+1}, y_{t+s+1}, R^{s+1}z_t, x_{t+s}, y_{t+s}, Rˢz_t)`, `s = 0, …, T − 1`, together
with `x_{t+T} = x̄` are `T(n(x) + n(y)) + n(x)` equations; the unknowns `{x_{t+s}}_{s=1}^T` and
`{y_{t+s}}_{s=0}^T` number `Tn(x) + (T + 1)n(y)`. The system is square iff `n(x) = n(y)`. -/
theorem algorithm_6_2_1_count (T nx ny : ℕ) :
    T * (nx + ny) + nx = T * nx + (T + 1) * ny ↔ nx = ny := by
  constructor <;> intro h
  · nlinarith
  · subst h; ring

/-- HM, p. 321: "it is not possible to set `y_{t+T}` equal to `ȳ` in Step 2.2, since this would
yield a system with more equations than unknown variables": with the extra `n(y)` conditions the
system has `n(x) + n(y)` more equations than unknowns (`T(n(x)+n(y)) + n(x) + n(y)` equations,
`Tn(x) + Tn(y)` remaining unknowns). -/
theorem algorithm_6_2_1_more_equations (T nx ny : ℕ) :
    T * (nx + ny) + nx + ny = T * nx + T * ny + (nx + ny) := by ring

/-- **HM, (6.7a)–(6.7b)**, p. 317, count. As printed, (6.7a) for `s = 0, …, T − 1` plus (6.7b)
are `T + 1` equations, while the text says "a system of `T` equations that determines
`{K_{t+s}}_{s=1}^T`"; the last Euler equation (`s = T − 1`) also involves `K_{t+T+1}`. With
(6.7a) for `s = 0, …, T − 2` (as in (6.11b)) the count is `T` equations in `T` unknowns. -/
theorem eq_6_7_count {T : ℕ} (hT : 1 ≤ T) : T + 1 ≠ T ∧ (T - 1) + 1 = T := by omega

/-- HM, (6.11), p. 322: (6.11a) for `s = 0, …, T − 1`, (6.11b) for `s = 0, …, T − 2` and (6.11c)
are `2T` equations in the `2T` unknowns `{L_{t+s}}_{s=0}^{T−1}`, `{k_{t+s}}_{s=1}^T`; the
unreduced system (6.10) for `T = 150` has the `4T = 600` unknowns quoted on p. 322. -/
theorem eq_6_11_count {T : ℕ} (hT : 1 ≤ T) : T + (T - 1) + 1 = T + T ∧ 4 * 150 = 600 := by
  omega

/-! ### The reduction (6.10) → (6.11) -/

/-- HM, (6.10c), p. 322: consumption from the resource constraint,
`c = Zk^αL^{1−α} + (1 − δ)k − ak'`. -/
noncomputable def epCons (α δ a Z k L k' : ℝ) : ℝ :=
  Z * k ^ α * L ^ (1 - α) + (1 - δ) * k - a * k'

/-- **HM, (6.11a)**, p. 322: with `c` given by (6.10c), the static condition (6.10b),
`θc/(1 − L) = (1 − α)Zk^αL^{−α}`, is equivalent to (6.11a),
`0 = Zk^αL^{1−α} + (1 − δ)k − ak' − ((1 − L)/θ)(1 − α)Zk^αL^{−α}` (`L < 1`, `θ ≠ 0`). -/
theorem eq_6_11a_iff {α δ a θ Z k L k' : ℝ} (hL : L < 1) (hθ : θ ≠ 0) :
    θ * epCons α δ a Z k L k' / (1 - L) = (1 - α) * Z * k ^ α * L ^ (-α) ↔
      0 = epCons α δ a Z k L k' - (1 - L) / θ * ((1 - α) * Z * k ^ α * L ^ (-α)) := by
  have h1 : (1 - L) ≠ 0 := by linarith
  rw [div_eq_iff h1]
  constructor <;> intro h
  · have hc : epCons α δ a Z k L k' = (1 - α) * Z * k ^ α * L ^ (-α) * (1 - L) / θ := by
      rw [eq_div_iff hθ]; linarith
    rw [hc]; ring
  · have hc : epCons α δ a Z k L k' = (1 - L) / θ * ((1 - α) * Z * k ^ α * L ^ (-α)) := by
      linarith
    rw [hc]; field_simp

/-- **HM, (6.11b)**, p. 322: with `λ = c^{−η}(1 − L)^{θ(1−η)}` (6.10a) at `t` and `t + 1` and
`c, c'` from (6.10c), the perfect-foresight Euler equation (6.10d),
`λ = βa^{−η}λ'(1 − δ + αZ'k'^{α−1}L'^{1−α})`, is equivalent to (6.11b),
`0 = 1 − βa^{−η}(c'/c)^{−η}((1 − L')/(1 − L))^{θ(1−η)}(1 − δ + αZ'k'^{α−1}L'^{1−α})`
(`c, c' > 0`, `L, L' < 1`). -/
theorem eq_6_11b_iff {β η θ a c c' L L' R : ℝ} (hc : 0 < c) (hc' : 0 < c') (hL : L < 1)
    (hL' : L' < 1) :
    c ^ (-η) * (1 - L) ^ (θ * (1 - η)) =
        β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ * (1 - η))) * R ↔
      0 = 1 - β * a ^ (-η) * (c' / c) ^ (-η) * ((1 - L') / (1 - L)) ^ (θ * (1 - η)) * R := by
  have h1 : 0 < 1 - L := by linarith
  have h1' : 0 < 1 - L' := by linarith
  have hlam : 0 < c ^ (-η) * (1 - L) ^ (θ * (1 - η)) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos h1 _)
  rw [Real.div_rpow hc'.le hc.le, Real.div_rpow h1'.le h1.le]
  have e : β * a ^ (-η) * (c' ^ (-η) / c ^ (-η)) * ((1 - L') ^ (θ * (1 - η)) /
      (1 - L) ^ (θ * (1 - η))) * R = β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ * (1 - η))) * R /
      (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) := by
    field_simp
  rw [e]
  constructor <;> intro h
  · rw [← h, div_self hlam.ne']; ring
  · have : β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ * (1 - η))) * R /
        (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) = 1 := by linarith
    rw [div_eq_one_iff_eq hlam.ne'] at this
    exact this.symm

end HM.SimulationMethods

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The small open economy of Correia, Neves and Rebelo

HM, §6.2.4, pp. 323–335. A household-producer with GHH preferences (6.17), Cobb–Douglas
technology (6.16), Jermann adjustment costs (6.18) and access to a world bond at the exogenous
rate `r_t`.

* Solvency. With `D_s = ∏_{i≤s}(1 + r_{t+i})` and the flow budget (6.13),
  `B_{t+s+1}/D_s ≤ B_t + Σ_{i≤s} TB_{t+i}/D_i` (`soe_discounted_budget`, equality when (6.13)
  binds). Hence the no-Ponzi condition (p. 325) implies the intertemporal solvency condition
  (6.14) (`eq_6_14`), and when (6.13) binds the two are equivalent (`eq_6_14_iff`); the same
  holds for expected values with a known interest path (`eq_6_14_iff_expectation`).
* First-order conditions. The GHH partial derivatives (`soe_ghh_partials`); the scaled
  conditions (6.19a) (`eq_6_19a`), (6.19b) (`eq_6_19b`), (6.19c) (`eq_6_19c`, needs `κ > 0`),
  the scaling of the stochastic discount factor and of the return in (6.15d)–(6.15e)
  (`eq_6_19de_integrand`), and the scaled laws of motion (6.19f)–(6.19g) (`eq_6_19f`,
  `eq_6_19g`).
* No income effect: hours solve `θL^{ν+α} = (1 − α)Zk^α`, so they depend on `(Z, k)` only,
  not on `λ` (`soe_hours_unique`).
* (6.18) with `φ₁ = (a + δ − 1)^κ`, `φ₂ = (a + δ − 1)κ/(κ − 1)` makes `i = (a + δ − 1)k`, `q = 1`
  a balanced-growth point with no adjustment cost (`soe_phi_calibration`, from Ch 5's
  `eq_5_63`).
* Balanced growth path: (6.20a) (`eq_6_20a`), (6.20b) (`eq_6_20b`), (6.20c) (`eq_6_20c`); the
  path is a one-parameter family in `b` (`soe_bgp_indeterminate`), and under perfect foresight
  with `r_t ≡ a^η/β − 1` marginal utility has a unit root, `λ_{t+1} = λ_t` (`soe_unit_root`).
* An unanticipated rate shock with `b_t = 0` does not enter (6.19g) (`soe_rate_shock_b_zero`).
* The debt-elastic rate `r_t = r + ψ(e^{b − b_t} − 1)` (p. 334) (`soe_debt_elastic`).
* The count on p. 331: `3T` unknowns, but `2T + (T + 1) = 3T + 1` equations as printed
  (`soe_count`).
-/

namespace HM.SimulationMethods

open Finset Filter Topology MeasureTheory

/-! ### Solvency: no-Ponzi condition and the intertemporal budget (6.14) -/

/-- The discount factor `D_s = (1 + r_t)(1 + r_{t+1})⋯(1 + r_{t+s})` of (6.14). -/
noncomputable def soeDisc (r : ℕ → ℝ) (s : ℕ) : ℝ := ∏ i ∈ range (s + 1), (1 + r i)

/-- `D_s > 0` when every gross rate is positive. -/
theorem soeDisc_pos {r : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i) (s : ℕ) : 0 < soeDisc r s :=
  prod_pos fun i _ => hr i

/-- HM, (6.13), p. 325: iterating the flow budget `B_{s+1} − B_s ≤ TB_s + r_sB_s` gives
`B_{s+1}/D_s ≤ B_0 + Σ_{i=0}^{s} TB_i/D_i`, with equality when (6.13) holds with equality. -/
theorem soe_discounted_budget {r B TB : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s, B (s + 1) - B s ≤ TB s + r s * B s) (s : ℕ) :
    B (s + 1) / soeDisc r s ≤ B 0 + ∑ i ∈ range (s + 1), TB i / soeDisc r i := by
  induction s with
  | zero =>
    simp only [soeDisc, zero_add, range_one, prod_singleton, sum_singleton]
    rw [div_le_iff₀ (hr 0)]
    have := hbud 0
    have e : (B 0 + TB 0 / (1 + r 0)) * (1 + r 0) = B 0 * (1 + r 0) + TB 0 := by
      field_simp [(hr 0).ne']
    rw [e]; linarith
  | succ s ih =>
    have hD : soeDisc r (s + 1) = soeDisc r s * (1 + r (s + 1)) := by
      unfold soeDisc; rw [prod_range_succ]
    have hDp := soeDisc_pos hr s
    rw [sum_range_succ, hD]
    have hq : 0 < soeDisc r s * (1 + r (s + 1)) := mul_pos hDp (hr _)
    have h1 : B (s + 1 + 1) / (soeDisc r s * (1 + r (s + 1))) ≤
        ((1 + r (s + 1)) * B (s + 1) + TB (s + 1)) / (soeDisc r s * (1 + r (s + 1))) :=
      (div_le_div_iff_of_pos_right hq).mpr (by linarith [hbud (s + 1)])
    have h2 : ((1 + r (s + 1)) * B (s + 1) + TB (s + 1)) / (soeDisc r s * (1 + r (s + 1))) =
        B (s + 1) / soeDisc r s + TB (s + 1) / (soeDisc r s * (1 + r (s + 1))) := by
      field_simp [(hr (s + 1)).ne', hDp.ne']
    linarith

/-- The equality version of `soe_discounted_budget`: if (6.13) binds,
`B_{s+1}/D_s = B_0 + Σ_{i≤s} TB_i/D_i`. -/
theorem soe_discounted_budget_eq {r B TB : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s, B (s + 1) - B s = TB s + r s * B s) (s : ℕ) :
    B (s + 1) / soeDisc r s = B 0 + ∑ i ∈ range (s + 1), TB i / soeDisc r i := by
  have h1 := soe_discounted_budget hr (fun s => (hbud s).le) s
  have h2 := soe_discounted_budget (r := r) (B := fun s => -B s) (TB := fun s => -TB s) hr
    (fun s => by have := hbud s; linarith) s
  simp only [neg_div, sum_neg_distrib] at h2
  linarith

/-- **HM, (6.14)**, p. 326: the no-Ponzi condition `lim_{s→∞} B_{t+s+1}/D_s ≥ 0` (here: the
limit exists and is nonnegative) together with the flow budget (6.13) implies the intertemporal
solvency condition `−B_t ≤ Σ_{s≥0} TB_{t+s}/D_s` (the discounted trade balances summable). -/
theorem eq_6_14 {r B TB : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s, B (s + 1) - B s ≤ TB s + r s * B s) {ℓ : ℝ}
    (hlim : Tendsto (fun s => B (s + 1) / soeDisc r s) atTop (𝓝 ℓ)) (hnpg : 0 ≤ ℓ)
    (hsum : Summable fun i => TB i / soeDisc r i) :
    -B 0 ≤ ∑' i, TB i / soeDisc r i := by
  have h2 : Tendsto (fun s => B 0 + ∑ i ∈ range (s + 1), TB i / soeDisc r i) atTop
      (𝓝 (B 0 + ∑' i, TB i / soeDisc r i)) :=
    tendsto_const_nhds.add (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have := le_of_tendsto_of_tendsto hlim h2
    (Eventually.of_forall fun s => soe_discounted_budget hr hbud s)
  linarith

/-- **HM, (6.14) ⇔ no-Ponzi**, p. 325–326: when the budget (6.13) binds and the discounted
trade balances are summable, `B_{t+s+1}/D_s` converges to `B_t + Σ TB/D`, so the no-Ponzi
condition (limit `≥ 0`) holds iff the intertemporal condition (6.14) holds. -/
theorem eq_6_14_iff {r B TB : ℕ → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s, B (s + 1) - B s = TB s + r s * B s)
    (hsum : Summable fun i => TB i / soeDisc r i) :
    Tendsto (fun s => B (s + 1) / soeDisc r s) atTop (𝓝 (B 0 + ∑' i, TB i / soeDisc r i)) ∧
      (0 ≤ B 0 + ∑' i, TB i / soeDisc r i ↔ -B 0 ≤ ∑' i, TB i / soeDisc r i) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h2 : Tendsto (fun s => B 0 + ∑ i ∈ range (s + 1), TB i / soeDisc r i) atTop
      (𝓝 (B 0 + ∑' i, TB i / soeDisc r i)) :=
    tendsto_const_nhds.add (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  exact h2.congr fun s => (soe_discounted_budget_eq hr hbud s).symm

/-- **HM, (6.14) with expectations**, pp. 325–326. With a known interest path (`r_t` "out of the
control of the domestic economy, but the household knows its time path") and random, integrable
`B_t`, `TB_t` satisfying (6.13) with equality in every state, the expected discounted debt
satisfies `E[B_{s+1}]/D_s = E[B_0] + Σ_{i≤s} E[TB_i]/D_i`; so, when `Σ E[TB_i]/D_i` converges,
`lim_s E[B_{s+1}/D_s] ≥ 0` iff `−E[B_0] ≤ Σ_s E[TB_s]/D_s`. -/
theorem eq_6_14_iff_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℕ → ℝ} {B TB : ℕ → Ω → ℝ} (hr : ∀ i, 0 < 1 + r i)
    (hbud : ∀ s ω, B (s + 1) ω - B s ω = TB s ω + r s * B s ω)
    (hB0 : Integrable (B 0) μ) (hTB : ∀ i, Integrable (TB i) μ)
    (hsum : Summable fun i => (∫ ω, TB i ω ∂μ) / soeDisc r i) :
    Tendsto (fun s => ∫ ω, B (s + 1) ω / soeDisc r s ∂μ) atTop
      (𝓝 ((∫ ω, B 0 ω ∂μ) + ∑' i, (∫ ω, TB i ω ∂μ) / soeDisc r i)) ∧
      (0 ≤ (∫ ω, B 0 ω ∂μ) + ∑' i, (∫ ω, TB i ω ∂μ) / soeDisc r i ↔
        -(∫ ω, B 0 ω ∂μ) ≤ ∑' i, (∫ ω, TB i ω ∂μ) / soeDisc r i) := by
  have hpath : ∀ s ω, B (s + 1) ω / soeDisc r s =
      B 0 ω + ∑ i ∈ range (s + 1), TB i ω / soeDisc r i :=
    fun s ω => soe_discounted_budget_eq (B := fun s => B s ω) (TB := fun s => TB s ω) hr
      (fun s => hbud s ω) s
  have hE : ∀ s, ∫ ω, B (s + 1) ω / soeDisc r s ∂μ =
      (∫ ω, B 0 ω ∂μ) + ∑ i ∈ range (s + 1), (∫ ω, TB i ω ∂μ) / soeDisc r i := by
    intro s
    simp_rw [hpath s]
    rw [integral_add hB0 (integrable_finsetSum _ fun i _ => (hTB i).div_const _),
      integral_finsetSum _ fun i _ => (hTB i).div_const _]
    simp_rw [integral_div]
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h2 := tendsto_const_nhds (x := ∫ ω, B 0 ω ∂μ) (f := (atTop : Filter ℕ)) |>.add
    (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  exact h2.congr fun s => (hE s).symm

/-! ### First-order conditions and the scaled system (6.19) -/

/-- HM, (6.17), p. 327: GHH utility `u(C, L) = (C − θ/(1+ν) A L^{1+ν})^{1−η}/(1 − η)`. -/
noncomputable def ghhU (η θ ν A C L : ℝ) : ℝ :=
  (C - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (1 - η) / (1 - η)

/-- **The GHH partial derivatives** (HM, (6.15a)–(6.15b) with (6.17), p. 326–327): with
`X = C − θ/(1+ν)AL^{1+ν} > 0`, `u_C = X^{−η}` and `u_L = −X^{−η}θAL^ν` (`η ≠ 1`, `L > 0`,
`ν > −1`). -/
theorem soe_ghh_partials {η θ ν A C L : ℝ} (hη : η ≠ 1) (hν : 0 < 1 + ν) (hL : 0 < L)
    (hX : 0 < C - θ / (1 + ν) * A * L ^ (1 + ν)) :
    HasDerivAt (fun c => ghhU η θ ν A c L) ((C - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (-η)) C ∧
    HasDerivAt (fun l => ghhU η θ ν A C l)
      (-((C - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (-η) * θ * A * L ^ ν)) L := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  constructor
  · have hin : HasDerivAt (fun c => c - θ / (1 + ν) * A * L ^ (1 + ν)) 1 C :=
      (hasDerivAt_id C).sub_const _
    have h := (hin.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η)
    convert h using 1
    · funext c; rfl
    · rw [show 1 - η - 1 = -η by ring]; field_simp
  · have hp : HasDerivAt (fun l => l ^ (1 + ν)) ((1 + ν) * L ^ ν) L := by
      have := Real.hasDerivAt_rpow_const (p := 1 + ν) (x := L) (Or.inl hL.ne')
      rwa [show 1 + ν - 1 = ν by ring] at this
    have hin : HasDerivAt (fun l => C - θ / (1 + ν) * A * l ^ (1 + ν))
        (-(θ / (1 + ν) * A * ((1 + ν) * L ^ ν))) L := by
      simpa using (hp.const_mul (θ / (1 + ν) * A)).const_sub C
    have h := (hin.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η)
    convert h using 1
    · funext l; rfl
    · rw [show 1 - η - 1 = -η by ring]; field_simp

/-- **HM, (6.19a)**, p. 328: (6.15a) `Λ = u_C = (C − θ/(1+ν)AL^{1+ν})^{−η}` with `C = Ac` and
`λ = A^ηΛ` is `λ = (c − θ/(1+ν)L^{1+ν})^{−η}` (`A > 0`, `x = c − θ/(1+ν)L^{1+ν} > 0`). -/
theorem eq_6_19a {η θ ν A c L Λ : ℝ} (hA : 0 < A) (hx : 0 < c - θ / (1 + ν) * L ^ (1 + ν))
    (h15a : Λ = (A * c - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (-η)) :
    A ^ η * Λ = (c - θ / (1 + ν) * L ^ (1 + ν)) ^ (-η) := by
  rw [h15a, show A * c - θ / (1 + ν) * A * L ^ (1 + ν) = A * (c - θ / (1 + ν) * L ^ (1 + ν)) by
    ring, Real.mul_rpow hA.le hx.le, Real.rpow_neg hA.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hA η).ne', one_mul]

/-- **HM, (6.19b)**, p. 328, "no income effect": (6.15b),
`0 = u_L + ΛZF_{AL}(K, AL)A`, with `u_L = −Λθ AL^ν` (from (6.15a) and `soe_ghh_partials`) and
`F_{AL} = (1 − α)(K/(AL))^α`, holds iff `θL^ν = (1 − α)Zk^αL^{−α}` with `k = K/A`: the
multiplier `Λ > 0` cancels. -/
theorem eq_6_19b {α θ ν A K L Λ Z : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hΛ : 0 < Λ) :
    0 = -(Λ * θ * A * L ^ ν) + Λ * Z * ((1 - α) * (K / (A * L)) ^ α) * A ↔
      θ * L ^ ν = (1 - α) * Z * (K / A) ^ α * L ^ (-α) := by
  have hKAL : (K / (A * L)) ^ α = (K / A) ^ α * L ^ (-α) := by
    rw [show K / (A * L) = K / A * L⁻¹ by field_simp, Real.mul_rpow (div_pos hK hA).le
      (inv_pos.mpr hL).le, Real.inv_rpow hL.le, Real.rpow_neg hL.le]
  rw [hKAL]
  constructor <;> intro h
  · have : Λ * A * (θ * L ^ ν - (1 - α) * Z * (K / A) ^ α * L ^ (-α)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_pos hΛ hA).ne'
    · linarith
  · have e : Λ * θ * A * L ^ ν = Λ * A * (θ * L ^ ν) := by ring
    rw [e, h]; ring

/-- **No income effect on labour supply** (HM, p. 328): for `Z, k > 0`, `θ > 0`, `α < 1`,
`ν + α > 0`, (6.19b) `θL^ν = (1 − α)Zk^αL^{−α}` has exactly one positive solution,
`L = ((1 − α)Zk^α/θ)^{1/(ν+α)}`; it depends on `(Z, k)` alone, not on `λ`. -/
theorem soe_hours_unique {α θ ν Z k : ℝ} (hα1 : α < 1) (hθ : 0 < θ) (hνα : 0 < ν + α)
    (hZ : 0 < Z) (hk : 0 < k) (L : ℝ) (hL : 0 < L) :
    θ * L ^ ν = (1 - α) * Z * k ^ α * L ^ (-α) ↔
      L = ((1 - α) * Z * k ^ α / θ) ^ (1 / (ν + α)) := by
  have hc : 0 < (1 - α) * Z * k ^ α / θ :=
    div_pos (mul_pos (mul_pos (by linarith) hZ) (Real.rpow_pos_of_pos hk α)) hθ
  have hLa : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  have hsplit : L ^ (ν + α) = L ^ ν * L ^ α := Real.rpow_add hL ν α
  have hne : ν + α ≠ 0 := hνα.ne'
  have step : θ * L ^ ν = (1 - α) * Z * k ^ α * L ^ (-α) ↔
      L ^ (ν + α) = (1 - α) * Z * k ^ α / θ := by
    rw [Real.rpow_neg hL.le, hsplit, eq_div_iff hθ.ne']
    constructor <;> intro h
    · field_simp at h ⊢; linarith
    · field_simp; linarith
  rw [step]
  constructor <;> intro h
  · rw [← h, ← Real.rpow_mul hL.le, mul_one_div_cancel hne, Real.rpow_one]
  · rw [h, ← Real.rpow_mul hc.le, one_div_mul_cancel hne, Real.rpow_one]

/-- **HM, (6.19c)**, p. 328: with `Φ'(x) = φ₁x^{−κ}` ((6.18), Ch 5's `adj_deriv`), (6.15c)
`q = 1/Φ'(i/k)` holds iff `i = (φ₁q)^{1/κ}k` (`φ₁ > 0`, `i, k > 0`, and `κ > 0`: for `κ = 0`,
allowed by the book's `κ ∈ ℝ_{≥0} \ {1}`, (6.15c) does not determine `i`). -/
theorem eq_6_19c {φ₁ κ q i k : ℝ} (hφ : 0 < φ₁) (hκ : 0 < κ) (hq : 0 < q) (hi : 0 < i)
    (hk : 0 < k) :
    q = 1 / (φ₁ * (i / k) ^ (-κ)) ↔ i = (φ₁ * q) ^ (1 / κ) * k := by
  have hx : 0 < i / k := div_pos hi hk
  have hxk : 0 < (i / k) ^ κ := Real.rpow_pos_of_pos hx κ
  have e : 1 / (φ₁ * (i / k) ^ (-κ)) = (i / k) ^ κ / φ₁ := by
    rw [Real.rpow_neg hx.le]; field_simp
  rw [e]
  constructor <;> intro h
  · rw [h, mul_div_cancel₀ _ hφ.ne', ← Real.rpow_mul hx.le, mul_one_div_cancel hκ.ne',
      Real.rpow_one, div_mul_cancel₀ _ hk.ne']
  · have hpos : 0 < φ₁ * q := mul_pos hφ hq
    have h2 : i / k = (φ₁ * q) ^ (1 / κ) := by rw [h, mul_div_cancel_right₀ _ hk.ne']
    have h3 : φ₁ * q = (i / k) ^ κ := by
      rw [h2, ← Real.rpow_mul hpos.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
    field_simp; linarith

/-- Scaling of the stochastic discount factor (HM, (6.15d)–(6.15e) → (6.19d)–(6.19e), p. 328):
with `Λ_t = A_t^{−η}λ_t` and `A_{t+1} = aA_t`, `Λ_{t+1}/Λ_t = a^{−η}λ_{t+1}/λ_t`. -/
theorem soe_sdf_scaling {η a A lam lam' : ℝ} (ha : 0 < a) (hA : 0 < A) :
    (a * A) ^ (-η) * lam' / (A ^ (-η) * lam) = a ^ (-η) * (lam' / lam) := by
  rw [Real.mul_rpow ha.le hA.le]
  have : 0 < A ^ (-η) := Real.rpow_pos_of_pos hA _
  rcases eq_or_ne lam 0 with h | h
  · subst h; simp
  · field_simp

/-- **HM, (6.15d) → (6.19d)** and **(6.15e) → (6.19e)**, p. 328: the integrands agree state by
state. With `Λ = A^{−η}λ`, `A' = aA`, `K' = A'k'`, Cobb–Douglas `F_K(K', A'L') =
α(K'/(A'L'))^{α−1}` (6.16) and Jermann's `Φ` (6.18) with `Φ'(x) = φ₁x^{−κ}`,
`(Λ'/Λ)[Z'F_K + q'(1 − δ + Φ(x') − Φ'(x')x')] =
a^{−η}(λ'/λ)[αZ'k'^{α−1}L'^{1−α} + q'(1 − δ + Φ(x') − φ₁x'^{1−κ})]`; hence (6.15d) ⇔ (6.19d),
and likewise `(Λ'/Λ)(1 + r') = a^{−η}(λ'/λ)(1 + r')` gives (6.15e) ⇔ (6.19e). -/
theorem eq_6_19de_integrand {η α κ φ₁ φ₂ δ a A lam lam' k' L' Z' q' x' : ℝ} (ha : 0 < a)
    (hA : 0 < A) (hk' : 0 < k') (hL' : 0 < L') (hx' : 0 < x') :
    (a * A) ^ (-η) * lam' / (A ^ (-η) * lam) * (Z' * (α * (a * A * k' / (a * A * L')) ^ (α - 1)) +
        q' * (1 - δ + HM.WeightedResiduals.adjPhi φ₁ φ₂ κ x' - φ₁ * x' ^ (-κ) * x')) =
      a ^ (-η) * (lam' / lam) * (α * Z' * k' ^ (α - 1) * L' ^ (1 - α) +
        q' * (1 - δ + HM.WeightedResiduals.adjPhi φ₁ φ₂ κ x' - φ₁ * x' ^ (1 - κ))) := by
  rw [soe_sdf_scaling ha hA]
  have h1 : (a * A * k' / (a * A * L')) ^ (α - 1) = k' ^ (α - 1) * L' ^ (1 - α) := by
    rw [mul_div_mul_left _ _ (mul_pos ha hA).ne', Real.div_rpow hk'.le hL'.le,
      show 1 - α = -(α - 1) by ring, Real.rpow_neg hL'.le, div_eq_mul_inv]
  have h2 : x' ^ (-κ) * x' = x' ^ (1 - κ) := by
    rw [show 1 - κ = -κ + 1 by ring, Real.rpow_add_one hx'.ne']
  rw [h1, mul_assoc φ₁, h2]
  ring

/-- **HM, (6.19f)**, p. 328: the capital law (6.12) `K' = Φ(I/K)K + (1 − δ)K` with `K = Ak`,
`I = Ai`, `K' = aAk'` is `ak' = Φ(i/k)k + (1 − δ)k`. -/
theorem eq_6_19f {Φ : ℝ → ℝ} {δ a A k i k' : ℝ} (hA : 0 < A) :
    a * A * k' = Φ (A * i / (A * k)) * (A * k) + (1 - δ) * (A * k) ↔
      0 = a * k' - Φ (i / k) * k - (1 - δ) * k := by
  rw [mul_div_mul_left _ _ hA.ne']
  constructor <;> intro h
  · have : A * (a * k' - Φ (i / k) * k - (1 - δ) * k) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hA.ne'
    · linarith
  · have : a * k' = Φ (i / k) * k + (1 - δ) * k := by linarith
    calc a * A * k' = A * (a * k') := by ring
      _ = _ := by rw [this]; ring

/-- **HM, (6.19g)**, p. 328: the binding budget (6.13) `B' − B = Y − C − I + rB` with
`Y = ZK^α(AL)^{1−α}` (6.16), `B = Ab`, `B' = aAb'`, `K = Ak`, `C = Ac`, `I = Ai` is
`0 = ab' − Zk^αL^{1−α} − (1 + r)b + c + i`. -/
theorem eq_6_19g {α a A Z k L b b' c i r : ℝ} (hA : 0 < A) (hk : 0 < k) (hL : 0 < L) :
    a * A * b' - A * b = Z * (A * k) ^ α * (A * L) ^ (1 - α) - A * c - A * i + r * (A * b) ↔
      0 = a * b' - Z * k ^ α * L ^ (1 - α) - (1 + r) * b + c + i := by
  have hY : Z * (A * k) ^ α * (A * L) ^ (1 - α) = A * (Z * k ^ α * L ^ (1 - α)) := by
    rw [Real.mul_rpow hA.le hk.le, Real.mul_rpow hA.le hL.le]
    have : A ^ α * A ^ (1 - α) = A := by
      rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
    calc Z * (A ^ α * k ^ α) * (A ^ (1 - α) * L ^ (1 - α))
        = (A ^ α * A ^ (1 - α)) * (Z * k ^ α * L ^ (1 - α)) := by ring
      _ = _ := by rw [this]
  rw [hY]
  constructor <;> intro h
  · have : A * (a * b' - Z * k ^ α * L ^ (1 - α) - (1 + r) * b + c + i) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hA.ne'
    · linarith
  · have : a * b' = Z * k ^ α * L ^ (1 - α) + (1 + r) * b - c - i := by linarith
    calc a * A * b' - A * b = A * (a * b') - A * b := by ring
      _ = _ := by rw [this]; ring

/-! ### Calibration of (6.18) and the balanced growth path (6.20) -/

/-- HM, p. 329: with `x̄ = a + δ − 1 > 0`, `φ₁ = x̄^κ`, `φ₂ = x̄κ/(κ − 1)` (`κ ≠ 1`), adjustment
costs play no role on the balanced growth path: `Φ(x̄) = x̄`, so `i = x̄k` satisfies the scaled
capital law `ak = Φ(i/k)k + (1 − δ)k`; `q = 1/Φ'(x̄) = 1`; and the extra term in (6.19d)
vanishes, `Φ(x̄) − φ₁x̄^{1−κ} = 0` (Ch 5's `eq_5_63`, identical function (5.62)). -/
theorem soe_phi_calibration {κ a δ k : ℝ} (hκ : κ ≠ 1) (hx : 0 < a + δ - 1) (hk : k ≠ 0) :
    HM.WeightedResiduals.adjPhi ((a + δ - 1) ^ κ) (κ / (κ - 1) * (a + δ - 1)) κ (a + δ - 1) =
        a + δ - 1 ∧
      a * k = HM.WeightedResiduals.adjPhi ((a + δ - 1) ^ κ) (κ / (κ - 1) * (a + δ - 1)) κ
        ((a + δ - 1) * k / k) * k + (1 - δ) * k ∧
      1 / ((a + δ - 1) ^ κ * (a + δ - 1) ^ (-κ)) = 1 ∧
      HM.WeightedResiduals.adjPhi ((a + δ - 1) ^ κ) (κ / (κ - 1) * (a + δ - 1)) κ (a + δ - 1) -
        (a + δ - 1) ^ κ * (a + δ - 1) ^ (1 - κ) = 0 := by
  have h := (HM.WeightedResiduals.eq_5_63 (φ₁ := (a + δ - 1) ^ κ)
    (φ₂ := κ / (κ - 1) * (a + δ - 1)) hκ hx).mpr ⟨rfl, rfl⟩
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ hk, h.1]; ring
  · rw [h.2, div_one]
  · rw [h.1, ← Real.rpow_add hx, add_sub_cancel, Real.rpow_one, sub_self]

/-- **HM, (6.20a)**, p. 329: on the balanced growth path (`λ_{t+1} = λ_t = λ > 0`, `r_t = r`),
(6.19e) `λ = βa^{−η}λ(1 + r)` holds iff `r = a^η/β − 1`. -/
theorem eq_6_20a {β η a r lam : ℝ} (hβ : 0 < β) (ha : 0 < a) (hlam : 0 < lam) :
    lam = β * a ^ (-η) * (lam * (1 + r)) ↔ r = a ^ η / β - 1 := by
  have haη : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  rw [Real.rpow_neg ha.le]
  constructor <;> intro h
  · field_simp at h
    rw [eq_sub_iff_add_eq, eq_div_iff hβ.ne']
    nlinarith [h]
  · rw [h]; field_simp; ring

/-- **HM, (6.20b)**, p. 329: on the balanced growth path (`q = 1`, no adjustment cost term by
`soe_phi_calibration`), (6.19d) `1 = βa^{−η}(α(y/k) + 1 − δ)` holds iff
`y/k = (a^η − β(1 − δ))/(αβ)`. -/
theorem eq_6_20b {α β δ η a yk : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) :
    1 = β * a ^ (-η) * (α * yk + 1 * (1 - δ + 0)) ↔
      yk = (a ^ η - β * (1 - δ)) / (α * β) := by
  have haη : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  rw [Real.rpow_neg ha.le, eq_div_iff (mul_pos hα hβ).ne']
  constructor <;> intro h
  · field_simp at h; linarith
  · field_simp; linarith

/-- **HM, (6.20c)**, p. 329: on the balanced growth path (6.19g) is
`(a − (1 + r))b = y − c − i`. -/
theorem eq_6_20c {a b y r c i : ℝ} :
    0 = a * b - y - (1 + r) * b + c + i ↔ (a - (1 + r)) * b = y - c - i := by
  constructor <;> intro h <;> linarith

/-- **Indeterminacy of `b` and `c`** (HM, p. 329): given `y`, `i`, `r`, every foreign-asset level
`b` is part of a balanced growth path, with a unique consumption level
`c = y − i − (a − 1 − r)b`; for `b = 0` (the book's choice) `c = y − i`. -/
theorem soe_bgp_indeterminate (a r y i : ℝ) :
    (∀ b : ℝ, ∃! c : ℝ, (a - (1 + r)) * b = y - c - i) ∧
      ∀ c, (a - (1 + r)) * 0 = y - c - i → c = y - i := by
  refine ⟨fun b => ⟨y - i - (a - (1 + r)) * b, by ring, fun c hc => by linarith⟩,
    fun c hc => by linarith⟩

/-- **The unit root** (HM, p. 330): under perfect foresight with the constant rate
`r = a^η/β − 1` of (6.20a), (6.19e) `λ_t = βa^{−η}λ_{t+1}(1 + r)` gives `λ_{t+1}/λ_t = 1`: the
multiplier never returns to any earlier value after a shock, `λ_t = λ_0` for all `t`. -/
theorem soe_unit_root {β η a : ℝ} (hβ : 0 < β) (ha : 0 < a) {lam : ℕ → ℝ}
    (h : ∀ t, lam t = β * a ^ (-η) * (lam (t + 1) * (1 + (a ^ η / β - 1)))) :
    ∀ t, lam (t + 1) = lam t ∧ lam t = lam 0 := by
  have hk : β * a ^ (-η) * (1 + (a ^ η / β - 1)) = 1 := by
    rw [Real.rpow_neg ha.le]
    have := Real.rpow_pos_of_pos ha η
    field_simp; ring
  have hstep : ∀ t, lam (t + 1) = lam t := fun t => by
    have := h t
    calc lam (t + 1) = β * a ^ (-η) * (1 + (a ^ η / β - 1)) * lam (t + 1) := by rw [hk, one_mul]
      _ = lam t := by rw [this]; ring
  intro t
  refine ⟨hstep t, ?_⟩
  induction t with
  | zero => rfl
  | succ n ih => rw [hstep n, ih]

/-- HM, pp. 331–332: an unanticipated world-rate shock in period 1 has no impact effect through
the budget (6.19g) if the country starts with `b_1 = 0`: the equation does not involve `r_1`.
(Hours `L_1` are unchanged too, since they depend only on `(Z_1, k_1)`, `soe_hours_unique`.) -/
theorem soe_rate_shock_b_zero (a b' y c i r r' : ℝ) :
    (0 = a * b' - y - (1 + r) * 0 + c + i) ↔ (0 = a * b' - y - (1 + r') * 0 + c + i) := by
  simp

/-- **The debt-elastic interest rate** (HM, p. 334): `r_t = r + ψ(e^{b − b_t} − 1)` with
`ψ > 0` exceeds `r` iff `b_t < b` (more debt than in the long run), equals `r` iff `b_t = b`, and
is strictly decreasing in `b_t`. -/
theorem soe_debt_elastic {r ψ b : ℝ} (hψ : 0 < ψ) :
    (∀ bt, r < r + ψ * (Real.exp (b - bt) - 1) ↔ bt < b) ∧
      (∀ bt, r + ψ * (Real.exp (b - bt) - 1) = r ↔ bt = b) ∧
      StrictAnti fun bt => r + ψ * (Real.exp (b - bt) - 1) := by
  refine ⟨fun bt => ?_, fun bt => ?_, fun x y hxy => ?_⟩
  · rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hψ, sub_pos, Real.one_lt_exp_iff,
      sub_pos]
  · rw [add_eq_left, mul_eq_zero, sub_eq_zero, Real.exp_eq_one_iff, sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hψ.ne'
      · exact h.symm
    · intro h; exact Or.inr h.symm
  · have : Real.exp (b - y) < Real.exp (b - x) := Real.exp_lt_exp.mpr (by linarith)
    simp only
    nlinarith

/-- **The equation count on p. 331**: the unknowns `λ_t`, `{k_{t+s}}_{s=1}^{T−1}`,
`{b_{t+s}}_{s=1}^{T−1}`, `{q_{t+s}}_{s=0}^{T}` number `3T`, but (6.19f)–(6.19g) for `t, …, t+T−1`
and (6.19d) for `t, …, t+T` are `3T + 1` equations as printed; with (6.19d) for
`t, …, t + T − 1` the count is `3T`. -/
theorem soe_count {T : ℕ} (hT : 1 ≤ T) :
    1 + (T - 1) + (T - 1) + (T + 1) = 3 * T ∧ 2 * T + (T + 1) = 3 * T + 1 ∧
      2 * T + T = 3 * T := by
  omega

end HM.SimulationMethods

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Generalized stochastic simulation (GSS)

HM, §6.3.1–6.3.3, pp. 336–349. The stochastic growth model (6.21) is solved by simulating it
with a parameterised policy, computing Euler residuals along the simulated path and updating
the parameters by least squares.

* (6.22): one policy suffices; consumption and marginal utility determine each other,
  `Λ = C^{−η} ⇔ C = Λ^{−1/η}` (`gss_marginal_utility_policy`), and the resource constraint
  gives `K'` from `C` and conversely (`gss_policy_capital_consumption`).
* (6.23)–(6.24): the complete quadratic basis `x_t = [1, K, z, K², Kz, z²]` and the simulation map
  (`gssBasis`, `gssSim`, `eq_6_24`).
* (6.25)–(6.26): the `m`-node residual `gssResidual`; with one node of weight one it is the
  realised Euler error `er_t` of p. 338 (`gss_one_node_residual`); the Gauss–Hermite rule (6.26) is
  exact for integrands polynomial of degree `< 2m` in the innovation (`eq_6_26`, from Ch 5).
* (6.28): the OLS update minimises the sum of squared errors and solves the normal equations
  (`eq_6_28_optimal`, `eq_6_28_normal`, Miao's least-squares lemmas); if the Euler residuals vanish
  along the simulation, `y = Xb₀` and the update returns `b₀` (`gss_exact_is_fixed_point`).
* (6.29) and (6.31): fixed points of the damped update coincide with those of the undamped one for
  every `ψ ≠ 0` (`eq_6_31_fixed_iff`), and the damped step shrinks the distance to the regression
  estimate by `1 − ψ` (`eq_6_31_step`). No convergence of the iteration is claimed by the book
  ("there is no guarantee that this system is asymptotically stable", p. 344), and none is proved.
* The analytic solution for `η = δ = 1` (p. 340), `K' = αβe^zK^α`, `C = (1 − αβ)e^zK^α`, has zero
  Euler residuals for every quadrature rule with weights summing to one (`gss_analytic_solution`).
* The ratios of Table 6.4 quoted on p. 348 are misstated (`gss_table_6_4_ratios`).
* Counts: `54 = 3·3·3·2` implementations (p. 340); complete monomial bases of sizes `6, 10, 15`
  (`d = 2, 3, 4`, two states) and `21` (`d = 2`, five states) (`gss_basis_counts`); the sigmoid
  network has `4N` parameters, `8` and `16` for `N = 2, 4` (`gss_net_param_count`).
* Simulation length (p. 344): sample moments of a simulated ergodic process converge in
  probability, for an ergodic measure-preserving system (`gss_moments_in_probability`) and for a
  positive Harris chain from every initial state (`gss_harris_in_probability`).
* Normalised regressors have mean zero and unit variance (`gss_normalise`, p. 345).
* Genetic search (initialisation 3, p. 340) is the algorithm of Ch 15 (`HMNonlinearEquations`);
  its only stated property, elitism, carries over (`gss_genetic_elitism`). No convergence claim.
-/

namespace HM.SimulationMethods

open Finset Filter Topology MeasureTheory

/-! ### Policies (6.22) -/

/-- HM, (6.22c), p. 337: the marginal-utility policy and the consumption policy determine each
other: for `C, Λ > 0` and `η > 0`, `Λ = C^{−η}` iff `C = Λ^{−1/η}`. -/
theorem gss_marginal_utility_policy {η C Λ : ℝ} (hη : 0 < η) (hC : 0 < C) (hΛ : 0 < Λ) :
    Λ = C ^ (-η) ↔ C = Λ ^ (-(1 / η)) := by
  constructor <;> intro h
  · rw [h, ← Real.rpow_mul hC.le, show -η * -(1 / η) = 1 by field_simp, Real.rpow_one]
  · rw [h, ← Real.rpow_mul hΛ.le, show -(1 / η) * -η = 1 by field_simp, Real.rpow_one]

/-- HM, (6.22a)–(6.22b) with (6.21a), p. 337: "we need only one of the two functions": the
capital policy `h_K(K, z) = e^zK^α + (1 − δ)K − h_C(K, z)` and the consumption policy determine
each other through the resource constraint. -/
theorem gss_policy_capital_consumption {α δ : ℝ} (hK hC : ℝ → ℝ → ℝ) :
    (∀ K z, hK K z = Real.exp z * K ^ α + (1 - δ) * K - hC K z) ↔
      ∀ K z, hC K z = Real.exp z * K ^ α + (1 - δ) * K - hK K z := by
  constructor <;> intro h K z <;> linarith [h K z]

/-! ### Simulation (6.23)–(6.24) and residuals (6.25)–(6.26) -/

/-- HM, (6.23), p. 337: the complete quadratic basis `x = [1, K, z, K², Kz, z²]`. -/
noncomputable def gssBasis (K z : ℝ) : Fin 6 → ℝ := ![1, K, z, K ^ 2, K * z, z ^ 2]

/-- HM, (6.24), p. 338: the simulated capital path for parameters `b` and shocks `z`:
`K_{t+1} = e^{z_t}K_t^α + (1 − δ)K_t − x_t'b`. -/
noncomputable def gssSim (α δ K0 : ℝ) (b : Fin 6 → ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => Real.exp (z t) * gssSim α δ K0 b z t ^ α + (1 - δ) * gssSim α δ K0 b z t -
      dotProduct (gssBasis (gssSim α δ K0 b z t) (z t)) b

/-- **HM, (6.24)**, p. 338: along the simulation, `C_t = x_t'b` and the resource constraint
(6.21a) `K_{t+1} = e^{z_t}K_t^α + (1 − δ)K_t − C_t` hold. -/
theorem eq_6_24 (α δ K0 : ℝ) (b : Fin 6 → ℝ) (z : ℕ → ℝ) (t : ℕ) :
    gssSim α δ K0 b z (t + 1) = Real.exp (z t) * gssSim α δ K0 b z t ^ α +
      (1 - δ) * gssSim α δ K0 b z t - dotProduct (gssBasis (gssSim α δ K0 b z t) (z t)) b ∧
    dotProduct (gssBasis (gssSim α δ K0 b z t) (z t)) b = b 0 + b 1 * gssSim α δ K0 b z t +
      b 2 * z t + b 3 * gssSim α δ K0 b z t ^ 2 + b 4 * (gssSim α δ K0 b z t * z t) +
      b 5 * z t ^ 2 := by
  refine ⟨rfl, ?_⟩
  simp [gssBasis, dotProduct, Fin.sum_univ_succ]
  ring

/-- HM, (6.25), p. 338: the `m`-node Euler residual `er = 1 − Σⱼ νⱼ β(C'ⱼ/C)^{−η}(1 − δ +
αe^{z'ⱼ}K'^{α−1})`, where `C'ⱼ` is next-period consumption at node `j`. -/
noncomputable def gssResidual {m : ℕ} (α β δ η C K' : ℝ) (ν C' z' : Fin m → ℝ) : ℝ :=
  1 - ∑ j, ν j * β * (C' j / C) ^ (-η) * (1 - δ + α * Real.exp (z' j) * K' ^ (α - 1))

/-- **HM, p. 338**: for `m = 1`, `ε_{t+1,1} = ε_{t+1}` and `ν₁ = 1`, (6.25) is the one-node Monte
Carlo residual `er_t = 1 − β(C_{t+1}/C_t)^{−η}(1 − δ + αe^{z_{t+1}}K_{t+1}^{α−1})`, and it vanishes
iff the realised Euler equation `C_t^{−η} = βC_{t+1}^{−η}(1 − δ + αe^{z_{t+1}}K_{t+1}^{α−1})`
holds (`C_t, C_{t+1} > 0`). -/
theorem gss_one_node_residual {α β δ η C C1 K1 z1 : ℝ} (hC : 0 < C) (hC1 : 0 < C1) :
    gssResidual α β δ η C K1 ![1] ![C1] ![z1] =
        1 - β * (C1 / C) ^ (-η) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1)) ∧
      (gssResidual α β δ η C K1 ![1] ![C1] ![z1] = 0 ↔
        C ^ (-η) = β * C1 ^ (-η) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1))) := by
  have h1 : gssResidual α β δ η C K1 ![1] ![C1] ![z1] =
      1 - β * (C1 / C) ^ (-η) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1)) := by
    simp [gssResidual]
  refine ⟨h1, ?_⟩
  rw [h1, Real.div_rpow hC1.le hC.le]
  have hCη : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  constructor <;> intro h
  · field_simp at h; linarith
  · rw [div_eq_mul_inv]
    have e : β * (C1 ^ (-η) * (C ^ (-η))⁻¹) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1)) =
        β * C1 ^ (-η) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1)) * (C ^ (-η))⁻¹ := by ring
    rw [e, ← h, mul_inv_cancel₀ hCη.ne', sub_self]

/-- **HM, (6.26)**, p. 339: the Gauss–Hermite version of the residual uses the nodes
`z_{t+1,j} = ρz_t + √2σxⱼ` and weights `νⱼ/√π`; this computes `E[g(ρz_t + ε)]`,
`ε ∼ N(0, σ²)`, as `π^{−1/2}∫g(ρz_t + √2σy)e^{−y²}dy`, and the rule is exact when `g` is a
polynomial of degree `< 2m` (Ch 5's `res_gauss_hermite`, from (14.31)). -/
theorem eq_6_26 (ρz : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) {m : ℕ} {ν x : Fin m → ℝ}
    (hG : Miao.NumericalMethods.nqIsGaussRule MeasureTheory.volume
      (fun y => Real.exp (-y ^ 2)) ν x) :
    (∫ e, g e ∂(ProbabilityTheory.gaussianReal ρz (Real.toNNReal (σ ^ 2))) =
      (√Real.pi)⁻¹ * ∫ y, g (√2 * σ * y + ρz) * Real.exp (-y ^ 2)) ∧
    ∀ q : Polynomial ℝ, q.natDegree < 2 * m →
      ∫ e, q.eval e ∂(ProbabilityTheory.gaussianReal ρz (Real.toNNReal (σ ^ 2))) =
        ∑ i, ν i / √Real.pi * q.eval (ρz + √2 * σ * x i) :=
  HM.WeightedResiduals.res_gauss_hermite ρz hσ g hG

/-! ### The update (6.28)–(6.31) -/

open Matrix in
/-- **HM, (6.28)**, p. 339: when `X'X` is invertible, `b₁ = (X'X)^{−1}X'y` minimises the sum of
squared errors `Σ_t (y_t − x_t'b)²` (Miao's `ni_leastSquares_optimal`). -/
theorem eq_6_28_optimal {T n : ℕ} (X : Matrix (Fin T) (Fin n) ℝ) (y : Fin T → ℝ)
    (h : IsUnit (Xᵀ * X).det) (b : Fin n → ℝ) :
    Miao.NumericalMethods.ni_ssr X y ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) ≤
      Miao.NumericalMethods.ni_ssr X y b :=
  Miao.NumericalMethods.ni_leastSquares_optimal X y h b

open Matrix in
/-- HM, (6.28)–(6.29), p. 339–340: the OLS update `b₁` satisfies the normal equations
`X'(y − Xb₁) = 0`; so `b` is a fixed point of the simulation-and-regression map, (6.29)
`0 = b − (X(b)'X(b))^{−1}X(b)'y(b)`, iff the regression errors at `b` are orthogonal to the
regressors, `X(b)'(y(b) − X(b)b) = 0`. -/
theorem eq_6_28_normal {T n : ℕ} (X : Matrix (Fin T) (Fin n) ℝ) (y : Fin T → ℝ)
    (h : IsUnit (Xᵀ * X).det) (b : Fin n → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) = 0 ∧
      (b - (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) = 0 ↔ Xᵀ *ᵥ (y - X *ᵥ b) = 0) := by
  refine ⟨Miao.NumericalMethods.ni_normal_equations X y h, ?_⟩
  have hinv : (Xᵀ * X)⁻¹ * (Xᵀ * X) = 1 := Matrix.nonsing_inv_mul _ h
  have hinv' : (Xᵀ * X) * (Xᵀ * X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  constructor <;> intro hb
  · have hb' : b = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) := sub_eq_zero.mp hb
    rw [mulVec_sub, mulVec_mulVec, hb', mulVec_mulVec, hinv', one_mulVec, sub_self]
  · rw [mulVec_sub, mulVec_mulVec] at hb
    have : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y := (sub_eq_zero.mp hb).symm
    rw [← this, mulVec_mulVec, hinv, one_mulVec, sub_self]

open Matrix in
/-- HM, p. 339: if the Euler residuals vanish along the simulation with `b₀` (`er_t = 0`, so
`y_t = (1 + er_t)C_t = C_t = x_t'b₀`), the OLS update returns `b₀`: an exact solution is a fixed
point of (6.24) + (6.28). -/
theorem gss_exact_is_fixed_point {T n : ℕ} (X : Matrix (Fin T) (Fin n) ℝ) (y : Fin T → ℝ)
    (h : IsUnit (Xᵀ * X).det) (b0 : Fin n → ℝ) (hy : y = X *ᵥ b0) :
    (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) = b0 := by
  rw [hy, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h,
    one_mulVec]

/-- **HM, (6.31)**, p. 345 (and p. 340): for every `ψ ≠ 0` the damped update
`Γ ↦ ψG(Γ) + (1 − ψ)Γ` has exactly the fixed points of `G`; so damping does not change the
solution of (6.29). -/
theorem eq_6_31_fixed_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (G : E → E) {ψ : ℝ}
    (hψ : ψ ≠ 0) (Γ : E) : ψ • G Γ + (1 - ψ) • Γ = Γ ↔ G Γ = Γ := by
  have e : ψ • G Γ + (1 - ψ) • Γ - Γ = ψ • (G Γ - Γ) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [← sub_eq_zero, e, smul_eq_zero, sub_eq_zero]
  exact or_iff_right hψ

/-- HM, (6.31), p. 345: the damped step `Γ_{s+1} = ψΓ* + (1 − ψ)Γ_s` is a convex combination;
its distance to the regression estimate is `Γ_{s+1} − Γ* = (1 − ψ)(Γ_s − Γ*)`. -/
theorem eq_6_31_step {E : Type*} [AddCommGroup E] [Module ℝ E] (ψ : ℝ) (Γs Γstar : E) :
    ψ • Γstar + (1 - ψ) • Γs - Γstar = (1 - ψ) • (Γs - Γstar) := by
  module

/-! ### The analytic solution for `η = δ = 1` -/

/-- **HM, p. 340** (initialisation 2): for `η = δ = 1` the policies `K' = αβe^zK^α` and
`C = (1 − αβ)e^zK^α` satisfy the resource constraint (6.21a), and the Euler integrand
`β(C'/C)^{−1}αe^{z'}K'^{α−1}` equals `1` at EVERY next-period shock `z'`; hence the residual (6.25)
vanishes for every set of nodes and weights summing to one (in particular for one-node Monte
Carlo and for Gauss–Hermite). -/
theorem gss_analytic_solution {α β K z : ℝ} (hα0 : 0 < α) (hαβ : α * β < 1) (hβ : 0 < β)
    (hK : 0 < K) {m : ℕ} (ν z' : Fin m → ℝ) (hν : ∑ j, ν j = 1) :
    α * β * Real.exp z * K ^ α = Real.exp z * K ^ α + (1 - 1) * K -
        (1 - α * β) * Real.exp z * K ^ α ∧
      gssResidual α β 1 1 ((1 - α * β) * Real.exp z * K ^ α) (α * β * Real.exp z * K ^ α) ν
        (fun j => (1 - α * β) * Real.exp (z' j) * (α * β * Real.exp z * K ^ α) ^ α) z' = 0 := by
  refine ⟨by ring, ?_⟩
  set K' := α * β * Real.exp z * K ^ α with hK'
  have hK'pos : 0 < K' := by positivity
  have hc : 0 < 1 - α * β := by linarith
  have hterm : ∀ j, ν j * β * ((1 - α * β) * Real.exp (z' j) * K' ^ α /
      ((1 - α * β) * Real.exp z * K ^ α)) ^ (-(1 : ℝ)) *
      (1 - 1 + α * Real.exp (z' j) * K' ^ (α - 1)) = ν j := by
    intro j
    rw [Real.rpow_neg_one, Real.rpow_sub hK'pos, Real.rpow_one]
    have h1 : 0 < Real.exp (z' j) := Real.exp_pos _
    have h2 : 0 < K' ^ α := Real.rpow_pos_of_pos hK'pos α
    have h3 : 0 < Real.exp z * K ^ α := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hK α)
    have h4 : K' = α * β * (Real.exp z * K ^ α) := by rw [hK']; ring
    have hc' : 1 - β * α ≠ 0 := by nlinarith
    rw [h4]
    field_simp
    ring
  unfold gssResidual
  rw [sum_congr rfl fun j _ => hterm j, hν, sub_self]

/-! ### Counts -/

/-- HM, p. 340: three methods × three policy functions × three initialisations × two
integration rules give `54` implementations; of the `13` successful ones (Table 6.3) `7 + 1 + 5`
use the three methods. -/
theorem gss_implementation_count : 3 * 3 * 3 * 2 = 54 ∧ 7 + 1 + 5 = 13 := by norm_num

/-- HM, pp. 345–346 and p. 356: complete polynomial bases. In two states the complete basis of
degree `d` has `C(d + 2, 2)` elements, `6, 10, 15` for `d = 2, 3, 4`; in the five states of the
limited participation model the degree-2 basis has `21` elements (Ch 5's `bs_complete_card`). -/
theorem gss_basis_counts :
    (HM.FunctionApproximation.multiComplete 2 2).card = 6 ∧
      (HM.FunctionApproximation.multiComplete 2 3).card = 10 ∧
      (HM.FunctionApproximation.multiComplete 2 4).card = 15 ∧
      (HM.FunctionApproximation.multiComplete 5 2).card = 21 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [(HM.WeightedResiduals.bs_complete_card _ _).1] <;> decide

/-- **Correction, HM p. 348**: "the ratio of the Euler equation residual of the former [the
network with `N = 4`] to the latter [degree `d = 2`] ranges from approximately 2 (`T = 20,000`)
to 0.25 (`T = 10,000`)". From the printed entries of Table 6.4 the ratios are
`1.424/5.613 ∈ (0.25, 0.26)` (`T = 10,000`), `3.227/16.00 ∈ (0.20, 0.21)` (`T = 20,000`) and
`3.570/6.565 ∈ (0.54, 0.55)` (`T = 50,000`); none is near 2. -/
theorem gss_table_6_4_ratios :
    (0.25 : ℝ) < 1.424e-6 / 5.613e-6 ∧ (1.424e-6 : ℝ) / 5.613e-6 < 0.26 ∧
      (0.20 : ℝ) < 3.227e-6 / 1.600e-5 ∧ (3.227e-6 : ℝ) / 1.600e-5 < 0.21 ∧
      (0.54 : ℝ) < 3.570e-6 / 6.565e-6 ∧ (3.570e-6 : ℝ) / 6.565e-6 < 0.55 := by
  norm_num

/-- HM, p. 346: the single-hidden-layer sigmoid network
`ĥ(k, z, γ) = Σ_{i=1}^{N} γ_{0i}/(1 + e^{−(γ_{i1} + γ_{i2}k + γ_{i3}z)})`. -/
noncomputable def gssNet {N : ℕ} (γ : Fin N → Fin 4 → ℝ) (k z : ℝ) : ℝ :=
  ∑ i, γ i 0 / (1 + Real.exp (-(γ i 1 + γ i 2 * k + γ i 3 * z)))

/-- HM, p. 346: the network `gssNet` has `4N` parameters (`γ : Fin N → Fin 4 → ℝ`): `8` for
`N = 2` and `16` for `N = 4`. -/
theorem gss_net_param_count (N : ℕ) :
    Fintype.card (Fin N × Fin 4) = 4 * N ∧ Fintype.card (Fin 2 × Fin 4) = 8 ∧
      Fintype.card (Fin 4 × Fin 4) = 16 := by
  simp [Fintype.card_prod, mul_comm]

/-! ### Simulation length: the law of large numbers (p. 344) -/

/-- **HM, p. 344**: "the first and second moments of time series estimated from this set
converge in probability to those constructed from the measure of the ergodic set". For an
ergodic measure-preserving system `θ` and an integrable `f` (a moment function of the state),
the time average `(1/T)Σ_{t<T} f(θᵗω)` converges in probability to `∫ f dμ` (almost surely, by
`sampleMean_consistent`, hence in probability). -/
theorem gss_moments_in_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f : Ω → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) :
    TendstoInMeasure μ (fun T ω => HM.DifferenceEquations.sampleMean (fun t => f (θ^[t] ω)) T)
      atTop (fun _ => ∫ ω, f ω ∂μ) := by
  refine tendstoInMeasure_of_tendsto_ae (fun T => ?_)
    (HM.DifferenceEquations.sampleMean_consistent hθ herg hfm hf)
  refine Measurable.aestronglyMeasurable ?_
  unfold HM.DifferenceEquations.sampleMean
  exact measurable_const.mul
    (Finset.measurable_sum _ fun t _ => hfm.comp (hθ.measurable.iterate t))

/-- **HM, p. 344, for a positive Harris chain** (Meyn–Tweedie's `lln_of_harris`, Theorem
17.0.1): if the simulated state follows a Harris chain with invariant probability `π`, then for
every `f ∈ L¹(π)` and every initial state `x`, the sample mean `(1/n)Σ_{k=1}^{n} f(Φ_k)`
converges in probability to `∫ f dπ`. -/
theorem gss_harris_in_probability {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {P : ProbabilityTheory.Kernel X X}
    [ProbabilityTheory.IsMarkovKernel P] {ψ : Measure X}
    (hHar : MeynTweedie.LimitTheorems.IsHarris P ψ) {piM : Measure X} [IsProbabilityMeasure piM]
    (hpiM : MeynTweedie.LimitTheorems.IsInvariant P piM) {f : X → ℝ} (hfm : Measurable f)
    (hfi : Integrable f piM) (x : X) :
    TendstoInMeasure (MeynTweedie.LimitTheorems.pathKernel P x)
      (fun n ω => MeynTweedie.LimitTheorems.pathSum f n ω / n) atTop (fun _ => ∫ y, f y ∂piM) := by
  have := MeynTweedie.LimitTheorems.isMarkovKernel_pathKernel P
  exact tendstoInMeasure_of_tendsto_ae
    (fun n => ((MeynTweedie.LimitTheorems.measurable_pathSum hfm n).div_const _)
      |>.aestronglyMeasurable)
    (MeynTweedie.LimitTheorems.lln_of_harris hHar hpiM hfm hfi x)

/-! ### Regressor normalisation (p. 345) -/

/-- HM, p. 345: normalising a regressor column `v` (`T ≥ 1` observations) by its mean `m` and
standard deviation `s > 0`, `w_t = (v_t − m)/s`, gives a column with mean zero and unit variance. -/
theorem gss_normalise {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) {s : ℝ} (hs : 0 < s)
    (hvar : (T : ℝ)⁻¹ * ∑ t, (v t - (T : ℝ)⁻¹ * ∑ u, v u) ^ 2 = s ^ 2) :
    (T : ℝ)⁻¹ * ∑ t, (v t - (T : ℝ)⁻¹ * ∑ u, v u) / s = 0 ∧
      (T : ℝ)⁻¹ * ∑ t, ((v t - (T : ℝ)⁻¹ * ∑ u, v u) / s) ^ 2 = 1 := by
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  constructor
  · rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · simp_rw [div_pow]
    rw [← sum_div, mul_div_assoc', hvar]
    field_simp

/-! ### Genetic search (initialisation 3, p. 340) -/

/-- HM, p. 340, initialisation by genetic search (Ch 15, `HMNonlinearEquations.Genetic`): with
elitism (the best parameter vector of the old population replaces one member of the new
population), the best fitness, e.g. minus the sum of squared Euler residuals (6.27), never
decreases from one generation to the next. The book makes no convergence claim. -/
theorem gss_genetic_elitism {X : Type*} {n : ℕ} (hn : 0 < n) (ssr : X → ℝ) (P P' : Fin n → X)
    (ib iw : Fin n) (hbest : ∀ i, -ssr (P i) ≤ -ssr (P ib)) :
    univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i => -ssr (P i)) ≤
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i => -ssr (Function.update P' iw (P ib) i)) :=
  HM.NonlinearEquations.elitism_best_monotone hn (fun x => -ssr x) P P' ib iw hbest

end HM.SimulationMethods

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The limited participation model of money

HM, §6.3.4, pp. 349–360: a cash-in-advance economy with capital in which firms borrow their wage
bill from a bank that receives the monetary injection after households have chosen their
deposits (Christiano, Eichenbaum and Evans, 1997).

* Bank and producer: bank profit (6.32) (`eq_6_32`); the producer's marginal products, first-order
  conditions (6.36a)–(6.36b) in scaled form and zero profit under constant returns (`eq_6_36`,
  `lp_output_partials`).
* Household: (6.42a) (`eq_6_42a`), the labour supply (6.42b) (`eq_6_42b`), the scaling of the
  three Euler equations (6.42c)–(6.42e) (`eq_6_42cde`) and of the complementarity condition
  (6.42f) (`eq_6_42f`).
* The wage bill (6.43) (`eq_6_43`), the cash-in-advance constraint (6.44a)–(6.44c) (`eq_6_44`),
  and the reduction of the budget constraint to the resource constraint (6.45) (`eq_6_45`).
* The stationary equilibrium (6.46a)–(6.46e) (`eq_6_46a`, …, `eq_6_46e`); the constraint binds iff
  `μ > βa^{1−η}` (`lp_cia_binds_iff`); `y/L` depends on `y/k` only (`lp_yL_of_yk`); steady-state
  hours are strictly decreasing in money growth: money is not superneutral
  (`lp_not_superneutral`).
* The solution procedure on pp. 356–357: hours from the wage bill (`lp_hours_from_wagebill`) and
  the case split for consumption, which yields the unique pair `(c, ξ)` satisfying (6.42a),
  (6.44a)–(6.44b) and complementarity (`lp_cia_solution`); the variable count `13 = 3 + 10`
  (`lp_count`).
-/

namespace HM.SimulationMethods

/-! ### Bank and producer -/

/-- **HM, (6.32)**, p. 351: bank profit
`q(B + M' − M)/P − qB/P = q(M' − M)/P`. -/
theorem eq_6_32 (q B M M' P : ℝ) : q * (B + M' - M) / P - q * B / P = q * ((M' - M) / P) := by
  ring

/-- HM, (6.33), p. 351: the partial derivatives of `Y = ZK^α(AL)^{1−α}` are
`∂Y/∂L = (1 − α)Y/L` and `∂Y/∂K = αY/K` (`K, L, A > 0`). -/
theorem lp_output_partials {α Z A K L : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun l => Z * K ^ α * (A * l) ^ (1 - α))
      ((1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L) L ∧
    HasDerivAt (fun k => Z * k ^ α * (A * L) ^ (1 - α))
      (α * (Z * K ^ α * (A * L) ^ (1 - α)) / K) K := by
  have hAL : 0 < A * L := mul_pos hA hL
  constructor
  · have h1 : HasDerivAt (fun l => A * l) A L := by simpa using (hasDerivAt_id L).const_mul A
    have h := (h1.rpow_const (p := 1 - α) (Or.inl hAL.ne')).const_mul (Z * K ^ α)
    convert h using 1
    rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hAL.le,
      show (1 - α) = -α + 1 by ring, Real.rpow_add_one hAL.ne']
    field_simp
    rw [show (-α + 1) * Z * (A * L) ^ (-α) * (A * L) ^ α =
      (-α + 1) * Z * ((A * L) ^ (-α) * (A * L) ^ α) by ring, ← Real.rpow_add hAL,
      neg_add_cancel, Real.rpow_zero, mul_one]
  · have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul Z
      |>.mul_const ((A * L) ^ (1 - α))
    convert h using 1
    rw [Real.rpow_sub_one hK.ne']
    field_simp

/-- **HM, (6.36a)–(6.36b)**, p. 351: with `w = W/(AP)`, `k = K/A`, the producer's conditions
`(1 − α)Y/L = qW/P` and `αY/K = r` (marginal products equal to the costs, `lp_output_partials`)
are `qw = (1 − α)Zk^αL^{−α}` and `r = αZk^{α−1}L^{1−α}`; at these prices profits (6.35)
`Y − qWL/P − rK` are zero. -/
theorem eq_6_36 {α Z A K L q W P r : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hP : 0 < P) :
    ((1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L = q * (W / P) ↔
        q * (W / (A * P)) = (1 - α) * Z * (K / A) ^ α * L ^ (-α)) ∧
      (α * (Z * K ^ α * (A * L) ^ (1 - α)) / K = r ↔
        r = α * Z * (K / A) ^ (α - 1) * L ^ (1 - α)) ∧
      ((1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L = q * (W / P) →
        α * (Z * K ^ α * (A * L) ^ (1 - α)) / K = r →
        Z * K ^ α * (A * L) ^ (1 - α) - q * (W / P) * L - r * K = 0) := by
  have hK' : 0 < K / A := div_pos hK hA
  have hY1 : (1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L =
      A * ((1 - α) * Z * (K / A) ^ α * L ^ (-α)) := by
    rw [Real.div_rpow hK.le hA.le, Real.mul_rpow hA.le hL.le, Real.rpow_neg hL.le,
      show (1 - α) = -α + 1 by ring, Real.rpow_add_one hA.ne', Real.rpow_add_one hL.ne',
      Real.rpow_neg hA.le]
    have := Real.rpow_pos_of_pos hA α
    have := Real.rpow_pos_of_pos hL α
    field_simp
    rw [show (-α + 1) * Z * L ^ (-α) * L ^ α = (-α + 1) * Z * (L ^ (-α) * L ^ α) by ring,
      ← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero, mul_one]
  have hY2 : α * (Z * K ^ α * (A * L) ^ (1 - α)) / K = α * Z * (K / A) ^ (α - 1) * L ^ (1 - α) := by
    rw [Real.div_rpow hK.le hA.le, Real.mul_rpow hA.le hL.le, Real.rpow_sub_one hK.ne',
      Real.rpow_sub_one hA.ne', show (1 - α) = -α + 1 by ring, Real.rpow_add_one hA.ne',
      Real.rpow_neg hA.le]
    have := Real.rpow_pos_of_pos hA α
    field_simp
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · rw [hY1]
    constructor <;> intro h
    · field_simp; field_simp at h; linarith
    · rw [show q * (W / P) = A * (q * (W / (A * P))) by field_simp, h]
  · rw [hY2]; exact eq_comm
  · have e1 : q * (W / P) * L = (1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) := by
      rw [← h1]; field_simp
    have e2 : r * K = α * (Z * K ^ α * (A * L) ^ (1 - α)) := by rw [← h2]; field_simp
    rw [e1, e2]; ring

/-! ### Household first-order conditions (6.42) -/

/-- **HM, (6.42a)**, p. 353: `u_C = Λ + Ξ` with `u_C = (C − θ/(1+ν)AL^{1+ν})^{−η}`, `C = Ac`,
`λ = A^ηΛ`, `ξ = A^ηΞ` is `λ + ξ = (c − θ/(1+ν)L^{1+ν})^{−η}`. -/
theorem eq_6_42a {η θ ν A c L Λ Ξ : ℝ} (hA : 0 < A) (hx : 0 < c - θ / (1 + ν) * L ^ (1 + ν))
    (h : Λ + Ξ = (A * c - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (-η)) :
    A ^ η * Λ + A ^ η * Ξ = (c - θ / (1 + ν) * L ^ (1 + ν)) ^ (-η) := by
  rw [← mul_add]; exact eq_6_19a hA hx h

/-- **HM, (6.42b)**, p. 353, labour supply: with `Λ + Ξ = u_C > 0`, the condition
`−u_Cθ AL^ν + (Λ + Ξ)W/P = 0` holds iff `L = (w/θ)^{1/ν}`, `w = W/(AP)` (`L, w, θ, ν > 0`). -/
theorem eq_6_42b {θ ν A L W P uC : ℝ} (hA : 0 < A) (hP : 0 < P) (hL : 0 < L) (hθ : 0 < θ)
    (hν : 0 < ν) (hu : 0 < uC) (hw : 0 < W / (A * P)) :
    -(uC * θ * A * L ^ ν) + uC * (W / P) = 0 ↔ L = (W / (A * P) / θ) ^ (1 / ν) := by
  have step : -(uC * θ * A * L ^ ν) + uC * (W / P) = 0 ↔ L ^ ν = W / (A * P) / θ := by
    constructor <;> intro h
    · have : uC * A * (θ * L ^ ν - W / (A * P)) = 0 := by
        have e : uC * (W / P) = uC * A * (W / (A * P)) := by field_simp
        linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 (mul_pos hu hA).ne'
      · rw [eq_div_iff hθ.ne']; linarith
    · have e : uC * (W / P) = uC * A * (θ * (W / (A * P) / θ)) := by field_simp
      rw [e, ← h]; ring
  rw [step]
  have hc : 0 < W / (A * P) / θ := div_pos hw hθ
  constructor <;> intro h
  · rw [← h, ← Real.rpow_mul hL.le, mul_one_div_cancel hν.ne', Real.rpow_one]
  · rw [h, ← Real.rpow_mul hc.le, one_div_mul_cancel hν.ne', Real.rpow_one]

/-- **HM, (6.42c)–(6.42e)**, p. 353: scaling of the Euler equations. With `Λ = A^{−η}λ`,
`Ξ = A^{−η}ξ`, `A' = aA` and `π' = P'/P`, the unscaled conditions (state by state, before taking
expectations) `Λ = βΛ'(1 − δ + r')`, `Λ/P = βΛ'q'/P'`, `Λ/P = β(Λ' + Ξ')/P'` are
`λ = βa^{−η}λ'(1 − δ + r')`, `λ = βa^{−η}λ'q'/π'`, `λ = βa^{−η}(λ' + ξ')/π'`. -/
theorem eq_6_42cde {β η a A P P' lam lam' xi' R q' : ℝ} (ha : 0 < a) (hA : 0 < A) (hP : 0 < P)
    (hP' : 0 < P') :
    (A ^ (-η) * lam = β * ((a * A) ^ (-η) * lam') * R ↔ lam = β * a ^ (-η) * (lam' * R)) ∧
    (A ^ (-η) * lam / P = β * ((a * A) ^ (-η) * lam') * q' / P' ↔
      lam = β * a ^ (-η) * (lam' * q' / (P' / P))) ∧
    (A ^ (-η) * lam / P = β * ((a * A) ^ (-η) * lam' + (a * A) ^ (-η) * xi') / P' ↔
      lam = β * a ^ (-η) * ((lam' + xi') / (P' / P))) := by
  have hAη : 0 < A ^ (-η) := Real.rpow_pos_of_pos hA _
  rw [Real.mul_rpow ha.le hA.le]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h
    · have : A ^ (-η) * (lam - β * a ^ (-η) * (lam' * R)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hAη.ne'
      · linarith
    · rw [h]; ring
  · constructor <;> intro h
    · field_simp at h ⊢
      linarith
    · rw [h]; field_simp
  · constructor <;> intro h
    · field_simp at h ⊢
      linarith
    · rw [h]; field_simp

/-- **HM, (6.42f)**, p. 353: with `Ξ = A^{−η}ξ`, `X = xA₋P₋`, `A = aA₋`, `P = πP₋`,
`W = wAP`, `C = Ac`, the complementarity condition `Ξ(X/P + WL/P − C) = 0` is
`ξ(x/(aπ) + wL − c) = 0`. -/
theorem eq_6_42f {η a pin Am Pm x w L c xi : ℝ} (ha : 0 < a) (hpin : 0 < pin) (hAm : 0 < Am)
    (hPm : 0 < Pm) :
    (a * Am) ^ (-η) * xi * (x * Am * Pm / (pin * Pm) + w * (a * Am) * (pin * Pm) * L / (pin * Pm) -
        (a * Am) * c) = 0 ↔ xi * (x / (a * pin) + w * L - c) = 0 := by
  have hAη : 0 < (a * Am) ^ (-η) := Real.rpow_pos_of_pos (mul_pos ha hAm) _
  have e : x * Am * Pm / (pin * Pm) + w * (a * Am) * (pin * Pm) * L / (pin * Pm) - (a * Am) * c =
      (a * Am) * (x / (a * pin) + w * L - c) := by
    field_simp
  rw [e, show (a * Am) ^ (-η) * xi * ((a * Am) * (x / (a * pin) + w * L - c)) =
    ((a * Am) ^ (-η) * (a * Am)) * (xi * (x / (a * pin) + w * L - c)) by ring,
    mul_eq_zero, or_iff_right (mul_pos hAη (mul_pos ha hAm)).ne']

/-! ### Wage bill, cash in advance and the resource constraint -/

/-- **HM, (6.43)**, p. 353: the producer borrows its wage bill, `WL = B + M' − M`, and
`M = B + X`; with `A = aA₋`, `P = πP₋`, `m' = M'/(AP)`, `x = X/(A₋P₋)`, the scaled wage bill is
`wL = (B + M' − M)/(AP) = m' − x/(aπ)`. -/
theorem eq_6_43 {a pin Am Pm B X M M' W L : ℝ} (ha : 0 < a) (hpin : 0 < pin) (hAm : 0 < Am)
    (hPm : 0 < Pm) (hloan : W * L = B + M' - M) (hM : M = B + X) :
    W / (a * Am * (pin * Pm)) * L = (B + M' - M) / (a * Am * (pin * Pm)) ∧
      (B + M' - M) / (a * Am * (pin * Pm)) =
        M' / (a * Am * (pin * Pm)) - X / (Am * Pm) / (a * pin) := by
  refine ⟨by rw [← hloan]; field_simp, ?_⟩
  rw [hM]; field_simp; ring

/-- **HM, (6.44a)–(6.44c)**, p. 354: (i) the cash-in-advance constraint (6.38) `C ≤ (X + WL)/P`
in scaled form is `c ≤ x/(aπ) + wL`, which by (6.43) is `c ≤ m'` (6.44b); (ii) if `ξ > 0`,
complementarity (6.42f) forces `c = m'` (6.44a); (iii) `M' = μM` gives `m' = μm/(aπ)` (6.44c). -/
theorem eq_6_44 {a pin μ m m' x wL c xi Am Pm M M' : ℝ} (ha : 0 < a) (hpin : 0 < pin) (hAm : 0 < Am)
    (hPm : 0 < Pm) (h43 : wL = m' - x / (a * pin)) :
    (c ≤ x / (a * pin) + wL ↔ c ≤ m') ∧
      (0 < xi → xi * (x / (a * pin) + wL - c) = 0 → c = m') ∧
      (M' = μ * M → m = M / (Am * Pm) → m' = M' / (a * Am * (pin * Pm)) →
        m' = μ * m / (a * pin)) := by
  refine ⟨by rw [h43]; constructor <;> intro h <;> linarith, fun hxi hcs => ?_,
    fun hM hm hm' => ?_⟩
  · rcases mul_eq_zero.mp hcs with h | h
    · exact absurd h hxi.ne'
    · rw [h43] at h; linarith
  · rw [hm', hM, hm]; field_simp

/-- **HM, (6.45)**, p. 354: in equilibrium the household budget (6.39) (with equality) reduces to
the resource constraint `K' = Y + (1 − δ)K − C`: use the bank's profit (6.32)
`D^B = q(M' − M)/P`, zero producer profit `Y = qWL/P + rK`, the loan market `WL = B + M' − M`, and
`M = X + B`, `M' = X' + B'`. -/
theorem eq_6_45 {K K' X X' B B' M M' P W L r δ q C Y DB : ℝ} (hP : 0 < P)
    (hbud : K' - K + ((X' - X) + (B' - B)) / P =
      W / P * L + (r - δ) * K + (q - 1) * B / P + DB - C)
    (hDB : DB = q * (M' - M) / P) (hY : Y = q * (W / P) * L + r * K)
    (hloan : W * L = B + M' - M) (hM : M = X + B) (hM' : M' = X' + B') :
    K' = Y + (1 - δ) * K - C := by
  have e1 : W / P * L = (B + M' - M) / P := by rw [← hloan]; field_simp
  have e2 : q * (W / P) * L = q * ((B + M' - M) / P) := by rw [mul_assoc, e1]
  rw [hY, e2]
  rw [e1, hDB] at hbud
  rw [hM, hM'] at hbud ⊢
  field_simp at hbud ⊢
  linarith

/-- HM, (6.45a)–(6.45c), p. 354: dividing `K' = Y + (1 − δ)K − C` by `A` (`A' = aA`) gives
`ak' = (1 − δ)k + i` with `i = y − c`. -/
theorem eq_6_45_scaled {a A k k' y c δ : ℝ} (hA : 0 < A)
    (h : a * A * k' = A * y + (1 - δ) * (A * k) - A * c) :
    a * k' = (1 - δ) * k + (y - c) := by
  have : A * (a * k' - ((1 - δ) * k + (y - c))) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hA.ne'
  · linarith

/-! ### The stationary equilibrium (6.46) -/

/-- **HM, (6.46a)**, p. 354: in the stationary equilibrium (6.44c) `m = μm/(aπ)` (`m > 0`)
gives `π = μ/a`. -/
theorem eq_6_46a {a pin μ m : ℝ} (ha : 0 < a) (hpin : 0 < pin) (hm : 0 < m)
    (h : m = μ * m / (a * pin)) : pin = μ / a := by
  field_simp at h ⊢
  nlinarith

/-- **HM, (6.46b)**, p. 354: (6.42c) at the stationary point with `r = α(y/k)` (6.36b),
`1 = βa^{−η}(1 − δ + α(y/k))`, holds iff `y/k = (a^η − β(1 − δ))/(αβ)`. -/
theorem eq_6_46b {α β δ η a yk : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) :
    1 = β * a ^ (-η) * (1 - δ + α * yk) ↔ yk = (a ^ η - β * (1 - δ)) / (α * β) := by
  rw [show 1 - δ + α * yk = α * yk + 1 * (1 - δ + 0) by ring]
  exact eq_6_20b hα hβ ha

/-- **HM, (6.46c)**, p. 354, the Fisher equation: if `1 = βa^{−η}(1 − δ + r)` (6.42c) and
`λ = βa^{−η}λq/π` (6.42d) with `λ > 0`, then `q = π(1 − δ + r)`; also `q = μa^{η−1}/β` when
`π = μ/a`. -/
theorem eq_6_46c {β δ η a pin r q lam μ : ℝ} (hβ : 0 < β) (ha : 0 < a) (hpin : 0 < pin)
    (hlam : 0 < lam)
    (h42c : 1 = β * a ^ (-η) * (1 - δ + r)) (h42d : lam = β * a ^ (-η) * (lam * q / pin))
    (hpinμ : pin = μ / a) : q = pin * (1 - δ + r) ∧ q = μ * a ^ (η - 1) / β := by
  have haη : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  rw [Real.rpow_neg ha.le] at h42c h42d
  have hq : q = pin * a ^ η / β := by
    field_simp at h42d ⊢; nlinarith
  have hr : 1 - δ + r = a ^ η / β := by field_simp at h42c ⊢; linarith
  refine ⟨by rw [hq, hr]; ring, ?_⟩
  rw [hq, hpinμ, Real.rpow_sub_one ha.ne']
  field_simp

/-- **HM, (6.46d)**, p. 354: if `λ = βa^{−η}(λ + ξ)/π` (6.42e) and `q = πa^η/β` (from (6.42d)),
then `ξ = λ(q − 1)`. -/
theorem eq_6_46d {β η a pin q lam xi : ℝ} (hβ : 0 < β) (ha : 0 < a) (hpin : 0 < pin)
    (h42e : lam = β * a ^ (-η) * ((lam + xi) / pin)) (hq : q = pin * a ^ η / β) :
    xi = lam * (q - 1) := by
  have haη : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  rw [Real.rpow_neg ha.le] at h42e
  rw [hq]
  field_simp at h42e ⊢
  linarith

/-- **HM, p. 354–355**: in the stationary equilibrium (`λ > 0`, `ξ = λ(q − 1)`,
`q = μa^{η−1}/β`), the cash-in-advance constraint binds (`ξ > 0`) iff the nominal interest rate
is positive (`q > 1`) iff `μ > βa^{1−η}`. -/
theorem lp_cia_binds_iff {β η a μ q lam xi : ℝ} (hβ : 0 < β) (ha : 0 < a) (hlam : 0 < lam)
    (hxi : xi = lam * (q - 1)) (hq : q = μ * a ^ (η - 1) / β) :
    (0 < xi ↔ 1 < q) ∧ (1 < q ↔ β * a ^ (1 - η) < μ) := by
  have h1 : 0 < a ^ (η - 1) := Real.rpow_pos_of_pos ha _
  have h2 : a ^ (1 - η) * a ^ (η - 1) = 1 := by
    rw [← Real.rpow_add ha, show 1 - η + (η - 1) = 0 by ring, Real.rpow_zero]
  refine ⟨?_, ?_⟩
  · rw [hxi, mul_pos_iff_of_pos_left hlam, sub_pos]
  · rw [hq, one_lt_div hβ]
    constructor <;> intro h
    · have := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos ha (1 - η))
      rw [← mul_assoc, mul_comm (a ^ (1 - η)) μ, mul_assoc, h2, mul_one] at this
      linarith
    · have := mul_lt_mul_of_pos_right h h1
      rw [mul_assoc, h2, mul_one] at this
      exact this

/-- **HM, (6.46e)**, p. 355: labour supply `L^ν = w/θ` (6.42b) and labour demand
`qw = (1 − α)y/L` (6.36a) give `L^ν = (1/q)((1 − α)/θ)(y/L)`. -/
theorem eq_6_46e {α θ ν q w L y : ℝ} (hθ : 0 < θ) (hq : 0 < q) (hs : L ^ ν = w / θ)
    (hd : q * w = (1 - α) * (y / L)) : L ^ ν = 1 / q * ((1 - α) / θ) * (y / L) := by
  rw [hs, show w = (1 - α) * (y / L) / q by rw [eq_div_iff hq.ne', mul_comm]; exact hd]
  field_simp

/-- HM, p. 355: "`y/L` is a function of `y/k`": with `y = k^αL^{1−α}` (`k, L > 0`, `α < 1`),
`y/L = (y/k)^{α/(α−1)}`. -/
theorem lp_yL_of_yk {α k L : ℝ} (hα1 : α < 1) (hk : 0 < k) (hL : 0 < L) :
    k ^ α * L ^ (1 - α) / L = (k ^ α * L ^ (1 - α) / k) ^ (α / (α - 1)) := by
  have hkL : 0 < k / L := div_pos hk hL
  have e1 : k ^ α * L ^ (1 - α) / L = (k / L) ^ α := by
    rw [Real.div_rpow hk.le hL.le, show (1 - α) = -α + 1 by ring, Real.rpow_add_one hL.ne',
      Real.rpow_neg hL.le]
    have := Real.rpow_pos_of_pos hL α
    field_simp
  have e2 : k ^ α * L ^ (1 - α) / k = (k / L) ^ (α - 1) := by
    rw [Real.div_rpow hk.le hL.le, Real.rpow_sub_one hk.ne', show (1 - α) = -(α - 1) by ring,
      Real.rpow_neg hL.le, Real.rpow_sub_one hL.ne']
    have := Real.rpow_pos_of_pos hL α
    have := Real.rpow_pos_of_pos hk α
    field_simp
  rw [e1, e2, ← Real.rpow_mul hkL.le, mul_div_cancel₀ _ (by linarith : α - 1 ≠ 0)]

/-- **Money is not superneutral** (HM, p. 355): with `y/L = Y₀ > 0` independent of `μ`
(`lp_yL_of_yk`, (6.46b)) and `q = μa^{η−1}/β` (6.46c), steady-state hours
`L(μ) = (Y₀(1 − α)/(θq(μ)))^{1/ν}` from (6.46e) are strictly decreasing in `μ > 0`. -/
theorem lp_not_superneutral {α β θ ν η a Y0 : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hθ : 0 < θ)
    (hν : 0 < ν) (ha : 0 < a) (hY : 0 < Y0) :
    StrictAntiOn (fun μ => (1 / (μ * a ^ (η - 1) / β) * ((1 - α) / θ) * Y0) ^ (1 / ν))
      (Set.Ioi 0) := by
  intro μ₁ h₁ μ₂ h₂ hlt
  have h1 : 0 < a ^ (η - 1) := Real.rpow_pos_of_pos ha _
  have hc : 0 < (1 - α) / θ * Y0 := mul_pos (div_pos (by linarith) hθ) hY
  have hpos : ∀ μ : ℝ, 0 < μ → 0 < 1 / (μ * a ^ (η - 1) / β) * ((1 - α) / θ) * Y0 :=
    fun μ hμ => by
      rw [mul_assoc]; exact mul_pos (one_div_pos.mpr (div_pos (mul_pos hμ h1) hβ)) hc
  refine Real.rpow_lt_rpow (hpos μ₂ h₂).le ?_ (one_div_pos.mpr hν)
  rw [mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ hc
  have hm1 : 0 < μ₁ * a ^ (η - 1) / β := div_pos (mul_pos (Set.mem_Ioi.mp h₁) h1) hβ
  apply one_div_lt_one_div_of_lt hm1
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt h1) hβ

/-! ### The solution procedure (pp. 356–357) -/

/-- HM, p. 356: "The labor supply condition (6.42b) allows us to determine working hours and the
real wage from the wage bill": for a wage bill `wL = b > 0`, `θL^ν = w` with `w = b/L` has the
unique positive solution `L = (b/θ)^{1/(1+ν)}` (`θ, ν > 0`). -/
theorem lp_hours_from_wagebill {θ ν b L : ℝ} (hθ : 0 < θ) (hν : 0 < ν) (hb : 0 < b)
    (hL : 0 < L) : θ * L ^ ν = b / L ↔ L = (b / θ) ^ (1 / (1 + ν)) := by
  have hc : 0 < b / θ := div_pos hb hθ
  have hne : (1 + ν) ≠ 0 := by linarith
  have step : θ * L ^ ν = b / L ↔ L ^ (1 + ν) = b / θ := by
    rw [add_comm, Real.rpow_add_one hL.ne']
    constructor <;> intro h
    · field_simp at h ⊢; linarith
    · field_simp at h ⊢; linarith
  rw [step]
  constructor <;> intro h
  · rw [← h, ← Real.rpow_mul hL.le, mul_one_div_cancel hne, Real.rpow_one]
  · rw [h, ← Real.rpow_mul hc.le, one_div_mul_cancel hne, Real.rpow_one]

/-- **The consumption step of the solution procedure** (HM, pp. 356–357). Let `h = θ/(1+ν)L^{1+ν}`,
`λ > 0` (from the policy `ĥ_λ`), `m' > h` (from (6.44c)) and `η > 0`. A pair `(c, ξ)` with `c > h`
satisfies (6.42a) `λ + ξ = (c − h)^{−η}`, `ξ ≥ 0`, the constraint (6.44b) `c ≤ m'` and
complementarity `ξ(m' − c) = 0` ((6.42f) with (6.43)) iff it is the pair the book's procedure
selects: if `(m' − h)^{−η} > λ` (try `c = m'`: "the rhs exceeds λ"), then `c = m'` and
`ξ = (m' − h)^{−η} − λ`; otherwise `ξ = 0` and `c = h + λ^{−1/η}` solves (6.42a). In particular
the procedure is well defined and its outcome is the unique solution of the KKT conditions. -/
theorem lp_cia_solution {η lam m' h : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hm : h < m') (c xi : ℝ)
    (hc : h < c) :
    (lam + xi = (c - h) ^ (-η) ∧ 0 ≤ xi ∧ c ≤ m' ∧ xi * (m' - c) = 0) ↔
      if lam < (m' - h) ^ (-η) then c = m' ∧ xi = (m' - h) ^ (-η) - lam
      else xi = 0 ∧ c = h + lam ^ (-(1 / η)) := by
  have hneg : -η < 0 := by linarith
  have hcm : 0 < c - h := by linarith
  have hmm : 0 < m' - h := by linarith
  have hinv : (lam ^ (-(1 / η))) ^ (-η) = lam := by
    rw [← Real.rpow_mul hlam.le, show -(1 / η) * -η = 1 by field_simp, Real.rpow_one]
  have hinv' : ∀ y : ℝ, 0 < y → (y ^ (-η)) ^ (-(1 / η)) = y := fun y hy => by
    rw [← Real.rpow_mul hy.le, show -η * -(1 / η) = 1 by field_simp, Real.rpow_one]
  split_ifs with hlt
  · constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases mul_eq_zero.mp h4 with h5 | h5
      · -- `ξ = 0`: then `(c − h)^{−η} = λ < (m' − h)^{−η}`, so `c > m'`, a contradiction
        exfalso
        rw [h5, add_zero] at h1
        rcases h3.lt_or_eq with h6 | h6
        · have := Real.rpow_lt_rpow_of_neg hcm (by linarith : c - h < m' - h) hneg
          linarith
        · rw [h6] at h1; linarith
      · have hc' : c = m' := by linarith
        refine ⟨hc', ?_⟩
        rw [← hc']; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1, h2]; ring, by rw [h2]; linarith, by rw [h1], by rw [h1, sub_self,
        mul_zero]⟩
  · rw [not_lt] at hlt
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases mul_eq_zero.mp h4 with h5 | h5
      · refine ⟨h5, ?_⟩
        rw [h5, add_zero] at h1
        rw [h1, hinv' _ hcm]; ring
      · have hc' : c = m' := by linarith
        rw [hc'] at h1
        have hxi : xi = 0 := by linarith
        refine ⟨hxi, ?_⟩
        rw [hxi, add_zero] at h1
        rw [hc', h1, hinv' _ hmm]; ring
    · rintro ⟨h1, h2⟩
      have hce : c - h = lam ^ (-(1 / η)) := by rw [h2]; ring
      refine ⟨by rw [h1, add_zero, hce, hinv], le_of_eq h1.symm, ?_, by rw [h1, zero_mul]⟩
      -- `(c − h)^{−η} = λ ≥ (m' − h)^{−η}` forces `c ≤ m'`
      by_contra hgt
      rw [not_le] at hgt
      have := Real.rpow_lt_rpow_of_neg hmm (by linarith : m' - h < c - h) hneg
      rw [hce, hinv] at this
      linarith

/-- HM, pp. 355–356: the model has `13` endogenous variables, the three states `k', m', x'` and the
`10` jump variables `y, c, i, L, w, r, q, π, λ, ξ`; the three Euler equations (6.42c)–(6.42e)
determine the parameters of three policy functions. -/
theorem lp_count : 3 + 10 = 13 ∧ Fintype.card (Fin 3 ⊕ Fin 10) = 13 := by simp

end HM.SimulationMethods

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems of Chapter 6

HM, pp. 362–368. The analytic parts of Problems 6.2, 6.4, 6.5 and 6.6. Problems 6.1 and 6.3 and
the computational parts of the others are listed in the source map.

* **Problem 6.2** (decentralised small open economy): with the firm's financing identities the
  consumer's budget aggregates to the binding flow budget (6.13) (`problem_6_2_budget`), so
  (6.19g) follows from `eq_6_19g`; as printed (with `−B_t` on the left AND `(1 + r_t)B_t` on the
  right) it double-counts the bond (`problem_6_2_budget_printed`). The net payout to shareholders
  is the cash flow whatever the mix of retained earnings and new shares
  (`problem_6_2_payout`); the firm's and the consumer's labour conditions give (6.19b)
  (`problem_6_2_hours`); the firm's capital condition with the SDF `M = βΛ'/Λ` is (6.15d)
  (`problem_6_2_firm_capital`).
* **Problem 6.4**, part 1 (preference shock `θ_t`): the partial derivatives of
  `C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)` (`problem_6_4_partials`), the scaled static condition
  (`problem_6_4_labour`), the extended-path Euler equation with `θ_t ≠ θ_{t+1}`
  (`problem_6_4_euler`), and the labour-supply shift (`problem_6_4_supply_shift`).
* **Problem 6.5**, parts 1–2 (Lucas 1990): the marginal utilities (`problem_6_5_partials`),
  human capital and physical capital grow at the factor `1 + Dv^γ` on the balanced growth path
  (`problem_6_5_growth`), the balanced-growth Euler equation `1 = βg^{−η}(1 + (1 − τ_r)r)`
  (`problem_6_5_bgp_euler`), the CES technology is homogeneous of degree one
  (`problem_6_5_ces_homogeneous`) and factor payments exhaust output (`problem_6_5_euler_thm`).
* **Problem 6.6**, parts 1–4 (home production): the composite's marginal rate of substitution
  (`problem_6_6_mrs`), the calibration of `a` from `C_H/C_M` (`problem_6_6_calibrate_a`), the home
  factor ratio (`problem_6_6_home_factor_ratio`), the steady-state interest rate and market
  capital intensity (`problem_6_6_steady_state`), and the calibration of `θ`
  (`problem_6_6_calibrate_theta`).
-/

namespace HM.SimulationMethods

/-! ### Problem 6.2 -/

/-- **Problem 6.2** (HM, pp. 362–363), corrected consumer budget
`B' − B + v(S' − S) = wAL + rB + dS − C`: with the firm's identities `I = RE + v(S' − S)` and
`dS = Y − wAL − RE`, it aggregates to the binding flow budget (6.13),
`B' − B = TB + rB`, `TB = Y − C − I`. -/
theorem problem_6_2_budget {B B' v S S' w A L r d C I RE Y : ℝ}
    (hcons : B' - B + v * (S' - S) = w * A * L + r * B + d * S - C)
    (hI : I = RE + v * (S' - S)) (hd : d * S = Y - w * A * L - RE) :
    B' - B = (Y - C - I) + r * B := by
  rw [hI]; linarith

/-- **Problem 6.2, the printed budget double-counts the bond** (HM, p. 362):
`B' − B + v(S' − S) = wAL + (1 + r)B + dS − C` together with the firm's identities gives
`B' − B = TB + rB + B`, which agrees with (6.13) only when `B = 0`. -/
theorem problem_6_2_budget_printed {B B' v S S' w A L r d C I RE Y : ℝ}
    (hcons : B' - B + v * (S' - S) = w * A * L + (1 + r) * B + d * S - C)
    (hI : I = RE + v * (S' - S)) (hd : d * S = Y - w * A * L - RE) :
    B' - B = (Y - C - I) + r * B + B ∧
      (B' - B = (Y - C - I) + r * B ↔ B = 0) := by
  have h : B' - B = (Y - C - I) + r * B + B := by rw [hI]; linarith
  exact ⟨h, by constructor <;> intro h' <;> linarith⟩

/-- **Problem 6.2** (Modigliani–Miller): the net payout to shareholders, dividends minus new
share issues `dS − v(S' − S)`, equals the cash flow `CF = Y − wAL − I` for every split of
investment funding between retained earnings `RE` and new shares. -/
theorem problem_6_2_payout {v S S' w A L I RE Y d : ℝ} (hI : I = RE + v * (S' - S))
    (hd : d * S = Y - w * A * L - RE) : d * S - v * (S' - S) = Y - w * A * L - I := by
  rw [hd, hI]; ring

/-- **Problem 6.2**: the firm hires labour until `w = (1 − α)Zk^αL^{−α}` (the marginal product per
efficiency unit) and the consumer's GHH condition is `θL^ν = w`; together they are (6.19b),
which involves no multiplier. -/
theorem problem_6_2_hours {α θ ν Z k L w : ℝ} (hfirm : w = (1 - α) * Z * k ^ α * L ^ (-α))
    (hcons : θ * L ^ ν = w) : θ * L ^ ν = (1 - α) * Z * k ^ α * L ^ (-α) := by
  rw [hcons, hfirm]

/-- **Problem 6.2**: the firm's first-order condition for `K'` with the stochastic discount factor
`M' = βΛ'/Λ` and the shadow price `q` of capital, `q = E[M'(Z'F_K + q'(1 − δ + Φ − Φ'x'))]`, has,
state by state, the integrand of the household-producer's (6.15d); scaling then gives (6.19d)
(`eq_6_19de_integrand`). -/
theorem problem_6_2_firm_capital {β Λ Λ' R : ℝ} :
    (β * Λ' / Λ) * R = β * (Λ' / Λ * R) := by ring

/-! ### Problem 6.4 -/

/-- **Problem 6.4**, part 1 (HM, p. 364): for `u(C, L) = C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)`
(`η ≠ 1`, `C > 0`, `L < 1`), `u_C = C^{−η}(1 − L)^{θ(1−η)}` and
`u_L = −θC^{1−η}(1 − L)^{θ(1−η)−1}`. -/
theorem problem_6_4_partials {η θ C L : ℝ} (hη : η ≠ 1) (hC : 0 < C) (hL : L < 1) :
    HasDerivAt (fun c => c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η))
      (C ^ (-η) * (1 - L) ^ (θ * (1 - η))) C ∧
    HasDerivAt (fun l => C ^ (1 - η) * (1 - l) ^ (θ * (1 - η)) / (1 - η))
      (-(θ * C ^ (1 - η) * (1 - L) ^ (θ * (1 - η) - 1))) L := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have hL1 : 0 < 1 - L := by linarith
  constructor
  · have h := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).mul_const
      ((1 - L) ^ (θ * (1 - η)))).div_const (1 - η)
    convert h using 1
    rw [show 1 - η - 1 = -η by ring]; field_simp
  · have hin : HasDerivAt (fun l : ℝ => 1 - l) (-1) L := by
      simpa using (hasDerivAt_id L).const_sub 1
    have h := ((hin.rpow_const (p := θ * (1 - η)) (Or.inl hL1.ne')).const_mul
      (C ^ (1 - η))).div_const (1 - η)
    convert h using 1
    field_simp

/-- **Problem 6.4**, part 1: the planner's labour condition `−u_L = u_C(1 − α)ZK^αA^{1−α}L^{−α}`
with `C = Ac`, `K = Ak` (`A, c > 0`, `L < 1`) is the scaled static condition
`θ_t c/(1 − L) = (1 − α)Zk^αL^{−α}` ((6.10b) with `θ = θ_t`). -/
theorem problem_6_4_labour {η θ A c L Z k α : ℝ} (hA : 0 < A) (hc : 0 < c) (hL : L < 1)
    (hk : 0 < k) :
    θ * (A * c) ^ (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) =
        (A * c) ^ (-η) * (1 - L) ^ (θ * (1 - η)) *
          ((1 - α) * Z * (A * k) ^ α * A ^ (1 - α) * L ^ (-α)) ↔
      θ * c / (1 - L) = (1 - α) * Z * k ^ α * L ^ (-α) := by
  have hL1 : 0 < 1 - L := by linarith
  have hAc : 0 < A * c := mul_pos hA hc
  have e1 : (A * c) ^ (1 - η) = (A * c) ^ (-η) * (A * c) := by
    rw [show 1 - η = -η + 1 by ring, Real.rpow_add_one hAc.ne']
  have e2 : (1 - L) ^ (θ * (1 - η)) = (1 - L) ^ (θ * (1 - η) - 1) * (1 - L) := by
    rw [Real.rpow_sub_one hL1.ne']; field_simp
  have e3 : (A * k) ^ α * A ^ (1 - α) = A * k ^ α := by
    rw [Real.mul_rpow hA.le hk.le]
    have : A ^ α * A ^ (1 - α) = A := by
      rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
    calc A ^ α * k ^ α * A ^ (1 - α) = (A ^ α * A ^ (1 - α)) * k ^ α := by ring
      _ = A * k ^ α := by rw [this]
  have hpos : 0 < (A * c) ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * A :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hAc _) (Real.rpow_pos_of_pos hL1 _)) hA
  rw [e1, e2, show (1 - α) * Z * (A * k) ^ α * A ^ (1 - α) * L ^ (-α) =
    (1 - α) * Z * ((A * k) ^ α * A ^ (1 - α)) * L ^ (-α) by ring, e3, div_eq_iff hL1.ne']
  constructor <;> intro h
  · have : (A * c) ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * A *
        (θ * c - (1 - α) * Z * k ^ α * L ^ (-α) * (1 - L)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hpos.ne'
    · linarith
  · have e : θ * ((A * c) ^ (-η) * (A * c)) * (1 - L) ^ (θ * (1 - η) - 1) =
        (A * c) ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * A * (θ * c) := by ring
    rw [e, h]; ring

/-- **Problem 6.4**, part 1, the extended-path Euler equation with a preference shock: with
`λ_t = c_t^{−η}(1 − L_t)^{θ_t(1−η)}`, (6.10d) `λ = βa^{−η}λ'R` holds iff
`0 = 1 − βa^{−η}(c'/c)^{−η}(1 − L')^{θ'(1−η)}/(1 − L)^{θ(1−η)}R`; for `θ' = θ` this is (6.11b). -/
theorem problem_6_4_euler {β η θ θ' a c c' L L' R : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hL : L < 1) :
    c ^ (-η) * (1 - L) ^ (θ * (1 - η)) =
        β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ' * (1 - η))) * R ↔
      0 = 1 - β * a ^ (-η) * (c' / c) ^ (-η) *
        ((1 - L') ^ (θ' * (1 - η)) / (1 - L) ^ (θ * (1 - η))) * R := by
  have h1 : 0 < 1 - L := by linarith
  have hlam : 0 < c ^ (-η) * (1 - L) ^ (θ * (1 - η)) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos h1 _)
  rw [Real.div_rpow hc'.le hc.le]
  have e : β * a ^ (-η) * (c' ^ (-η) / c ^ (-η)) * ((1 - L') ^ (θ' * (1 - η)) /
      (1 - L) ^ (θ * (1 - η))) * R = β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ' * (1 - η))) * R /
      (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) := by
    field_simp
  rw [e]
  constructor <;> intro h
  · rw [← h, div_self hlam.ne']; ring
  · have : β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ' * (1 - η))) * R /
        (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) = 1 := by linarith
    rw [div_eq_one_iff_eq hlam.ne'] at this
    exact this.symm

/-- **Problem 6.4** (HM, p. 364): "the innovations `ε_θ` induce shifts of the labor supply
schedule along a given labor demand schedule": for given `c, w > 0`, the hours solving
`θc/(1 − L) = w`, `L = 1 − θc/w`, are strictly decreasing in `θ`. -/
theorem problem_6_4_supply_shift {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    (∀ θ L, L < 1 → (θ * c / (1 - L) = w ↔ L = 1 - θ * c / w)) ∧
      StrictAnti fun θ : ℝ => 1 - θ * c / w := by
  refine ⟨fun θ L hL => ?_, fun x y hxy => ?_⟩
  · have h1 : 1 - L ≠ 0 := by linarith
    rw [div_eq_iff h1]
    constructor <;> intro h
    · field_simp; linarith
    · rw [h]; field_simp; ring
  · have : x * c / w < y * c / w :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hc) hw
    simp only
    linarith

/-! ### Problem 6.5 -/

/-- **Problem 6.5**, part 1 (HM, p. 365): for `u(c, s) = (cs^θ)^{1−η}/(1 − η)` (`c, s > 0`,
`η ≠ 1`), `u_c = c^{−η}s^{θ(1−η)}` and `u_s = θc^{1−η}s^{θ(1−η)−1}`. -/
theorem problem_6_5_partials {η θ c s : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hs : 0 < s) :
    HasDerivAt (fun x => (x * s ^ θ) ^ (1 - η) / (1 - η)) (c ^ (-η) * s ^ (θ * (1 - η))) c ∧
    HasDerivAt (fun y => (c * y ^ θ) ^ (1 - η) / (1 - η))
      (θ * c ^ (1 - η) * s ^ (θ * (1 - η) - 1)) s := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have hsθ : 0 < s ^ θ := Real.rpow_pos_of_pos hs θ
  have hform : ∀ x y : ℝ, 0 < x → 0 < y → (x * y ^ θ) ^ (1 - η) =
      x ^ (1 - η) * y ^ (θ * (1 - η)) := fun x y hx hy => by
    rw [Real.mul_rpow hx.le (Real.rpow_pos_of_pos hy θ).le, ← Real.rpow_mul hy.le]
  constructor
  · have h := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).mul_const
      (s ^ (θ * (1 - η)))).div_const (1 - η)
    have hev : (fun x => (x * s ^ θ) ^ (1 - η) / (1 - η)) =ᶠ[nhds c]
        (fun x => x ^ (1 - η) * s ^ (θ * (1 - η)) / (1 - η)) := by
      filter_upwards [Ioi_mem_nhds hc] with x hx
      rw [hform x s hx hs]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert h using 1
    rw [show 1 - η - 1 = -η by ring]; field_simp
  · have h := ((Real.hasDerivAt_rpow_const (p := θ * (1 - η)) (Or.inl hs.ne')).const_mul
      (c ^ (1 - η))).div_const (1 - η)
    have hev : (fun y => (c * y ^ θ) ^ (1 - η) / (1 - η)) =ᶠ[nhds s]
        (fun y => c ^ (1 - η) * y ^ (θ * (1 - η)) / (1 - η)) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [hform c y hc hy]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert h using 1
    field_simp

/-- **Problem 6.5**, part 2 (HM, p. 366): with constant learning time `v`, human capital grows at
the factor `g = 1 + Dv^γ`, `h_t = gᵗh_0`; if moreover `k_t = z l h_t` with constant `z = k/(lh)`
and `l`, physical capital grows at the same factor, `k_{t+1} = gk_t`. -/
theorem problem_6_5_growth {D γ v z l : ℝ} {h k : ℕ → ℝ}
    (hh : ∀ t, h (t + 1) = h t * (1 + D * v ^ γ)) (hk : ∀ t, k t = z * l * h t) :
    (∀ t, h t = (1 + D * v ^ γ) ^ t * h 0) ∧ ∀ t, k (t + 1) = (1 + D * v ^ γ) * k t := by
  refine ⟨fun t => ?_, fun t => by rw [hk, hk, hh]; ring⟩
  induction t with
  | zero => simp
  | succ n ih => rw [hh, ih, pow_succ]; ring

/-- **Problem 6.5**, part 2: on the balanced growth path consumption grows at `g` and leisure is
constant, so `λ_t = c_t^{−η}s^{θ(1−η)}` satisfies `λ_{t+1} = g^{−η}λ_t`, and the capital Euler
equation `λ_t = βλ_{t+1}(1 + (1 − τ_r)r)` becomes `1 = βg^{−η}(1 + (1 − τ_r)r)`. -/
theorem problem_6_5_bgp_euler {β η θ g s c τr r : ℝ} (hg : 0 < g) (hc : 0 < c) (hs : 0 < s) :
    (g * c) ^ (-η) * s ^ (θ * (1 - η)) = g ^ (-η) * (c ^ (-η) * s ^ (θ * (1 - η))) ∧
      (c ^ (-η) * s ^ (θ * (1 - η)) =
          β * ((g * c) ^ (-η) * s ^ (θ * (1 - η))) * (1 + (1 - τr) * r) ↔
        1 = β * g ^ (-η) * (1 + (1 - τr) * r)) := by
  have h1 : (g * c) ^ (-η) * s ^ (θ * (1 - η)) = g ^ (-η) * (c ^ (-η) * s ^ (θ * (1 - η))) := by
    rw [Real.mul_rpow hg.le hc.le]; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hlam : 0 < c ^ (-η) * s ^ (θ * (1 - η)) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hs _)
  constructor <;> intro h
  · have : c ^ (-η) * s ^ (θ * (1 - η)) * (1 - β * g ^ (-η) * (1 + (1 - τr) * r)) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd h2 hlam.ne'
    · linarith
  · rw [show β * (g ^ (-η) * (c ^ (-η) * s ^ (θ * (1 - η)))) * (1 + (1 - τr) * r) =
      (β * g ^ (-η) * (1 + (1 - τr) * r)) * (c ^ (-η) * s ^ (θ * (1 - η))) by ring, ← h,
      one_mul]

/-- **Problem 6.5** (HM, p. 365): the CES technology `F(k, n) = a₀(a₁k^ρ + a₂n^ρ)^{1/ρ}`
(`n = lh`, `a₁, a₂ > 0`, `ρ ≠ 0`) is homogeneous of degree one on `k, n > 0`, so
`F(k, n) = n f(k/n)` with `f(z) = F(z, 1)`. -/
theorem problem_6_5_ces_homogeneous {a₀ a₁ a₂ ρ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ : ρ ≠ 0)
    {k n μ : ℝ} (hk : 0 < k) (hn : 0 < n) (hμ : 0 < μ) :
    a₀ * (a₁ * (μ * k) ^ ρ + a₂ * (μ * n) ^ ρ) ^ (1 / ρ) =
      μ * (a₀ * (a₁ * k ^ ρ + a₂ * n ^ ρ) ^ (1 / ρ)) := by
  have hX : 0 < a₁ * k ^ ρ + a₂ * n ^ ρ :=
    add_pos (mul_pos ha₁ (Real.rpow_pos_of_pos hk ρ)) (mul_pos ha₂ (Real.rpow_pos_of_pos hn ρ))
  rw [Real.mul_rpow hμ.le hk.le, Real.mul_rpow hμ.le hn.le,
    show a₁ * (μ ^ ρ * k ^ ρ) + a₂ * (μ ^ ρ * n ^ ρ) = μ ^ ρ * (a₁ * k ^ ρ + a₂ * n ^ ρ) by ring,
    Real.mul_rpow (Real.rpow_pos_of_pos hμ ρ).le hX.le, ← Real.rpow_mul hμ.le,
    mul_one_div_cancel hρ, Real.rpow_one]
  ring

/-- **Problem 6.5** (HM, p. 365): factor rewards `w = f(z) − zf'(z)`, `r = f'(z)` at `z = k/n`
exhaust output for any technology `F(k, n) = n f(k/n)`: `F(k, n) = rk + wn` (`n > 0`). -/
theorem problem_6_5_euler_thm {f : ℝ → ℝ} {f'z k n : ℝ} (hn : 0 < n) :
    n * f (k / n) = f'z * k + (f (k / n) - k / n * f'z) * n := by
  field_simp; ring

/-! ### Problem 6.6 -/

/-- **Problem 6.6**, part 1 (HM, p. 366): for the composite
`C = (aC_M^φ + (1 − a)C_H^φ)^{1/φ}` (`C_M, C_H > 0`, `a ∈ (0,1)`, `φ ≠ 0`), the marginal rate of
substitution is `(∂C/∂C_H)/(∂C/∂C_M) = ((1 − a)/a)(C_H/C_M)^{φ−1}`. -/
theorem problem_6_6_mrs {a φ CM CH : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hφ : φ ≠ 0) (hM : 0 < CM)
    (hH : 0 < CH) :
    HasDerivAt (fun x => (a * x ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ))
      (a * CM ^ (φ - 1) * (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1)) CM ∧
    HasDerivAt (fun y => (a * CM ^ φ + (1 - a) * y ^ φ) ^ (1 / φ))
      ((1 - a) * CH ^ (φ - 1) * (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1)) CH ∧
    (1 - a) * CH ^ (φ - 1) * (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1) /
        (a * CM ^ (φ - 1) * (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1)) =
      (1 - a) / a * (CH / CM) ^ (φ - 1) := by
  have hX : 0 < a * CM ^ φ + (1 - a) * CH ^ φ :=
    add_pos (mul_pos ha0 (Real.rpow_pos_of_pos hM φ))
      (mul_pos (by linarith) (Real.rpow_pos_of_pos hH φ))
  refine ⟨?_, ?_, ?_⟩
  · have hin := ((Real.hasDerivAt_rpow_const (p := φ) (Or.inl hM.ne')).const_mul a).add_const
      ((1 - a) * CH ^ φ)
    have h := hin.rpow_const (p := 1 / φ) (Or.inl hX.ne')
    convert h using 1
    field_simp
  · have hin := ((Real.hasDerivAt_rpow_const (p := φ) (Or.inl hH.ne')).const_mul
      (1 - a)).const_add (a * CM ^ φ)
    have h := hin.rpow_const (p := 1 / φ) (Or.inl hX.ne')
    convert h using 1
    field_simp
  · have hXp : 0 < (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1) := Real.rpow_pos_of_pos hX _
    have hMp : 0 < CM ^ (φ - 1) := Real.rpow_pos_of_pos hM _
    rw [Real.div_rpow hH.le hM.le]
    field_simp

/-- **Problem 6.6**, part 3 (HM, p. 367): calibrating `a` so that `C_H/C_M = x` (here `1/4`) at a
relative price `p = Λ_H/Λ_M` of the home good: the marginal-rate condition
`p = ((1 − a)/a)x^{φ−1}` holds iff `a = 1/(1 + px^{1−φ})` (`a > 0`, `x > 0`). -/
theorem problem_6_6_calibrate_a {a p x φ : ℝ} (ha : 0 < a) (hx : 0 < x) :
    p = (1 - a) / a * x ^ (φ - 1) ↔ a = 1 / (1 + p * x ^ (1 - φ)) := by
  have h1 : x ^ (φ - 1) * x ^ (1 - φ) = 1 := by
    rw [← Real.rpow_add hx, show φ - 1 + (1 - φ) = 0 by ring, Real.rpow_zero]
  have hxp : 0 < x ^ (1 - φ) := Real.rpow_pos_of_pos hx _
  have hxq : 0 < x ^ (φ - 1) := Real.rpow_pos_of_pos hx _
  constructor <;> intro h
  · have hp : p * x ^ (1 - φ) = (1 - a) / a := by
      rw [h, mul_assoc, h1, mul_one]
    rw [hp]; field_simp; ring
  · have hden : 0 < 1 + p * x ^ (1 - φ) := by
      have := one_div_pos.mp (h ▸ ha); exact this
    have hpx : p * x ^ (1 - φ) = (1 - a) / a := by
      rw [h]; field_simp; ring
    calc p = p * x ^ (1 - φ) * x ^ (φ - 1) := by rw [mul_assoc, mul_comm (x ^ (1 - φ)), h1,
          mul_one]
      _ = (1 - a) / a * x ^ (φ - 1) := by rw [hpx]

/-- **Problem 6.6**, parts 1–2: with home technology `Y_H = K_H^γL_H^{1−γ}` (`Z_H = 1`), the
household's allocation conditions `Λ_Hγ Y_H/K_H = Λ_M r` (capital) and
`Λ_H(1 − γ)Y_H/L_H = Λ_M w` (labour; the two kinds of work are perfect substitutes) imply the home
factor ratio `K_H/L_H = (γ/(1 − γ))(w/r)`. -/
theorem problem_6_6_home_factor_ratio {γ ΛH ΛM YH KH LH r w : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hΛ : 0 < ΛH) (hY : 0 < YH) (hK : 0 < KH) (hL : 0 < LH) (hr : 0 < r)
    (hcap : ΛH * γ * YH / KH = ΛM * r) (hlab : ΛH * (1 - γ) * YH / LH = ΛM * w) :
    KH / LH = γ / (1 - γ) * (w / r) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  have hM : ΛM * r ≠ 0 := by
    rw [← hcap]; exact (div_pos (mul_pos (mul_pos hΛ hγ0) hY) hK).ne'
  have hM0 : ΛM ≠ 0 := left_ne_zero_of_mul hM
  field_simp at hcap hlab ⊢
  have : ΛM * (KH * (1 - γ) * r - γ * LH * w) = 0 := by
    linear_combination (-(1 - γ)) * hcap + γ * hlab
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hM0
  · linarith

/-- **Problem 6.6**, part 3: in the steady state the capital Euler equation `1 = β(1 − δ + r)`
gives `r = 1/β − 1 + δ`, and the market firm's `r = α(K_M/L_M)^{α−1}` (`Z_M = 1`) gives
`K_M/L_M = (α/r)^{1/(1−α)}`. -/
theorem problem_6_6_steady_state {α β δ r κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hr : 0 < r) (hκ : 0 < κ) :
    (1 = β * (1 - δ + r) ↔ r = 1 / β - 1 + δ) ∧
      (r = α * κ ^ (α - 1) ↔ κ = (α / r) ^ (1 / (1 - α))) := by
  refine ⟨?_, ?_⟩
  · constructor <;> intro h
    · field_simp; linarith
    · rw [h]; field_simp; ring
  · have hne : (1 - α) ≠ 0 := by linarith
    have hκ' : κ ^ (α - 1) = (κ ^ (1 - α))⁻¹ := by
      rw [← Real.rpow_neg hκ.le, neg_sub]
    have hpos : 0 < κ ^ (1 - α) := Real.rpow_pos_of_pos hκ _
    have hc : 0 < α / r := div_pos hα0 hr
    constructor <;> intro h
    · have : κ ^ (1 - α) = α / r := by
        rw [h, hκ']; field_simp
      rw [← this, ← Real.rpow_mul hκ.le, mul_one_div_cancel hne, Real.rpow_one]
    · have : κ ^ (1 - α) = α / r := by
        rw [h, ← Real.rpow_mul hc.le, one_div_mul_cancel hne, Real.rpow_one]
      rw [hκ', this]; field_simp

/-- **Problem 6.6**, part 3: calibrating `θ` from steady-state leisure. With
`u = C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)` and `Λ_M = u_C ∂C/∂C_M`, the market-labour condition
`−u_L = Λ_M w`, i.e. `θC^{1−η}(1 − L)^{θ(1−η)−1} = C^{−η}(1 − L)^{θ(1−η)}C_{CM}w`, holds iff
`θ = w(1 − L)C_{CM}/C` (`C > 0`, `L < 1`, `C_{CM} = ∂C/∂C_M`). -/
theorem problem_6_6_calibrate_theta {η θ C L CCM w : ℝ} (hC : 0 < C) (hL : L < 1) :
    θ * C ^ (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) =
        C ^ (-η) * (1 - L) ^ (θ * (1 - η)) * CCM * w ↔
      θ = w * (1 - L) * CCM / C := by
  have hL1 : 0 < 1 - L := by linarith
  have e1 : C ^ (1 - η) = C ^ (-η) * C := by
    rw [show 1 - η = -η + 1 by ring, Real.rpow_add_one hC.ne']
  have e2 : (1 - L) ^ (θ * (1 - η)) = (1 - L) ^ (θ * (1 - η) - 1) * (1 - L) := by
    rw [Real.rpow_sub_one hL1.ne']; field_simp
  have hpos : 0 < C ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hL1 _)
  rw [e1, e2, eq_div_iff hC.ne']
  constructor <;> intro h
  · have : C ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * (θ * C - w * (1 - L) * CCM) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hpos.ne'
    · linarith
  · have e : θ * (C ^ (-η) * C) * (1 - L) ^ (θ * (1 - η) - 1) =
        C ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * (θ * C) := by ring
    rw [e, h]; ring

end HM.SimulationMethods

set_option linter.style.longLine false
#print axioms HM.SimulationMethods.fhCons
#print axioms HM.SimulationMethods.fhObj
#print axioms HM.SimulationMethods.fh_first_order_le
#print axioms HM.SimulationMethods.fh_euler_optimal
#print axioms HM.SimulationMethods.fh_euler_unique
#print axioms HM.SimulationMethods.crraU
#print axioms HM.SimulationMethods.crraU'
#print axioms HM.SimulationMethods.cdF
#print axioms HM.SimulationMethods.cdF'
#print axioms HM.SimulationMethods.fh_crra_hasDerivAt
#print axioms HM.SimulationMethods.fh_cd_hasDerivAt
#print axioms HM.SimulationMethods.fh_bernoulli
#print axioms HM.SimulationMethods.fh_crra_tangent_strict
#print axioms HM.SimulationMethods.fh_crra_u'_pos
#print axioms HM.SimulationMethods.fh_cd_tangent
#print axioms HM.SimulationMethods.eq_6_1b_iff
#print axioms HM.SimulationMethods.eq_6_3_unique
#print axioms HM.SimulationMethods.eq_6_7_unique
#print axioms HM.SimulationMethods.kBar
#print axioms HM.SimulationMethods.eq_6_4
#print axioms HM.SimulationMethods.fh_initial_C0
#print axioms HM.SimulationMethods.fh_initial_CT
#print axioms HM.SimulationMethods.fh_initial_Ct_iff
#print axioms HM.SimulationMethods.fh_initial_counterexample
#print axioms HM.SimulationMethods.fh_small_K0_C0_neg
#print axioms HM.SimulationMethods.fh_small_K0_CT_neg
#print axioms HM.SimulationMethods.ep_ar1_iterate
#print axioms HM.SimulationMethods.ep_ar1_condexp
#print axioms HM.SimulationMethods.ep_printed_forecast_false
#print axioms HM.SimulationMethods.ep_var_iterate
#print axioms HM.SimulationMethods.ep_certainty_equivalence
#print axioms HM.SimulationMethods.algorithm_6_2_1_count
#print axioms HM.SimulationMethods.algorithm_6_2_1_more_equations
#print axioms HM.SimulationMethods.eq_6_7_count
#print axioms HM.SimulationMethods.eq_6_11_count
#print axioms HM.SimulationMethods.epCons
#print axioms HM.SimulationMethods.eq_6_11a_iff
#print axioms HM.SimulationMethods.eq_6_11b_iff
#print axioms HM.SimulationMethods.soeDisc
#print axioms HM.SimulationMethods.soeDisc_pos
#print axioms HM.SimulationMethods.soe_discounted_budget
#print axioms HM.SimulationMethods.soe_discounted_budget_eq
#print axioms HM.SimulationMethods.eq_6_14
#print axioms HM.SimulationMethods.eq_6_14_iff
#print axioms HM.SimulationMethods.eq_6_14_iff_expectation
#print axioms HM.SimulationMethods.ghhU
#print axioms HM.SimulationMethods.soe_ghh_partials
#print axioms HM.SimulationMethods.eq_6_19a
#print axioms HM.SimulationMethods.eq_6_19b
#print axioms HM.SimulationMethods.soe_hours_unique
#print axioms HM.SimulationMethods.eq_6_19c
#print axioms HM.SimulationMethods.soe_sdf_scaling
#print axioms HM.SimulationMethods.eq_6_19de_integrand
#print axioms HM.SimulationMethods.eq_6_19f
#print axioms HM.SimulationMethods.eq_6_19g
#print axioms HM.SimulationMethods.soe_phi_calibration
#print axioms HM.SimulationMethods.eq_6_20a
#print axioms HM.SimulationMethods.eq_6_20b
#print axioms HM.SimulationMethods.eq_6_20c
#print axioms HM.SimulationMethods.soe_bgp_indeterminate
#print axioms HM.SimulationMethods.soe_unit_root
#print axioms HM.SimulationMethods.soe_rate_shock_b_zero
#print axioms HM.SimulationMethods.soe_debt_elastic
#print axioms HM.SimulationMethods.soe_count
#print axioms HM.SimulationMethods.gss_marginal_utility_policy
#print axioms HM.SimulationMethods.gss_policy_capital_consumption
#print axioms HM.SimulationMethods.gssBasis
#print axioms HM.SimulationMethods.gssSim
#print axioms HM.SimulationMethods.eq_6_24
#print axioms HM.SimulationMethods.gssResidual
#print axioms HM.SimulationMethods.gss_one_node_residual
#print axioms HM.SimulationMethods.eq_6_26
#print axioms HM.SimulationMethods.eq_6_28_optimal
#print axioms HM.SimulationMethods.eq_6_28_normal
#print axioms HM.SimulationMethods.gss_exact_is_fixed_point
#print axioms HM.SimulationMethods.eq_6_31_fixed_iff
#print axioms HM.SimulationMethods.eq_6_31_step
#print axioms HM.SimulationMethods.gss_analytic_solution
#print axioms HM.SimulationMethods.gss_implementation_count
#print axioms HM.SimulationMethods.gss_basis_counts
#print axioms HM.SimulationMethods.gss_table_6_4_ratios
#print axioms HM.SimulationMethods.gssNet
#print axioms HM.SimulationMethods.gss_net_param_count
#print axioms HM.SimulationMethods.gss_moments_in_probability
#print axioms HM.SimulationMethods.gss_harris_in_probability
#print axioms HM.SimulationMethods.gss_normalise
#print axioms HM.SimulationMethods.gss_genetic_elitism
#print axioms HM.SimulationMethods.eq_6_32
#print axioms HM.SimulationMethods.lp_output_partials
#print axioms HM.SimulationMethods.eq_6_36
#print axioms HM.SimulationMethods.eq_6_42a
#print axioms HM.SimulationMethods.eq_6_42b
#print axioms HM.SimulationMethods.eq_6_42cde
#print axioms HM.SimulationMethods.eq_6_42f
#print axioms HM.SimulationMethods.eq_6_43
#print axioms HM.SimulationMethods.eq_6_44
#print axioms HM.SimulationMethods.eq_6_45
#print axioms HM.SimulationMethods.eq_6_45_scaled
#print axioms HM.SimulationMethods.eq_6_46a
#print axioms HM.SimulationMethods.eq_6_46b
#print axioms HM.SimulationMethods.eq_6_46c
#print axioms HM.SimulationMethods.eq_6_46d
#print axioms HM.SimulationMethods.lp_cia_binds_iff
#print axioms HM.SimulationMethods.eq_6_46e
#print axioms HM.SimulationMethods.lp_yL_of_yk
#print axioms HM.SimulationMethods.lp_not_superneutral
#print axioms HM.SimulationMethods.lp_hours_from_wagebill
#print axioms HM.SimulationMethods.lp_cia_solution
#print axioms HM.SimulationMethods.lp_count
#print axioms HM.SimulationMethods.problem_6_2_budget
#print axioms HM.SimulationMethods.problem_6_2_budget_printed
#print axioms HM.SimulationMethods.problem_6_2_payout
#print axioms HM.SimulationMethods.problem_6_2_hours
#print axioms HM.SimulationMethods.problem_6_2_firm_capital
#print axioms HM.SimulationMethods.problem_6_4_partials
#print axioms HM.SimulationMethods.problem_6_4_labour
#print axioms HM.SimulationMethods.problem_6_4_euler
#print axioms HM.SimulationMethods.problem_6_4_supply_shift
#print axioms HM.SimulationMethods.problem_6_5_partials
#print axioms HM.SimulationMethods.problem_6_5_growth
#print axioms HM.SimulationMethods.problem_6_5_bgp_euler
#print axioms HM.SimulationMethods.problem_6_5_ces_homogeneous
#print axioms HM.SimulationMethods.problem_6_5_euler_thm
#print axioms HM.SimulationMethods.problem_6_6_mrs
#print axioms HM.SimulationMethods.problem_6_6_calibrate_a
#print axioms HM.SimulationMethods.problem_6_6_home_factor_ratio
#print axioms HM.SimulationMethods.problem_6_6_steady_state
#print axioms HM.SimulationMethods.problem_6_6_calibrate_theta
