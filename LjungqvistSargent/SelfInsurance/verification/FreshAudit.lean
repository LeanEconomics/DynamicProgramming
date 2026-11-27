import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Ring.Parity
import LSOverview.PermanentIncome
import LSOverview.SavingsProblem
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Martingale.Convergence
import IncompleteMarkets.SIBounded
import IncompleteMarkets.SIPolicies
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The nonstochastic savings problem under the natural borrowing limit

Ljungqvist and Sargent (LS), §17.2–§17.3, pp. 760–763. A consumer with `β ∈ (0, 1)` and
`β(1 + r) = 1` owes one-period debt `b_t`, and faces `c_t + b_t ≤ β b_{t+1} + y_t` (17.3.1) with
`b₀ = 0` and a known endowment sequence `y_t ∈ [0, Y]`.

* `nl_tangent`: the tangent inequality `u(x) ≤ u(c) + u'(c)(x − c)` for a differentiable `u`
  with decreasing marginal utility (used for every sufficiency argument of the chapter).
* `nl_summable`, `nl_iterate_le`, `nl_iterate_eq`: solving (17.3.1) forward.
* `eq_17_3_3`: the natural debt limit `b̄_t = ∑_j β^j y_{t+j}` satisfies `b̄_t = y_t + β b̄_{t+1}`;
  `nl_debt_le_limit`: every debt that can be repaid with `c ≥ 0` (and `β^n b_{t+n} → 0`) is at
  most `b̄_t`, i.e. (17.3.3) is the natural limit.
* `eq_17_3_4`: the present-value budget `∑ β^t c_t ≤ ∑ β^t y_t`.
* `eq_17_3_6`, `eq_17_3_7`, `nl_constant_debt`, `nl_constant_debt_eq`,
  `nl_constant_debt_le_limit`: constant consumption `c = (1 − β)∑ β^t y_t` exhausts (17.3.4); its
  debt is `b_t = β^{−t}∑_{j<t} β^j (c − y_j) = ∑_j β^j y_{t+j} − c/(1 − β) ≤ b̄_t`.
* `eq_17_3_5`, `nl_constant_optimal`, `nl_constant_optimal_tan`: the constant plan satisfies the
  first-order conditions
  (17.3.5) with equality (its debt stays strictly below the limit), and it is optimal: every
  nonnegative plan satisfying (17.3.4) has
  `∑ β^t u(c_t) ≤ u(c)/(1 − β)` (perfect consumption smoothing).

**Departures.** Utility `u : ℝ → ℝ` is differentiable on all of `ℝ` with strictly decreasing
derivative; this is the book's case "`c_t ≥ 0` is imposed" (an Inada condition is not used). The
first-order conditions (17.3.5) are not derived as necessary conditions here; the constant plan is
shown to satisfy them and to be optimal, which is the conclusion the text draws.
-/

open Filter Topology

namespace LS.SelfInsurance

/-- The tangent inequality for a utility function `u` differentiable on `ℝ` whose derivative
`du` is antitone: `u(x) ≤ u(c) + u'(c)(x − c)` for all `x, c`. -/
theorem nl_tangent (u du : ℝ → ℝ) (hu : ∀ c, HasDerivAt u (du c) c) (hdu : Antitone du)
    (c x : ℝ) : u x ≤ u c + du c * (x - c) := by
  rcases lt_trichotomy x c with hxc | hxc | hxc
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u du hxc
      (fun z _ => (hu z).continuousAt.continuousWithinAt) (fun z _ => hu z)
    have hpos : 0 < c - x := sub_pos.2 hxc
    have heq : u c - u x = du ξ * (c - x) := by rw [hslope]; field_simp
    have hle : du c ≤ du ξ := hdu hξ.2.le
    nlinarith
  · subst hxc; simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u du hxc
      (fun z _ => (hu z).continuousAt.continuousWithinAt) (fun z _ => hu z)
    have hpos : 0 < x - c := sub_pos.2 hxc
    have heq : u x - u c = du ξ * (x - c) := by rw [hslope]; field_simp
    have hle : du ξ ≤ du c := hdu hξ.1.le
    nlinarith

/-- Discounted sums of a bounded nonnegative sequence converge. -/
theorem nl_summable {β Y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t)
    (hyY : ∀ t, y t ≤ Y) (t : ℕ) : Summable fun j => β ^ j * y (t + j) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hβ0 j) (hy0 _))
    (fun j => mul_le_mul_of_nonneg_left (hyY _) (pow_nonneg hβ0 j)) ?_
  exact (summable_geometric_of_lt_one hβ0 hβ1).mul_right Y

/-- LS, (17.3.1), p. 762, solved forward `n` periods:
`b_t ≤ ∑_{j<n} β^j (y_{t+j} − c_{t+j}) + β^n b_{t+n}`. -/
theorem nl_iterate_le {β : ℝ} (hβ0 : 0 ≤ β) (b c y : ℕ → ℝ) (t : ℕ)
    (hbud : ∀ j, c (t + j) + b (t + j) ≤ β * b (t + j + 1) + y (t + j)) (n : ℕ) :
    b t ≤ ∑ j ∈ Finset.range n, β ^ j * (y (t + j) - c (t + j)) + β ^ n * b (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := hbud n
    have h2 : β ^ n * b (t + n) ≤ β ^ n * (β * b (t + n + 1) + y (t + n) - c (t + n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hβ0 n)
    have h3 : t + (n + 1) = t + n + 1 := by ring
    rw [h3, pow_succ]
    nlinarith

/-- LS, (17.3.1) at equality, solved forward `n` periods. -/
theorem nl_iterate_eq (β : ℝ) (b c y : ℕ → ℝ) (t : ℕ)
    (hbud : ∀ j, c (t + j) + b (t + j) = β * b (t + j + 1) + y (t + j)) (n : ℕ) :
    b t = ∑ j ∈ Finset.range n, β ^ j * (y (t + j) - c (t + j)) + β ^ n * b (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := hbud n
    have h3 : t + (n + 1) = t + n + 1 := by ring
    rw [h3, pow_succ]
    have h4 : b (t + n) = β * b (t + n + 1) + y (t + n) - c (t + n) := by linarith
    rw [ih, h4]
    ring

/-- The natural debt limit `b̄_t = ∑_j β^j y_{t+j}` of LS (17.3.3), p. 762. -/
noncomputable def nlDebtLimit (β : ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ := ∑' j, β ^ j * y (t + j)

/-- LS, (17.3.3), p. 762: the natural debt limit is (17.3.1) solved forward with `c ≡ 0`,
`b̄_t = y_t + β b̄_{t+1}`. -/
theorem eq_17_3_3 {β Y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t)
    (hyY : ∀ t, y t ≤ Y) (t : ℕ) :
    nlDebtLimit β y t = y t + β * nlDebtLimit β y (t + 1) := by
  unfold nlDebtLimit
  rw [(nl_summable hβ0 hβ1 hy0 hyY t).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun j => ?_
    rw [pow_succ, show t + (j + 1) = t + 1 + j by ring]
    ring

/-- LS, (17.3.3), p. 762: the natural debt limit is the maximal debt that can be repaid. If the
consumer owes `b_t`, satisfies (17.3.1) from `t` on with `c ≥ 0` and `β^n b_{t+n} → 0`, then
`b_t ≤ b̄_t`. -/
theorem nl_debt_le_limit {β Y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (b c : ℕ → ℝ) (t : ℕ)
    (hc : ∀ j, 0 ≤ c (t + j))
    (hbud : ∀ j, c (t + j) + b (t + j) ≤ β * b (t + j + 1) + y (t + j))
    (htv : Tendsto (fun n => β ^ n * b (t + n)) atTop (𝓝 0)) :
    b t ≤ nlDebtLimit β y t := by
  have hsum := (nl_summable hβ0 hβ1 hy0 hyY t).hasSum.tendsto_sum_nat
  have hlim := hsum.add htv
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have h := nl_iterate_le hβ0 b c y t hbud n
  have h2 : ∑ j ∈ Finset.range n, β ^ j * (y (t + j) - c (t + j)) ≤
      ∑ j ∈ Finset.range n, β ^ j * y (t + j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_nonneg (pow_nonneg hβ0 j) (hc j)
    nlinarith
  linarith

/-- LS, (17.3.4), p. 762: with `b₀ = 0` and `β^n b_n → 0`, the budget constraints (17.3.1)
imply the present-value budget `∑ β^t c_t ≤ ∑ β^t y_t`. -/
theorem eq_17_3_4 {β Y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t)
    (hyY : ∀ t, y t ≤ Y) (b c : ℕ → ℝ) (hb0 : b 0 = 0)
    (hbud : ∀ t, c t + b t ≤ β * b (t + 1) + y t)
    (htv : Tendsto (fun n => β ^ n * b n) atTop (𝓝 0))
    (hcs : Summable fun t => β ^ t * c t) :
    ∑' t, β ^ t * c t ≤ ∑' t, β ^ t * y t := by
  have hys : Summable fun t => β ^ t * y t := by
    simpa using nl_summable hβ0 hβ1 hy0 hyY 0
  have hlim := ((hys.hasSum.sub hcs.hasSum).tendsto_sum_nat.add htv)
  rw [add_zero] at hlim
  have hge : 0 ≤ ∑' t, β ^ t * y t - ∑' t, β ^ t * c t := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have h := nl_iterate_le hβ0 b c y 0 (by simpa using hbud) n
    simp only [zero_add, hb0] at h
    have hfun : ∑ j ∈ Finset.range n, (β ^ j * y j - β ^ j * c j) =
        ∑ j ∈ Finset.range n, β ^ j * (y j - c j) :=
      Finset.sum_congr rfl fun j _ => by ring
    simp only [hfun]
    exact h
  linarith

/-- The constant consumption level `c = (1 − β)∑ β^t y_t` of LS (17.3.6). -/
noncomputable def nlConstCons (β : ℝ) (y : ℕ → ℝ) : ℝ := (1 - β) * ∑' t, β ^ t * y t

/-- LS, (17.3.6), p. 762: the constant level `c` satisfies `c/(1 − β) = ∑ β^t y_t`, so the
constant plan satisfies (17.3.4) at equality: `∑ β^t c = ∑ β^t y_t`. -/
theorem eq_17_3_6 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : ℕ → ℝ) :
    nlConstCons β y / (1 - β) = ∑' t, β ^ t * y t ∧
      ∑' t, β ^ t * nlConstCons β y = ∑' t, β ^ t * y t := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hA : nlConstCons β y / (1 - β) = ∑' t, β ^ t * y t := by
    unfold nlConstCons; field_simp
  refine ⟨hA, ?_⟩
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, ← hA]
  field_simp

/-- LS, (17.3.7), p. 763: when (17.3.1) holds with equality and `β^n b_{t+n} → 0`,
`∑_j β^j c_{t+j} + b_t = ∑_j β^j y_{t+j}`. -/
theorem eq_17_3_7 (β : ℝ) (b c y : ℕ → ℝ) (t : ℕ)
    (hbud : ∀ j, c (t + j) + b (t + j) = β * b (t + j + 1) + y (t + j))
    (htv : Tendsto (fun n => β ^ n * b (t + n)) atTop (𝓝 0))
    (hcs : Summable fun j => β ^ j * c (t + j)) (hys : Summable fun j => β ^ j * y (t + j)) :
    ∑' j, β ^ j * c (t + j) + b t = ∑' j, β ^ j * y (t + j) := by
  have hlim := ((hys.hasSum.sub hcs.hasSum).tendsto_sum_nat.add htv)
  rw [add_zero] at hlim
  have heq : ∀ n, b t = ∑ j ∈ Finset.range n, (fun j => β ^ j * y (t + j) -
      β ^ j * c (t + j)) j + β ^ n * b (t + n) := fun n => by
    rw [nl_iterate_eq β b c y t hbud n]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hb : Tendsto (fun _ : ℕ => b t) atTop
      (𝓝 (∑' j, β ^ j * y (t + j) - ∑' j, β ^ j * c (t + j))) :=
    hlim.congr fun n => (heq n).symm
  have := tendsto_nhds_unique tendsto_const_nhds hb
  linarith

/-- The debt path of the constant plan, (17.3.1) at equality with `b₀ = 0`:
`b_{t+1} = β^{-1}(b_t + c − y_t)`. -/
noncomputable def nlConstDebt (β : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β⁻¹ * (nlConstDebt β y t + nlConstCons β y - y t)

/-- LS, p. 763: the debt of the constant plan is `b_t = β^{-t}∑_{j<t} β^j (c − y_j)`, and it
satisfies the budget constraint (17.3.1) with equality. -/
theorem nl_constant_debt {β : ℝ} (hβ : 0 < β) (y : ℕ → ℝ) (t : ℕ) :
    nlConstDebt β y t = (β ^ t)⁻¹ * ∑ j ∈ Finset.range t, β ^ j * (nlConstCons β y - y j) ∧
      nlConstCons β y + nlConstDebt β y t = β * nlConstDebt β y (t + 1) + y t := by
  have hb : β ≠ 0 := hβ.ne'
  refine ⟨?_, ?_⟩
  · induction t with
    | zero => simp [nlConstDebt]
    | succ t ih =>
      rw [nlConstDebt, ih, Finset.sum_range_succ, pow_succ]
      field_simp
      ring
  · rw [nlConstDebt]
    field_simp
    ring

/-- LS, p. 763: the debt of the constant plan is `b_t = ∑_j β^j y_{t+j} − c/(1 − β)`. -/
theorem nl_constant_debt_eq {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (t : ℕ) :
    nlConstDebt β y t = nlDebtLimit β y t - nlConstCons β y / (1 - β) := by
  have hb : β ≠ 0 := hβ.ne'
  have h1 : (1 - β) ≠ 0 := by linarith
  have hs0 : Summable fun j => β ^ j * y j := by simpa using nl_summable hβ.le hβ1 hy0 hyY 0
  -- split `∑_j β^j y_j` at `t`
  have hsplit := (hs0.sum_add_tsum_nat_add t).symm
  have htail : ∑' j, β ^ (j + t) * y (j + t) = β ^ t * nlDebtLimit β y t := by
    unfold nlDebtLimit
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by rw [pow_add, add_comm j t]; ring
  rw [htail] at hsplit
  have hA := (eq_17_3_6 hβ.le hβ1 y).1
  rw [(nl_constant_debt hβ y t).1, Finset.sum_congr rfl (fun j _ => mul_sub (β ^ j) _ _),
    Finset.sum_sub_distrib, ← Finset.sum_mul, geom_sum_eq (by linarith : β ≠ 1)]
  have hpt : β ^ t ≠ 0 := pow_ne_zero t hb
  have hc : nlConstCons β y = (1 - β) * ∑' t, β ^ t * y t := rfl
  rw [hc, hsplit]
  set q := β ^ t
  set P := ∑ i ∈ Finset.range t, β ^ i * y i
  set D := nlDebtLimit β y t
  have hb1 : β - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- LS, p. 763: the debt of the constant plan never exceeds the natural limit, `b_t ≤ b̄_t`,
when `c ≥ 0`. -/
theorem nl_constant_debt_le_limit {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (t : ℕ) :
    nlConstDebt β y t ≤ nlDebtLimit β y t := by
  rw [nl_constant_debt_eq hβ hβ1 hy0 hyY t]
  have hc : 0 ≤ nlConstCons β y :=
    mul_nonneg (by linarith) (tsum_nonneg fun j => mul_nonneg (pow_nonneg hβ.le j) (hy0 j))
  have : 0 ≤ nlConstCons β y / (1 - β) := div_nonneg hc (by linarith)
  linarith

/-- LS, (17.3.5), p. 762: the constant plan satisfies the first-order conditions
`u'(c_t) ≥ u'(c_{t+1})` with equality at every date, and, when `c > 0`, its debt is strictly
below the natural limit at every date, `b_{t+1} < b̄_{t+1}`, as the equality clause requires. -/
theorem eq_17_3_5 (du : ℝ → ℝ) {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (hc : 0 < nlConstCons β y) (t : ℕ) :
    du (nlConstCons β y) ≥ du (nlConstCons β y) ∧
      nlConstDebt β y (t + 1) < nlDebtLimit β y (t + 1) := by
  refine ⟨le_rfl, ?_⟩
  rw [nl_constant_debt_eq hβ hβ1 hy0 hyY (t + 1)]
  have : 0 < nlConstCons β y / (1 - β) := div_pos hc (by linarith)
  linarith

/-- LS, pp. 762–763: **perfect consumption smoothing**, for any utility with a supergradient
`m = u'(c) ≥ 0` at the constant level `c = (1 − β)∑ β^t y_t` on `[0, ∞)`
(`u(x) ≤ u(c) + m(x − c)` for `x ≥ 0`; this covers concave utilities with an Inada condition):
every plan `c' ≥ 0` satisfying (17.3.4) has `∑ β^t u(c'_t) ≤ ∑ β^t u(c) = u(c)/(1 − β)`. -/
theorem nl_constant_optimal_tan (u : ℝ → ℝ) {m β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (y c' : ℕ → ℝ) (htan : ∀ x, 0 ≤ x → u x ≤ u (nlConstCons β y) + m * (x - nlConstCons β y))
    (hm : 0 ≤ m) (hc' : ∀ t, 0 ≤ c' t)
    (hcs : Summable fun t => β ^ t * c' t) (hus : Summable fun t => β ^ t * u (c' t))
    (hpv : ∑' t, β ^ t * c' t ≤ ∑' t, β ^ t * y t) :
    ∑' t, β ^ t * u (c' t) ≤ ∑' t, β ^ t * u (nlConstCons β y) ∧
      ∑' t, β ^ t * u (nlConstCons β y) = u (nlConstCons β y) / (1 - β) := by
  set c := nlConstCons β y
  have hg : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0 hβ1
  have hgeo : ∑' t : ℕ, β ^ t = (1 - β)⁻¹ := tsum_geometric_of_lt_one hβ0 hβ1
  have h2 : ∑' t, β ^ t * u c = u c / (1 - β) := by
    rw [tsum_mul_right, hgeo]; ring
  refine ⟨?_, h2⟩
  have hbound : ∀ t, β ^ t * u (c' t) ≤ β ^ t * u c + m * (β ^ t * c' t - β ^ t * c) :=
    fun t => by
      have := mul_le_mul_of_nonneg_left (htan (c' t) (hc' t)) (pow_nonneg hβ0 t)
      linarith
  have hS1 : Summable fun t => β ^ t * u c := hg.mul_right _
  have hS2 : Summable fun t => β ^ t * c := hg.mul_right _
  have hS : Summable fun t => β ^ t * u c + m * (β ^ t * c' t - β ^ t * c) :=
    hS1.add ((hcs.sub hS2).mul_left _)
  have hle := hus.tsum_le_tsum hbound hS
  rw [hS1.tsum_add ((hcs.sub hS2).mul_left _), tsum_mul_left, hcs.tsum_sub hS2] at hle
  have hpv' : ∑' t, β ^ t * c = ∑' t, β ^ t * y t := (eq_17_3_6 hβ0 hβ1 y).2
  have : m * (∑' t, β ^ t * c' t - ∑' t, β ^ t * c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm (by linarith)
  linarith

/-- LS, pp. 762–763: **perfect consumption smoothing**. Under the natural borrowing limit the
constant plan `c = (1 − β)∑ β^t y_t` is optimal: every plan `c' ≥ 0` satisfying the
present-value budget (17.3.4) has `∑ β^t u(c'_t) ≤ ∑ β^t u(c) = u(c)/(1 − β)`. -/
theorem nl_constant_optimal (u du : ℝ → ℝ) (hu : ∀ c, HasDerivAt u (du c) c)
    (hdu : Antitone du) (hdu0 : ∀ c, 0 ≤ du c) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (y c' : ℕ → ℝ) (hc' : ∀ t, 0 ≤ c' t)
    (hcs : Summable fun t => β ^ t * c' t) (hus : Summable fun t => β ^ t * u (c' t))
    (hpv : ∑' t, β ^ t * c' t ≤ ∑' t, β ^ t * y t) :
    ∑' t, β ^ t * u (c' t) ≤ ∑' t, β ^ t * u (nlConstCons β y) ∧
      ∑' t, β ^ t * u (nlConstCons β y) = u (nlConstCons β y) / (1 - β) :=
  nl_constant_optimal_tan u hβ0 hβ1 y c' (fun x _ => nl_tangent u du hu hdu _ x) (hdu0 _) hc'
    hcs hus hpv

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The no-borrowing constraint under certainty: Proposition 1

Ljungqvist and Sargent (LS), §17.2 and §17.3.1–§17.3.2, pp. 760, 763–767. The endowment
`y_t ∈ [0, Y]` is known, `β ∈ (0, 1)`, `1 + r = β⁻¹`, assets including current income evolve
as `a_{t+1} = (1 + r)(a_t − c_t) + y_{t+1}` (17.2.2), `a₀ = y₀`, and the consumer must keep
`0 ≤ c_t ≤ a_t`. A plan is described by its consumption sequence; its end-of-period savings
`s_t = a_t − c_t` are `nbSav` (with `s_t ≥ 0` the no-borrowing constraint).

Optimality (`nbOptimal`) is the weakest notion the book's arguments use: no feasible plan that
changes consumption at finitely many dates raises `∑_{t<T} β^t u(c_t)` (`nbImproves`). Every
plan optimal in a stronger sense (larger total discounted utility) is optimal in this sense, so
the necessity results below apply to them.

* `eq_17_2_2`: the asset recursion; `nb_budget_sum`: (17.2.2) solved forward.
* `eq_17_3_8`, `nb_conditions_ab`: the first-order conditions (17.3.8) and conditions (a)/(b):
  consumption never falls, and it rises only when the no-borrowing constraint binds, in which
  case next period's assets equal next period's income (by two-date perturbations).
* `nb_sav_small`: the book's `c^ε` construction: savings cannot stay above `ε(1 + r)^{t−τ}`.
* `eq_17_3_9`, `eq_17_3_10`: the present-value identities `∑_j β^j c_{t+j} = a_t + ∑_{j≥1}
  β^j y_{t+j}`, and `= ∑_{j≥0} β^j y_{t+j}` at dates with `a_t = y_t`.
* `nbAnnuity`, `eq_17_3_11`: `x_t`, the annuity value of the income tail.
* **Proposition 1** (`proposition_1`): optimal consumption is nondecreasing, bounded by
  `x̄ = sup_t x_t`, and converges to `x̄`.
* `nb_jump_is_record`: every date at which consumption jumps is a date at which `x_t` attains a
  new high; `nb_record_not_jump`: the converse, printed on p. 766, is false.
* `nb_no_improve`, `nb_sufficiency`: a feasible plan with nondecreasing consumption that rises
  only when the constraint binds and with `β^t s_t → 0` is optimal (the converse used to
  verify the examples).
* §17.3.2 (`eq_17_3_13`, `nb_periodic_optimal`, `nb_periodic_assets`): the periodic endowment,
  `x_even = 1/(1 + β)`, `x_odd = β/(1 + β)`, `c̄ = 1/(1 + β)` from date `0` on, with assets
  alternating between `1` and `1/(1 + β)`.

**Departures.** (1) `u : ℝ → ℝ` is differentiable on `ℝ` with strictly decreasing positive
derivative (the case where `c ≥ 0` is imposed; an Inada condition is not needed). (2) The book's
statement that the jump dates "coincide with" the record dates of `x_t` holds in one direction
only (`nb_jump_is_record`, `nb_record_not_jump`). (3) The book's proof of `c̄ ≤ x̄` iterates the
budget to a finite date; here it is (17.3.10) at the last binding date, which needs the
transversality `liminf β^t s_t = 0` proved in `nb_sav_small`.
-/

open Filter Topology

namespace LS.SelfInsurance

/-- End-of-period savings `s_t = a_t − c_t` of the consumption plan `c` with initial assets
`a₀`: `s₀ = a₀ − c₀`, `s_{t+1} = β⁻¹ s_t + y_{t+1} − c_{t+1}`. -/
noncomputable def nbSav (β a0 : ℝ) (y c : ℕ → ℝ) : ℕ → ℝ
  | 0 => a0 - c 0
  | t + 1 => β⁻¹ * nbSav β a0 y c t + y (t + 1) - c (t + 1)

/-- Beginning-of-period assets including current income, `a_t = s_t + c_t`. -/
noncomputable def nbAssets (β a0 : ℝ) (y c : ℕ → ℝ) (t : ℕ) : ℝ := nbSav β a0 y c t + c t

/-- A plan is feasible if `c_t ≥ 0` and savings `a_t − c_t` are nonnegative at every date. -/
def nbFeasible (β a0 : ℝ) (y c : ℕ → ℝ) : Prop := ∀ t, 0 ≤ c t ∧ 0 ≤ nbSav β a0 y c t

/-- `c'` improves on `c` by changing consumption at finitely many dates. -/
def nbImproves (β : ℝ) (u : ℝ → ℝ) (c c' : ℕ → ℝ) : Prop :=
  ∃ T, (∀ t, T ≤ t → c' t = c t) ∧
    ∑ t ∈ Finset.range T, β ^ t * u (c t) < ∑ t ∈ Finset.range T, β ^ t * u (c' t)

/-- An optimal plan: feasible, and no feasible plan improves on it. -/
def nbOptimal (β a0 : ℝ) (y : ℕ → ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  nbFeasible β a0 y c ∧ ∀ c', nbFeasible β a0 y c' → ¬ nbImproves β u c c'

/-- The annuity value `x_t = (1 − β) ∑_j β^j y_{t+j}` of the income tail, LS (17.3.11). -/
noncomputable def nbAnnuity (β : ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ := (1 - β) * nlDebtLimit β y t

/-- LS, (17.2.2), p. 760: `a₀` is the initial asset level and
`a_{t+1} = (1 + r)(a_t − c_t) + y_{t+1}` with `1 + r = β⁻¹`. -/
theorem eq_17_2_2 (β a0 : ℝ) (y c : ℕ → ℝ) (t : ℕ) :
    nbAssets β a0 y c 0 = a0 ∧
      nbAssets β a0 y c (t + 1) = β⁻¹ * (nbAssets β a0 y c t - c t) + y (t + 1) := by
  refine ⟨by simp [nbAssets, nbSav], ?_⟩
  simp only [nbAssets, nbSav]
  ring

/-- LS, (17.3.11), p. 765: with `β(1 + r) = 1`, the book's
`x_t = (r/(1 + r)) ∑_{j ≥ t} (1 + r)^{t − j} y_j` is `nbAnnuity`. -/
theorem eq_17_3_11 {β r : ℝ} (hr : -1 < r) (hβr : β * (1 + r) = 1) (y : ℕ → ℝ) (t : ℕ) :
    r / (1 + r) * ∑' j, ((1 + r)⁻¹) ^ j * y (t + j) = nbAnnuity β y t := by
  have h1 : (1 + r) ≠ 0 := by linarith
  have hβ : β = (1 + r)⁻¹ := eq_inv_of_mul_eq_one_left hβr
  have h2 : r / (1 + r) = 1 - β := by rw [hβ]; field_simp; ring
  unfold nbAnnuity nlDebtLimit
  rw [h2, ← hβ]

theorem nb_sav_succ (β a0 : ℝ) (y c : ℕ → ℝ) (t : ℕ) :
    nbSav β a0 y c (t + 1) = β⁻¹ * nbSav β a0 y c t + y (t + 1) - c (t + 1) := rfl

/-- At a date `t + 1` the constraint bound at `t` (`s_t = 0`) exactly when `a_{t+1} = y_{t+1}`
(for `β > 0`). -/
theorem nb_assets_eq_income_iff {β : ℝ} (hβ : 0 < β) (a0 : ℝ) (y c : ℕ → ℝ) (t : ℕ) :
    nbAssets β a0 y c (t + 1) = y (t + 1) ↔ nbSav β a0 y c t = 0 := by
  simp only [nbAssets, nbSav]
  constructor
  · intro h
    have : β⁻¹ * nbSav β a0 y c t = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (inv_ne_zero hβ.ne')
    · exact h1
  · intro h; rw [h]; ring

/-- (17.2.2) solved forward: `∑_{j ≤ n} β^j c_{t+j} = a_t + ∑_{j<n} β^{j+1} y_{t+j+1} −
β^n s_{t+n}`. -/
theorem nb_budget_sum {β : ℝ} (hβ : 0 < β) (a0 : ℝ) (y c : ℕ → ℝ) (t n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), β ^ j * c (t + j) = nbAssets β a0 y c t +
      ∑ j ∈ Finset.range n, β ^ (j + 1) * y (t + j + 1) - β ^ n * nbSav β a0 y c (t + n) := by
  induction n with
  | zero => simp [nbAssets]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, show t + (n + 1) = t + n + 1 by ring,
      nb_sav_succ]
    have hb : β ≠ 0 := hβ.ne'
    rw [pow_succ]
    field_simp
    ring

/-- Savings differences: `s'_{t+1} − s_{t+1} = β⁻¹(s'_t − s_t) − (c'_{t+1} − c_{t+1})`. -/
theorem nb_sav_diff_succ (β a0 : ℝ) (y c c' : ℕ → ℝ) (t : ℕ) :
    nbSav β a0 y c' (t + 1) - nbSav β a0 y c (t + 1) =
      β⁻¹ * (nbSav β a0 y c' t - nbSav β a0 y c t) - (c' (t + 1) - c (t + 1)) := by
  simp only [nbSav]; ring

/-- The two-date perturbation of the plan `c`: consume `ε` less at `τ` and `β⁻¹ε` more at
`τ + 1`. -/
noncomputable def nbTwoDate (β : ℝ) (c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) : ℝ :=
  if t = τ then c t - ε else if t = τ + 1 then c t + β⁻¹ * ε else c t

/-- The two-date perturbation raises savings by `ε` at `τ` and leaves them unchanged otherwise. -/
theorem nb_twoDate_sav {β : ℝ} (hβ : 0 < β) (a0 : ℝ) (y c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) :
    nbSav β a0 y (nbTwoDate β c τ ε) t = nbSav β a0 y c t + if t = τ then ε else 0 := by
  have hb : β ≠ 0 := hβ.ne'
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; simp only [nbSav, nbTwoDate, ↓reduceIte]; ring
    · have h0 : (0 : ℕ) ≠ τ := by omega
      simp [nbSav, nbTwoDate, h0]
  | succ t ih =>
    have hd := nb_sav_diff_succ β a0 y c (nbTwoDate β c τ ε) t
    have key : nbSav β a0 y (nbTwoDate β c τ ε) (t + 1) - nbSav β a0 y c (t + 1) =
        if t + 1 = τ then ε else 0 := by
      rw [hd, ih]
      by_cases h1 : t + 1 = τ
      · have h2 : t ≠ τ := by omega
        have e : nbTwoDate β c τ ε (t + 1) = c (t + 1) - ε := by
          simp only [nbTwoDate, h1, ↓reduceIte]
        rw [e]
        simp only [h1, h2, ↓reduceIte]
        ring
      · by_cases h3 : t = τ
        · have h5 : τ + 1 ≠ τ := by omega
          subst h3
          have e : nbTwoDate β c t ε (t + 1) = c (t + 1) + β⁻¹ * ε := by
            simp only [nbTwoDate, h5, ↓reduceIte]
          rw [e]
          simp only [h5, ↓reduceIte]
          ring
        · have h4 : t + 1 ≠ τ + 1 := by omega
          have e : nbTwoDate β c τ ε (t + 1) = c (t + 1) := by
            simp only [nbTwoDate, h1, h4, ↓reduceIte]
          rw [e]
          simp only [h1, h3, ↓reduceIte]
          ring
    linarith

/-- The utility gain of the two-date perturbation over the first `τ + 2` periods. -/
theorem nb_twoDate_gain (β : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) :
    ∑ t ∈ Finset.range (τ + 2), β ^ t * u (nbTwoDate β c τ ε t) -
        ∑ t ∈ Finset.range (τ + 2), β ^ t * u (c t) =
      β ^ τ * (u (c τ - ε) - u (c τ)) + β ^ (τ + 1) * (u (c (τ + 1) + β⁻¹ * ε) - u (c (τ + 1)))
      := by
  have hrest : ∑ t ∈ Finset.range τ, β ^ t * u (nbTwoDate β c τ ε t) =
      ∑ t ∈ Finset.range τ, β ^ t * u (c t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have h1 : t ≠ τ := by have := Finset.mem_range.1 ht; omega
    have h2 : t ≠ τ + 1 := by have := Finset.mem_range.1 ht; omega
    simp [nbTwoDate, h1, h2]
  have e1 : nbTwoDate β c τ ε τ = c τ - ε := by simp [nbTwoDate]
  have e2 : nbTwoDate β c τ ε (τ + 1) = c (τ + 1) + β⁻¹ * ε := by simp [nbTwoDate]
  rw [show τ + 2 = τ + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, hrest, e1, e2]
  ring

/-- The two-date perturbation agrees with `c` from `τ + 2` on. -/
theorem nb_twoDate_eq (β : ℝ) (c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) (ht : τ + 2 ≤ t) :
    nbTwoDate β c τ ε t = c t := by
  have h1 : t ≠ τ := by omega
  have h2 : t ≠ τ + 1 := by omega
  simp [nbTwoDate, h1, h2]

/-- Standing hypotheses on utility used in this module: `u` differentiable on `ℝ` with
derivative `du`, which is strictly decreasing and positive. -/
theorem nb_utility_example :
    (∀ c, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-c)) c) ∧
      StrictAnti (fun c => Real.exp (-c)) ∧ ∀ c, 0 < Real.exp (-c) := by
  refine ⟨fun c => ?_, fun a b hab => Real.exp_lt_exp.2 (by linarith), fun c => Real.exp_pos _⟩
  convert ((hasDerivAt_neg c).exp).neg using 1
  ring

variable {u du : ℝ → ℝ}

/-- LS, p. 764: **consumption never falls** along an optimal path (a two-date perturbation
`c_t − ε`, `c_{t+1} + (1 + r)ε` improves on a falling path). -/
theorem nb_cons_mono (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β a0 : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (t : ℕ) : c t ≤ c (t + 1) := by
  by_contra hlt
  push Not at hlt
  have hc1 := (hopt.1 (t + 1)).1
  set ε := (c t - c (t + 1)) / (2 * (β⁻¹ + 1)) with hε
  have hb1 : 0 < β⁻¹ := inv_pos.2 hβ
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  have hεk : (β⁻¹ + 1) * ε = (c t - c (t + 1)) / 2 := by
    rw [hε]; field_simp
  have hεle : ε ≤ (c t - c (t + 1)) / 2 := by nlinarith
  refine hopt.2 (nbTwoDate β c t ε) (fun s => ⟨?_, ?_⟩) ⟨t + 2, nb_twoDate_eq β c t ε, ?_⟩
  · by_cases h1 : s = t
    · subst h1; simp only [nbTwoDate, ↓reduceIte]; linarith
    · by_cases h2 : s = t + 1
      · subst h2; simp only [nbTwoDate, h1, ↓reduceIte]
        have := mul_pos hb1 hεpos; linarith
      · simp only [nbTwoDate, h1, h2, ↓reduceIte]; exact (hopt.1 s).1
  · rw [nb_twoDate_sav hβ]
    have := (hopt.1 s).2
    split_ifs <;> linarith
  · have hg := nb_twoDate_gain β u c t ε
    have t1 := nl_tangent u du hu hdu.antitone (c t - ε) (c t)
    have t2 := nl_tangent u du hu hdu.antitone (c (t + 1) + β⁻¹ * ε) (c (t + 1))
    have hlt2 : c (t + 1) + β⁻¹ * ε < c t - ε := by nlinarith
    have hd := hdu hlt2
    have hβt : 0 < β ^ t := pow_pos hβ t
    have hpow : β ^ (t + 1) * β⁻¹ = β ^ t := by rw [pow_succ]; field_simp
    have key : 0 < β ^ t * (u (c t - ε) - u (c t)) +
        β ^ (t + 1) * (u (c (t + 1) + β⁻¹ * ε) - u (c (t + 1))) := by
      have e1 : u (c t) - u (c t - ε) ≤ du (c t - ε) * ε := by nlinarith
      have e2 : du (c (t + 1) + β⁻¹ * ε) * (β⁻¹ * ε) ≤
          u (c (t + 1) + β⁻¹ * ε) - u (c (t + 1)) := by nlinarith
      have e3 : β ^ (t + 1) * (du (c (t + 1) + β⁻¹ * ε) * (β⁻¹ * ε)) =
          β ^ t * (du (c (t + 1) + β⁻¹ * ε) * ε) := by
        rw [← hpow]; ring
      have e4 : β ^ (t + 1) * (du (c (t + 1) + β⁻¹ * ε) * (β⁻¹ * ε)) ≤
          β ^ (t + 1) * (u (c (t + 1) + β⁻¹ * ε) - u (c (t + 1))) :=
        mul_le_mul_of_nonneg_left e2 (pow_pos hβ _).le
      have e5 : β ^ t * (u (c t) - u (c t - ε)) ≤ β ^ t * (du (c t - ε) * ε) :=
        mul_le_mul_of_nonneg_left e1 hβt.le
      have e6 : 0 < β ^ t * ((du (c (t + 1) + β⁻¹ * ε) - du (c t - ε)) * ε) :=
        mul_pos hβt (mul_pos (by linarith) hεpos)
      nlinarith
    linarith

/-- LS, p. 764: consumption rises from `t` to `t + 1` only if the no-borrowing constraint
binds at `t` (`s_t = 0`); otherwise the reverse perturbation improves on the path. -/
theorem nb_sav_zero_of_lt (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β a0 : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (t : ℕ)
    (hlt : c t < c (t + 1)) : nbSav β a0 y c t = 0 := by
  have hs0 := (hopt.1 t).2
  by_contra hne
  have hspos : 0 < nbSav β a0 y c t := lt_of_le_of_ne hs0 (Ne.symm hne)
  have hct := (hopt.1 t).1
  have hb1 : 0 < β⁻¹ := inv_pos.2 hβ
  set δ := (c (t + 1) - c t) / (2 * (β⁻¹ + 1)) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  have hδk : (β⁻¹ + 1) * δ = (c (t + 1) - c t) / 2 := by rw [hδ]; field_simp
  set ε := min (nbSav β a0 y c t) δ with hεdef
  have hεpos : 0 < ε := lt_min hspos hδpos
  have hεs : ε ≤ nbSav β a0 y c t := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  have hεk : (β⁻¹ + 1) * ε ≤ (c (t + 1) - c t) / 2 := by
    rw [← hδk]; exact mul_le_mul_of_nonneg_left hεδ (by positivity)
  refine hopt.2 (nbTwoDate β c t (-ε)) (fun s => ⟨?_, ?_⟩)
    ⟨t + 2, nb_twoDate_eq β c t (-ε), ?_⟩
  · by_cases h1 : s = t
    · subst h1; simp only [nbTwoDate, ↓reduceIte]; linarith
    · by_cases h2 : s = t + 1
      · subst h2; simp only [nbTwoDate, h1, ↓reduceIte]
        nlinarith
      · simp only [nbTwoDate, h1, h2, ↓reduceIte]; exact (hopt.1 s).1
  · rw [nb_twoDate_sav hβ]
    have := (hopt.1 s).2
    split_ifs with h
    · subst h; linarith
    · linarith
  · have hg := nb_twoDate_gain β u c t (-ε)
    have t1 := nl_tangent u du hu hdu.antitone (c t + ε) (c t)
    have t2 := nl_tangent u du hu hdu.antitone (c (t + 1) - β⁻¹ * ε) (c (t + 1))
    have hlt2 : c t + ε < c (t + 1) - β⁻¹ * ε := by nlinarith
    have hd := hdu hlt2
    have hβt : 0 < β ^ t := pow_pos hβ t
    have hpow : β ^ (t + 1) * β⁻¹ = β ^ t := by rw [pow_succ]; field_simp
    have e0 : c t - -ε = c t + ε := by ring
    have e0' : c (t + 1) + β⁻¹ * -ε = c (t + 1) - β⁻¹ * ε := by ring
    rw [e0, e0'] at hg
    have key : 0 < β ^ t * (u (c t + ε) - u (c t)) +
        β ^ (t + 1) * (u (c (t + 1) - β⁻¹ * ε) - u (c (t + 1))) := by
      have e1 : du (c t + ε) * ε ≤ u (c t + ε) - u (c t) := by nlinarith
      have e2 : u (c (t + 1)) - u (c (t + 1) - β⁻¹ * ε) ≤
          du (c (t + 1) - β⁻¹ * ε) * (β⁻¹ * ε) := by nlinarith
      have e3 : β ^ (t + 1) * (du (c (t + 1) - β⁻¹ * ε) * (β⁻¹ * ε)) =
          β ^ t * (du (c (t + 1) - β⁻¹ * ε) * ε) := by
        rw [← hpow]; ring
      have e4 : β ^ (t + 1) * (u (c (t + 1)) - u (c (t + 1) - β⁻¹ * ε)) ≤
          β ^ (t + 1) * (du (c (t + 1) - β⁻¹ * ε) * (β⁻¹ * ε)) :=
        mul_le_mul_of_nonneg_left e2 (pow_pos hβ _).le
      have e5 : β ^ t * (du (c t + ε) * ε) ≤ β ^ t * (u (c t + ε) - u (c t)) :=
        mul_le_mul_of_nonneg_left e1 hβt.le
      have e6 : 0 < β ^ t * ((du (c t + ε) - du (c (t + 1) - β⁻¹ * ε)) * ε) :=
        mul_pos hβt (mul_pos (by linarith) hεpos)
      nlinarith
    linarith

/-- LS, (17.3.8), p. 763: along an optimal path `u'(c_t) ≥ u'(c_{t+1})`, with equality if
`c_t < a_t`. -/
theorem eq_17_3_8 (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β a0 : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (t : ℕ) :
    du (c (t + 1)) ≤ du (c t) ∧ (c t < nbAssets β a0 y c t → du (c t) = du (c (t + 1))) := by
  have hm := nb_cons_mono hu hdu hβ hopt t
  refine ⟨hdu.antitone hm, fun hlt => ?_⟩
  rcases hm.lt_or_eq with h | h
  · have := nb_sav_zero_of_lt hu hdu hβ hopt t h
    simp only [nbAssets, this, zero_add] at hlt
    exact absurd hlt (lt_irrefl _)
  · rw [h]

/-- LS, p. 764, conditions (a)/(b): along an optimal path, either `c_t = c_{t+1}`, or
`c_t < c_{t+1}` with `c_t = a_t` and hence `a_{t+1} = y_{t+1}`. -/
theorem nb_conditions_ab (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β a0 : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (t : ℕ) :
    c t = c (t + 1) ∨ (c t < c (t + 1) ∧ c t = nbAssets β a0 y c t ∧
      nbAssets β a0 y c (t + 1) = y (t + 1)) := by
  rcases (nb_cons_mono hu hdu hβ hopt t).lt_or_eq with h | h
  · have hs := nb_sav_zero_of_lt hu hdu hβ hopt t h
    refine Or.inr ⟨h, by simp [nbAssets, hs], (nb_assets_eq_income_iff hβ a0 y c t).2 hs⟩
  · exact Or.inl h

/-- The one-date perturbation: consume `ε` more at `τ`. -/
noncomputable def nbBump (c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) : ℝ :=
  if t = τ then c t + ε else c t

/-- The one-date perturbation lowers savings by `ε β^{-(t−τ)}` from `τ` on. -/
theorem nb_bump_sav {β : ℝ} (a0 : ℝ) (y c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) :
    nbSav β a0 y (nbBump c τ ε) t =
      nbSav β a0 y c t - if τ ≤ t then ε * (β⁻¹) ^ (t - τ) else 0 := by
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; simp only [nbSav, nbBump, ↓reduceIte, le_refl, Nat.sub_self, pow_zero]; ring
    · have h0 : (0 : ℕ) ≠ τ := by omega
      have h' : ¬ τ ≤ 0 := by omega
      simp [nbSav, nbBump, h0, h']
  | succ t ih =>
    have hd := nb_sav_diff_succ β a0 y c (nbBump c τ ε) t
    have key : nbSav β a0 y (nbBump c τ ε) (t + 1) - nbSav β a0 y c (t + 1) =
        -(if τ ≤ t + 1 then ε * (β⁻¹) ^ (t + 1 - τ) else 0) := by
      rw [hd, ih]
      by_cases h1 : t + 1 = τ
      · have h2 : ¬ τ ≤ t := by omega
        have h3 : τ ≤ t + 1 := by omega
        have e : nbBump c τ ε (t + 1) = c (t + 1) + ε := by simp only [nbBump, h1, ↓reduceIte]
        rw [e, show t + 1 - τ = 0 by omega]
        simp only [h2, h3, ↓reduceIte]
        ring
      · have e : nbBump c τ ε (t + 1) = c (t + 1) := by simp only [nbBump, h1, ↓reduceIte]
        rw [e]
        by_cases h2 : τ ≤ t
        · have h3 : τ ≤ t + 1 := by omega
          simp only [h2, h3, ↓reduceIte]
          rw [show t + 1 - τ = (t - τ) + 1 by omega, pow_succ]
          ring
        · have h3 : ¬ τ ≤ t + 1 := by omega
          simp only [h2, h3, ↓reduceIte]
          ring
    linarith

/-- LS, p. 766, the construction of `c^ε`: along an optimal path, savings cannot stay above
`ε(1 + r)^{t−τ}` at all dates `t ≥ τ` (else consuming `ε` more at `τ` is feasible and better). -/
theorem nb_sav_small (hu : ∀ c, HasDerivAt u (du c) c) (hdu0 : ∀ c, 0 < du c)
    {β a0 : ℝ} (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (τ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ t, τ ≤ t ∧ nbSav β a0 y c t < ε * (β⁻¹) ^ (t - τ) := by
  by_contra hcon
  push Not at hcon
  have hstrict : StrictMono u := strictMono_of_hasDerivAt_pos hu hdu0
  refine hopt.2 (nbBump c τ ε) (fun s => ⟨?_, ?_⟩) ⟨τ + 1, fun t ht => ?_, ?_⟩
  · by_cases h : s = τ
    · subst h; simp only [nbBump, ↓reduceIte]; linarith [(hopt.1 s).1]
    · simp only [nbBump, h, ↓reduceIte]; exact (hopt.1 s).1
  · rw [nb_bump_sav]
    split_ifs with h
    · linarith [hcon s h]
    · linarith [(hopt.1 s).2]
  · have : t ≠ τ := by omega
    simp [nbBump, this]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest : ∑ t ∈ Finset.range τ, β ^ t * u (nbBump c τ ε t) =
        ∑ t ∈ Finset.range τ, β ^ t * u (c t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have : t ≠ τ := by have := Finset.mem_range.1 ht; omega
      simp [nbBump, this]
    rw [hrest]
    have e : nbBump c τ ε τ = c τ + ε := by simp [nbBump]
    rw [e]
    have := hstrict (lt_add_of_pos_right (c τ) hε)
    have hp : 0 < β ^ τ := pow_pos hβ τ
    nlinarith

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 1, its converse, and the periodic endowment

Ljungqvist and Sargent (LS), §17.3.1–§17.3.2, pp. 764–767, in the setting of
`LSSelfInsurance.NoBorrowing` (`a₀ = y₀`, `y_t ∈ [0, Y]`, `β ∈ (0, 1)`, `1 + r = β⁻¹`).

* `eq_17_3_9`, `eq_17_3_10`: along an optimal path `∑_j β^j c_{t+j} = a_t + ∑_{j ≥ 1} β^j y_{t+j}`,
  and `= ∑_{j ≥ 0} β^j y_{t+j}` at dates with `a_t = y_t` (the transversality comes from
  `nb_sav_small`).
* **Proposition 1** (`proposition_1`): optimal consumption is nondecreasing, never exceeds
  `x̄ = sup_t x_t`, and converges to `x̄`.
* `nb_jump_is_record`: if consumption jumps at `t + 1`, then `x_{t+1} > x_s` for all `s ≤ t`.
  `nb_record_not_jump`: the converse fails (`β = 1/2`, `y = (1, 0, 4, 4, …)`: `x₁ > x₀` but
  `c₀ = c₁`); the book's "jump dates coincide with the dates at which `x_t` attains new highs"
  (p. 766) holds only in the first direction.
* `nb_weighted_identity`, `nb_no_improve`, `nb_sufficiency`: sufficiency of (a)/(b) plus
  `β^t s_t → 0` for optimality (summation by parts and concavity).
* §17.3.2, `eq_17_3_13`, `nb_periodic_optimal`, `nb_periodic_assets`, `nb_periodic_limit`: the
  periodic endowment `1, 0, 1, 0, …`: `x_even = 1/(1 + β)`, `x_odd = β/(1 + β)`, consumption
  `c̄ = 1/(1 + β)` from date `0` on, and assets alternating between `1` and `1/(1 + β)`.
-/

open Filter Topology

namespace LS.SelfInsurance

variable {u du : ℝ → ℝ}

theorem nb_tail_summable {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (t : ℕ) :
    Summable fun j => β ^ (j + 1) * y (t + j + 1) := by
  refine ((nl_summable hβ.le hβ1 hy0 hyY (t + 1)).mul_left β).congr fun j => ?_
  rw [pow_succ, show t + 1 + j = t + j + 1 by ring]; ring

theorem nb_debtLimit_split {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (t : ℕ) :
    nlDebtLimit β y t = y t + ∑' j, β ^ (j + 1) * y (t + j + 1) := by
  unfold nlDebtLimit
  rw [(nl_summable hβ.le hβ1 hy0 hyY t).tsum_eq_zero_add]
  simp only [pow_zero, add_zero, one_mul]
  congr 1

/-- LS, (17.3.9), p. 764: along an optimal path,
`∑_j β^j c_{t+j} = a_t + ∑_{j ≥ 1} β^j y_{t+j}`. -/
theorem eq_17_3_9 (hu : ∀ c, HasDerivAt u (du c) c) (hdu0 : ∀ c, 0 < du c) {β Y a0 : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y)
    (hopt : nbOptimal β a0 y u c) (t : ℕ) :
    HasSum (fun j => β ^ j * c (t + j))
      (nbAssets β a0 y c t + ∑' j, β ^ (j + 1) * y (t + j + 1)) := by
  set A := nbAssets β a0 y c t
  have hys := nb_tail_summable hβ hβ1 hy0 hyY t
  set Yt := ∑' j, β ^ (j + 1) * y (t + j + 1)
  have hf0 : ∀ j, 0 ≤ β ^ j * c (t + j) := fun j => mul_nonneg (pow_pos hβ j).le (hopt.1 _).1
  have hyj0 : ∀ j, 0 ≤ β ^ (j + 1) * y (t + j + 1) := fun j =>
    mul_nonneg (pow_pos hβ _).le (hy0 _)
  have hpart : ∀ n, ∑ j ∈ Finset.range (n + 1), β ^ j * c (t + j) ≤ A + Yt := fun n => by
    rw [nb_budget_sum hβ a0 y c t n]
    have h1 : ∑ j ∈ Finset.range n, β ^ (j + 1) * y (t + j + 1) ≤ Yt :=
      hys.sum_le_tsum _ (fun j _ => hyj0 j)
    have h2 := mul_nonneg (pow_pos hβ n).le (hopt.1 (t + n)).2
    linarith
  have hcs : Summable fun j => β ^ j * c (t + j) := by
    refine summable_of_sum_range_le hf0 (c := A + Yt) fun n => ?_
    refine le_trans ?_ (hpart n)
    rw [Finset.sum_range_succ]
    linarith [hf0 n]
  set C := ∑' j, β ^ j * c (t + j)
  have hC : Tendsto (fun n => ∑ j ∈ Finset.range (n + 1), β ^ j * c (t + j)) atTop (𝓝 C) :=
    hcs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hg : Tendsto (fun n => β ^ n * nbSav β a0 y c (t + n)) atTop (𝓝 (A + Yt - C)) := by
    have := (tendsto_const_nhds (x := A)).add hys.hasSum.tendsto_sum_nat |>.sub hC
    refine this.congr fun n => ?_
    rw [nb_budget_sum hβ a0 y c t n]; ring
  have hL0 : 0 ≤ A + Yt - C :=
    ge_of_tendsto hg (Eventually.of_forall fun n =>
      mul_nonneg (pow_pos hβ n).le (hopt.1 _).2)
  have hL : A + Yt - C = 0 := by
    by_contra hne
    have hpos : 0 < A + Yt - C := lt_of_le_of_ne hL0 (Ne.symm hne)
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hg.eventually (lt_mem_nhds (half_lt_self hpos))))
    have hβN : 0 < β ^ N := pow_pos hβ N
    obtain ⟨m, hm, hsm⟩ := nb_sav_small hu hdu0 hβ hopt (t + N)
      (ε := (A + Yt - C) / 2 / β ^ N) (div_pos (half_pos hpos) hβN)
    set n := m - t
    have hn : N ≤ n := by omega
    have hmn : m = t + n := by omega
    have key := hN n hn
    rw [← hmn] at key
    have hk : m - (t + N) = n - N := by omega
    rw [hk] at hsm
    have hpow : β ^ n * (β⁻¹) ^ (n - N) = β ^ N := by
      have e : β ^ n = β ^ N * β ^ (n - N) := by rw [← pow_add]; congr 1; omega
      rw [e, mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ.ne', one_pow, mul_one]
    have h3 : β ^ n * nbSav β a0 y c m < β ^ n * ((A + Yt - C) / 2 / β ^ N * β⁻¹ ^ (n - N)) :=
      mul_lt_mul_of_pos_left hsm (pow_pos hβ n)
    have h4 : β ^ n * ((A + Yt - C) / 2 / β ^ N * β⁻¹ ^ (n - N)) = (A + Yt - C) / 2 := by
      rw [show β ^ n * ((A + Yt - C) / 2 / β ^ N * β⁻¹ ^ (n - N)) =
        (β ^ n * β⁻¹ ^ (n - N)) * ((A + Yt - C) / 2 / β ^ N) by ring, hpow]
      field_simp
    linarith
  have hCeq : C = A + Yt := by linarith
  rw [← hCeq]
  exact hcs.hasSum

/-- LS, (17.3.10), p. 764: at a date with `a_t = y_t` (the constraint bound at `t − 1`),
`∑_j β^j c_{t+j} = ∑_j β^j y_{t+j}`. -/
theorem eq_17_3_10 (hu : ∀ c, HasDerivAt u (du c) c) (hdu0 : ∀ c, 0 < du c) {β Y a0 : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y)
    (hopt : nbOptimal β a0 y u c) (t : ℕ) (hbind : nbAssets β a0 y c t = y t) :
    HasSum (fun j => β ^ j * c (t + j)) (nlDebtLimit β y t) := by
  have h := eq_17_3_9 hu hdu0 hβ hβ1 hy0 hyY hopt t
  rwa [hbind, ← nb_debtLimit_split hβ hβ1 hy0 hyY t] at h

/-- With `a₀ = y₀`, assets never fall short of current income: `y_t ≤ a_t`. -/
theorem nb_income_le_assets {β : ℝ} (hβ : 0 < β) {y c : ℕ → ℝ}
    (hfeas : nbFeasible β (y 0) y c) (t : ℕ) : y t ≤ nbAssets β (y 0) y c t := by
  cases t with
  | zero => simp [nbAssets, nbSav]
  | succ t =>
    simp only [nbAssets, nbSav]
    have := mul_nonneg (inv_pos.2 hβ).le (hfeas t).2
    linarith

theorem nb_geom_hasSum {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (k : ℝ) :
    HasSum (fun j : ℕ => β ^ j * k) (k / (1 - β)) := by
  have := (hasSum_geometric_of_lt_one hβ.le hβ1).mul_right k
  convert this using 1
  field_simp

/-- At a date with `a_t = y_t`, consumption is at most the annuity value: `c_t ≤ x_t`. -/
theorem nb_cons_le_annuity (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (hopt : nbOptimal β (y 0) y u c) (t : ℕ)
    (hbind : nbAssets β (y 0) y c t = y t) : c t ≤ nbAnnuity β y t := by
  have hmono : Monotone c := monotone_nat_of_le_succ (nb_cons_mono hu hdu hβ hopt)
  have h := eq_17_3_10 hu hdu0 hβ hβ1 hy0 hyY hopt t hbind
  have hle := hasSum_le (fun j => mul_le_mul_of_nonneg_left (hmono (Nat.le_add_right t j))
    (pow_pos hβ j).le) (nb_geom_hasSum hβ hβ1 (c t)) h
  have h1 : 0 < 1 - β := by linarith
  unfold nbAnnuity
  rw [div_le_iff₀ h1] at hle
  linarith

/-- The annuity values are bounded by `Y`. -/
theorem nb_annuity_le {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t)
    (hyY : ∀ t, y t ≤ Y) (t : ℕ) : nbAnnuity β y t ≤ Y := by
  have hle := hasSum_le (fun j => mul_le_mul_of_nonneg_left (hyY (t + j)) (pow_pos hβ j).le)
    (nl_summable hβ.le hβ1 hy0 hyY t).hasSum (nb_geom_hasSum hβ hβ1 Y)
  have h1 : 0 < 1 - β := by linarith
  unfold nbAnnuity
  change (1 - β) * ∑' j, β ^ j * y (t + j) ≤ Y
  rw [le_div_iff₀ h1] at hle
  linarith

/-- The last date `t ≤ t₀` with `a_t = y_t` has `c_t = c_{t₀}` (consumption is constant between
binding dates). -/
theorem nb_last_binding (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β (y 0) y u c) (t₀ : ℕ) :
    ∃ t ≤ t₀, nbAssets β (y 0) y c t = y t ∧ c t = c t₀ := by
  induction t₀ with
  | zero => exact ⟨0, le_rfl, by simp [nbAssets, nbSav], rfl⟩
  | succ t₀ ih =>
    by_cases hs : nbSav β (y 0) y c t₀ = 0
    · exact ⟨t₀ + 1, le_rfl, (nb_assets_eq_income_iff hβ _ y c t₀).2 hs, rfl⟩
    · obtain ⟨t, ht, hb, hc⟩ := ih
      have heq : c t₀ = c (t₀ + 1) := by
        rcases (nb_cons_mono hu hdu hβ hopt t₀).lt_or_eq with h | h
        · exact absurd (nb_sav_zero_of_lt hu hdu hβ hopt t₀ h) hs
        · exact h
      exact ⟨t, by omega, hb, hc.trans heq⟩

/-- **Proposition 1** (LS, p. 765). Under the no-borrowing constraint and a known endowment
`y_t ∈ [0, Y]`, optimal consumption is nondecreasing, bounded by `x̄ = sup_t x_t`, and
`c̄ = lim_t c_t = x̄` (17.3.12). -/
theorem proposition_1 (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (hopt : nbOptimal β (y 0) y u c) :
    Monotone c ∧ (∀ t, c t ≤ ⨆ s, nbAnnuity β y s) ∧
      Tendsto c atTop (𝓝 (⨆ s, nbAnnuity β y s)) := by
  have hmono : Monotone c := monotone_nat_of_le_succ (nb_cons_mono hu hdu hβ hopt)
  have hbx : BddAbove (Set.range (nbAnnuity β y)) :=
    ⟨Y, by rintro _ ⟨s, rfl⟩; exact nb_annuity_le hβ hβ1 hy0 hyY s⟩
  have hle : ∀ t, c t ≤ ⨆ s, nbAnnuity β y s := fun t₀ => by
    obtain ⟨t, -, hb, hc⟩ := nb_last_binding hu hdu hβ hopt t₀
    rw [← hc]
    exact (nb_cons_le_annuity hu hdu hdu0 hβ hβ1 hy0 hyY hopt t hb).trans (le_ciSup hbx t)
  have hbc : BddAbove (Set.range c) := ⟨_, by rintro _ ⟨t, rfl⟩; exact hle t⟩
  have hlim := tendsto_atTop_ciSup hmono hbc
  have heq : (⨆ t, c t) = ⨆ s, nbAnnuity β y s := by
    refine le_antisymm (ciSup_le hle) (ciSup_le fun t => ?_)
    have h := eq_17_3_9 hu hdu0 hβ hβ1 hy0 hyY hopt t
    have h2 := hasSum_le (fun j => mul_le_mul_of_nonneg_left (le_ciSup hbc (t + j))
      (pow_pos hβ j).le) h (nb_geom_hasSum hβ hβ1 (⨆ t, c t))
    have h3 := nb_income_le_assets hβ hopt.1 t
    have h4 := nb_debtLimit_split hβ hβ1 hy0 hyY t
    have h1 : 0 < 1 - β := by linarith
    rw [le_div_iff₀ h1] at h2
    unfold nbAnnuity
    nlinarith
  exact ⟨hmono, hle, heq ▸ hlim⟩

/-- LS, p. 766: every jump date of optimal consumption is a date at which `x_t` attains a new
high: if `c_t < c_{t+1}`, then `x_s < x_{t+1}` for all `s ≤ t`. -/
theorem nb_jump_is_record (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (hopt : nbOptimal β (y 0) y u c) (t : ℕ)
    (hjump : c t < c (t + 1)) (s : ℕ) (hs : s ≤ t) :
    nbAnnuity β y s < nbAnnuity β y (t + 1) := by
  have hmono : Monotone c := monotone_nat_of_le_succ (nb_cons_mono hu hdu hβ hopt)
  have hsav := nb_sav_zero_of_lt hu hdu hβ hopt t hjump
  have hbind := (nb_assets_eq_income_iff hβ (y 0) y c t).2 hsav
  set k := t + 1 - s with hk
  have hk1 : 1 ≤ k := by omega
  have hsk : s + k = t + 1 := by omega
  have h9 := eq_17_3_9 hu hdu0 hβ hβ1 hy0 hyY hopt s
  have h10 := eq_17_3_10 hu hdu0 hβ hβ1 hy0 hyY hopt (t + 1) hbind
  have hcx := nb_cons_le_annuity hu hdu hdu0 hβ hβ1 hy0 hyY hopt (t + 1) hbind
  -- split the sum from `s` at `k`
  have hsplit := (h9.summable.sum_add_tsum_nat_add k).symm
  rw [h9.tsum_eq] at hsplit
  have htail : ∑' j, β ^ (j + k) * c (s + (j + k)) = β ^ k * nlDebtLimit β y (t + 1) := by
    rw [← h10.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [show s + (j + k) = t + 1 + j by omega, pow_add]; ring
  rw [htail] at hsplit
  have hhead : ∑ j ∈ Finset.range k, β ^ j * c (s + j) ≤
      ∑ j ∈ Finset.range k, β ^ j * c t :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hmono (by have := Finset.mem_range.1 hj; omega)) (pow_pos hβ j).le
  rw [← Finset.sum_mul, geom_sum_eq (by linarith : β ≠ 1)] at hhead
  have hA := nb_income_le_assets hβ hopt.1 s
  have hD := nb_debtLimit_split hβ hβ1 hy0 hyY s
  have hβk : β ^ k < 1 := pow_lt_one₀ hβ.le hβ1 (by omega)
  have h1 : 0 < 1 - β := by linarith
  have hgeo : (β ^ k - 1) / (β - 1) = (1 - β ^ k) / (1 - β) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hgeo] at hhead
  -- `(1 − β) D_s ≤ c_t (1 − β^k) + β^k x_{t+1}`
  have hDs : (1 - β) * nlDebtLimit β y s ≤
      c t * (1 - β ^ k) + β ^ k * ((1 - β) * nlDebtLimit β y (t + 1)) := by
    have e1 : nlDebtLimit β y s ≤
        c t * ((1 - β ^ k) / (1 - β)) + β ^ k * nlDebtLimit β y (t + 1) := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 h1.le
    have e3 : (1 - β) * (c t * ((1 - β ^ k) / (1 - β)) + β ^ k * nlDebtLimit β y (t + 1)) =
        c t * (1 - β ^ k) + β ^ k * ((1 - β) * nlDebtLimit β y (t + 1)) := by
      field_simp
    linarith
  unfold nbAnnuity at hcx ⊢
  have e4 : c t * (1 - β ^ k) < c (t + 1) * (1 - β ^ k) :=
    mul_lt_mul_of_pos_right hjump (by linarith)
  nlinarith

/-- **Summation by parts** for two plans from the same initial assets, with weights `m_t`:
`∑_{t ≤ n} β^t m_t (c'_t − c_t) = ∑_{t<n} β^t (m_{t+1} − m_t) Δ_t − β^n m_n Δ_n`,
`Δ_t = s'_t − s_t`. -/
theorem nb_weighted_identity {β : ℝ} (hβ : β ≠ 0) (a0 : ℝ) (y c c' m : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), β ^ t * m t * (c' t - c t) =
      ∑ t ∈ Finset.range n, β ^ t * (m (t + 1) - m t) *
          (nbSav β a0 y c' t - nbSav β a0 y c t) -
        β ^ n * m n * (nbSav β a0 y c' n - nbSav β a0 y c n) := by
  induction n with
  | zero => simp [nbSav]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hd := nb_sav_diff_succ β a0 y c c' n
    have hc : c' (n + 1) - c (n + 1) = β⁻¹ * (nbSav β a0 y c' n - nbSav β a0 y c n) -
        (nbSav β a0 y c' (n + 1) - nbSav β a0 y c (n + 1)) := by linarith
    rw [hc, pow_succ]
    field_simp
    ring

/-- **Sufficiency** (LS, §17.3.1, the converse of conditions (a)/(b)). Let `c` be feasible with
weights `m_t ≥ 0` nonincreasing, `m_{t+1} < m_t` only when `s_t = 0`, and `β^t s_t → 0`. Then
no feasible `c'` whose utility lies below the tangent lines `u(c_t) + m_t(c'_t − c_t)` improves
on `c`. -/
theorem nb_no_improve {β : ℝ} (hβ : 0 < β) {a0 : ℝ} {y c : ℕ → ℝ}
    (hfeas : nbFeasible β a0 y c) (u : ℝ → ℝ) (m : ℕ → ℝ)
    (hm0 : ∀ t, 0 ≤ m t) (hmanti : ∀ t, m (t + 1) ≤ m t)
    (hbind : ∀ t, m (t + 1) < m t → nbSav β a0 y c t = 0)
    (htv : Tendsto (fun t => β ^ t * nbSav β a0 y c t) atTop (𝓝 0))
    (c' : ℕ → ℝ) (hfeas' : nbFeasible β a0 y c')
    (htan : ∀ t, u (c' t) ≤ u (c t) + m t * (c' t - c t)) : ¬ nbImproves β u c c' := by
  rintro ⟨T, hagree, hlt⟩
  set G := ∑ t ∈ Finset.range T, β ^ t * u (c' t) - ∑ t ∈ Finset.range T, β ^ t * u (c t)
  have hG : 0 < G := by simp only [G]; linarith
  have hm_le : ∀ n, m n ≤ m 0 := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hmanti n).trans ih
  have hbound : ∀ k, G ≤ m 0 * (β ^ (T + k) * nbSav β a0 y c (T + k)) := fun k => by
    have hsplit : ∑ t ∈ Finset.range (T + k + 1), β ^ t * (u (c' t) - u (c t)) = G := by
      rw [show T + k + 1 = T + (k + 1) by ring, Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range (k + 1), β ^ (T + j) * (u (c' (T + j)) - u (c (T + j))) =
          0 := Finset.sum_eq_zero fun j _ => by rw [hagree (T + j) (by omega)]; ring
      rw [h0, add_zero]
      simp only [G, mul_sub, Finset.sum_sub_distrib]
    have hle : ∑ t ∈ Finset.range (T + k + 1), β ^ t * (u (c' t) - u (c t)) ≤
        ∑ t ∈ Finset.range (T + k + 1), β ^ t * m t * (c' t - c t) :=
      Finset.sum_le_sum fun t _ => by
        have := mul_le_mul_of_nonneg_left (show u (c' t) - u (c t) ≤ m t * (c' t - c t) by
          linarith [htan t]) (pow_pos hβ t).le
        linarith
    rw [hsplit, nb_weighted_identity hβ.ne' a0 y c c' m] at hle
    have hterm : ∑ t ∈ Finset.range (T + k), β ^ t * (m (t + 1) - m t) *
        (nbSav β a0 y c' t - nbSav β a0 y c t) ≤ 0 :=
      Finset.sum_nonpos fun t _ => by
        rcases (hmanti t).lt_or_eq with h | h
        · rw [hbind t h, sub_zero]
          have := (hfeas' t).2
          have h2 : β ^ t * (m (t + 1) - m t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (pow_pos hβ t).le (by linarith)
          exact mul_nonpos_of_nonpos_of_nonneg h2 this
        · rw [h, sub_self, mul_zero, zero_mul]
    have hs' := (hfeas' (T + k)).2
    have hpk := pow_pos hβ (T + k)
    have hmk := hm0 (T + k)
    have hmle := hm_le (T + k)
    have hsk := (hfeas (T + k)).2
    have e1 : 0 ≤ β ^ (T + k) * m (T + k) * nbSav β a0 y c' (T + k) :=
      mul_nonneg (mul_nonneg hpk.le hmk) hs'
    have e2 : β ^ (T + k) * m (T + k) * nbSav β a0 y c (T + k) ≤
        m 0 * (β ^ (T + k) * nbSav β a0 y c (T + k)) := by
      have := mul_le_mul_of_nonneg_right hmle (mul_nonneg hpk.le hsk)
      linarith
    nlinarith
  have hlim : Tendsto (fun k => m 0 * (β ^ (T + k) * nbSav β a0 y c (T + k))) atTop
      (𝓝 (m 0 * 0)) := (htv.comp (tendsto_add_atTop_nat T)).const_mul _ |>.congr fun k => by
        simp [Function.comp_apply, add_comm]
  rw [mul_zero] at hlim
  have := ge_of_tendsto hlim (Eventually.of_forall hbound)
  linarith

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sufficiency, the record-date counterexample, and the periodic endowment

Ljungqvist and Sargent (LS), §17.3.1–§17.3.2, pp. 766–767.

* `nb_sufficiency`, `nb_sufficiency_tan`: a feasible plan whose consumption is nondecreasing,
  rises only when the
  no-borrowing constraint binds, and has `β^t s_t → 0` is optimal (for `u` differentiable with
  strictly decreasing positive derivative). This gives concrete instances of `nbOptimal`.
* `nb_record_not_jump`: with `β = 1/2` and `y = (1, 0, 4, 4, …)` the optimal plan is
  `c = (2/3, 2/3, 4, 4, …)`; `x₀ = 3/2 < x₁ = 2`, so date `1` is a record date of `x_t`, yet
  consumption does not jump at date `1`. The book's claim that the jump dates "coincide with the
  dates at which `x_t` attains new highs" (p. 766) is therefore false in the direction
  record ⇒ jump (correction; the true direction is `nb_jump_is_record`).
* §17.3.2: `eq_17_3_13` (`x_even = (1 − β)∑ β^{2j} = 1/(1 + β)`, `x_odd = β/(1 + β)`),
  `nb_periodic_optimal` (constant consumption `1/(1 + β)` is optimal from date `0`),
  `nb_periodic_assets` (assets alternate between `1` and `1/(1 + β)`), `nb_periodic_limit`
  (`c̄ = sup_t x_t = 1/(1 + β)`, as Proposition 1 predicts).
-/

open Filter Topology

namespace LS.SelfInsurance

variable {u du : ℝ → ℝ}

/-- **Sufficiency** for the no-borrowing problem: a feasible plan with `c_t ≤ c_{t+1}`, which
rises only when the constraint binds (`s_t = 0`), and with `β^t s_t → 0`, is optimal. -/
theorem nb_sufficiency (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β a0 : ℝ} (hβ : 0 < β) {y c : ℕ → ℝ}
    (hfeas : nbFeasible β a0 y c) (hmono : ∀ t, c t ≤ c (t + 1))
    (hbind : ∀ t, c t < c (t + 1) → nbSav β a0 y c t = 0)
    (htv : Tendsto (fun t => β ^ t * nbSav β a0 y c t) atTop (𝓝 0)) :
    nbOptimal β a0 y u c := by
  refine ⟨hfeas, fun c' hfeas' => nb_no_improve hβ hfeas u (fun t => du (c t))
    (fun t => (hdu0 _).le) (fun t => hdu.antitone (hmono t)) (fun t h => ?_) htv c' hfeas'
    (fun t => nl_tangent u du hu hdu.antitone (c t) (c' t))⟩
  refine hbind t ((hmono t).lt_of_ne fun heq => ?_)
  rw [heq] at h
  exact lt_irrefl _ h

/-- **Sufficiency** for utilities defined on `[0, ∞)` (for instance with an Inada condition):
if `u` lies below its tangent lines `u(c) + u'(c)(x − c)` at every `c > 0` for `x ≥ 0`, with `u'`
positive and strictly decreasing on `(0, ∞)`, a feasible positive plan with nondecreasing
consumption that rises only when the constraint binds and with `β^t s_t → 0` is optimal. -/
theorem nb_sufficiency_tan (u du : ℝ → ℝ)
    (htan : ∀ c, 0 < c → ∀ x, 0 ≤ x → u x ≤ u c + du c * (x - c))
    (hdu : StrictAntiOn du (Set.Ioi 0)) (hdu0 : ∀ c, 0 < c → 0 < du c) {β a0 : ℝ} (hβ : 0 < β)
    {y c : ℕ → ℝ} (hfeas : nbFeasible β a0 y c) (hpos : ∀ t, 0 < c t)
    (hmono : ∀ t, c t ≤ c (t + 1)) (hbind : ∀ t, c t < c (t + 1) → nbSav β a0 y c t = 0)
    (htv : Tendsto (fun t => β ^ t * nbSav β a0 y c t) atTop (𝓝 0)) :
    nbOptimal β a0 y u c := by
  refine ⟨hfeas, fun c' hfeas' => nb_no_improve hβ hfeas u (fun t => du (c t))
    (fun t => (hdu0 _ (hpos t)).le)
    (fun t => hdu.antitoneOn (Set.mem_Ioi.2 (hpos t)) (Set.mem_Ioi.2 (hpos (t + 1))) (hmono t))
    (fun t h => ?_) htv c' hfeas' (fun t => htan (c t) (hpos t) (c' t) (hfeas' t).1)⟩
  refine hbind t ((hmono t).lt_of_ne fun heq => ?_)
  rw [heq] at h
  exact lt_irrefl _ h

/-- The endowment `(1, 0, 4, 4, …)` of the counterexample. -/
def nbCexIncome (t : ℕ) : ℝ := if t = 0 then 1 else if t = 1 then 0 else 4

/-- The consumption plan `(2/3, 2/3, 4, 4, …)` of the counterexample. -/
noncomputable def nbCexCons (t : ℕ) : ℝ := if t ≤ 1 then 2 / 3 else 4

theorem nb_cex_sav (t : ℕ) : nbSav (1 / 2) (nbCexIncome 0) nbCexIncome nbCexCons (t + 1) = 0 := by
  induction t with
  | zero => simp [nbSav, nbCexIncome, nbCexCons]; norm_num
  | succ t ih =>
    rw [nb_sav_succ, ih]
    have h3 : ¬ t + 1 + 1 ≤ 1 := by omega
    simp [nbCexIncome, nbCexCons, h3]

theorem nb_cex_debtLimit :
    nlDebtLimit (1 / 2) nbCexIncome 0 = 3 ∧ nlDebtLimit (1 / 2) nbCexIncome 1 = 4 := by
  have hy0 : ∀ t, 0 ≤ nbCexIncome t := fun t => by
    unfold nbCexIncome; split_ifs <;> norm_num
  have hyY : ∀ t, nbCexIncome t ≤ 4 := fun t => by
    unfold nbCexIncome; split_ifs <;> norm_num
  have h2 : nlDebtLimit (1 / 2) nbCexIncome 2 = 8 := by
    unfold nlDebtLimit
    have : ∀ j : ℕ, (1 / 2 : ℝ) ^ j * nbCexIncome (2 + j) = (1 / 2) ^ j * 4 := fun j => by
      have h2 : 2 + j ≠ 1 := by omega
      simp [nbCexIncome, h2]
    rw [tsum_congr this, tsum_mul_right, tsum_geometric_two]
    norm_num
  have e1 := eq_17_3_3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy0 hyY 1
  have e0 := eq_17_3_3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy0 hyY 0
  rw [h2] at e1
  simp only [nbCexIncome, one_ne_zero, ↓reduceIte] at e1
  rw [e1] at e0
  simp only [nbCexIncome, ↓reduceIte] at e0
  refine ⟨?_, ?_⟩
  · rw [e0]; norm_num
  · rw [e1]; norm_num

/-- LS, p. 766, corrected: **record dates need not be jump dates.** With `β = 1/2` and
`y = (1, 0, 4, 4, …)`, the plan `c = (2/3, 2/3, 4, 4, …)` is optimal for every admissible `u`;
`x₁ = 2 > x₀ = 3/2` (so date `1` is a record date of `x_t`), but `c₀ = c₁`. -/
theorem nb_record_not_jump (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) :
    nbOptimal (1 / 2) (nbCexIncome 0) nbCexIncome u nbCexCons ∧
      nbAnnuity (1 / 2) nbCexIncome 0 < nbAnnuity (1 / 2) nbCexIncome 1 ∧
      nbCexCons 0 = nbCexCons 1 := by
  have hsav : ∀ t, nbSav (1 / 2) (nbCexIncome 0) nbCexIncome nbCexCons t =
      if t = 0 then 1 / 3 else 0 := fun t => by
    cases t with
    | zero => simp [nbSav, nbCexIncome, nbCexCons]; norm_num
    | succ t => rw [nb_cex_sav]; simp
  refine ⟨nb_sufficiency hu hdu hdu0 (by norm_num) (fun t => ⟨?_, ?_⟩) (fun t => ?_)
    (fun t h => ?_) ?_, ?_, ?_⟩
  · unfold nbCexCons; split_ifs <;> norm_num
  · rw [hsav]; split_ifs <;> norm_num
  · unfold nbCexCons; split_ifs <;> first | omega | norm_num
  · rw [hsav]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp [nbCexCons] at h
    · simp [h0.ne']
  · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
    simp only [hsav, show t ≠ 0 by omega, ↓reduceIte, mul_zero]
  · unfold nbAnnuity; rw [nb_cex_debtLimit.1, nb_cex_debtLimit.2]; norm_num
  · simp [nbCexCons]

/-- The periodic endowment of LS §17.3.2: `1` in even periods, `0` in odd periods. -/
noncomputable def nbPeriodic (t : ℕ) : ℝ := if Even t then 1 else 0

theorem nb_periodic_debtLimit {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (k : ℕ) :
    nlDebtLimit β nbPeriodic (2 * k) = 1 / (1 - β ^ 2) ∧
      nlDebtLimit β nbPeriodic (2 * k + 1) = β / (1 - β ^ 2) := by
  have hy0 : ∀ t, 0 ≤ nbPeriodic t := fun t => by unfold nbPeriodic; split_ifs <;> norm_num
  have hyY : ∀ t, nbPeriodic t ≤ 1 := fun t => by unfold nbPeriodic; split_ifs <;> norm_num
  have hper : ∀ t, nlDebtLimit β nbPeriodic (t + 2) = nlDebtLimit β nbPeriodic t := fun t => by
    unfold nlDebtLimit
    refine tsum_congr fun j => ?_
    unfold nbPeriodic
    have : Even (t + 2 + j) ↔ Even (t + j) := by
      rw [show t + 2 + j = t + j + 2 by ring, Nat.even_add]; simp
    simp only [this]
  have hrec := eq_17_3_3 hβ.le hβ1 hy0 hyY
  have hD0 : nlDebtLimit β nbPeriodic 0 = 1 / (1 - β ^ 2) := by
    have e0 := hrec 0
    have e1 := hrec 1
    rw [show (1 : ℕ) + 1 = 0 + 2 by rfl, hper 0] at e1
    have hy0' : nbPeriodic 0 = 1 := by simp [nbPeriodic]
    have hy1' : nbPeriodic 1 = 0 := by simp [nbPeriodic]
    rw [hy1', zero_add] at e1
    rw [hy0', show (0 : ℕ) + 1 = 1 by rfl, e1] at e0
    have h2 : 1 - β ^ 2 ≠ 0 := by nlinarith
    field_simp
    linarith
  have hD1 : nlDebtLimit β nbPeriodic 1 = β / (1 - β ^ 2) := by
    have e1 := hrec 1
    rw [show (1 : ℕ) + 1 = 0 + 2 by rfl, hper 0, hD0] at e1
    simp only [nbPeriodic, Nat.not_even_one, ↓reduceIte, zero_add] at e1
    rw [e1]; ring
  induction k with
  | zero => exact ⟨by simpa using hD0, by simpa using hD1⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, hper]; exact ih.1
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, hper]; exact ih.2

/-- LS, (17.3.13a,b), p. 767: for the periodic endowment `x_t = 1/(1 + β)` in even periods,
which is `(1 − β)∑_j β^{2j}`, and `x_t = β/(1 + β)` in odd periods. -/
theorem eq_17_3_13 {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (t : ℕ) :
    (1 - β) * ∑' j : ℕ, β ^ (2 * j) = 1 / (1 + β) ∧
      nbAnnuity β nbPeriodic t = if Even t then 1 / (1 + β) else β / (1 + β) := by
  have h1 : 1 + β ≠ 0 := by linarith
  have h2 : 1 - β ≠ 0 := by linarith
  have h3 : 1 - β ^ 2 ≠ 0 := by nlinarith
  have hfac : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  refine ⟨?_, ?_⟩
  · have : ∀ j : ℕ, β ^ (2 * j) = (β ^ 2) ^ j := fun j => by rw [pow_mul]
    rw [tsum_congr this, tsum_geometric_of_lt_one (by positivity) (by nlinarith), hfac]
    field_simp
  · unfold nbAnnuity
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
    · have he : Even (2 * k) := even_two_mul k
      rw [(nb_periodic_debtLimit hβ hβ1 k).1, hfac]
      simp only [he, ↓reduceIte]
      field_simp
    · have he : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)
      rw [(nb_periodic_debtLimit hβ hβ1 k).2, hfac]
      simp only [he, ↓reduceIte]
      field_simp

theorem nb_periodic_sav {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * k) = β / (1 + β) ∧
      nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * k + 1) = 0 := by
  have h1 : 1 + β ≠ 0 := by linarith
  have hb : β ≠ 0 := hβ.ne'
  have hodd : ∀ j, nbPeriodic (2 * j + 1) = 0 := fun j => by
    simp [nbPeriodic, Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)]
  have hev : ∀ j, nbPeriodic (2 * j) = 1 := fun j => by simp [nbPeriodic]
  have hstep : ∀ j, nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * j) =
      β / (1 + β) →
      nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * j + 1) = 0 := fun j h => by
    rw [nb_sav_succ, h, hodd]
    field_simp
    ring
  induction k with
  | zero =>
    have h0 : nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) 0 = β / (1 + β) := by
      have hz : Even (0 : ℕ) := ⟨0, rfl⟩
      simp only [nbSav, nbPeriodic, hz, ↓reduceIte]
      field_simp
      ring
    exact ⟨by simpa using h0, hstep 0 (by simpa using h0)⟩
  | succ k ih =>
    have h : nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * (k + 1)) =
        β / (1 + β) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, nb_sav_succ, ih.2,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hev]
      field_simp
      ring
    exact ⟨h, hstep (k + 1) h⟩

/-- LS, §17.3.2, p. 767: for the periodic endowment the constant plan `c̄ = 1/(1 + β)` from date
`0` on is optimal. -/
theorem nb_periodic_optimal (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    nbOptimal β (nbPeriodic 0) nbPeriodic u (fun _ => 1 / (1 + β)) := by
  have hs : ∀ t, 0 ≤ nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) t ∧
      nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) t ≤ 1 := fun t => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
    · rw [(nb_periodic_sav hβ k).1]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith)]; linarith
    · rw [(nb_periodic_sav hβ k).2]; norm_num
  refine nb_sufficiency hu hdu hdu0 hβ (fun t => ⟨by positivity, (hs t).1⟩) (fun t => le_rfl)
    (fun t h => absurd h (lt_irrefl _)) ?_
  refine squeeze_zero (fun t => mul_nonneg (pow_pos hβ t).le (hs t).1) (fun t => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1)
  have := mul_le_mul_of_nonneg_left (hs t).2 (pow_pos hβ t).le
  linarith

/-- LS, §17.3.2, p. 767: under the optimal plan assets `a_t` alternate between `1` (even
periods) and `1/(1 + β)` (odd periods). -/
theorem nb_periodic_assets {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    nbAssets β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) t =
      if Even t then 1 else 1 / (1 + β) := by
  have h1 : 1 + β ≠ 0 := by linarith
  unfold nbAssets
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [(nb_periodic_sav hβ k).1]
    simp only [even_two_mul k, ↓reduceIte]
    field_simp
    ring
  · rw [(nb_periodic_sav hβ k).2]
    simp only [Nat.not_even_iff_odd.2 (odd_two_mul_add_one k), ↓reduceIte]
    ring

/-- LS, §17.3.2, p. 767: `c̄ = sup_t x_t = 1/(1 + β)`, in agreement with Proposition 1. -/
theorem nb_periodic_limit {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    (⨆ t, nbAnnuity β nbPeriodic t) = 1 / (1 + β) := by
  have h1 : 0 < 1 + β := by linarith
  have hle : ∀ t, nbAnnuity β nbPeriodic t ≤ 1 / (1 + β) := fun t => by
    rw [(eq_17_3_13 hβ hβ1 t).2]
    split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right hβ1.le h1.le
  refine le_antisymm (ciSup_le hle) ?_
  have h0 := (eq_17_3_13 hβ hβ1 0).2
  have hz : Even (0 : ℕ) := ⟨0, rfl⟩
  simp only [hz, ↓reduceIte] at h0
  rw [← h0]
  exact le_ciSup ⟨_, by rintro _ ⟨t, rfl⟩; exact hle t⟩ 0

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Quadratic preferences: the permanent income benchmark

Ljungqvist and Sargent (LS), §17.4, pp. 767–769. Utility is `u(c) = −½(c − γ)²`, so
`u'(c) = γ − c`; `β(1 + r) = 1`, the budget is (17.3.1) at equality,
`c_t + b_t = β b_{t+1} + y_t`, and debt is restricted by (17.4.1), `lim β^t b_t² = 0`.

* `qd_marginal_utility`: `u'(c) = γ − c`.
* `qd_tv_of_sq`: (17.4.1) (pathwise) implies `β^t b_t → 0`; `eq_17_4_2`: then (17.3.1) solved
  forward gives `b_t = ∑_j β^j (y_{t+j} − c_{t+j})` (limit of partial sums).
* `eq_17_4_3`: the Euler equation `u'(c_t) = E_t u'(c_{t+1})` gives `E_t c_{t+1} = c_t`
  (from `LS.Overview.eq_1_3_4`, the Chapter 1 version with `u = −(c − γ)²`).
* `eq_17_4_4`: the permanent income rule `c_t = (r/(1 + r))(−b_t + ∑_j (1 + r)^{−j} E_t y_{t+j})`
  (from `LS.Overview.eq_1_3_5` with assets `A_t = −b_t`), in the abstract conditional
  expectation setting `Miao.RationalExpectations.CondExpSystem` of Chapter 1;
  `qd_instance`: a plan satisfying all its hypotheses.
* `eq_17_4_5`, `eq_17_4_6`: `b_{t+1} = b_t + r h_t − (1 + r) y_t = b_t + (1 + r)(y^p_t − y_t)`
  with human wealth `h_t` and permanent income `y^p_t = (r/(1 + r)) h_t`.
* `qd_cointegration`: `c_t + (r/(1 + r)) b_t = y^p_t`, the cointegrating relation between
  consumption and debt.

**Departures.** (17.4.1) is used pathwise. For (17.4.4) the boundary condition is Chapter 1's
`∑_t β^t ‖b_t‖² < ∞` (in the norm of the space of random variables), which implies (17.4.1) in
mean square; the expectation of the human-wealth series is the limit `∑_j β^j E_t y_{t+j}`,
whose existence is proved rather than assumed.
-/

open Filter Topology MeasureTheory

namespace LS.SelfInsurance

/-- LS, p. 768: `u(c) = −½(c − γ)²` has marginal utility `u'(c) = γ − c`. -/
theorem qd_marginal_utility (γ c : ℝ) :
    HasDerivAt (fun x : ℝ => -(1 / 2) * (x - γ) ^ 2) (γ - c) c := by
  have h := (LS.Overview.overview_quadratic_deriv γ c).const_mul (1 / 2)
  convert h using 1
  · funext x; ring
  · ring

/-- LS, (17.4.1), p. 767: `β^t b_t² → 0` implies `β^t b_t → 0` (for `0 < β ≤ 1`). -/
theorem qd_tv_of_sq {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (b : ℕ → ℝ)
    (h : Tendsto (fun t => β ^ t * b t ^ 2) atTop (𝓝 0)) :
    Tendsto (fun t => β ^ t * b t) atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_zero] at hs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hs
  simp only [Function.comp_apply, Real.norm_eq_abs]
  have hpt : 0 < β ^ t := pow_pos hβ t
  have hp1 : β ^ t ≤ 1 := pow_le_one₀ hβ.le hβ1
  rw [Real.sqrt_mul hpt.le, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hpt]
  have h1 : β ^ t ≤ Real.sqrt (β ^ t) := by
    rw [Real.le_sqrt hpt.le hpt.le]
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- LS, (17.4.2), p. 767: with (17.3.1) at equality and (17.4.1), solving forward gives
`b_t = ∑_j β^j (y_{t+j} − c_{t+j})` (as the limit of the partial sums). -/
theorem eq_17_4_2 {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (b c y : ℕ → ℝ) (t : ℕ)
    (hbud : ∀ j, c (t + j) + b (t + j) = β * b (t + j + 1) + y (t + j))
    (hsq : Tendsto (fun n => β ^ n * b (t + n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, β ^ j * (y (t + j) - c (t + j))) atTop
      (𝓝 (b t)) := by
  have htv := qd_tv_of_sq hβ hβ1 (fun n => b (t + n)) hsq
  have h := (tendsto_const_nhds (x := b t)).sub htv
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [nl_iterate_eq β b c y t hbud n]; ring

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- LS, (17.4.3), p. 768: with `u'(c) = γ − c`, `β(1 + r) = 1` and the Euler equation
`β(1 + r) E_t u'(c_{t+1}) = u'(c_t)`, consumption is a martingale: `E_t c_{t+1} = c_t`. -/
theorem eq_17_4_3 (β R γ : ℝ) (hβR : β * R = 1) (c : ℕ → Ω → ℝ) (t : ℕ)
    (hint : Integrable (c (t + 1)) μ)
    (heul : μ[fun ω => β * R * (γ - c (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => γ - c t ω) :
    μ[c (t + 1) | ℱ t] =ᵐ[μ] c t := by
  refine LS.Overview.eq_1_3_4 β R γ hβR c t hint ?_
  have hfun : (fun ω => β * R * (-2 * (c (t + 1) ω - γ))) =
      (2 : ℝ) • fun ω => β * R * (γ - c (t + 1) ω) := by
    funext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun]
  filter_upwards [condExp_smul (2 : ℝ) (fun ω => β * R * (γ - c (t + 1) ω)) (ℱ t), heul]
    with ω h1 h2
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul, h2]
  ring

open Miao.RationalExpectations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- LS, (17.4.4), p. 768: the **permanent income rule**. With `E_t c_{t+1} = c_t` (17.4.3),
the budget `c_t + b_t = (1 + r)⁻¹ b_{t+1} + y_t`, `b_t` known at `t` and the boundary condition,
`c_t = (r/(1 + r))(−b_t + h_t)`, where `h_t = ∑_j (1 + r)^{−j} E_t y_{t+j}`. -/
theorem eq_17_4_4 (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r) (c y b : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hb : ∀ t, E.E t (b t) = b t)
    (hbud : ∀ t, c t + b t = (1 + r)⁻¹ • b (t + 1) + y t)
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖b t‖ ^ 2) (t : ℕ) (h : V)
    (hh : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y (t + j))) atTop
      (𝓝 h)) :
    c t = (r / (1 + r)) • (-b t + h) := by
  have hR : (1 + r) ≠ 0 := by positivity
  have hA : ∀ t, E.E t (-b t) = -b t := fun t => by rw [map_neg, hb]
  have hbud' : ∀ t, -b (t + 1) = (1 + r) • (-b t + y t - c t) := fun t => by
    have e : b (t + 1) = (1 + r) • (c t + b t - y t) := by
      rw [hbud t]
      simp only [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hR, one_smul]
    rw [e]
    module
  have hbd' : Summable fun t => (1 + r)⁻¹ ^ t * ‖-b t‖ ^ 2 := by simpa using hbd
  have := LS.Overview.eq_1_3_5 E r hr c y (fun t => -b t) hmart hA hbud' hbd' t h hh
  rw [this, add_comm h]

/-- LS, (17.4.4), p. 768: the hypotheses of `eq_17_4_4` are satisfiable: under perfect
foresight, `y_t = 1`, `b_t = 0`, `c_t = 1` satisfy them, with human wealth `(1 + r)/r`. -/
theorem qd_instance (r : ℝ) (hr : 0 < r) :
    let c : ℕ → ℝ := fun _ => 1
    let y : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun _ => 0
    (∀ t, LS.Overview.overview_idSystem.E t (c (t + 1)) = c t) ∧
      (∀ t, LS.Overview.overview_idSystem.E t (b t) = b t) ∧
      (∀ t, c t + b t = (1 + r)⁻¹ • b (t + 1) + y t) ∧
      (Summable fun t => (1 + r)⁻¹ ^ t * ‖b t‖ ^ 2) ∧
      Tendsto (fun N => ∑ j ∈ Finset.range N,
        (1 + r)⁻¹ ^ j • LS.Overview.overview_idSystem.E 0 (y (0 + j))) atTop
        (𝓝 ((1 + r) / r)) := by
  intro c y b
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => by simp [b, y, c], by simp [b], ?_⟩
  have hR : (1 + r) ≠ 0 := by positivity
  have hβ0 : 0 ≤ (1 + r)⁻¹ := by positivity
  have hβ1 : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg := (hasSum_geometric_of_lt_one hβ0 hβ1).tendsto_sum_nat
  have he : (1 - (1 + r)⁻¹)⁻¹ = (1 + r) / r := by
    field_simp; ring_nf; field_simp
  rw [he] at hg
  refine hg.congr fun N => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [y, LS.Overview.overview_idSystem]

/-- LS, (17.4.5), p. 768: substituting (17.4.4) into the budget,
`b_{t+1} = b_t + r h_t − (1 + r) y_t`. -/
theorem eq_17_4_5 (r : ℝ) (hr : 0 < r) (c y b : ℕ → V) (h : V) (t : ℕ)
    (hbud : c t + b t = (1 + r)⁻¹ • b (t + 1) + y t)
    (hrule : c t = (r / (1 + r)) • (-b t + h)) :
    b (t + 1) = b t + r • h - (1 + r) • y t := by
  have hR : (1 + r) ≠ 0 := by positivity
  have e : b (t + 1) = (1 + r) • (c t + b t - y t) := by
    rw [hbud]
    simp only [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hR, one_smul]
  rw [e, hrule, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hR]
  module

/-- LS, (17.4.6), p. 768: with permanent income `y^p_t = (r/(1 + r)) h_t`,
`b_{t+1} = b_t + (1 + r)(y^p_t − y_t)`. -/
theorem eq_17_4_6 (r : ℝ) (hr : 0 < r) (c y b : ℕ → V) (h : V) (t : ℕ)
    (hbud : c t + b t = (1 + r)⁻¹ • b (t + 1) + y t)
    (hrule : c t = (r / (1 + r)) • (-b t + h)) :
    b (t + 1) = b t + (1 + r) • ((r / (1 + r)) • h - y t) := by
  have hR : (1 + r) ≠ 0 := by positivity
  rw [eq_17_4_5 r hr c y b h t hbud hrule, smul_sub, smul_smul, mul_div_cancel₀ _ hR]
  abel

/-- LS, p. 768: consumption and debt are cointegrated: `c_t + (r/(1 + r)) b_t = y^p_t`. -/
theorem qd_cointegration (r : ℝ) (c b : ℕ → V) (h : V) (t : ℕ)
    (hrule : c t = (r / (1 + r)) • (-b t + h)) :
    c t + (r / (1 + r)) • b t = (r / (1 + r)) • h := by
  rw [hrule]; module

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The ratchet: convex marginal utility and rising expected consumption

Ljungqvist and Sargent (LS), §17.7, pp. 772–773. With strictly convex marginal utility
(`u''' > 0`) Jensen's inequality gives `∑_s Π_s u'(c'_s) > u'(∑_s Π_s c'_s)` whenever next
period's consumption `c'` is not constant across states; combined with the first-order condition
(17.5.4), `u'(c) ≥ ∑_s Π_s u'(c'_s)`, this gives (17.7.1), `c < ∑_s Π_s c'_s`.

* `int_jensen`: the strict Jensen step.
* `eq_17_7_1`: the ratchet inequality.
* `int_weak`: without variation in `c'` (or without strict convexity), only `c ≤ E c'` follows
  from monotonicity; strictness needs both ingredients the text names.
* `int_instance`: marginal utility `u'(c) = c⁻¹` (log utility) is strictly convex and strictly
  decreasing on `(0, ∞)`, so the hypotheses are satisfiable.
-/

namespace LS.SelfInsurance

open Finset

/-- LS, p. 773: Jensen's inequality for strictly convex marginal utility,
`u'(∑_s Π_s c'_s) < ∑_s Π_s u'(c'_s)` when `c'` takes two different values. -/
theorem int_jensen {n : ℕ} (du : ℝ → ℝ) (hconv : StrictConvexOn ℝ (Set.Ioi 0) du)
    (prob c' : Fin n → ℝ) (hprob : ∀ s, 0 < prob s) (hsum : ∑ s, prob s = 1)
    (hc' : ∀ s, 0 < c' s) (hvar : ∃ s s', c' s ≠ c' s') :
    du (∑ s, prob s * c' s) < ∑ s, prob s * du (c' s) := by
  obtain ⟨j, k, hjk⟩ := hvar
  have h := hconv.map_sum_lt (t := univ) (w := prob) (p := c') (fun s _ => hprob s) hsum
    (fun s _ => hc' s) ⟨j, mem_univ _, k, mem_univ _, hjk⟩
  simpa [smul_eq_mul] using h

/-- LS, (17.7.1), p. 773: if marginal utility is strictly decreasing and strictly convex on
`(0, ∞)`, the first-order condition `u'(c) ≥ ∑_s Π_s u'(c'_s)` holds, and next period's
consumption varies across states, then `c < ∑_s Π_s c'_s`. -/
theorem eq_17_7_1 {n : ℕ} (du : ℝ → ℝ) (hanti : StrictAntiOn du (Set.Ioi 0))
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) du) (prob c' : Fin n → ℝ) (hprob : ∀ s, 0 < prob s)
    (hsum : ∑ s, prob s = 1) (hc' : ∀ s, 0 < c' s) (hvar : ∃ s s', c' s ≠ c' s') {c : ℝ}
    (hc : 0 < c) (hfoc : ∑ s, prob s * du (c' s) ≤ du c) : c < ∑ s, prob s * c' s := by
  have hJ := int_jensen du hconv prob c' hprob hsum hc' hvar
  have hmean : 0 < ∑ s, prob s * c' s := by
    obtain ⟨j, -, -⟩ := hvar
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨j, mem_univ _⟩
    exact sum_pos (fun s _ => mul_pos (hprob s) (hc' s)) hne
  by_contra hle
  push Not at hle
  have := hanti.antitoneOn (Set.mem_Ioi.2 hmean) (Set.mem_Ioi.2 hc) hle
  linarith

/-- LS, p. 773: without the strict inequalities only the weak ratchet `c ≤ E c'` survives: with
strictly decreasing and convex marginal utility and `u'(c) ≥ E u'(c')`, `c ≤ ∑_s Π_s c'_s`. -/
theorem int_weak {n : ℕ} (du : ℝ → ℝ) (hanti : StrictAntiOn du (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) du) (prob c' : Fin n → ℝ) (hprob : ∀ s, 0 ≤ prob s)
    (hsum : ∑ s, prob s = 1) (hc' : ∀ s, 0 < c' s) {c : ℝ} (hc : 0 < c)
    (hfoc : ∑ s, prob s * du (c' s) ≤ du c) : c ≤ ∑ s, prob s * c' s := by
  have hJ := hconv.map_sum_le (t := univ) (w := prob) (p := c') (fun s _ => hprob s) hsum
    (fun s _ => hc' s)
  simp only [smul_eq_mul] at hJ
  have hmem : (∑ s, prob s * c' s) ∈ Set.Ioi (0 : ℝ) := by
    have := hconv.1.sum_mem (t := univ) (w := prob) (z := c') (fun s _ => hprob s) hsum
      (fun s _ => hc' s)
    simpa [smul_eq_mul] using this
  by_contra hlt
  push Not at hlt
  have := hanti hmem (Set.mem_Ioi.2 hc) hlt
  linarith

/-- LS, p. 773: log utility has marginal utility `c⁻¹`, strictly convex and strictly decreasing
on `(0, ∞)` (`u''' > 0`). -/
theorem int_instance :
    StrictConvexOn ℝ (Set.Ioi 0) (fun c : ℝ => c⁻¹) ∧ StrictAntiOn (fun c : ℝ => c⁻¹) (Set.Ioi 0)
    := by
  refine ⟨?_, fun a ha b _ hab => inv_strictAnti₀ ha hab⟩
  have h := strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)
  refine h.congr fun x _ => ?_
  simp

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Endogenous labour supply (Marcet–Obiols-Homs–Weil, Zhu)

Ljungqvist and Sargent (LS), §17.8, pp. 774–777. The household values `∑ β^t u(c_t, h_t)`
(`h` leisure), earns `(1 − h_t)e_t w`, holds `A_{t+1} ≥ 0`, and `βR = 1`. The problem is solved in
two steps: the static problem `J(Y, e) = max u(c, h)` s.t. `c + h e w = Y`, `0 ≤ h ≤ 1`,
`c ≥ 0`, and the Bellman equation (17.8.9) in `A` with `Y = RA + ew − A'`.

* `eq_17_8_1`, `lab_eq_17_8_1_divergent`: with `r > 0`, `βR = 1` forces `0 < β < 1`; the printed
  range `0 < β < +∞` is wrong: for `β ≥ 1` the bounded utility functional diverges.
* `eq_17_8_2`: the two forms of the budget.
* `lab_deriv_nonneg_of_left_max`, `lab_deriv_nonpos_of_right_max`, `lab_envelope`: one-sided
  first-order conditions and the envelope argument (a differentiable function lying above a
  differentiable minorant that touches it has the minorant's derivative).
* `eq_17_8_5`, `lab_foc_instance`: the static first-order condition `u₂/u₁ ≥ ew`, with equality
  if `h < 1`, and an instance (`u = log c + log h`).
* `eq_17_8_6`: `J₁(Y, e) = u₁(c(Y, e), h(Y, e))`; `eq_17_8_10`: `V₁(A, e) = R J₁(Y(A, e), e)`;
  `eq_17_8_11`: the corrected (17.8.11), `V₁(A, e) = R J₁(Y, e) = R u₁(c, h)`;
  `lab_eq_17_8_11_printed`, `lab_eq_17_8_11_counterexample`: the printed `V₁(A, h) = R J₁(A, e)`
  is false whenever `Y ≠ A`.
* `eq_17_8_12`, `lab_supermartingale_step`: the Euler inequality for assets
  `V₁(A, e) ≥ βR E[V₁(A', e') | e]`, with equality if `A' > 0`; with `βR = 1`, `V₁` is a
  supermartingale.
* `lab_case_1`, `lab_case_1_instance`, `lab_case_2`: the two cases: if `u₁(c_t, h_t) → 0` then
  `c_t → ∞` and `A_t → ∞`; if `h_t → 1` and `A_t → Ā` then `c_t → rĀ`.
* `lab_mrs_increasing_c`, `lab_mrs_decreasing_h`, `lab_A4'_implies_A4`: Assumption A4 makes
  `u₂/u₁` increasing in `c` and decreasing in `h`, and A4′ (`u₁₂ > 0`) implies A4.
* `lab_ghh_mrs`: footnote 11, for `u(c, h) = U(c − G(1 − h))` the marginal rate of substitution
  `u₂/u₁ = G'(1 − h)` depends only on `h`.

**Departures.** Zhu's regularity results (boundedness, strict concavity and differentiability of
`J` and `V`, monotonicity of the policies) are hypotheses: the envelope formulas assume `J` and
`V` differentiable, as Zhu proves. Zhu's Proposition (p. 777) is quoted without proof and is not
formalised; its "`c(A, Y)` and `h(A, Y)`" should read `c(A, e)` and `h(A, e)` (correction).
-/

open Filter Topology

namespace LS.SelfInsurance

/-- LS, (17.8.1), p. 774, corrected: with `r > 0` and `βR = 1`, `R = 1 + r`, the discount
factor satisfies `0 < β < 1` (the book prints `0 < β < +∞`). -/
theorem eq_17_8_1 {β r : ℝ} (hr : 0 < r) (hβR : β * (1 + r) = 1) : 0 < β ∧ β < 1 := by
  have hR : 0 < 1 + r := by linarith
  have hβ : β = (1 + r)⁻¹ := eq_inv_of_mul_eq_one_left hβR
  rw [hβ]
  exact ⟨inv_pos.2 hR, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- LS, (17.8.1), p. 774: for `β ≥ 1` the utility functional need not exist: with the
bounded utility `u ≡ M > 0` (allowed by A3) the series `∑ β^t u` diverges. -/
theorem lab_eq_17_8_1_divergent {β M : ℝ} (hβ : 1 ≤ β) (hM : 0 < M) :
    ¬ Summable fun t : ℕ => β ^ t * M := by
  intro hs
  have h := hs.tendsto_atTop_zero
  have hev := h.eventually (gt_mem_nhds hM)
  obtain ⟨n, hn⟩ := hev.exists
  have : M ≤ β ^ n * M := le_mul_of_one_le_left hM.le (one_le_pow₀ hβ)
  linarith

/-- LS, (17.8.2), p. 774: `c_t + A_{t+1} = RA_t + (1 − h_t)e_t w` is
`c_t + h_t e_t w = RA_t + e_t w − A_{t+1}`. -/
theorem eq_17_8_2 (c h e w R A A' : ℝ) :
    c + A' = R * A + (1 - h) * e * w ↔ c + h * e * w = R * A + e * w - A' := by
  constructor <;> intro H <;> linarith

/-- A left local maximum of a differentiable function has nonnegative derivative. -/
theorem lab_deriv_nonneg_of_left_max {φ : ℝ → ℝ} {d x : ℝ} (hφ : HasDerivAt φ d x)
    (hmax : ∀ᶠ z in 𝓝[<] x, φ z ≤ φ x) : 0 ≤ d := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hφ).mono_left (nhdsLT_le_nhdsNE x)
  refine ge_of_tendsto hs ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with z hz hzx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith [Set.mem_Iio.1 hzx])

/-- A right local maximum of a differentiable function has nonpositive derivative. -/
theorem lab_deriv_nonpos_of_right_max {φ : ℝ → ℝ} {d x : ℝ} (hφ : HasDerivAt φ d x)
    (hmax : ∀ᶠ z in 𝓝[>] x, φ z ≤ φ x) : d ≤ 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hφ).mono_left (nhdsGT_le_nhdsNE x)
  refine le_of_tendsto hs ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with z hz hzx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [Set.mem_Ioi.1 hzx])

/-- **The envelope argument**: if `J` and `g` are differentiable at `x`, `g ≤ J` near `x` and
`g(x) = J(x)`, then `J'(x) = g'(x)`. -/
theorem lab_envelope {J g : ℝ → ℝ} {dJ dg x : ℝ} (hJ : HasDerivAt J dJ x)
    (hg : HasDerivAt g dg x) (hle : ∀ᶠ z in 𝓝 x, g z ≤ J z) (heq : g x = J x) : dJ = dg := by
  have hmin : IsLocalMin (fun z => J z - g z) x := by
    filter_upwards [hle] with z hz
    simp only [heq, sub_self]
    linarith
  have := hmin.hasDerivAt_eq_zero (hJ.sub hg)
  linarith

/-- LS, (17.8.5), p. 775: the static first-order condition. If leisure `h* ∈ (0, 1]` with
consumption `c* = Y − h*ew > 0` maximises `u(Y − hew, h)` over the feasible set, and the
objective has derivative `u₂ − ew u₁` at `h*` (`u₁ > 0`), then `u₂/u₁ ≥ ew`, with equality if
`h* < 1`. -/
theorem eq_17_8_5 (u : ℝ → ℝ → ℝ) {u1 u2 Y e w hs : ℝ} (hew : 0 < e * w) (hh0 : 0 < hs)
    (hh1 : hs ≤ 1) (hc : 0 < Y - hs * (e * w)) (hu1 : 0 < u1)
    (hφ : HasDerivAt (fun h => u (Y - h * (e * w)) h) (u2 - e * w * u1) hs)
    (hmax : ∀ h ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Y - h * (e * w) →
      u (Y - h * (e * w)) h ≤ u (Y - hs * (e * w)) hs) :
    e * w ≤ u2 / u1 ∧ (hs < 1 → u2 / u1 = e * w) := by
  have hleft : 0 ≤ u2 - e * w * u1 := by
    refine lab_deriv_nonneg_of_left_max hφ ?_
    filter_upwards [Ioo_mem_nhdsLT hh0] with h hh
    refine hmax h ⟨hh.1.le, by linarith [hh.2]⟩ ?_
    nlinarith [hh.2]
  have hge : e * w ≤ u2 / u1 := by rw [le_div_iff₀ hu1]; linarith
  refine ⟨hge, fun hlt => ?_⟩
  have hY : hs < Y / (e * w) := by rw [lt_div_iff₀ hew]; linarith
  have hright : u2 - e * w * u1 ≤ 0 := by
    refine lab_deriv_nonpos_of_right_max hφ ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hlt hY)] with h hh
    have h1 : h < 1 := hh.2.trans_le (min_le_left _ _)
    have h2 : h < Y / (e * w) := hh.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hew] at h2
    exact hmax h ⟨(hh0.trans hh.1).le, h1.le⟩ (by linarith)
  have : u2 = e * w * u1 := by linarith
  rw [this]; field_simp

/-- LS, (17.8.5): an instance. For `u(c, h) = log c + log h` the objective `h ↦ u(Y − hew, h)`
has derivative `u₂ − ew u₁` with `u₁ = 1/c`, `u₂ = 1/h`. -/
theorem lab_foc_instance {Y e w hs : ℝ} (hh0 : 0 < hs) (hc : 0 < Y - hs * (e * w)) :
    HasDerivAt (fun h => Real.log (Y - h * (e * w)) + Real.log h)
      (hs⁻¹ - e * w * (Y - hs * (e * w))⁻¹) hs := by
  have h1 : HasDerivAt (fun h => Y - h * (e * w)) (-(e * w)) hs := by
    simpa using ((hasDerivAt_id hs).mul_const (e * w)).const_sub Y
  have h2 := (h1.log hc.ne').add (Real.hasDerivAt_log hh0.ne')
  convert h2 using 1
  field_simp
  ring

/-- LS, (17.8.6), p. 775: **`J₁(Y, e) = u₁(c(Y, e), h(Y, e))`**. If `J(Y') ≥ u(Y' − hew, h)` for
every feasible `(Y', h)`, with equality at `(Y, h*)` and `c* = Y − h*ew > 0`, and `J` is
differentiable at `Y` (Zhu), then `J'(Y) = u₁(c*, h*)`. -/
theorem eq_17_8_6 (u : ℝ → ℝ → ℝ) (J : ℝ → ℝ) {Y e w hs dJ u1 : ℝ} (hh : hs ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 < Y - hs * (e * w))
    (hJge : ∀ Y' h, h ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ Y' - h * (e * w) → u (Y' - h * (e * w)) h ≤ J Y')
    (hJeq : J Y = u (Y - hs * (e * w)) hs) (hJd : HasDerivAt J dJ Y)
    (hu1 : HasDerivAt (fun c => u c hs) u1 (Y - hs * (e * w))) : dJ = u1 := by
  have hg : HasDerivAt (fun Y' => u (Y' - hs * (e * w)) hs) u1 Y := by
    have h0 : HasDerivAt (fun Y' : ℝ => Y' - hs * (e * w)) 1 Y := by
      simpa using (hasDerivAt_id Y).sub_const (hs * (e * w))
    have := hu1.comp Y h0
    rw [mul_one] at this
    exact this
  refine lab_envelope hJd hg ?_ hJeq.symm
  have hcont : ContinuousAt (fun Y' => Y' - hs * (e * w)) Y := by fun_prop
  filter_upwards [hcont.eventually (lt_mem_nhds hc)] with Y' hY'
  exact hJge Y' hs hh hY'.le

/-- LS, (17.8.10), p. 776: **`V₁(A, e) = R J₁(Y(A, e), e)`**. If
`V(A'') ≥ J(RA'' + ew − A'*) + βEV(A'*)` for all `A''` with `A'* ≤ RA'' + ew`, with equality at
`A`, `Y* = RA + ew − A'* > 0`, and `J`, `V` are differentiable (Zhu), then `V'(A) = R J'(Y*)`. -/
theorem eq_17_8_10 (J V EV : ℝ → ℝ) {R β e w A Ap dJ dV : ℝ}
    (hY : 0 < R * A + e * w - Ap) (hAp : 0 ≤ Ap)
    (hVge : ∀ A'' A', 0 ≤ A' → A' ≤ R * A'' + e * w → J (R * A'' + e * w - A') + β * EV A' ≤ V A'')
    (hVeq : V A = J (R * A + e * w - Ap) + β * EV Ap) (hJd : HasDerivAt J dJ (R * A + e * w - Ap))
    (hVd : HasDerivAt V dV A) : dV = R * dJ := by
  have hg : HasDerivAt (fun A'' => J (R * A'' + e * w - Ap) + β * EV Ap) (dJ * R) A := by
    have h1 : HasDerivAt (fun A'' => R * A'' + e * w - Ap) R A := by
      simpa using (((hasDerivAt_id A).const_mul R).add_const (e * w)).sub_const Ap
    exact (hJd.comp A h1).add_const _
  have := lab_envelope hVd hg ?_ hVeq.symm
  · rw [this, mul_comm]
  have hcont : ContinuousAt (fun A'' => R * A'' + e * w - Ap) A := by fun_prop
  filter_upwards [hcont.eventually (lt_mem_nhds hY)] with A'' hA''
  exact hVge A'' Ap hAp (by linarith)

/-- LS, (17.8.11), p. 776, corrected: **`V₁(A, e) = R J₁(Y, e) = R u₁(c, h)`** (the book prints
`V₁(A, h) = R J₁(A, e)`), combining (17.8.10) and (17.8.6). -/
theorem eq_17_8_11 {R dV dJ u1 : ℝ} (h10 : dV = R * dJ) (h6 : dJ = u1) :
    dV = R * dJ ∧ dV = R * u1 :=
  ⟨h10, by rw [h10, h6]⟩

/-- LS, (17.8.11), p. 776: the printed `V₁(A, e) = R J₁(A, e)` (with `J₁` evaluated at assets
`A` instead of expenditure `Y`) is false whenever `Y ≠ A`, `R ≠ 0` and `J₁` is strictly
decreasing (`J` strictly concave). -/
theorem lab_eq_17_8_11_printed {dJf : ℝ → ℝ} (hanti : StrictAntiOn dJf (Set.Ioi 0)) {R Y A : ℝ}
    (hR : R ≠ 0) (hY : 0 < Y) (hA : 0 < A) (hne : Y ≠ A) : R * dJf Y ≠ R * dJf A := by
  intro h
  have := mul_left_cancel₀ hR h
  exact hne (hanti.injOn (Set.mem_Ioi.2 hY) (Set.mem_Ioi.2 hA) this)

/-- LS, (17.8.11): a concrete counterexample to the printed formula: with `J₁(Y) = 1/Y`,
`R = 2`, `A = 1`, `ew = 1`, `A' = 0`, expenditure is `Y = 3`, and `R J₁(Y) = 2/3 ≠ 2 = R J₁(A)`. -/
theorem lab_eq_17_8_11_counterexample :
    let R : ℝ := 2
    let A : ℝ := 1
    let Y : ℝ := R * A + 1 - 0
    R * Y⁻¹ ≠ R * A⁻¹ := by
  intro R A Y
  norm_num [R, A, Y]

/-- LS, (17.8.12), p. 776: **the Euler inequality for assets**. Let `A'*` maximise
`ψ(A'') = J(RA + ew − A'') + βE[V(A'', e')|e]` over `[0, RA + ew]` with `A'* < RA + ew`, `ψ`
differentiable at `A'*` with `ψ'(A'*) = −J₁(Y*) + β E V₁(A'*, e')`, and `V₁(A, e) = R J₁(Y*)`
(17.8.10), `R > 0`. Then `V₁(A, e) ≥ βR E V₁(A'*, e')`, with equality if `A'* > 0`. -/
theorem eq_17_8_12 {ψ : ℝ → ℝ} {Ap Amax dJ EV1 dV R β : ℝ} (hAp : Ap ∈ Set.Icc 0 Amax)
    (hlt : Ap < Amax) (hψ : HasDerivAt ψ (-dJ + β * EV1) Ap)
    (hmax : ∀ A'' ∈ Set.Icc 0 Amax, ψ A'' ≤ ψ Ap) (hV : dV = R * dJ) (hR : 0 < R) :
    β * R * EV1 ≤ dV ∧ (0 < Ap → dV = β * R * EV1) := by
  have hright : -dJ + β * EV1 ≤ 0 := by
    refine lab_deriv_nonpos_of_right_max hψ ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
    exact hmax z ⟨hAp.1.trans hz.1.le, hz.2.le⟩
  refine ⟨by rw [hV]; nlinarith, fun hpos => ?_⟩
  have hleft : 0 ≤ -dJ + β * EV1 := by
    refine lab_deriv_nonneg_of_left_max hψ ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with z hz
    exact hmax z ⟨hz.1.le, hz.2.le.trans hAp.2⟩
  have : dJ = β * EV1 := by linarith
  rw [hV, this]; ring

/-- LS, p. 776: with `βR = 1`, (17.8.12) states `E V₁(A', e') ≤ V₁(A, e)`: `V₁(A_t, e_t)` (and
`u₁(c_t, h_t)`) is a supermartingale. -/
theorem lab_supermartingale_step {EV1 dV R β : ℝ} (hβR : β * R = 1) (h : β * R * EV1 ≤ dV) :
    EV1 ≤ dV := by
  rwa [hβR, one_mul] at h

/-- LS, p. 776, case 1: if `u₁(c_t, h_t) → 0`, where `u₁` is bounded below by a positive
constant on every set `{c ≤ K}`, then `c_t → ∞`; with `c_t ≤ RA_t + Ē` (expenditure does not
exceed cash), also `A_t → ∞`. -/
theorem lab_case_1 (u1 : ℝ → ℝ → ℝ) (c h A : ℕ → ℝ) {R E : ℝ} (hR : 0 < R)
    (hh : ∀ t, h t ∈ Set.Icc (0 : ℝ) 1) (hc0 : ∀ t, 0 ≤ c t)
    (hpos : ∀ K, ∃ m > 0, ∀ c h, 0 ≤ c → c ≤ K → h ∈ Set.Icc (0 : ℝ) 1 → m ≤ u1 c h)
    (hlim : Tendsto (fun t => u1 (c t) (h t)) atTop (𝓝 0)) (hbud : ∀ t, c t ≤ R * A t + E) :
    Tendsto c atTop atTop ∧ Tendsto A atTop atTop := by
  have hc : Tendsto c atTop atTop := by
    rw [tendsto_atTop]
    intro K
    obtain ⟨m, hm, hmK⟩ := hpos K
    filter_upwards [hlim.eventually (gt_mem_nhds hm)] with t ht
    by_contra hlt
    push Not at hlt
    have := hmK (c t) (h t) (hc0 t) hlt.le (hh t)
    linarith
  refine ⟨hc, ?_⟩
  have hlin : Tendsto (fun t => (c t - E) / R) atTop atTop :=
    Tendsto.atTop_div_const hR (tendsto_atTop_add_const_right _ _ hc)
  refine tendsto_atTop_mono (fun t => ?_) hlin
  rw [div_le_iff₀ hR]
  linarith [hbud t]

/-- LS, p. 776, case 1: an instance of the lower bound hypothesis, `u = log(1 + c) + log h`
with `u₁(c, h) = 1/(1 + c) ≥ 1/(1 + K)` on `c ≤ K`. -/
theorem lab_case_1_instance (K : ℝ) :
    ∃ m > 0, ∀ c h : ℝ, 0 ≤ c → c ≤ K → h ∈ Set.Icc (0 : ℝ) 1 → m ≤ (1 + c)⁻¹ := by
  refine ⟨(1 + max K 0)⁻¹, by positivity, fun c h hc hcK _ => ?_⟩
  exact inv_anti₀ (by linarith) (by linarith [le_max_left K 0])

/-- LS, p. 776, case 2: if `h_t → 1` (the household retires), productivity is bounded and
`A_t → Ā`, then the budget `c_t + A_{t+1} = RA_t + (1 − h_t)e_t w` gives `c_t → (R − 1)Ā = rĀ`. -/
theorem lab_case_2 (c h e A : ℕ → ℝ) {R w ebar Abar : ℝ}
    (hbud : ∀ t, c t + A (t + 1) = R * A t + (1 - h t) * e t * w) (he : ∀ t, |e t| ≤ ebar)
    (hh : Tendsto h atTop (𝓝 1)) (hA : Tendsto A atTop (𝓝 Abar)) :
    Tendsto c atTop (𝓝 ((R - 1) * Abar)) := by
  have hlab : Tendsto (fun t => (1 - h t) * e t * w) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => |1 - h t| * ebar * |w|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t => (1 : ℝ) - h t) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh
      have := (h0.abs.mul_const ebar).mul_const |w|
      simpa using this
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    exact he t
  have hA1 : Tendsto (fun t => A (t + 1)) atTop (𝓝 Abar) := hA.comp (tendsto_add_atTop_nat 1)
  have := ((hA.const_mul R).add hlab).sub hA1
  rw [add_zero, show R * Abar - Abar = (R - 1) * Abar by ring] at this
  refine this.congr fun t => ?_
  have := hbud t
  linarith

/-- LS, p. 777, Assumption A4: if `u₁₂u₁ − u₁₁u₂ > 0`, the marginal rate of substitution `u₂/u₁`
is strictly increasing in `c` (here `f₁ = u₁(·, h)`, `f₂ = u₂(·, h)` with derivatives `u₁₁`,
`u₂₁ = u₁₂`). -/
theorem lab_mrs_increasing_c {f1 f2 : ℝ → ℝ} {u11 u12 x : ℝ} (h1 : HasDerivAt f1 u11 x)
    (h2 : HasDerivAt f2 u12 x) (hu1 : 0 < f1 x) (hA4 : 0 < u12 * f1 x - u11 * f2 x) :
    HasDerivAt (fun c => f2 c / f1 c) ((u12 * f1 x - f2 x * u11) / f1 x ^ 2) x ∧
      0 < (u12 * f1 x - f2 x * u11) / f1 x ^ 2 := by
  refine ⟨h2.div h1 hu1.ne', div_pos (by linarith) (by positivity)⟩

/-- LS, p. 777, Assumption A4: if `u₁₂u₂ − u₂₂u₁ > 0`, `u₂/u₁` is strictly decreasing in `h`
(here `g₁ = u₁(c, ·)`, `g₂ = u₂(c, ·)` with derivatives `u₁₂`, `u₂₂`). -/
theorem lab_mrs_decreasing_h {g1 g2 : ℝ → ℝ} {u12 u22 x : ℝ} (h1 : HasDerivAt g1 u12 x)
    (h2 : HasDerivAt g2 u22 x) (hu1 : 0 < g1 x) (hA4 : 0 < u12 * g2 x - u22 * g1 x) :
    HasDerivAt (fun h => g2 h / g1 h) ((u22 * g1 x - g2 x * u12) / g1 x ^ 2) x ∧
      (u22 * g1 x - g2 x * u12) / g1 x ^ 2 < 0 := by
  refine ⟨h2.div h1 hu1.ne', div_neg_of_neg_of_pos (by linarith) (by positivity)⟩

/-- LS, p. 777: Assumption A4′ (`u₁₂ > 0`, complements), with `u₁, u₂ > 0` and
`u₁₁, u₂₂ < 0` (A2), implies A4. -/
theorem lab_A4'_implies_A4 {u1 u2 u11 u22 u12 : ℝ} (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hu11 : u11 < 0) (hu22 : u22 < 0) (hu12 : 0 < u12) :
    0 < u12 * u1 - u11 * u2 ∧ 0 < u12 * u2 - u22 * u1 := by
  constructor <;> nlinarith [mul_pos hu12 hu1, mul_pos hu12 hu2]

/-- LS, footnote 11, p. 777: for Greenwood–Hercowitz–Huffman preferences
`u(c, h) = U(c − G(1 − h))`, `u₁ = U'(x)`, `u₂ = U'(x)G'(1 − h)` with `x = c − G(1 − h)`, so the
marginal rate of substitution `u₂/u₁ = G'(1 − h)` depends only on `h`. -/
theorem lab_ghh_mrs {U G dU dG : ℝ → ℝ} (hU : ∀ x, HasDerivAt U (dU x) x)
    (hG : ∀ x, HasDerivAt G (dG x) x) (hdU : ∀ x, 0 < dU x) (c h : ℝ) :
    HasDerivAt (fun c' => U (c' - G (1 - h))) (dU (c - G (1 - h))) c ∧
      HasDerivAt (fun h' => U (c - G (1 - h'))) (dU (c - G (1 - h)) * dG (1 - h)) h ∧
      dU (c - G (1 - h)) * dG (1 - h) / dU (c - G (1 - h)) = dG (1 - h) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : HasDerivAt (fun c' : ℝ => c' - G (1 - h)) 1 c := by
      simpa using (hasDerivAt_id c).sub_const (G (1 - h))
    have := (hU (c - G (1 - h))).comp c h0
    rw [mul_one] at this
    exact this
  · have hin : HasDerivAt (fun h' => c - G (1 - h')) (dG (1 - h)) h := by
      have := ((hG (1 - h)).comp h ((hasDerivAt_id h).const_sub 1)).const_sub c
      simpa using this
    exact (hU (c - G (1 - h))).comp h hin
  · field_simp [(hdU _).ne']

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Appendix A: the supermartingale convergence theorem

Ljungqvist and Sargent (LS), Chapter 17, Appendix A, p. 779. The definitions of martingales,
submartingales and supermartingales (conditions (i)–(iii)) are Mathlib's `Martingale`,
`Submartingale` and `Supermartingale` with respect to a filtration `ℱ`.

* `theorem_17_A`: a nonnegative supermartingale `Z_t` converges almost surely to a random
  variable `Z` with `E|Z| < ∞` (obtained from Mathlib's martingale convergence theorem applied to
  the submartingale `−Z_t`, whose `L¹` norms are bounded by `E Z₀`); moreover `Z ≥ 0` a.s.
* `app_martingale_is_super`: every martingale is a supermartingale (and a submartingale).
-/

open MeasureTheory Filter Topology

namespace LS.SelfInsurance

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- The `L¹` norms of a nonnegative supermartingale are bounded by `E Z₀`. -/
theorem app_eLpNorm_le (Z : ℕ → Ω → ℝ) (hZ : Supermartingale Z ℱ μ) (hnn : ∀ t ω, 0 ≤ Z t ω)
    (n : ℕ) : eLpNorm ((-Z) n) 1 μ ≤ ((∫ ω, Z 0 ω ∂μ).toNNReal : ENNReal) := by
  have hneg : eLpNorm ((-Z) n) 1 μ = eLpNorm (Z n) 1 μ := by
    rw [Pi.neg_apply, eLpNorm_neg]
  rw [hneg, eLpNorm_one_eq_lintegral_enorm (hZ.integrable n).aestronglyMeasurable]
  have hcongr : ∫⁻ ω, ‖Z n ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Z n ω) ∂μ :=
    lintegral_congr fun ω => Real.enorm_eq_ofReal (hnn n ω)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable n)
    (Eventually.of_forall (hnn n))]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hZ.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  simpa using h

/-- **Supermartingale Convergence Theorem** (LS, Appendix A, p. 779). Let `{Z_t, ℱ_t}` be a
nonnegative supermartingale. Then there is a random variable `Z` with `E|Z| < ∞` (indeed
integrable) such that `Z_t → Z` almost surely; moreover `Z ≥ 0` almost surely. -/
theorem theorem_17_A (Z : ℕ → Ω → ℝ) (hZ : Supermartingale Z ℱ μ) (hnn : ∀ t ω, 0 ≤ Z t ω) :
    ∃ Zinf : Ω → ℝ, Integrable Zinf μ ∧ (∀ᵐ ω ∂μ, 0 ≤ Zinf ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t => Z t ω) atTop (𝓝 (Zinf ω)) := by
  have hsub : Submartingale (-Z) ℱ μ := hZ.neg
  have hbdd := app_eLpNorm_le Z hZ hnn
  set W := ℱ.limitProcess (-Z) μ
  have hconv := hsub.ae_tendsto_limitProcess hbdd
  have hint : Integrable W μ := (memLp_one_iff_integrable).1 (hsub.memLp_limitProcess hbdd)
  have hconv' : ∀ᵐ ω ∂μ, Tendsto (fun t => Z t ω) atTop (𝓝 (-W ω)) := by
    filter_upwards [hconv] with ω hω
    have := hω.neg
    simpa using this
  refine ⟨fun ω => -W ω, hint.neg, ?_, hconv'⟩
  filter_upwards [hconv'] with ω hω
  exact ge_of_tendsto hω (Eventually.of_forall fun t => hnn t ω)

omit [IsProbabilityMeasure μ] in
/-- LS, Appendix A, p. 779: a martingale is both a supermartingale and a submartingale. -/
theorem app_martingale_is_super (Z : ℕ → Ω → ℝ) (hZ : Martingale Z ℱ μ) :
    Supermartingale Z ℱ μ ∧ Submartingale Z ℱ μ :=
  ⟨hZ.supermartingale, hZ.submartingale⟩

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The i.i.d. savings problem: Bellman equation, Euler inequalities, non-monotone assets

Ljungqvist and Sargent (LS), §17.2 and §17.5, pp. 760, 769–771. The model is Miao's
income-fluctuation problem `Miao.IncompleteMarkets.SIModel` (Miao, §8.3.2) in cash on hand,
with borrowing limit `b`. With `b = 0` it is exactly LS's problem: cash on hand is LS's `a_t`
(assets including current income), saving is `a_t − c_t ≥ 0`, and
`a_{t+1} = (1 + r)(a_t − c_t) + y_{t+1}` (`iid_ls_budget`). A solution `S : M.Solution`
(value function `V`, its derivative `V'`, the saving policy) is what LS assume on p. 760: `V`
solves the Bellman equation (17.2.3) and is increasing, strictly concave and differentiable,
with the Benveniste–Scheinkman condition `V'(a) = u'(c(a))`.

* `iid_ls_budget`, `eq_17_2_3`: the budget (17.2.2) and the Bellman equation (17.2.3).
* `iid_integral_finite_law`: for LS's finite income distribution `Prob(y = y_s) = Π_s`, the
  integral against the law is the sum `∑_s Π_s f(y_s)` used in the text.
* `eq_17_5_1`, `eq_17_5_2`: the Euler inequality `u'(c) ≥ β(1 + r) E V'(a')`, with equality when
  saving is positive, and its `V'` form (Benveniste–Scheinkman), derived from the Bellman
  equation by Miao (`SIModel.Solution.euler`).
* `iid_supermartingale_step`: with `β(1 + r) = 1`, `E V'(a') ≤ V'(a)`: the one-step
  supermartingale inequality for `V'(a_t)`.
* `eq_17_5_3`: **assets are not monotone**: with `β(1 + r) = 1`, non-degenerate income and a
  non-binding constraint, the lowest income realization lowers assets, `a'_1 < a`.
* `eq_17_5_4`: `u'(c) ≥ ∑_s Π_s u'(c'_s)` when `β(1 + r) = 1`.
* `iid_next_low_le`, `iid_cons_lower`, `iid_cons_tendsto`: with `β(1 + r) = 1`,
  `c(a) ≥ (1 − β) a + β a_min`, so consumption diverges whenever assets do (the step "the fact
  that assets diverge to infinity means that the individual's consumption also diverges",
  p. 770).

**Departures.** (1) Income has a general law on `[y_min, y_max]` (LS's finite distribution is
the special case `iid_integral_finite_law`). (2) Miao's model has `u` continuous at `0` with the
Inada condition `u'(0+) = ∞`, which excludes the logarithm. (3) That a solution `V` with the
stated properties exists is assumed, as in the book ("`V(a)` inherits some properties from
`u(c)`").
-/

open MeasureTheory Filter Topology

namespace LS.SelfInsurance

open Miao.IncompleteMarkets

variable {M : SIModel} (S : M.Solution)

/-- LS, (17.2.2), p. 760: with no borrowing (`b = 0`), next period's cash on hand after saving
`s = a − c` and income `y` is `(1 + r)s + y`, and the lowest cash on hand is `y_min`. -/
theorem iid_ls_budget (hb : M.b = 0) (s y : ℝ) :
    M.next s y = (1 + M.r) * s + y ∧ M.xmin = M.ymin := by
  simp only [SIModel.next, SIModel.xmin, SIModel.r, hb, mul_zero, sub_zero]
  exact ⟨by ring, trivial⟩

/-- LS, (17.2.3), p. 760: the Bellman equation: `V(a) = u(c(a)) + β E V((1 + r)(a − c(a)) + y)`
and `u(a − s) + β E V((1 + r)s + y) ≤ V(a)` for every saving `s ∈ [0, a]`. -/
theorem eq_17_2_3 {x : ℝ} (hx : M.xmin ≤ x) :
    S.V x = M.u (S.cons x) + M.β * ∫ y, S.V (M.next (S.sav x) y) ∂M.law ∧
      ∀ s ∈ Set.Icc 0 x, M.u (x - s) + M.β * ∫ y, S.V (M.next s y) ∂M.law ≤ S.V x :=
  ⟨S.bellman x hx, S.bellman_le x hx⟩

/-- LS, §17.2, p. 760: for the finite income distribution `Prob(y = y_s) = Π_s`, integrals
against the law are the sums `∑_s Π_s f(y_s)`. -/
theorem iid_integral_finite_law {n : ℕ} (prob : Fin n → ℝ) (hprob : ∀ s, 0 ≤ prob s)
    (ys : Fin n → ℝ)
    (f : ℝ → ℝ) :
    ∫ y, f y ∂(∑ s, ENNReal.ofReal (prob s) • Measure.dirac (ys s)) = ∑ s, prob s * f (ys s) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hprob s), smul_eq_mul]
  · intro s _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- LS, (17.5.1), p. 769: the Euler inequality `u'(c) ≥ β(1 + r) E V'((1 + r)(a − c) + y)`,
with equality if saving `a − c` is positive. -/
theorem eq_17_5_1 {x : ℝ} (hx : M.xmin ≤ x) :
    M.β * M.R * ∫ y, S.dV (M.next (S.sav x) y) ∂M.law ≤ M.du (S.cons x) ∧
      (0 < S.sav x → M.du (S.cons x) = M.β * M.R * ∫ y, S.dV (M.next (S.sav x) y) ∂M.law) :=
  S.euler hx

/-- LS, (17.5.2), p. 769: with the Benveniste–Scheinkman formula `u'(c) = V'(a)`,
`V'(a) ≥ β(1 + r) E V'(a')`, with equality if saving is positive. -/
theorem eq_17_5_2 {x : ℝ} (hx : M.xmin ≤ x) :
    M.β * M.R * S.D (S.sav x) ≤ S.dV x ∧
      (0 < S.sav x → S.dV x = M.β * M.R * S.D (S.sav x)) := by
  rw [S.envelope x hx]
  exact S.euler hx

/-- LS, p. 769: with `β(1 + r) = 1`, `E V'(a') ≤ V'(a)`, the one-step supermartingale inequality
for marginal value along the optimal path. -/
theorem iid_supermartingale_step (hβR : M.β * M.R = 1) {x : ℝ} (hx : M.xmin ≤ x) :
    S.D (S.sav x) ≤ S.dV x := by
  have := (eq_17_5_2 S hx).1
  rwa [hβR, one_mul] at this

/-- With non-degenerate income, `E V'(Rs + y − rb) < V'(Rs + y_min − rb)`. -/
theorem iid_D_lt_low (hnd : 0 < M.law (Set.Ioi M.ymin)) {s : ℝ} (hs : 0 ≤ s) :
    S.D s < S.dV (M.next s M.ymin) := by
  set m := M.next s M.ymin
  have hmx : M.xmin ≤ m := M.next_ge hs le_rfl
  have hint := (integrable_const (S.dV m)).sub (S.integrable_dV hs)
  have hnn : 0 ≤ᵐ[M.law] fun y => S.dV m - S.dV (M.next s y) := by
    filter_upwards [M.supp] with y hy
    refine sub_nonneg.2 (S.dV_strictAnti.antitoneOn (Set.mem_Ici.2 hmx)
      (Set.mem_Ici.2 (M.next_ge hs hy.1)) ?_)
    simp only [m, SIModel.next]; linarith [hy.1]
  have hpos : 0 < ∫ y, (S.dV m - S.dV (M.next s y)) ∂M.law := by
    refine (integral_pos_iff_support_of_nonneg_ae hnn hint).2
      (hnd.trans_le (measure_mono fun y hy => ?_))
    have hlt' : m < M.next s y := by
      simp only [m, SIModel.next]; linarith [Set.mem_Ioi.1 hy]
    exact (sub_pos.2 (S.dV_strictAnti (Set.mem_Ici.2 hmx)
      (Set.mem_Ici.2 (hmx.trans hlt'.le)) hlt')).ne'
  rw [integral_sub (integrable_const _) (S.integrable_dV hs)] at hpos
  simp only [integral_const, probReal_univ, one_smul] at hpos
  change 0 < S.dV m - S.D s at hpos
  linarith

/-- LS, p. 770 (with p. 771): with `β(1 + r) = 1` and saving positive, the lowest income
realization does not raise assets: `(1 + r)(a − c) + y_1 ≤ a` (Sotomayor's bound). -/
theorem iid_next_low_le (hβR : M.β * M.R = 1) {x : ℝ} (hx : M.xmin ≤ x)
    (hpos : 0 < S.sav x) : M.next (S.sav x) M.ymin ≤ x := by
  have he := (eq_17_5_2 S hx).2 hpos
  rw [hβR, one_mul] at he
  have hm : M.xmin ≤ M.next (S.sav x) M.ymin := M.next_ge hpos.le le_rfl
  by_contra hcon
  push Not at hcon
  have h1 := S.dV_strictAnti (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hm) hcon
  have h2 := S.D_le_low hpos.le
  linarith

/-- LS, (17.5.3), p. 770: **assets do not increase monotonically**. With `β(1 + r) = 1`,
non-degenerate income (`Prob(y > y_1) > 0`) and a non-binding constraint (`a − c > 0`), the
lowest income realization strictly lowers assets: `(1 + r)(a − c) + y_1 < a`. -/
theorem eq_17_5_3 (hβR : M.β * M.R = 1) (hnd : 0 < M.law (Set.Ioi M.ymin)) {x : ℝ}
    (hx : M.xmin ≤ x) (hpos : 0 < S.sav x) : M.next (S.sav x) M.ymin < x := by
  have he := (eq_17_5_2 S hx).2 hpos
  rw [hβR, one_mul] at he
  have hm : M.xmin ≤ M.next (S.sav x) M.ymin := M.next_ge hpos.le le_rfl
  by_contra hcon
  push Not at hcon
  have h1 := S.dV_strictAnti.antitoneOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hm) hcon
  have h2 := iid_D_lt_low S hnd hpos.le
  linarith

/-- LS, (17.5.4), p. 770: with `β(1 + r) = 1`, `u'(c) ≥ E u'(c')`, with equality if saving is
positive (`c'` is next period's consumption). -/
theorem eq_17_5_4 (hβR : M.β * M.R = 1) {x : ℝ} (hx : M.xmin ≤ x) :
    ∫ y, M.du (S.cons (M.next (S.sav x) y)) ∂M.law ≤ M.du (S.cons x) ∧
      (0 < S.sav x → M.du (S.cons x) = ∫ y, M.du (S.cons (M.next (S.sav x) y)) ∂M.law) := by
  have h := S.eq_8_7 hx
  simp only [hβR, one_mul] at h
  exact h

/-- LS, p. 770: with `β(1 + r) = 1`, consumption is at least `(1 − β)a + βa_min` at every
`a ≥ a_min`. -/
theorem iid_cons_lower (hβR : M.β * M.R = 1) {x : ℝ} (hx : M.xmin ≤ x) :
    (1 - M.β) * x + M.β * M.xmin ≤ S.cons x := by
  have hβ := M.β_pos
  have hβ1 := M.β_lt_one
  rw [SIModel.Solution.cons_eq]
  rcases (S.sav_mem x hx).1.lt_or_eq with hpos | hz
  · have h := iid_next_low_le S hβR hx hpos
    have hR : M.R = M.β⁻¹ := eq_inv_of_mul_eq_one_right hβR
    simp only [SIModel.next, SIModel.xmin] at h ⊢
    rw [hR] at h
    have key : S.sav x ≤ M.β * (x - (M.ymin - M.r * M.b)) := by
      have := mul_le_mul_of_nonneg_left (show M.β⁻¹ * S.sav x ≤ x - (M.ymin - M.r * M.b) by
        linarith) hβ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at this
    nlinarith
  · rw [← hz, sub_zero]
    nlinarith

/-- LS, p. 770: with `β(1 + r) = 1`, `c(a) → ∞` as `a → ∞`. -/
theorem iid_cons_tendsto (hβR : M.β * M.R = 1) : Tendsto S.cons atTop atTop := by
  have hβ1 : 0 < 1 - M.β := by linarith [M.β_lt_one]
  have hlin : Tendsto (fun x => (1 - M.β) * x + M.β * M.xmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hβ1 tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop M.xmin] with x hx
  exact iid_cons_lower S hβR hx

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A closed-form solution of the savings problem (degenerate income)

Ljungqvist and Sargent (LS), §17.2, p. 760, assume that the Bellman equation (17.2.3) has a
solution `V` that is increasing, strictly concave and differentiable with `V'(a) = u'(c(a))`
(`Miao.IncompleteMarkets.SIModel.Solution`). This module shows that the assumption is
consistent, with a closed-form instance at `β(1 + r) = 1`:

* `iidSqrtModel`: utility `u(c) = 2√c` (`u'(c) = 1/√c`, Inada at `0`), constant income `y₀ > 0`,
  no borrowing, `R = β⁻¹`.
* `iidSqrtSolution`: `V(a) = 2√((1 − β)a + βy₀)/(1 − β)`, saving `β(a − y₀)`; all properties of
  `SIModel.Solution` are proved (the maximisation by two tangent-line bounds).
* `iid_instance_annuity`, `iid_instance_no_divergence`: consumption is the annuity value
  `(1 − β)a + βy₀` and assets stay constant. Without income risk assets do not diverge: the
  non-degeneracy hypotheses of `iid_divergence` cannot be dropped (cf. LS footnote 3 of
  Chapter 1, `LS.Overview.overview_fn3_counterexample`).
-/

open MeasureTheory Filter Topology

namespace LS.SelfInsurance

open Miao.IncompleteMarkets

/-- The tangent-line bound for `2√·`: `2√w ≤ 2√q + (w − q)/√q` for `w ≥ 0`, `q > 0`. -/
theorem iid_sqrt_tangent {w q : ℝ} (hw : 0 ≤ w) (hq : 0 < q) :
    2 * Real.sqrt w ≤ 2 * Real.sqrt q + (w - q) / Real.sqrt q := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ w = a ^ 2 := ⟨Real.sqrt w, Real.sqrt_nonneg _,
    (Real.sq_sqrt hw).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ q = b ^ 2 := ⟨Real.sqrt q, Real.sqrt_pos.2 hq,
    (Real.sq_sqrt hq.le).symm⟩
  rw [Real.sqrt_sq ha, Real.sqrt_sq hb.le]
  rw [← sub_nonneg]
  have : 2 * b + (a ^ 2 - b ^ 2) / b - 2 * a = (a - b) ^ 2 / b := by field_simp; ring
  rw [this]
  positivity

/-- The model of the closed-form instance: `u(c) = 2√c`, income `y₀` for sure, `b = 0`,
`R = β⁻¹`. -/
noncomputable def iidSqrtModel (β y0 : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hy : 0 < y0) : SIModel where
  β := β
  R := β⁻¹
  b := 0
  ymin := y0
  ymax := y0
  μ := ⟨Measure.dirac y0, inferInstance⟩
  u := fun c => 2 * Real.sqrt c
  du := fun c => (Real.sqrt c)⁻¹
  β_pos := hβ
  β_lt_one := hβ1
  R_pos := inv_pos.2 hβ
  b_nonneg := le_rfl
  ymin_le_ymax := le_rfl
  supp := by
    rw [ProbabilityMeasure.coe_mk, ae_dirac_eq]
    exact ⟨le_rfl, le_rfl⟩
  xmin_pos := by simpa using hy
  u_cont := (continuous_const.mul Real.continuous_sqrt).continuousOn
  hasDerivAt_u := fun c hc => by
    have := (Real.hasDerivAt_sqrt hc.ne').const_mul 2
    convert this using 1
    have : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    field_simp
  du_pos := fun c hc => inv_pos.2 (Real.sqrt_pos.2 hc)
  du_anti := fun a ha b _ hab =>
    inv_strictAnti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_lt_sqrt (le_of_lt ha) hab)
  du_cont := Real.continuous_sqrt.continuousOn.inv₀ fun c hc => (Real.sqrt_pos.2 hc).ne'
  inada_zero := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact Real.sqrt_pos.2 hc
  inada_top := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

variable {β y0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hy : 0 < y0)

theorem iid_sqrt_xmin : (iidSqrtModel β y0 hβ hβ1 hy).xmin = y0 := by
  simp [SIModel.xmin, iidSqrtModel]

theorem iid_sqrt_next (s y : ℝ) : (iidSqrtModel β y0 hβ hβ1 hy).next s y = β⁻¹ * s + y := by
  simp [SIModel.next, iidSqrtModel]

theorem iid_sqrt_integral (f : ℝ → ℝ) : ∫ y, f y ∂(iidSqrtModel β y0 hβ hβ1 hy).law = f y0 := by
  simp [SIModel.law, iidSqrtModel]

/-- The closed-form solution: `V(a) = 2√((1 − β)a + βy₀)/(1 − β)`, `V'(a) = 1/√((1 − β)a + βy₀)`,
saving `β(a − y₀)`. -/
noncomputable def iidSqrtSolution : (iidSqrtModel β y0 hβ hβ1 hy).Solution where
  V := fun x => 2 * Real.sqrt ((1 - β) * x + β * y0) / (1 - β)
  dV := fun x => (Real.sqrt ((1 - β) * x + β * y0))⁻¹
  sav := fun x => β * (x - y0)
  hasDerivAt_V := fun x hx => by
    rw [iid_sqrt_xmin] at hx
    have hz : 0 < (1 - β) * x + β * y0 := by nlinarith
    have h1 : HasDerivAt (fun x => (1 - β) * x + β * y0) (1 - β) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 - β)).add_const (β * y0)
    have h2 := (h1.sqrt hz.ne').const_mul 2 |>.div_const (1 - β)
    convert h2 using 1
    have : Real.sqrt ((1 - β) * x + β * y0) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
    have : 1 - β ≠ 0 := by linarith
    field_simp
  dV_cont := by
    rw [iid_sqrt_xmin]
    refine (Real.continuous_sqrt.comp (by fun_prop : Continuous fun x => (1 - β) * x + β * y0)
      ).continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 ?_).ne'
    have : y0 ≤ x := hx
    nlinarith
  V_mono := by
    rw [iid_sqrt_xmin]
    intro a ha b hb hab
    have ha' : y0 ≤ a := ha
    have h1 : 0 < 1 - β := by linarith
    refine div_lt_div_of_pos_right ?_ h1
    have := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith : (1 - β) * a + β * y0 <
      (1 - β) * b + β * y0)
    linarith
  V_concave := by
    rw [iid_sqrt_xmin]
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici y0) ?_ ?_
    · refine ((continuous_const.mul (Real.continuous_sqrt.comp
        (by fun_prop : Continuous fun x => (1 - β) * x + β * y0))).div_const _).continuousOn
    · rw [interior_Ici]
      intro a ha b hb hab
      have ha' : y0 < a := ha
      have hza : 0 < (1 - β) * a + β * y0 := by nlinarith
      have hzb : 0 < (1 - β) * b + β * y0 := by nlinarith [show y0 < b from hb]
      have hd : ∀ x, 0 < (1 - β) * x + β * y0 →
          deriv (fun x => 2 * Real.sqrt ((1 - β) * x + β * y0) / (1 - β)) x =
            (Real.sqrt ((1 - β) * x + β * y0))⁻¹ := fun x hz => by
        have h1 : HasDerivAt (fun x => (1 - β) * x + β * y0) (1 - β) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 - β)).add_const (β * y0)
        have h2 := (h1.sqrt hz.ne').const_mul 2 |>.div_const (1 - β)
        rw [h2.deriv]
        have : Real.sqrt ((1 - β) * x + β * y0) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
        have : 1 - β ≠ 0 := by linarith
        field_simp
      rw [hd a hza, hd b hzb]
      exact inv_strictAnti₀ (Real.sqrt_pos.2 hza) (Real.sqrt_lt_sqrt hza.le (by nlinarith))
  sav_mem := fun x hx => by
    rw [iid_sqrt_xmin] at hx
    exact ⟨mul_nonneg hβ.le (by linarith), by nlinarith⟩
  bellman := fun x hx => by
    rw [iid_sqrt_xmin] at hx
    rw [iid_sqrt_integral, iid_sqrt_next]
    simp only [iidSqrtModel]
    have h1 : 1 - β ≠ 0 := by linarith
    have hb : β ≠ 0 := hβ.ne'
    have e1 : x - β * (x - y0) = (1 - β) * x + β * y0 := by ring
    have e2 : (1 - β) * (β⁻¹ * (β * (x - y0)) + y0) + β * y0 = (1 - β) * x + β * y0 := by
      field_simp; ring
    rw [e1, e2]
    field_simp
    ring
  bellman_le := fun x hx s hs => by
    rw [iid_sqrt_xmin] at hx
    rw [iid_sqrt_integral, iid_sqrt_next]
    simp only [iidSqrtModel]
    have h1 : 0 < 1 - β := by linarith
    have hb : β ≠ 0 := hβ.ne'
    set q := (1 - β) * x + β * y0
    have hq : 0 < q := by simp only [q]; nlinarith
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    have t1 := iid_sqrt_tangent (w := x - s) (by linarith [hs.2]) hq
    have hw2 : 0 ≤ (1 - β) * (β⁻¹ * s + y0) + β * y0 := by
      have : 0 ≤ β⁻¹ * s := mul_nonneg (inv_pos.2 hβ).le hs.1
      nlinarith
    have t2 := iid_sqrt_tangent hw2 hq
    have key : (x - s - q) / Real.sqrt q + β / (1 - β) *
        (((1 - β) * (β⁻¹ * s + y0) + β * y0 - q) / Real.sqrt q) = 0 := by
      simp only [q]
      field_simp
      ring
    have e : 2 * Real.sqrt ((1 - β) * (β⁻¹ * s + y0) + β * y0) / (1 - β) =
        1 / (1 - β) * (2 * Real.sqrt ((1 - β) * (β⁻¹ * s + y0) + β * y0)) := by ring
    have hβ' : 0 ≤ β / (1 - β) := div_nonneg hβ.le h1.le
    have t2' := mul_le_mul_of_nonneg_left t2 hβ'
    have goal_eq : 2 * Real.sqrt q / (1 - β) = 2 * Real.sqrt q + β / (1 - β) *
        (2 * Real.sqrt q) := by field_simp; ring
    rw [goal_eq]
    have e3 : β * (2 * Real.sqrt ((1 - β) * (β⁻¹ * s + y0) + β * y0) / (1 - β)) =
        β / (1 - β) * (2 * Real.sqrt ((1 - β) * (β⁻¹ * s + y0) + β * y0)) := by ring
    rw [e3]
    nlinarith [key, t1, t2']
  envelope := fun x _ => by
    simp only [iidSqrtModel]
    congr 2
    ring

/-- With degenerate income and `β(1 + r) = 1`, consumption is the annuity value
`(1 − β)a + βy₀` and `β(1 + r) = 1` holds for the instance. -/
theorem iid_instance_annuity (x : ℝ) :
    (iidSqrtModel β y0 hβ hβ1 hy).β * (iidSqrtModel β y0 hβ hβ1 hy).R = 1 ∧
      (iidSqrtSolution hβ hβ1 hy).cons x = (1 - β) * x + β * y0 := by
  refine ⟨by simp [iidSqrtModel, hβ.ne'], ?_⟩
  simp only [SIModel.Solution.cons, iidSqrtSolution]
  ring

/-- Without income risk assets do not diverge: next period's assets equal this period's,
`(1 + r)(a − c(a)) + y₀ = a`. The non-degeneracy hypotheses of `iid_divergence` are needed. -/
theorem iid_instance_no_divergence (x : ℝ) :
    (iidSqrtModel β y0 hβ hβ1 hy).next ((iidSqrtSolution hβ hβ1 hy).sav x) y0 = x := by
  rw [iid_sqrt_next]
  simp only [iidSqrtSolution]
  field_simp
  ring

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimal asset paths and their pathwise divergence

Ljungqvist and Sargent (LS), §17.5, pp. 769–770. Along an optimal path
`a_{t+1} = (1 + r)(a_t − c(a_t)) + y_{t+1}` of Miao's `SIModel` (LS's model when `b = 0`):

* `iidClamp`, `iidSavM`, `iidDVM`: the saving policy and `V'` extended continuously from
  `[a_min, ∞)` to `ℝ` (by evaluating at `max a a_min`), and income clamped into
  `[y_min, y_max]`; these make the path a measurable function of the income history.
* `iidPath`: the optimal asset path from `a₀ = (1 + r)·0 + y₀` (LS: `a₀ = y₀`, `b₀ = 0`) driven
  by an income sequence; `iid_path_ge`, `iid_path_succ`.
* `iid_path_not_converge` (LS, p. 770, "the random nature of `y_s` contradicts a finite limit for
  `a`"): if income is infinitely often within `δ` of `y_min` and infinitely often within `δ` of
  `y_max` (`2δ < y_max − y_min`), the path has no finite limit.
* `iid_path_diverges`: if moreover `V'(a_t)` converges (the supermartingale convergence
  theorem), then `a_t → ∞`; the argument of p. 770 that a positive limit of `V'` would force a
  finite limit of `a` (strict monotonicity and continuity of `V'`, and the intermediate value
  theorem).
-/

open MeasureTheory Filter Topology

namespace LS.SelfInsurance

open Miao.IncompleteMarkets

variable {M : SIModel} (S : M.Solution)

/-- Income clamped into `[y_min, y_max]`. -/
def iidClamp (M : SIModel) (y : ℝ) : ℝ := max M.ymin (min M.ymax y)

/-- The saving policy evaluated at `max a a_min` (continuous on `ℝ`). -/
noncomputable def iidSavM (x : ℝ) : ℝ := S.sav (max x M.xmin)

/-- `V'` evaluated at `max a a_min` (continuous on `ℝ`). -/
noncomputable def iidDVM (x : ℝ) : ℝ := S.dV (max x M.xmin)

/-- The optimal asset (cash-on-hand) path driven by the income sequence `Y`:
`a₀ = M.next 0 y₀`, `a_{t+1} = M.next (â(a_t)) y_{t+1}`. -/
noncomputable def iidPath {Ω : Type*} (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω => M.next 0 (iidClamp M (Y 0 ω))
  | t + 1 => fun ω => M.next (iidSavM S (iidPath Y t ω)) (iidClamp M (Y (t + 1) ω))

theorem iid_clamp_mem (y : ℝ) : iidClamp M y ∈ Set.Icc M.ymin M.ymax :=
  ⟨le_max_left _ _, max_le M.ymin_le_ymax (min_le_left _ _)⟩

theorem iid_clamp_eq {y : ℝ} (hy : y ∈ Set.Icc M.ymin M.ymax) : iidClamp M y = y := by
  unfold iidClamp; rw [min_eq_right hy.2, max_eq_right hy.1]

theorem iid_continuous_clamp : Continuous (iidClamp M) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem iid_continuous_savM : Continuous (iidSavM S) :=
  S.continuousOn_sav.comp_continuous (continuous_id.max continuous_const)
    fun _ => Set.mem_Ici.2 (le_max_right _ _)

theorem iid_continuous_dVM : Continuous (iidDVM S) :=
  S.dV_cont.comp_continuous (continuous_id.max continuous_const)
    fun _ => Set.mem_Ici.2 (le_max_right _ _)

theorem iid_savM_nonneg (x : ℝ) : 0 ≤ iidSavM S x := (S.sav_mem _ (le_max_right _ _)).1

theorem iid_next_ge' (s y : ℝ) (hs : 0 ≤ s) : M.xmin ≤ M.next s (iidClamp M y) :=
  M.next_ge hs (iid_clamp_mem y).1

/-- The path stays in `[a_min, ∞)`. -/
theorem iid_path_ge {Ω : Type*} (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    M.xmin ≤ iidPath S Y t ω := by
  cases t with
  | zero => exact iid_next_ge' 0 _ le_rfl
  | succ t => exact iid_next_ge' _ _ (iid_savM_nonneg S _)

theorem iid_path_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    iidPath S Y (t + 1) ω = M.next (S.sav (iidPath S Y t ω)) (iidClamp M (Y (t + 1) ω)) := by
  change M.next (S.sav (max (iidPath S Y t ω) M.xmin)) _ = _
  rw [max_eq_left (iid_path_ge S Y t ω)]

theorem iid_dVM_eq {x : ℝ} (hx : M.xmin ≤ x) : iidDVM S x = S.dV x := by
  unfold iidDVM; rw [max_eq_left hx]

theorem iid_savM_eq {x : ℝ} (hx : M.xmin ≤ x) : iidSavM S x = S.sav x := by
  unfold iidSavM; rw [max_eq_left hx]

/-- LS, p. 770: a path `a_{t+1} = (1 + r)â(a_t) + ỹ_{t+1} − rb` with income infinitely often
within `δ` of `y_min` and infinitely often within `δ` of `y_max` (`2δ < y_max − y_min`) has no
finite limit. -/
theorem iid_path_not_converge {x yt : ℕ → ℝ} (hx : ∀ t, M.xmin ≤ x t)
    (hrec : ∀ t, x (t + 1) = M.next (S.sav (x t)) (yt (t + 1))) {δ : ℝ}
    (hδ : 2 * δ < M.ymax - M.ymin) (hlow : ∃ᶠ t in atTop, yt (t + 1) ≤ M.ymin + δ)
    (hhigh : ∃ᶠ t in atTop, M.ymax - δ ≤ yt (t + 1)) (ℓ : ℝ) :
    ¬ Tendsto x atTop (𝓝 ℓ) := by
  intro hL
  have hℓ : M.xmin ≤ ℓ := ge_of_tendsto hL (Eventually.of_forall hx)
  have hs : Tendsto (fun t => S.sav (x t)) atTop (𝓝 (S.sav ℓ)) :=
    (S.continuousOn_sav ℓ (Set.mem_Ici.2 hℓ)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall fun t => Set.mem_Ici.2 (hx t)⟩)
  have h1 : Tendsto (fun t => x (t + 1)) atTop (𝓝 ℓ) := hL.comp (tendsto_add_atTop_nat 1)
  have hy : Tendsto (fun t => yt (t + 1)) atTop (𝓝 (ℓ - M.R * S.sav ℓ + M.r * M.b)) := by
    refine ((h1.sub (hs.const_mul M.R)).add_const (M.r * M.b)).congr fun t => ?_
    rw [hrec t]; simp only [SIModel.next]; ring
  have hl := le_of_tendsto_of_frequently hy hlow
  have hh := ge_of_tendsto_of_frequently hy hhigh
  linarith

/-- LS, p. 770: if, along the path of `iid_path_not_converge`, `V'(a_t)` converges, then
`a_t → ∞`. -/
theorem iid_path_diverges {x yt : ℕ → ℝ} (hx : ∀ t, M.xmin ≤ x t)
    (hrec : ∀ t, x (t + 1) = M.next (S.sav (x t)) (yt (t + 1))) {δ : ℝ}
    (hδ : 2 * δ < M.ymax - M.ymin) (hlow : ∃ᶠ t in atTop, yt (t + 1) ≤ M.ymin + δ)
    (hhigh : ∃ᶠ t in atTop, M.ymax - δ ≤ yt (t + 1)) {L : ℝ}
    (hL : Tendsto (fun t => S.dV (x t)) atTop (𝓝 L)) : Tendsto x atTop atTop := by
  have hanti := S.dV_strictAnti
  by_contra hnot
  rw [tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨K, hK⟩ := hnot
  set K2 := max K M.xmin + 1
  have hK2 : M.xmin < K2 := by simp only [K2]; linarith [le_max_right K M.xmin]
  set K3 := K2 + 1
  have hK3 : M.xmin < K3 := by simp only [K3]; linarith
  -- frequently `V'(x_t) ≥ V'(K2)`, so `L ≥ V'(K2) > V'(K3)`
  have hfreq : ∃ᶠ t in atTop, S.dV K2 ≤ S.dV (x t) := hK.mono fun t ht => by
    exact hanti.antitoneOn (Set.mem_Ici.2 (hx t)) (Set.mem_Ici.2 hK2.le)
      (by simp only [K2]; linarith [le_max_left K M.xmin])
  have hLK2 : S.dV K2 ≤ L := ge_of_tendsto_of_frequently hL hfreq
  have hK23 : S.dV K3 < S.dV K2 :=
    hanti (Set.mem_Ici.2 hK2.le) (Set.mem_Ici.2 hK3.le) (by simp only [K3]; linarith)
  have hLmax : L ≤ S.dV M.xmin := le_of_tendsto' hL fun t =>
    hanti.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hx t)) (hx t)
  -- intermediate value: `L = V'(z)` with `z ∈ [x_min, K3]`
  obtain ⟨z, hz, hzL⟩ := intermediate_value_Icc' hK3.le (S.dV_cont.mono Set.Icc_subset_Ici_self)
    ⟨by linarith, hLmax⟩
  -- then `x_t → z`
  have hconv : Tendsto x atTop (𝓝 z) := by
    refine tendsto_order.2 ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩
    · rcases lt_or_ge a' M.xmin with h | h
      · exact Eventually.of_forall fun t => h.trans_le (hx t)
      · have hd : L < S.dV a' := hzL ▸ hanti (Set.mem_Ici.2 h) (Set.mem_Ici.2 hz.1) ha'
        filter_upwards [hL.eventually (gt_mem_nhds hd)] with t ht
        by_contra hle
        push Not at hle
        have := hanti.antitoneOn (Set.mem_Ici.2 (hx t)) (Set.mem_Ici.2 h) hle
        linarith
    · have hb0 : M.xmin ≤ b' := hz.1.trans hb'.le
      have hd : S.dV b' < L := hzL ▸ hanti (Set.mem_Ici.2 hz.1) (Set.mem_Ici.2 hb0) hb'
      filter_upwards [hL.eventually (lt_mem_nhds hd)] with t ht
      by_contra hle
      push Not at hle
      have := hanti.antitoneOn (Set.mem_Ici.2 hb0) (Set.mem_Ici.2 (hx t)) hle
      linarith
  exact iid_path_not_converge S hx hrec hδ hlow hhigh z hconv

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Almost sure divergence of assets and consumption when `β(1 + r) = 1`

Ljungqvist and Sargent (LS), §17.5, pp. 769–771. On a probability space `(Ω, P)` with
i.i.d. income `y_t` of law `μ` (the model's law, supported in `[y_min, y_max]`), the optimal
asset path `a_t` (`iidPath`) is adapted to the income filtration `ℱ_t = σ(y₀, …, y_t)`
(`iidFiltration`, `iid_path_measurable`).

* `iid_setIntegral_step`, `iid_supermartingale` (LS, p. 769): with `β(1 + r) = 1`, `V'(a_t)` is
  a nonnegative supermartingale. The step `E[V'(a_{t+1}) | ℱ_t] ≤ V'(a_t)` is computed from the
  independence of `y_{t+1}` and `ℱ_t` (Fubini on the joint law) and the Euler inequality
  (17.5.2).
* `iid_marginal_converges`: by the supermartingale convergence theorem (LS, appendix, through
  `LS.Overview.overview_marginal_utility_converges`), `V'(a_t)` converges almost surely.
* `iid_frequently`: by the second Borel–Cantelli lemma, every income event of positive
  probability recurs infinitely often, almost surely.
* `iid_divergence` (LS, pp. 770–771; beyond the text's level of rigour): if income is
  non-degenerate in the sense that it falls within `δ` of `y_min`, and within `δ` of `y_max`,
  with positive probability (`2δ < y_max − y_min`; for LS's finite distribution, `δ = 0` and
  both extreme values have positive probability), then almost surely `a_t → ∞`, `c_t → ∞` and
  `V'(a_t) = u'(c_t) → 0`.
* `iid_canonical`: the canonical i.i.d. sequence (coordinates on `ℝ^ℕ` under the product
  measure) satisfies the probabilistic hypotheses.

The theorem holds for every borrowing limit `b` of Miao's model (`b < y_min / r`), so it also
gives LS Exercise 17.3(c) for every limit tighter than the natural one.
-/

open MeasureTheory Filter Topology ProbabilityTheory

namespace LS.SelfInsurance

open Miao.IncompleteMarkets

variable {M : SIModel} (S : M.Solution)
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The income filtration `ℱ_t = σ(y₀, …, y_t)`. -/
def iidFiltration (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) : Filtration ℕ mΩ :=
  Filtration.natural Y fun t => (hY t).stronglyMeasurable

theorem iid_income_adapted (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (t : ℕ) :
    Measurable[iidFiltration Y hY t] (Y t) :=
  (Filtration.stronglyAdapted_natural (fun t => (hY t).stronglyMeasurable) t).measurable

theorem iid_continuous_step :
    Continuous fun p : ℝ × ℝ => M.next (iidSavM S p.1) (iidClamp M p.2) := by
  have h : (fun p : ℝ × ℝ => M.next (iidSavM S p.1) (iidClamp M p.2)) =
      fun p => M.R * iidSavM S p.1 + iidClamp M p.2 - M.r * M.b := rfl
  rw [h]
  exact ((continuous_const.mul ((iid_continuous_savM S).comp continuous_fst)).add
    (iid_continuous_clamp.comp continuous_snd)).sub continuous_const

/-- The optimal asset path is adapted to the income filtration. -/
theorem iid_path_measurable (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (t : ℕ) :
    Measurable[iidFiltration Y hY t] (iidPath S Y t) := by
  induction t with
  | zero =>
    have hc : Continuous fun y => M.next 0 (iidClamp M y) :=
      (M.continuous_next_y 0).comp iid_continuous_clamp
    exact hc.measurable.comp (iid_income_adapted Y hY 0)
  | succ t ih =>
    have ih' : Measurable[iidFiltration Y hY (t + 1)] (iidPath S Y t) :=
      ih.mono ((iidFiltration Y hY).mono (Nat.le_succ t)) le_rfl
    exact (iid_continuous_step S).measurable.comp (ih'.prodMk (iid_income_adapted Y hY (t + 1)))

theorem iid_dVM_bounds (x : ℝ) : 0 ≤ iidDVM S x ∧ iidDVM S x ≤ S.dV M.xmin :=
  ⟨S.dV_nonneg (le_max_right _ _), S.dV_strictAnti.antitoneOn (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 (le_max_right _ _)) (le_max_right _ _)⟩

theorem iid_marginal_eq (Y : ℕ → Ω → ℝ) (t : ℕ) :
    (fun ω => S.dV (iidPath S Y t ω)) = fun ω => iidDVM S (iidPath S Y t ω) :=
  funext fun ω => (iid_dVM_eq S (iid_path_ge S Y t ω)).symm

/-- The clamp of a weight into `[0, 1]`. -/
def iidUnit (z : ℝ) : ℝ := max 0 (min 1 z)

theorem iid_unit_bounds (z : ℝ) : 0 ≤ iidUnit z ∧ iidUnit z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem iid_continuous_unit : Continuous iidUnit :=
  continuous_const.max (continuous_const.min continuous_id)

/-- A set integral over `s` as an integral weighted by the clamped indicator of `s`. -/
theorem iid_setIntegral_eq {s : Set Ω} (hs : MeasurableSet s) (f : Ω → ℝ) :
    ∫ ω in s, f ω ∂P = ∫ ω, iidUnit (s.indicator (fun _ => (1 : ℝ)) ω) * f ω ∂P := by
  rw [← integral_indicator hs]
  congr 1
  funext ω
  by_cases h : ω ∈ s
  · simp [h, iidUnit]
  · simp [h, iidUnit]

/-- LS, p. 769: **the supermartingale step.** With `β(1 + r) = 1`, i.i.d. income of the model's
law, and `s ∈ ℱ_t`, `∫_s V'(a_{t+1}) dP ≤ ∫_s V'(a_t) dP`. -/
theorem iid_setIntegral_step [IsProbabilityMeasure P] (hβR : M.β * M.R = 1)
    (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hlaw : ∀ t, P.map (Y t) = M.law) (t : ℕ) (s : Set Ω)
    (hs : MeasurableSet[iidFiltration Y hY t] s) :
    ∫ ω in s, S.dV (iidPath S Y (t + 1) ω) ∂P ≤ ∫ ω in s, S.dV (iidPath S Y t ω) ∂P := by
  set ℱ := iidFiltration Y hY
  have hXt := iid_path_measurable S Y hY t
  have hX0 : Measurable (iidPath S Y t) := hXt.mono (ℱ.le t) le_rfl
  have hs0 : MeasurableSet s := ℱ.le t s hs
  set ind : Ω → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hindm : Measurable[ℱ t] ind := measurable_const.indicator hs
  set W : Ω → ℝ × ℝ := fun ω => (iidPath S Y t ω, ind ω)
  have hW : Measurable[ℱ t] W := hXt.prodMk hindm
  have hW0 : Measurable W := hW.mono (ℱ.le t) le_rfl
  have hY' : Measurable (Y (t + 1)) := hY (t + 1)
  have hindep : IndepFun W (Y (t + 1)) P := by
    rw [IndepFun_iff_Indep]
    have h1 := hind.indep_comap_natural_of_lt (fun t => (hY t).stronglyMeasurable)
      (Nat.lt_succ_self t)
    exact indep_of_indep_of_le_left h1.symm hW.comap_le
  set φ : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    iidUnit p.1.2 * iidDVM S (M.next (iidSavM S p.1.1) (iidClamp M p.2))
  have hφc : Continuous φ :=
    (iid_continuous_unit.comp (continuous_snd.comp continuous_fst)).mul
      ((iid_continuous_dVM S).comp ((iid_continuous_step S).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have hφb : ∀ p, ‖φ p‖ ≤ S.dV M.xmin := fun p => by
    have h1 := iid_unit_bounds p.1.2
    have h2 := iid_dVM_bounds S (M.next (iidSavM S p.1.1) (iidClamp M p.2))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    nlinarith
  -- the left side as an integral of `φ(W, y_{t+1})`
  have hLHS : ∫ ω in s, S.dV (iidPath S Y (t + 1) ω) ∂P = ∫ ω, φ (W ω, Y (t + 1) ω) ∂P := by
    rw [iid_setIntegral_eq hs0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change iidUnit (ind ω) * S.dV (iidPath S Y (t + 1) ω) =
      iidUnit (ind ω) * iidDVM S (iidPath S Y (t + 1) ω)
    rw [iid_dVM_eq S (iid_path_ge S Y (t + 1) ω)]
  have hmap : P.map (fun ω => (W ω, Y (t + 1) ω)) = (P.map W).prod (P.map (Y (t + 1))) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW0.aemeasurable hY'.aemeasurable).1 hindep
  have hφint : Integrable φ ((P.map W).prod (P.map (Y (t + 1)))) :=
    Integrable.of_bound hφc.aestronglyMeasurable (S.dV M.xmin) (Eventually.of_forall hφb)
  have hcomp : ∫ ω, φ (W ω, Y (t + 1) ω) ∂P = ∫ w, ∫ y, φ (w, y) ∂M.law ∂(P.map W) := by
    rw [← integral_map (hW0.prodMk hY').aemeasurable hφc.aestronglyMeasurable, hmap,
      integral_prod φ hφint, hlaw (t + 1)]
  have hinner : ∀ w : ℝ × ℝ, ∫ y, φ (w, y) ∂M.law = iidUnit w.2 * S.D (iidSavM S w.1) := by
    intro w
    simp only [φ]
    rw [integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [M.supp] with y hy
    rw [iid_clamp_eq hy, iid_dVM_eq S (M.next_ge (iid_savM_nonneg S _) hy.1)]
  have hDc : Continuous fun x => S.D (iidSavM S x) :=
    S.D_continuousOn.comp_continuous (iid_continuous_savM S)
      fun x => Set.mem_Ici.2 (iid_savM_nonneg S x)
  have hψ : Continuous fun w : ℝ × ℝ => iidUnit w.2 * S.D (iidSavM S w.1) :=
    (iid_continuous_unit.comp continuous_snd).mul (hDc.comp continuous_fst)
  have hback : ∫ w, iidUnit w.2 * S.D (iidSavM S w.1) ∂(P.map W) =
      ∫ ω, iidUnit (ind ω) * S.D (iidSavM S (iidPath S Y t ω)) ∂P :=
    integral_map hW0.aemeasurable hψ.aestronglyMeasurable
  have hRHS : ∫ ω in s, S.dV (iidPath S Y t ω) ∂P =
      ∫ ω, iidUnit (ind ω) * iidDVM S (iidPath S Y t ω) ∂P := by
    rw [iid_setIntegral_eq hs0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change iidUnit (ind ω) * S.dV (iidPath S Y t ω) = iidUnit (ind ω) * iidDVM S (iidPath S Y t ω)
    rw [iid_dVM_eq S (iid_path_ge S Y t ω)]
  rw [hLHS, hcomp, integral_congr_ae (Eventually.of_forall hinner), hback, hRHS]
  have hDb : ∀ x, ‖S.D (iidSavM S x)‖ ≤ S.dV M.xmin := fun x => by
    have h0 := iid_savM_nonneg S x
    rw [Real.norm_eq_abs, abs_of_nonneg (S.D_nonneg h0)]
    exact S.D_le h0
  refine integral_mono ?_ ?_ fun ω => ?_
  · refine Integrable.of_bound ((iid_continuous_unit.measurable.comp
      (hindm.mono (ℱ.le t) le_rfl)).mul (hDc.measurable.comp hX0)).aestronglyMeasurable
      (S.dV M.xmin) (Eventually.of_forall fun ω => ?_)
    have h1 := iid_unit_bounds (ind ω)
    rw [norm_mul, Real.norm_of_nonneg h1.1]
    have := hDb (iidPath S Y t ω)
    nlinarith [norm_nonneg (S.D (iidSavM S (iidPath S Y t ω)))]
  · refine Integrable.of_bound ((iid_continuous_unit.measurable.comp
      (hindm.mono (ℱ.le t) le_rfl)).mul
        ((iid_continuous_dVM S).measurable.comp hX0)).aestronglyMeasurable
      (S.dV M.xmin) (Eventually.of_forall fun ω => ?_)
    have h1 := iid_unit_bounds (ind ω)
    have h2 := iid_dVM_bounds S (iidPath S Y t ω)
    rw [norm_mul, Real.norm_of_nonneg h1.1, Real.norm_of_nonneg h2.1]
    nlinarith
  · have hx := iid_path_ge S Y t ω
    have h1 := iid_unit_bounds (ind ω)
    refine mul_le_mul_of_nonneg_left ?_ h1.1
    rw [iid_savM_eq S hx, iid_dVM_eq S hx]
    exact iid_supermartingale_step S hβR hx

/-- LS, p. 769: with `β(1 + r) = 1`, `V'(a_t)` is a supermartingale with respect to the income
filtration. -/
theorem iid_supermartingale [IsProbabilityMeasure P] (hβR : M.β * M.R = 1)
    (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hlaw : ∀ t, P.map (Y t) = M.law) :
    Supermartingale (fun t ω => S.dV (iidPath S Y t ω)) (iidFiltration Y hY) P := by
  refine supermartingale_of_setIntegral_succ_le (fun t => ?_) (fun t => ?_)
    (fun t s hs => iid_setIntegral_step S hβR Y hY hind hlaw t s hs)
  · rw [iid_marginal_eq S Y t]
    exact ((iid_continuous_dVM S).measurable.comp
      (iid_path_measurable S Y hY t)).stronglyMeasurable
  · rw [iid_marginal_eq S Y t]
    refine Integrable.of_bound ((iid_continuous_dVM S).measurable.comp
      ((iid_path_measurable S Y hY t).mono ((iidFiltration Y hY).le t) le_rfl)
      ).aestronglyMeasurable (S.dV M.xmin) (Eventually.of_forall fun ω => ?_)
    have h := iid_dVM_bounds S (iidPath S Y t ω)
    rw [Real.norm_of_nonneg h.1]
    exact h.2

/-- LS, p. 769: by the supermartingale convergence theorem, `V'(a_t)` converges almost surely. -/
theorem iid_marginal_converges [IsProbabilityMeasure P] (hβR : M.β * M.R = 1)
    (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hlaw : ∀ t, P.map (Y t) = M.law) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun t => S.dV (iidPath S Y t ω)) atTop (𝓝 L) :=
  LS.Overview.overview_marginal_utility_converges _ (iid_supermartingale S hβR Y hY hind hlaw)
    fun t ω => S.dV_nonneg (iid_path_ge S Y t ω)

/-- The second Borel–Cantelli lemma for i.i.d. income: an event `{y ∈ B}` of positive probability
occurs infinitely often, almost surely. -/
theorem iid_frequently [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun Y P) (hlaw : ∀ t, P.map (Y t) = M.law) {B : Set ℝ}
    (hB : MeasurableSet B) (hpos : 0 < M.law B) :
    ∀ᵐ ω ∂P, ∃ᶠ t in atTop, Y (t + 1) ω ∈ B := by
  set s : ℕ → Set Ω := fun n => Y (n + 1) ⁻¹' B
  have hsm : ∀ n, MeasurableSet (s n) := fun n => hY (n + 1) hB
  have hsi : iIndepSet s P := by
    rw [iIndepSet_iff_iIndep]
    refine iIndep_of_iIndep_of_le (m₂ := fun n => MeasurableSpace.comap (Y (n + 1)) inferInstance)
      ?_ fun n => ?_
    · exact (iIndepFun_iff_iIndep _ _ _).1 (hind.precomp Nat.succ_injective)
    · refine MeasurableSpace.generateFrom_le fun u hu => ?_
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact ⟨B, hB, rfl⟩
  have hmeas : ∀ n, P (s n) = M.law B := fun n => by
    rw [← hlaw (n + 1), Measure.map_apply (hY (n + 1)) hB]
  have hsum : ∑' n, P (s n) = ⊤ := by
    simp only [hmeas]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have h1 := measure_limsup_eq_one hsm hsi hsum
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    have hc : P (limsup s atTop)ᶜ = 0 := by
      rw [measure_compl (MeasurableSet.measurableSet_limsup hsm) (measure_ne_top _ _), h1,
        measure_univ, tsub_self]
    exact ae_iff.2 hc
  filter_upwards [hae] with ω hω
  exact Filter.mem_limsup_iff_frequently_mem.1 hω

/-- **Divergence of assets and consumption** (LS, §17.5, pp. 770–771). With `β(1 + r) = 1`,
i.i.d. income of the model's law, and income non-degenerate (`P(y ≤ y_min + δ) > 0` and
`P(y ≥ y_max − δ) > 0` for some `δ ≥ 0` with `2δ < y_max − y_min`), almost surely
`a_t → ∞`, `c_t → ∞`, and `V'(a_t) = u'(c_t) → 0`. -/
theorem iid_divergence [IsProbabilityMeasure P] (hβR : M.β * M.R = 1)
    (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hlaw : ∀ t, P.map (Y t) = M.law) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ < M.ymax - M.ymin)
    (hlow : 0 < M.law (Set.Iic (M.ymin + δ))) (hhigh : 0 < M.law (Set.Ici (M.ymax - δ))) :
    ∀ᵐ ω ∂P, Tendsto (fun t => iidPath S Y t ω) atTop atTop ∧
      Tendsto (fun t => S.cons (iidPath S Y t ω)) atTop atTop ∧
      Tendsto (fun t => S.dV (iidPath S Y t ω)) atTop (𝓝 0) := by
  filter_upwards [iid_marginal_converges S hβR Y hY hind hlaw,
    iid_frequently Y hY hind hlaw measurableSet_Iic hlow,
    iid_frequently Y hY hind hlaw measurableSet_Ici hhigh] with ω hL hlo hhi
  obtain ⟨L, hL⟩ := hL
  have hlow' : ∃ᶠ t in atTop, iidClamp M (Y (t + 1) ω) ≤ M.ymin + δ :=
    hlo.mono fun t ht => max_le (by linarith) ((min_le_right _ _).trans ht)
  have hhigh' : ∃ᶠ t in atTop, M.ymax - δ ≤ iidClamp M (Y (t + 1) ω) :=
    hhi.mono fun t ht => le_max_of_le_right (le_min (by linarith) ht)
  have hx := iid_path_diverges S (x := fun t => iidPath S Y t ω)
    (yt := fun t => iidClamp M (Y t ω)) (fun t => iid_path_ge S Y t ω)
    (fun t => iid_path_succ S Y t ω) hδ hlow' hhigh' hL
  have hc := (iid_cons_tendsto S hβR).comp hx
  refine ⟨hx, hc, ?_⟩
  refine (M.inada_top.comp hc).congr fun t => ?_
  simp only [Function.comp_apply]
  rw [S.envelope _ (iid_path_ge S Y t ω), SIModel.Solution.cons_eq]

/-- The hypotheses of `iid_divergence` on the income process are satisfiable: the coordinates of
`ℝ^ℕ` under the product of copies of the model's law are measurable, independent, and have the
model's law. -/
theorem iid_canonical :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => M.law
    (∀ t, Measurable fun ω : ℕ → ℝ => ω t) ∧ iIndepFun (fun t (ω : ℕ → ℝ) => ω t) P ∧
      ∀ t, P.map (fun ω : ℕ → ℝ => ω t) = M.law := by
  intro P
  exact ⟨fun t => measurable_pi_apply t,
    iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id,
    fun t => Measure.infinitePi_map_eval _ t⟩

end LS.SelfInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 17.1–17.5

Ljungqvist and Sargent (LS), Chapter 17 exercises, pp. 779–783.

* **Exercise 17.1** (`y_t = λ^t`, `β(1 + r) = 1`). Part I (no borrowing): for `λ < 1` constant
  consumption `(1 − β)/(1 − βλ)` with debt `b_t = (λ^t − 1)/(1 − βλ) ≤ 0` is optimal
  (`exercise_17_1_a`); for `1 < λ < 1/β` consumption equals income and `b_t = 0`
  (`exercise_17_1_b`). Part II (natural limits): `b̄_t = λ^t/(1 − βλ)` (`exercise_17_1_c`); for
  either `λ` the constant `(1 − β)/(1 − βλ)` is optimal with `b_t = (λ^t − 1)/(1 − βλ) ≤ b̄_t`
  (`exercise_17_1_de`, `exercise_17_1_de_optimal`).
* **Exercise 17.2** (log utility, two random dates). With `y₁` known from `t = 1` on, the
  continuation plan is constant, `c_t = y₁ + rs` (`exercise_17_2_tail`), so the date-0 problem
  is `max_s log(y₀ − s) + (1/r) E log(y₁ + rs)`. For `y₀ = 2` the saving is the positive root of
  `r(r + 1)s² + (r + 2 − π)s − 2(1 − π) = 0` (`exercise_17_2_b`); for `y₀ = 1` the constraint
  binds, `s = 0` (`exercise_17_2_c`); the limit distribution of `u'(c_t)` is non-degenerate
  (`exercise_17_2_d`), because income is not "sufficiently stochastic": `x_t` is constant from
  `t = 1` on (`exercise_17_2_e`). Part (a) (the tree) is a drawing.
* **Exercise 17.3**: the natural debt limit `(1 + r)⁻¹ b_{t+1} ≤ y₁/r` (`exercise_17_3_a`), its
  asset form (`exercise_17_3_b`), and divergence (`exercise_17_3_c`, for every debt limit
  tighter than the natural one). Part (d) is open-ended and not formalised.
* **Exercise 17.4** (quadratic utility, negatively correlated random walks). Aggregate endowment
  is constant (`exercise_17_4_endowment`); the equal-weight Pareto allocation splits it equally
  (`exercise_17_4_b`); expected endowments are constant, so the complete-markets budget holds at
  constant consumption (`exercise_17_4_c`); with incomplete markets the no-trade guess is
  verified with `R_t = β⁻¹`, `b_{it} = 0`: each household's Euler equation holds
  (`exercise_17_4_d`, from `E_t ε_{t+1} = 0`, `exercise_17_4_d_increment`).
* **Exercise 17.5** (CRRA, lognormal growth, `μ = γσ²/2`): `E(y_{t+1}/y_t)^{−γ} = 1`
  (`exercise_17_5_a`), so `b_{t+1} = 0`, `c_t = y_t` satisfies the Euler equation and the budget
  (`exercise_17_5_a_euler`): there is no precautionary saving (part c). Part (b) is discussion.

**Departures.** Exercise 17.2 is solved by reducing to the date-0 saving choice with optimal
continuation; the optimality of the constant continuation is proved among positive plans (log
utility). In Exercise 17.4(d) "verify" is the Euler equation, budget, and bond-market clearing;
Exercise 17.3(c) is proved for every borrowing limit strictly tighter than the natural one
(Miao's model needs `b < y₁/r`).
-/

open Filter Topology MeasureTheory ProbabilityTheory

namespace LS.SelfInsurance

/-! ### Exercise 17.1 -/

theorem ex17_1_sav_a {β lam : ℝ} (hβ : 0 < β) (hbl : β * lam < 1) (t : ℕ) :
    nbSav β 1 (fun t => lam ^ t) (fun _ => (1 - β) / (1 - β * lam)) t =
      β * (1 - lam ^ (t + 1)) / (1 - β * lam) := by
  have h1 : 1 - β * lam ≠ 0 := by linarith
  have hb : β ≠ 0 := hβ.ne'
  induction t with
  | zero => simp only [nbSav]; field_simp; ring
  | succ t ih =>
    rw [nb_sav_succ, ih]
    field_simp
    ring

/-- LS, Exercise 17.1(a), p. 780: with the no-borrowing constraint and `0 < λ < 1`, constant
consumption `(1 − β)/(1 − βλ)` is optimal, and debt is `b_t = (λ^t − 1)/(1 − βλ) ≤ 0` (the
constraint never binds). -/
theorem exercise_17_1_a (u du : ℝ → ℝ)
    (htan : ∀ c, 0 < c → ∀ x, 0 ≤ x → u x ≤ u c + du c * (x - c))
    (hdu : StrictAntiOn du (Set.Ioi 0)) (hdu0 : ∀ c, 0 < c → 0 < du c) {β lam : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hl0 : 0 < lam) (hl1 : lam < 1) :
    nbOptimal β 1 (fun t => lam ^ t) u (fun _ => (1 - β) / (1 - β * lam)) ∧
      ∀ t, lam ^ t - nbAssets β 1 (fun t => lam ^ t) (fun _ => (1 - β) / (1 - β * lam)) t =
        (lam ^ t - 1) / (1 - β * lam) ∧ (lam ^ t - 1) / (1 - β * lam) ≤ 0 := by
  have hbl : β * lam < 1 := by nlinarith
  have h1 : 0 < 1 - β * lam := by linarith
  have hsav := ex17_1_sav_a hβ hbl
  have hpl : ∀ t, lam ^ t ≤ 1 := fun t => pow_le_one₀ hl0.le hl1.le
  have hs0 : ∀ t, 0 ≤ β * (1 - lam ^ (t + 1)) / (1 - β * lam) := fun t =>
    div_nonneg (mul_nonneg hβ.le (by linarith [hpl (t + 1)])) h1.le
  have hc : 0 < (1 - β) / (1 - β * lam) := div_pos (by linarith) h1
  refine ⟨nb_sufficiency_tan u du htan hdu hdu0 hβ (fun t => ⟨hc.le, by rw [hsav]; exact hs0 t⟩)
    (fun _ => hc) (fun _ => le_rfl) (fun t h => absurd h (lt_irrefl _)) ?_, fun t => ⟨?_, ?_⟩⟩
  · have hlim : Tendsto (fun t : ℕ => β ^ t * (β / (1 - β * lam))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (β / (1 - β * lam))
      rwa [zero_mul] at this
    refine squeeze_zero (fun t => by rw [hsav]; exact mul_nonneg (pow_pos hβ t).le (hs0 t))
      (fun t => ?_) hlim
    rw [hsav]
    have hle : β * (1 - lam ^ (t + 1)) / (1 - β * lam) ≤ β / (1 - β * lam) :=
      div_le_div_of_nonneg_right (by nlinarith [pow_pos hl0 (t + 1)]) h1.le
    have := mul_le_mul_of_nonneg_left hle (pow_pos hβ t).le
    linarith
  · simp only [nbAssets, hsav]
    field_simp
    ring
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hpl t]) h1.le

/-- LS, Exercise 17.1(b), p. 780: with the no-borrowing constraint and `1 < λ < 1/β`, the
consumer consumes his income, `c_t = λ^t`, holds no assets (`b_{t+1} = 0`), and this is
optimal. -/
theorem exercise_17_1_b (u du : ℝ → ℝ)
    (htan : ∀ c, 0 < c → ∀ x, 0 ≤ x → u x ≤ u c + du c * (x - c))
    (hdu : StrictAntiOn du (Set.Ioi 0)) (hdu0 : ∀ c, 0 < c → 0 < du c) {β lam : ℝ}
    (hβ : 0 < β) (hl1 : 1 < lam) :
    nbOptimal β 1 (fun t => lam ^ t) u (fun t => lam ^ t) ∧
      ∀ t, nbSav β 1 (fun t => lam ^ t) (fun t => lam ^ t) t = 0 := by
  have hsav : ∀ t, nbSav β 1 (fun t => lam ^ t) (fun t => lam ^ t) t = 0 := fun t => by
    induction t with
    | zero => simp [nbSav]
    | succ t ih => rw [nb_sav_succ, ih]; ring
  refine ⟨nb_sufficiency_tan u du htan hdu hdu0 hβ (fun t => ⟨(pow_pos (by linarith) t).le,
    (hsav t).ge⟩) (fun t => pow_pos (by linarith) t)
    (fun t => pow_le_pow_right₀ hl1.le (Nat.le_succ t)) (fun t _ => hsav t) ?_, hsav⟩
  simp only [hsav, mul_zero]
  exact tendsto_const_nhds

/-- LS, Exercise 17.1(c), p. 780: the natural borrowing limits are `b̄_t = λ^t/(1 − βλ)`. -/
theorem exercise_17_1_c {β lam : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hbl : β * lam < 1) (t : ℕ) :
    nlDebtLimit β (fun t => lam ^ t) t = lam ^ t / (1 - β * lam) := by
  unfold nlDebtLimit
  have : ∀ j : ℕ, β ^ j * lam ^ (t + j) = lam ^ t * (β * lam) ^ j := fun j => by
    rw [pow_add, mul_pow]; ring
  rw [tsum_congr this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hbl]
  field_simp

/-- LS, Exercise 17.1(d)–(e), p. 780: under the natural limits, for either `λ < 1` or
`1 < λ < 1/β`, the constant consumption level is `(1 − β)/(1 − βλ)`, the debt
`b_t = (λ^t − 1)/(1 − βλ)` (with `b₀ = 0`) satisfies the budget with equality and stays below
the natural limit. -/
theorem exercise_17_1_de {β lam : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hbl : β * lam < 1) :
    nlConstCons β (fun t => lam ^ t) = (1 - β) / (1 - β * lam) ∧
      (lam ^ 0 - 1) / (1 - β * lam) = 0 ∧
      (∀ t, (1 - β) / (1 - β * lam) + (lam ^ t - 1) / (1 - β * lam) =
        β * ((lam ^ (t + 1) - 1) / (1 - β * lam)) + lam ^ t) ∧
      ∀ t, (lam ^ t - 1) / (1 - β * lam) ≤ nlDebtLimit β (fun t => lam ^ t) t := by
  have h1 : 0 < 1 - β * lam := by linarith
  refine ⟨?_, by simp, fun t => ?_, fun t => ?_⟩
  · unfold nlConstCons
    have := exercise_17_1_c hβ hl0 hbl 0
    unfold nlDebtLimit at this
    simp only [zero_add, pow_zero, one_div] at this
    rw [this]; ring
  · field_simp; ring
  · rw [exercise_17_1_c hβ hl0 hbl t]
    exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- LS, Exercise 17.1(d)–(e), p. 780: the constant plan is optimal among all plans `c' ≥ 0`
satisfying the present-value budget, for any utility with a supergradient at the constant
level. -/
theorem exercise_17_1_de_optimal (u : ℝ → ℝ) {m β lam : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (c' : ℕ → ℝ)
    (htan : ∀ x, 0 ≤ x → u x ≤ u ((1 - β) / (1 - β * lam)) + m * (x - (1 - β) / (1 - β * lam)))
    (hm : 0 ≤ m) (hl0 : 0 < lam) (hbl : β * lam < 1) (hc' : ∀ t, 0 ≤ c' t)
    (hcs : Summable fun t => β ^ t * c' t) (hus : Summable fun t => β ^ t * u (c' t))
    (hpv : ∑' t, β ^ t * c' t ≤ ∑' t, β ^ t * lam ^ t) :
    ∑' t, β ^ t * u (c' t) ≤ u ((1 - β) / (1 - β * lam)) / (1 - β) := by
  have hc := (exercise_17_1_de hβ hl0 hbl).1
  rw [← hc] at htan ⊢
  have h := nl_constant_optimal_tan u hβ.le hβ1 (fun t => lam ^ t) c' htan hm hc' hcs hus hpv
  rw [← h.2]
  exact h.1

/-! ### Exercise 17.2 -/

/-- LS, Exercise 17.2, p. 780: from date `1` on income is constant at `y₁`; with assets
`a₁ = (1 + r)s + y₁` the constant plan `c = y₁ + rs` keeps savings at `s` forever and is
optimal (log utility, among positive plans). -/
theorem exercise_17_2_tail {β y1 s : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hy1 : 0 < y1) (hs : 0 ≤ s) :
    (∀ t, nbSav β (β⁻¹ * s + y1) (fun _ => y1) (fun _ => y1 + (β⁻¹ - 1) * s) t = s) ∧
      ∀ c', nbFeasible β (β⁻¹ * s + y1) (fun _ => y1) c' → (∀ t, 0 < c' t) →
        ¬ nbImproves β Real.log (fun _ => y1 + (β⁻¹ - 1) * s) c' := by
  have hsav : ∀ t, nbSav β (β⁻¹ * s + y1) (fun _ => y1) (fun _ => y1 + (β⁻¹ - 1) * s) t = s :=
    fun t => by
      induction t with
      | zero => simp only [nbSav]; ring
      | succ t ih => rw [nb_sav_succ, ih]; ring
  have hβi : 1 < β⁻¹ := one_lt_inv_iff₀.2 ⟨hβ, hβ1⟩
  have hc : 0 < y1 + (β⁻¹ - 1) * s := by nlinarith
  refine ⟨hsav, fun c' hfeas' hpos => ?_⟩
  refine nb_no_improve hβ (fun t => ⟨hc.le, by rw [hsav]; exact hs⟩) Real.log
    (fun _ => (y1 + (β⁻¹ - 1) * s)⁻¹) (fun _ => (inv_pos.2 hc).le) (fun _ => le_rfl)
    (fun t h => absurd h (lt_irrefl _)) ?_ c' hfeas' (fun t => ?_)
  · simp only [hsav]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const s |>.congr
      (fun t => rfl) |> fun h => by simpa using h
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (hpos t) hc)
    rw [Real.log_div (hpos t).ne' hc.ne'] at h1
    have : c' t / (y1 + (β⁻¹ - 1) * s) - 1 = (y1 + (β⁻¹ - 1) * s)⁻¹ *
        (c' t - (y1 + (β⁻¹ - 1) * s)) := by rw [div_sub_one hc.ne', div_eq_inv_mul]
    linarith

/-- The date-0 objective of Exercise 17.2 given income `y₀` and saving `s`:
`log(y₀ − s) + (1/r)[π log(2 + rs) + (1 − π) log(1 + rs)]` (`β/(1 − β) = 1/r`). -/
noncomputable def ex17_2_F (r p y0 s : ℝ) : ℝ :=
  Real.log (y0 - s) + r⁻¹ * (p * Real.log (2 + r * s) + (1 - p) * Real.log (1 + r * s))

theorem ex17_2_log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a ≤ Real.log b + (a - b) / b := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have : a / b - 1 = (a - b) / b := by field_simp
  linarith

/-- The concavity bound: `F(s) ≤ F(s*) + (s − s*)F'(s*)` with
`F'(s*) = −1/(y₀ − s*) + π/(2 + rs*) + (1 − π)/(1 + rs*)`. -/
theorem ex17_2_F_le {r p y0 s s0 : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (hs0 : 0 ≤ s0) (hy : s < y0) (hy0 : s0 < y0) :
    ex17_2_F r p y0 s ≤ ex17_2_F r p y0 s0 +
      (s - s0) * (-(1 / (y0 - s0)) + p / (2 + r * s0) + (1 - p) / (1 + r * s0)) := by
  have h1 := ex17_2_log_tangent (a := y0 - s) (b := y0 - s0) (by linarith) (by linarith)
  have h2 := ex17_2_log_tangent (a := 2 + r * s) (b := 2 + r * s0) (by positivity) (by positivity)
  have h3 := ex17_2_log_tangent (a := 1 + r * s) (b := 1 + r * s0) (by positivity) (by positivity)
  have hb2 : 0 < 2 + r * s0 := by positivity
  have hb3 : 0 < 1 + r * s0 := by positivity
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have e2 : r⁻¹ * (p * Real.log (2 + r * s)) ≤
      r⁻¹ * (p * (Real.log (2 + r * s0) + (2 + r * s - (2 + r * s0)) / (2 + r * s0))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hp0) hri.le
  have e3 : r⁻¹ * ((1 - p) * Real.log (1 + r * s)) ≤
      r⁻¹ * ((1 - p) * (Real.log (1 + r * s0) + (1 + r * s - (1 + r * s0)) / (1 + r * s0))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by linarith)) hri.le
  have key : r⁻¹ * (p * ((2 + r * s - (2 + r * s0)) / (2 + r * s0))) +
      r⁻¹ * ((1 - p) * ((1 + r * s - (1 + r * s0)) / (1 + r * s0))) +
      (y0 - s - (y0 - s0)) / (y0 - s0) =
      (s - s0) * (-(1 / (y0 - s0)) + p / (2 + r * s0) + (1 - p) / (1 + r * s0)) := by
    have : y0 - s0 ≠ 0 := by linarith
    field_simp
    ring
  unfold ex17_2_F
  nlinarith [key, e2, e3, h1]

/-- LS, Exercise 17.2(b), p. 780: with `y₀ = 2` the optimal saving is
`s* = (−B + √(B² + 4AC))/(2A)`, `A = r(r + 1)`, `B = r + 2 − π`, `C = 2(1 − π)`, the positive
root of `As² + Bs − C = 0`; `0 < s* < 2`, the Euler equation
`1/(2 − s*) = π/(2 + rs*) + (1 − π)/(1 + rs*)` holds, and `s*` maximises the date-0 objective
over `[0, 2)`. Consumption is `c₀ = 2 − s*` and `c_t = y₁ + rs*` for `t ≥ 1`. -/
theorem exercise_17_2_b {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    let A := r * (r + 1)
    let B := r + 2 - p
    let C := 2 * (1 - p)
    let s := (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
    0 < s ∧ s < 2 ∧ 1 / (2 - s) = p / (2 + r * s) + (1 - p) / (1 + r * s) ∧
      ∀ s' ∈ Set.Ico (0 : ℝ) 2, ex17_2_F r p 2 s' ≤ ex17_2_F r p 2 s := by
  intro A B C s
  have hA : 0 < A := by positivity
  have hB : 0 < B := by simp only [B]; linarith
  have hC : 0 < C := by simp only [C]; linarith
  have hD : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  have hsq := Real.sq_sqrt hD
  have hsqrt0 := Real.sqrt_nonneg (B ^ 2 + 4 * A * C)
  have hgt : B < Real.sqrt (B ^ 2 + 4 * A * C) :=
    (Real.lt_sqrt hB.le).2 (by nlinarith [mul_pos hA hC])
  have hroot : A * s ^ 2 + B * s - C = 0 := by
    have e : A * s ^ 2 + B * s - C =
        (Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 - B ^ 2 - 4 * A * C) / (4 * A) := by
      simp only [s]
      field_simp
      ring
    rw [e, hsq]
    ring
  have hs0 : 0 < s := div_pos (by linarith) (by positivity)
  have hs2 : s < 2 := by
    have hq2 : 0 < A * 2 ^ 2 + B * 2 - C := by simp only [A, B, C]; nlinarith
    by_contra hge
    push Not at hge
    nlinarith
  have hb2 : 0 < 2 + r * s := by positivity
  have hb3 : 0 < 1 + r * s := by positivity
  have heul : 1 / (2 - s) = p / (2 + r * s) + (1 - p) / (1 + r * s) := by
    have h2s : 2 - s ≠ 0 := by linarith
    rw [div_add_div _ _ hb2.ne' hb3.ne', div_eq_div_iff h2s (by positivity)]
    simp only [A, B, C] at hroot
    nlinarith [hroot]
  refine ⟨hs0, hs2, heul, fun s' hs' => ?_⟩
  have h := ex17_2_F_le hr hp0.le hp1.le hs'.1 hs0.le hs'.2 hs2
  have hz : -(1 / (2 - s)) + p / (2 + r * s) + (1 - p) / (1 + r * s) = 0 := by
    rw [heul]; ring
  rw [hz, mul_zero, add_zero] at h
  exact h

/-- LS, Exercise 17.2(c), p. 780: with `y₀ = 1` the no-borrowing constraint binds: `s = 0`
maximises the date-0 objective over `[0, 1)`, so `c₀ = 1` and `c_t = y₁` for `t ≥ 1`. -/
theorem exercise_17_2_c {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, ex17_2_F r p 1 s ≤ ex17_2_F r p 1 0 := by
  intro s hs
  have h := ex17_2_F_le hr hp0.le hp1.le hs.1 le_rfl hs.2 one_pos
  have hz : -(1 / (1 - 0)) + p / (2 + r * 0) + (1 - p) / (1 + r * 0) = -(p / 2) := by ring
  rw [hz] at h
  nlinarith [hs.1]

/-- LS, Exercise 17.2(d), p. 781: for `t ≥ 1`, `u'(c_t) = 1/(y₁ + rs)` takes the two distinct
positive values `1/(2 + rs)` (probability `π`) and `1/(1 + rs)` (probability `1 − π`): the
limiting distribution of marginal utility is non-degenerate (with `s = s*` if `y₀ = 2`, `s = 0`
if `y₀ = 1`). -/
theorem exercise_17_2_d {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    0 < (2 + r * s)⁻¹ ∧ 0 < (1 + r * s)⁻¹ ∧ (2 + r * s)⁻¹ ≠ (1 + r * s)⁻¹ := by
  have h2 : 0 < 2 + r * s := by positivity
  have h1 : 0 < 1 + r * s := by positivity
  refine ⟨inv_pos.2 h2, inv_pos.2 h1, fun h => ?_⟩
  have := inv_injective h
  linarith

/-- LS, Exercise 17.2(e), p. 781: from `t = 1` on income is constant, so the annuity value
`x_t = y₁` is known: Chamberlain–Wilson's condition `P(α ≤ x_t ≤ α + ε | I_t) < 1 − ε` fails
(the probability is `1` for `α = y₁`), which is why marginal utility need not converge to `0`. -/
theorem exercise_17_2_e {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y1 : ℝ) (t : ℕ) :
    nbAnnuity β (fun _ => y1) t = y1 := by
  unfold nbAnnuity nlDebtLimit
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  have : 1 - β ≠ 0 := by linarith
  field_simp

/-! ### Exercise 17.3 -/

/-- LS, Exercise 17.3(a), p. 781: if income can be `y₁` at every future date, a debt that can be
repaid almost surely (with `c ≥ 0` and `β^n b_{t+1+n} → 0` along that path) satisfies
`b_{t+1} ≤ y₁/(1 − β)`, i.e. `(1 + r)⁻¹ b_{t+1} ≤ y₁/r`. -/
theorem exercise_17_3_a {β r y1 : ℝ} (hr : 0 < r) (hβr : β * (1 + r) = 1) (hy1 : 0 ≤ y1)
    (b c : ℕ → ℝ) (t : ℕ) (hc : ∀ j, 0 ≤ c (t + 1 + j))
    (hbud : ∀ j, c (t + 1 + j) + b (t + 1 + j) ≤ β * b (t + 1 + j + 1) + y1)
    (htv : Tendsto (fun n => β ^ n * b (t + 1 + n)) atTop (𝓝 0)) :
    b (t + 1) ≤ y1 / (1 - β) ∧ β * b (t + 1) ≤ y1 / r := by
  have hβ : β = (1 + r)⁻¹ := eq_inv_of_mul_eq_one_left hβr
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β < 1 := by rw [hβ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have h := nl_debt_le_limit hβ0.le hβ1 (y := fun _ => y1) (fun _ => hy1) (fun _ => le_rfl)
    b c (t + 1) hc hbud htv
  have hD : nlDebtLimit β (fun _ => y1) (t + 1) = y1 / (1 - β) := by
    unfold nlDebtLimit
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1]
    ring
  rw [hD] at h
  refine ⟨h, ?_⟩
  have e : β * (y1 / (1 - β)) = y1 / r := by
    have hR : 1 + r ≠ 0 := by linarith
    have h1b : 1 - β = r * β := by rw [hβ]; field_simp; ring
    rw [h1b]
    field_simp
  have := mul_le_mul_of_nonneg_left h hβ0.le
  linarith

/-- LS, Exercise 17.3(b), p. 781: with `a_{t+1} = −b_{t+1} + y_{t+1}`, the natural debt limit
`(1 + r)⁻¹ b_{t+1} ≤ y₁/r` is `a_{t+1} − y_{t+1} ≥ −(1 + r)y₁/r`. -/
theorem exercise_17_3_b {r y1 b a y : ℝ} (hr : 0 < r) (ha : a = -b + y) :
    (1 + r)⁻¹ * b ≤ y1 / r ↔ -((1 + r) * y1 / r) ≤ a - y := by
  have hR : 0 < 1 + r := by linarith
  rw [ha, inv_mul_le_iff₀ hR, mul_div_assoc]
  constructor <;> intro h <;> linarith

open Miao.IncompleteMarkets in
/-- LS, Exercise 17.3(c), p. 781: under a debt limit `b` (assets `≥ −b`, Miao's model, any
`b < y₁/r`, arbitrarily close to the natural limit) and non-degenerate i.i.d. income, optimal
consumption diverges to `+∞` almost surely. -/
theorem exercise_17_3_c {M : SIModel} (S : M.Solution) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hβR : M.β * M.R = 1) (Y : ℕ → Ω → ℝ)
    (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P) (hlaw : ∀ t, P.map (Y t) = M.law)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ < M.ymax - M.ymin)
    (hlow : 0 < M.law (Set.Iic (M.ymin + δ))) (hhigh : 0 < M.law (Set.Ici (M.ymax - δ))) :
    ∀ᵐ ω ∂P, Tendsto (fun t => S.cons (iidPath S Y t ω)) atTop atTop := by
  filter_upwards [iid_divergence S hβR Y hY hind hlaw hδ0 hδ hlow hhigh] with ω h
  exact h.2.1

/-! ### Exercise 17.4 -/

/-- LS, Exercise 17.4, (2)–(3), p. 781: with `y₁,t+1 = y₁t + σε_{t+1}`,
`y₂,t+1 = y₂t − σε_{t+1}` and `y₁₀ = y₂₀`, the aggregate endowment is constant,
`y₁t + y₂t = 2y₁₀`. -/
theorem exercise_17_4_endowment {Ω : Type*} (y₁ y₂ ε : ℕ → Ω → ℝ) (σ : ℝ)
    (h1 : ∀ t ω, y₁ (t + 1) ω = y₁ t ω + σ * ε (t + 1) ω)
    (h2 : ∀ t ω, y₂ (t + 1) ω = y₂ t ω - σ * ε (t + 1) ω) (h0 : ∀ ω, y₂ 0 ω = y₁ 0 ω)
    (t : ℕ) (ω : Ω) : y₁ t ω + y₂ t ω = 2 * y₁ 0 ω := by
  induction t with
  | zero => rw [h0]; ring
  | succ t ih => rw [h1, h2]; linarith

/-- LS, Exercise 17.4(b), p. 782: the equal-weight Pareto problem. With
`u(c) = u₁c − ½u₂c²`, `u₂ > 0`, among allocations with `c₁ + c₂ = Y`, `u(c₁) + u(c₂)` is
maximised exactly at `c₁ = c₂ = Y/2`; with `Y_t = 2y₁₀` each household consumes `y₁₀`. -/
theorem exercise_17_4_b {u1 u2 : ℝ} (hu2 : 0 < u2) (Y c₁ c₂ : ℝ) (hY : c₁ + c₂ = Y) :
    (u1 * c₁ - u2 * c₁ ^ 2 / 2) + (u1 * c₂ - u2 * c₂ ^ 2 / 2) ≤
        2 * (u1 * (Y / 2) - u2 * (Y / 2) ^ 2 / 2) ∧
      ((u1 * c₁ - u2 * c₁ ^ 2 / 2) + (u1 * c₂ - u2 * c₂ ^ 2 / 2) =
        2 * (u1 * (Y / 2) - u2 * (Y / 2) ^ 2 / 2) ↔ c₁ = c₂) := by
  subst hY
  have key : 2 * (u1 * ((c₁ + c₂) / 2) - u2 * ((c₁ + c₂) / 2) ^ 2 / 2) -
      ((u1 * c₁ - u2 * c₁ ^ 2 / 2) + (u1 * c₂ - u2 * c₂ ^ 2 / 2)) = u2 * (c₁ - c₂) ^ 2 / 4 := by
    ring
  refine ⟨by nlinarith [sq_nonneg (c₁ - c₂)], ⟨fun h => ?_, fun h => by subst h; ring⟩⟩
  have : u2 * (c₁ - c₂) ^ 2 / 4 = 0 := by linarith
  have h2 : (c₁ - c₂) ^ 2 = 0 := by
    rcases mul_eq_zero.1 (show u2 * (c₁ - c₂) ^ 2 = 0 by linarith) with h | h
    · linarith
    · exact h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  linarith

/-- LS, Exercise 17.4(c), p. 782: with mean-zero integrable shocks the expected endowment is
constant, `E y₁t = y₁₀`; hence at constant consumption `y₁₀` and Arrow–Debreu prices
`β^t × probability` every date's contribution `β^t(c − E y₁t)` to the budget vanishes. -/
theorem exercise_17_4_c {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (y₁ ε : ℕ → Ω → ℝ) (σ y10 β : ℝ) (hy0 : ∀ ω, y₁ 0 ω = y10)
    (h1 : ∀ t ω, y₁ (t + 1) ω = y₁ t ω + σ * ε (t + 1) ω) (hεi : ∀ t, Integrable (ε t) μ)
    (hε0 : ∀ t, ∫ ω, ε t ω ∂μ = 0) (t : ℕ) :
    Integrable (y₁ t) μ ∧ ∫ ω, y₁ t ω ∂μ = y10 ∧ β ^ t * (y10 - ∫ ω, y₁ t ω ∂μ) = 0 := by
  have main : Integrable (y₁ t) μ ∧ ∫ ω, y₁ t ω ∂μ = y10 := by
    induction t with
    | zero =>
      have : y₁ 0 = fun _ => y10 := funext hy0
      rw [this]
      exact ⟨integrable_const _, by simp⟩
    | succ t ih =>
      have hfun : y₁ (t + 1) = fun ω => y₁ t ω + σ * ε (t + 1) ω := funext (h1 t)
      rw [hfun]
      refine ⟨ih.1.add ((hεi (t + 1)).const_mul σ), ?_⟩
      rw [integral_add ih.1 ((hεi (t + 1)).const_mul σ), integral_const_mul, hε0, ih.2]
      ring
  exact ⟨main.1, main.2, by rw [main.2]; ring⟩

/-- LS, Exercise 17.4(d), p. 783: a shock independent of `ℱ_t` with mean zero has
`E_t ε_{t+1} = 0`. -/
theorem exercise_17_4_d_increment {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} (ε : Ω → ℝ) (hε : Measurable ε) (t : ℕ)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap ε inferInstance) (ℱ t) μ)
    (hε0 : ∫ ω, ε ω ∂μ = 0) : μ[ε | ℱ t] =ᵐ[μ] 0 := by
  have h := condExp_indep_eq hε.comap_le (ℱ.le t)
    (comap_measurable ε).stronglyMeasurable hind
  rw [hε0] at h
  exact h

/-- LS, Exercise 17.4(d), p. 783: **no trade is an equilibrium.** With `u'(c) = u₁ − u₂c`,
`R_t = β⁻¹`, `c_it = y_it`, `b_it = 0`, the budget (4) and the bond-market clearing hold, and
each household's Euler equation `u'(c_t) = βR_t E_t u'(c_{t+1})` holds because
`y_{t+1} = y_t ± σε_{t+1}` with `E_t ε_{t+1} = 0`. -/
theorem exercise_17_4_d {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} (y ε : ℕ → Ω → ℝ) (σ u1 u2 β : ℝ)
    (hβ : 0 < β) (t : ℕ) (hy : ∀ ω, y (t + 1) ω = y t ω + σ * ε (t + 1) ω)
    (hyt : StronglyMeasurable[ℱ t] (y t)) (hyi : Integrable (y t) μ)
    (hεi : Integrable (ε (t + 1)) μ) (hεc : μ[ε (t + 1) | ℱ t] =ᵐ[μ] 0) :
    (μ[fun ω => β * β⁻¹ * (u1 - u2 * y (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => u1 - u2 * y t ω) ∧
      (∀ ω, y t ω + β⁻¹⁻¹ * 0 = y t ω + 0) ∧ (0 : ℝ) + 0 = 0 := by
  refine ⟨?_, fun ω => by ring, by ring⟩
  have hfun : (fun ω => β * β⁻¹ * (u1 - u2 * y (t + 1) ω)) =
      (fun _ => u1) + ((-u2) • y t + (-(u2 * σ)) • ε (t + 1)) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy]
    field_simp
    ring
  rw [hfun]
  have hA := condExp_add (integrable_const u1)
    ((hyi.smul (-u2)).add (hεi.smul (-(u2 * σ)))) (ℱ t) (μ := μ)
  have hB := condExp_add (hyi.smul (-u2)) (hεi.smul (-(u2 * σ))) (ℱ t) (μ := μ)
  have hC := condExp_smul (-u2) (y t) (ℱ t) (μ := μ)
  have hD := condExp_smul (-(u2 * σ)) (ε (t + 1)) (ℱ t) (μ := μ)
  have hconst : μ[fun _ => u1 | ℱ t] = fun _ => u1 := condExp_const (ℱ.le t) u1
  have hyy : μ[y t | ℱ t] = y t := condExp_of_stronglyMeasurable (ℱ.le t) hyt hyi
  filter_upwards [hA, hB, hC, hD, hεc] with ω hA hB hC hD hE
  rw [hA, Pi.add_apply, hB, Pi.add_apply, hC, hD, hconst]
  simp only [Pi.smul_apply, smul_eq_mul, hyy, hE, Pi.zero_apply]
  ring

/-! ### Exercise 17.5 -/

/-- LS, Exercise 17.5(a), p. 783: with `ε ~ N(0, 1)` and `μ = ½γσ²`, the growth factor
`g = exp(σε + μ)` satisfies `E g^{−γ} = 1` (Hint 1). -/
theorem exercise_17_5_a (γ σ : ℝ) :
    ∫ x, (Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ) ∂(gaussianReal 0 1) = 1 := by
  have hfun : (fun x => (Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ)) =
      fun x => Real.exp (-γ * (γ * σ ^ 2 / 2)) * Real.exp ((-γ * σ) * x) := by
    funext x
    rw [← Real.exp_mul, ← Real.exp_add]
    ring_nf
  rw [hfun, integral_const_mul]
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-γ * σ)
  simp only [mgf, id] at hm
  rw [hm, ← Real.exp_add]
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
  rw [show -γ * (γ * σ ^ 2 / 2) + (-γ * σ) ^ 2 / 2 = 0 by ring, Real.exp_zero]

/-- LS, Exercise 17.5(a), p. 783: **the guess `b_{t+1} = 0`, `c_t = y_t` is verified.** For every
`y_t > 0`, `E[(y_t g)^{−γ}] = y_t^{−γ}`, so with `R = β⁻¹` the Euler equation
`c_t^{−γ} = βR E_t c_{t+1}^{−γ}` holds at `c = y`; the budget `c_t + R⁻¹b_{t+1} = y_t + b_t`
holds with `b ≡ 0`, within the natural limit. Hence no precautionary saving (part c). -/
theorem exercise_17_5_a_euler (γ σ β : ℝ) (hβ : 0 < β) {yt : ℝ} (hyt : 0 < yt) :
    β * β⁻¹ * ∫ x, (yt * Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ) ∂(gaussianReal 0 1) =
      yt ^ (-γ) ∧ yt + β * 0 = yt + 0 := by
  refine ⟨?_, by ring⟩
  have hfun : (fun x => (yt * Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ)) =
      fun x => yt ^ (-γ) * (Real.exp (σ * x + γ * σ ^ 2 / 2)) ^ (-γ) := by
    funext x
    rw [Real.mul_rpow hyt.le (Real.exp_pos _).le]
  rw [hfun, integral_const_mul, exercise_17_5_a, mul_inv_cancel₀ hβ.ne']
  ring

end LS.SelfInsurance

set_option linter.style.longLine false
#print axioms LS.SelfInsurance.nl_tangent
#print axioms LS.SelfInsurance.nl_summable
#print axioms LS.SelfInsurance.nl_iterate_le
#print axioms LS.SelfInsurance.nl_iterate_eq
#print axioms LS.SelfInsurance.nlDebtLimit
#print axioms LS.SelfInsurance.eq_17_3_3
#print axioms LS.SelfInsurance.nl_debt_le_limit
#print axioms LS.SelfInsurance.eq_17_3_4
#print axioms LS.SelfInsurance.nlConstCons
#print axioms LS.SelfInsurance.eq_17_3_6
#print axioms LS.SelfInsurance.eq_17_3_7
#print axioms LS.SelfInsurance.nlConstDebt
#print axioms LS.SelfInsurance.nl_constant_debt
#print axioms LS.SelfInsurance.nl_constant_debt_eq
#print axioms LS.SelfInsurance.nl_constant_debt_le_limit
#print axioms LS.SelfInsurance.eq_17_3_5
#print axioms LS.SelfInsurance.nl_constant_optimal_tan
#print axioms LS.SelfInsurance.nl_constant_optimal
#print axioms LS.SelfInsurance.nbSav
#print axioms LS.SelfInsurance.nbAssets
#print axioms LS.SelfInsurance.nbFeasible
#print axioms LS.SelfInsurance.nbImproves
#print axioms LS.SelfInsurance.nbOptimal
#print axioms LS.SelfInsurance.nbAnnuity
#print axioms LS.SelfInsurance.eq_17_2_2
#print axioms LS.SelfInsurance.eq_17_3_11
#print axioms LS.SelfInsurance.nb_sav_succ
#print axioms LS.SelfInsurance.nb_assets_eq_income_iff
#print axioms LS.SelfInsurance.nb_budget_sum
#print axioms LS.SelfInsurance.nb_sav_diff_succ
#print axioms LS.SelfInsurance.nbTwoDate
#print axioms LS.SelfInsurance.nb_twoDate_sav
#print axioms LS.SelfInsurance.nb_twoDate_gain
#print axioms LS.SelfInsurance.nb_twoDate_eq
#print axioms LS.SelfInsurance.nb_utility_example
#print axioms LS.SelfInsurance.nb_cons_mono
#print axioms LS.SelfInsurance.nb_sav_zero_of_lt
#print axioms LS.SelfInsurance.eq_17_3_8
#print axioms LS.SelfInsurance.nb_conditions_ab
#print axioms LS.SelfInsurance.nbBump
#print axioms LS.SelfInsurance.nb_bump_sav
#print axioms LS.SelfInsurance.nb_sav_small
#print axioms LS.SelfInsurance.nb_tail_summable
#print axioms LS.SelfInsurance.nb_debtLimit_split
#print axioms LS.SelfInsurance.eq_17_3_9
#print axioms LS.SelfInsurance.eq_17_3_10
#print axioms LS.SelfInsurance.nb_income_le_assets
#print axioms LS.SelfInsurance.nb_geom_hasSum
#print axioms LS.SelfInsurance.nb_cons_le_annuity
#print axioms LS.SelfInsurance.nb_annuity_le
#print axioms LS.SelfInsurance.nb_last_binding
#print axioms LS.SelfInsurance.proposition_1
#print axioms LS.SelfInsurance.nb_jump_is_record
#print axioms LS.SelfInsurance.nb_weighted_identity
#print axioms LS.SelfInsurance.nb_no_improve
#print axioms LS.SelfInsurance.nb_sufficiency
#print axioms LS.SelfInsurance.nb_sufficiency_tan
#print axioms LS.SelfInsurance.nbCexIncome
#print axioms LS.SelfInsurance.nbCexCons
#print axioms LS.SelfInsurance.nb_cex_sav
#print axioms LS.SelfInsurance.nb_cex_debtLimit
#print axioms LS.SelfInsurance.nb_record_not_jump
#print axioms LS.SelfInsurance.nbPeriodic
#print axioms LS.SelfInsurance.nb_periodic_debtLimit
#print axioms LS.SelfInsurance.eq_17_3_13
#print axioms LS.SelfInsurance.nb_periodic_sav
#print axioms LS.SelfInsurance.nb_periodic_optimal
#print axioms LS.SelfInsurance.nb_periodic_assets
#print axioms LS.SelfInsurance.nb_periodic_limit
#print axioms LS.SelfInsurance.qd_marginal_utility
#print axioms LS.SelfInsurance.qd_tv_of_sq
#print axioms LS.SelfInsurance.eq_17_4_2
#print axioms LS.SelfInsurance.eq_17_4_3
#print axioms LS.SelfInsurance.eq_17_4_4
#print axioms LS.SelfInsurance.qd_instance
#print axioms LS.SelfInsurance.eq_17_4_5
#print axioms LS.SelfInsurance.eq_17_4_6
#print axioms LS.SelfInsurance.qd_cointegration
#print axioms LS.SelfInsurance.int_jensen
#print axioms LS.SelfInsurance.eq_17_7_1
#print axioms LS.SelfInsurance.int_weak
#print axioms LS.SelfInsurance.int_instance
#print axioms LS.SelfInsurance.eq_17_8_1
#print axioms LS.SelfInsurance.lab_eq_17_8_1_divergent
#print axioms LS.SelfInsurance.eq_17_8_2
#print axioms LS.SelfInsurance.lab_deriv_nonneg_of_left_max
#print axioms LS.SelfInsurance.lab_deriv_nonpos_of_right_max
#print axioms LS.SelfInsurance.lab_envelope
#print axioms LS.SelfInsurance.eq_17_8_5
#print axioms LS.SelfInsurance.lab_foc_instance
#print axioms LS.SelfInsurance.eq_17_8_6
#print axioms LS.SelfInsurance.eq_17_8_10
#print axioms LS.SelfInsurance.eq_17_8_11
#print axioms LS.SelfInsurance.lab_eq_17_8_11_printed
#print axioms LS.SelfInsurance.lab_eq_17_8_11_counterexample
#print axioms LS.SelfInsurance.eq_17_8_12
#print axioms LS.SelfInsurance.lab_supermartingale_step
#print axioms LS.SelfInsurance.lab_case_1
#print axioms LS.SelfInsurance.lab_case_1_instance
#print axioms LS.SelfInsurance.lab_case_2
#print axioms LS.SelfInsurance.lab_mrs_increasing_c
#print axioms LS.SelfInsurance.lab_mrs_decreasing_h
#print axioms LS.SelfInsurance.lab_A4'_implies_A4
#print axioms LS.SelfInsurance.lab_ghh_mrs
#print axioms LS.SelfInsurance.app_eLpNorm_le
#print axioms LS.SelfInsurance.theorem_17_A
#print axioms LS.SelfInsurance.app_martingale_is_super
#print axioms LS.SelfInsurance.iid_ls_budget
#print axioms LS.SelfInsurance.eq_17_2_3
#print axioms LS.SelfInsurance.iid_integral_finite_law
#print axioms LS.SelfInsurance.eq_17_5_1
#print axioms LS.SelfInsurance.eq_17_5_2
#print axioms LS.SelfInsurance.iid_supermartingale_step
#print axioms LS.SelfInsurance.iid_D_lt_low
#print axioms LS.SelfInsurance.iid_next_low_le
#print axioms LS.SelfInsurance.eq_17_5_3
#print axioms LS.SelfInsurance.eq_17_5_4
#print axioms LS.SelfInsurance.iid_cons_lower
#print axioms LS.SelfInsurance.iid_cons_tendsto
#print axioms LS.SelfInsurance.iid_sqrt_tangent
#print axioms LS.SelfInsurance.iidSqrtModel
#print axioms LS.SelfInsurance.iid_sqrt_xmin
#print axioms LS.SelfInsurance.iid_sqrt_next
#print axioms LS.SelfInsurance.iid_sqrt_integral
#print axioms LS.SelfInsurance.iidSqrtSolution
#print axioms LS.SelfInsurance.iid_instance_annuity
#print axioms LS.SelfInsurance.iid_instance_no_divergence
#print axioms LS.SelfInsurance.iidClamp
#print axioms LS.SelfInsurance.iidSavM
#print axioms LS.SelfInsurance.iidDVM
#print axioms LS.SelfInsurance.iidPath
#print axioms LS.SelfInsurance.iid_clamp_mem
#print axioms LS.SelfInsurance.iid_clamp_eq
#print axioms LS.SelfInsurance.iid_continuous_clamp
#print axioms LS.SelfInsurance.iid_continuous_savM
#print axioms LS.SelfInsurance.iid_continuous_dVM
#print axioms LS.SelfInsurance.iid_savM_nonneg
#print axioms LS.SelfInsurance.iid_next_ge'
#print axioms LS.SelfInsurance.iid_path_ge
#print axioms LS.SelfInsurance.iid_path_succ
#print axioms LS.SelfInsurance.iid_dVM_eq
#print axioms LS.SelfInsurance.iid_savM_eq
#print axioms LS.SelfInsurance.iid_path_not_converge
#print axioms LS.SelfInsurance.iid_path_diverges
#print axioms LS.SelfInsurance.iidFiltration
#print axioms LS.SelfInsurance.iid_income_adapted
#print axioms LS.SelfInsurance.iid_continuous_step
#print axioms LS.SelfInsurance.iid_path_measurable
#print axioms LS.SelfInsurance.iid_dVM_bounds
#print axioms LS.SelfInsurance.iid_marginal_eq
#print axioms LS.SelfInsurance.iidUnit
#print axioms LS.SelfInsurance.iid_unit_bounds
#print axioms LS.SelfInsurance.iid_continuous_unit
#print axioms LS.SelfInsurance.iid_setIntegral_eq
#print axioms LS.SelfInsurance.iid_setIntegral_step
#print axioms LS.SelfInsurance.iid_supermartingale
#print axioms LS.SelfInsurance.iid_marginal_converges
#print axioms LS.SelfInsurance.iid_frequently
#print axioms LS.SelfInsurance.iid_divergence
#print axioms LS.SelfInsurance.iid_canonical
#print axioms LS.SelfInsurance.ex17_1_sav_a
#print axioms LS.SelfInsurance.exercise_17_1_a
#print axioms LS.SelfInsurance.exercise_17_1_b
#print axioms LS.SelfInsurance.exercise_17_1_c
#print axioms LS.SelfInsurance.exercise_17_1_de
#print axioms LS.SelfInsurance.exercise_17_1_de_optimal
#print axioms LS.SelfInsurance.exercise_17_2_tail
#print axioms LS.SelfInsurance.ex17_2_F
#print axioms LS.SelfInsurance.ex17_2_log_tangent
#print axioms LS.SelfInsurance.ex17_2_F_le
#print axioms LS.SelfInsurance.exercise_17_2_b
#print axioms LS.SelfInsurance.exercise_17_2_c
#print axioms LS.SelfInsurance.exercise_17_2_d
#print axioms LS.SelfInsurance.exercise_17_2_e
#print axioms LS.SelfInsurance.exercise_17_3_a
#print axioms LS.SelfInsurance.exercise_17_3_b
#print axioms LS.SelfInsurance.exercise_17_3_c
#print axioms LS.SelfInsurance.exercise_17_4_endowment
#print axioms LS.SelfInsurance.exercise_17_4_b
#print axioms LS.SelfInsurance.exercise_17_4_c
#print axioms LS.SelfInsurance.exercise_17_4_d_increment
#print axioms LS.SelfInsurance.exercise_17_4_d
#print axioms LS.SelfInsurance.exercise_17_5_a
#print axioms LS.SelfInsurance.exercise_17_5_a_euler
