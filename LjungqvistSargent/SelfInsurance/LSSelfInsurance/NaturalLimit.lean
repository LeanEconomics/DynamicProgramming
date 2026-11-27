/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real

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
