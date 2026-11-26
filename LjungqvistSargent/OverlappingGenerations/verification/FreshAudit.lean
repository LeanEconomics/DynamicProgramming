import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import AKMMWelfare.BalaskoShell
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence
import AKMMMoney.KarekenWallace
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Scalar Möbius dynamics `a ↦ r + s − rs/a`

LS, §9.2.4 (pp. 337–341) and §9.5.1 (p. 347). Every log-utility difference equation of Chapter 9
is an iteration of the map `a ↦ r + s − rs/a` with fixed points `0 < r < s`:

* Example 5, (9.2.9): `αᵢ = ε⁻¹ − (ε⁻¹ − 1)/α_{i−1}` has `r = 1`, `s = (1 − ε)/ε`;
* Example 3, (9.2.7), and Example 4: the roots of `εα² − (1 ± 2d)α + (1 − ε) = 0`;
* the deficit-finance equation (9.5.4a) in the variable `1/Rₜ`.

This module proves the dynamics once (`lsMob`): the identities
`h(a) − s = r(a − s)/a`, `h(a) − r = s(a − r)/a`, `h(a) − a = −(a − r)(a − s)/a`; from any
`a₀ > r` the iterates stay above `r` and converge to `s` (`ls_mob_tendsto`); from `a₀ = r` they
stay at `r`; from `0 < a₀ < r` some iterate is `≤ 0` (`ls_mob_hits_nonpos`); `r` is unstable and
`s` is stable (`ls_mob_unstable_r`, `ls_mob_stable_s`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- The map `a ↦ r + s − rs/a` whose fixed points are `r` and `s`. -/
noncomputable def lsMob (r s a : ℝ) : ℝ := r + s - r * s / a

/-- `h(a) − s = r(a − s)/a`. -/
theorem ls_mob_sub_s {r s a : ℝ} (ha : a ≠ 0) : lsMob r s a - s = r * (a - s) / a := by
  unfold lsMob; field_simp; ring

/-- `h(a) − r = s(a − r)/a`. -/
theorem ls_mob_sub_r {r s a : ℝ} (ha : a ≠ 0) : lsMob r s a - r = s * (a - r) / a := by
  unfold lsMob; field_simp; ring

/-- `h(a) − a = −(a − r)(a − s)/a`. -/
theorem ls_mob_sub_self {r s a : ℝ} (ha : a ≠ 0) :
    lsMob r s a - a = -((a - r) * (a - s)) / a := by
  unfold lsMob; field_simp; ring

/-- `r` is a fixed point. -/
theorem ls_mob_fixed_r {r s : ℝ} (hr : r ≠ 0) : lsMob r s r = r := by
  unfold lsMob; field_simp; ring

/-- `s` is a fixed point. -/
theorem ls_mob_fixed_s {r s : ℝ} (hs : s ≠ 0) : lsMob r s s = s := by
  unfold lsMob; field_simp; ring

/-- The only nonzero fixed points are `r` and `s`. -/
theorem ls_mob_fixed_iff {r s a : ℝ} (ha : a ≠ 0) : lsMob r s a = a ↔ a = r ∨ a = s := by
  have h := ls_mob_sub_self (r := r) (s := s) ha
  constructor
  · intro he
    have h0 : -((a - r) * (a - s)) / a = 0 := by rw [← h, he, sub_self]
    rcases mul_eq_zero.1 (neg_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right ha)) with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h1)
  · rintro (rfl | rfl)
    · exact ls_mob_fixed_r ha
    · exact ls_mob_fixed_s ha

/-- From `a₀ = r` the iterates stay at `r`. -/
theorem ls_mob_const {r s : ℝ} {a : ℕ → ℝ} (hr : r ≠ 0) (ha : ∀ i, a (i + 1) = lsMob r s (a i))
    (h0 : a 0 = r) : ∀ i, a i = r := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih => rw [ha, ih, ls_mob_fixed_r hr]

/-- From `a₀ > r > 0` (with `r < s`) every iterate is at least `min a₀ s > r`. -/
theorem ls_mob_lower {r s : ℝ} {a : ℕ → ℝ} (hr : 0 < r) (hrs : r < s)
    (ha : ∀ i, a (i + 1) = lsMob r s (a i)) (h0 : r < a 0) : ∀ i, min (a 0) s ≤ a i := by
  intro i
  induction i with
  | zero => exact min_le_left _ _
  | succ i ih =>
    have hm : r < min (a 0) s := lt_min h0 hrs
    have hai : 0 < a i := hr.trans (hm.trans_le ih)
    rcases le_or_gt s (a i) with hs | hs
    · have h1 := ls_mob_sub_s (r := r) (s := s) hai.ne'
      have h2 : 0 ≤ r * (a i - s) / a i := div_nonneg (mul_nonneg hr.le (by linarith)) hai.le
      rw [ha]
      exact (min_le_right _ _).trans (by linarith)
    · have h1 := ls_mob_sub_self (r := r) (s := s) hai.ne'
      have h2 : 0 < -((a i - r) * (a i - s)) / a i := by
        apply div_pos _ hai
        have : 0 < (a i - r) * (s - a i) := mul_pos (by linarith) (by linarith)
        linarith
      rw [ha]
      linarith

/-- From `r < a₀ ≤ s` the iterates stay in `(r, s]`. -/
theorem ls_mob_between {r s : ℝ} {a : ℕ → ℝ} (hr : 0 < r) (hrs : r < s)
    (ha : ∀ i, a (i + 1) = lsMob r s (a i)) (h0 : r < a 0) (h0s : a 0 ≤ s) :
    ∀ i, r < a i ∧ a i ≤ s := by
  intro i
  induction i with
  | zero => exact ⟨h0, h0s⟩
  | succ i ih =>
    have hai : 0 < a i := hr.trans ih.1
    have h1 := ls_mob_sub_s (r := r) (s := s) hai.ne'
    have h2 := ls_mob_sub_r (r := r) (s := s) hai.ne'
    have h3 : r * (a i - s) / a i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)) hai.le
    have h4 : 0 < s * (a i - r) / a i := div_pos (mul_pos (hr.trans hrs) (by linarith [ih.1])) hai
    rw [ha]
    constructor <;> linarith

/-- From `r < a₀ < s` the iterates increase strictly. -/
theorem ls_mob_strictMono {r s : ℝ} {a : ℕ → ℝ} (hr : 0 < r) (hrs : r < s)
    (ha : ∀ i, a (i + 1) = lsMob r s (a i)) (h0 : r < a 0) (h0s : a 0 < s) :
    ∀ i, a i < a (i + 1) := by
  have hb : ∀ i, r < a i ∧ a i < s := by
    intro i
    induction i with
    | zero => exact ⟨h0, h0s⟩
    | succ i ih =>
      have hai : 0 < a i := hr.trans ih.1
      have h1 := ls_mob_sub_s (r := r) (s := s) hai.ne'
      have h2 := ls_mob_sub_r (r := r) (s := s) hai.ne'
      have h3 : r * (a i - s) / a i < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr (by linarith [ih.2])) hai
      have h4 : 0 < s * (a i - r) / a i :=
        div_pos (mul_pos (hr.trans hrs) (by linarith [ih.1])) hai
      rw [ha]
      constructor <;> linarith
  intro i
  have hai : 0 < a i := hr.trans (hb i).1
  have h1 := ls_mob_sub_self (r := r) (s := s) hai.ne'
  have h2 : 0 < -((a i - r) * (a i - s)) / a i := by
    apply div_pos _ hai
    have : 0 < (a i - r) * (s - a i) := mul_pos (by linarith [(hb i).1]) (by linarith [(hb i).2])
    linarith
  rw [ha]
  linarith

/-- **Convergence to the stable fixed point.** From `a₀ > r`, `|aᵢ − s| ≤ (r/m)ⁱ|a₀ − s|` with
`m = min a₀ s > r`, so `aᵢ → s`. -/
theorem ls_mob_tendsto {r s : ℝ} {a : ℕ → ℝ} (hr : 0 < r) (hrs : r < s)
    (ha : ∀ i, a (i + 1) = lsMob r s (a i)) (h0 : r < a 0) : Tendsto a atTop (𝓝 s) := by
  set m := min (a 0) s with hm_def
  have hm : r < m := lt_min h0 hrs
  have hm0 : 0 < m := hr.trans hm
  have hlow := ls_mob_lower hr hrs ha h0
  have key : ∀ i, |a i - s| ≤ (r / m) ^ i * |a 0 - s| := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hai : 0 < a i := hm0.trans_le (hlow i)
      rw [ha, ls_mob_sub_s hai.ne', abs_div, abs_mul, abs_of_pos hr, abs_of_pos hai, pow_succ]
      have h1 : r * |a i - s| / a i ≤ r / m * |a i - s| := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hm0 (hlow i)
      have h2 : r / m * |a i - s| ≤ r / m * ((r / m) ^ i * |a 0 - s|) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      calc r * |a i - s| / a i ≤ r / m * ((r / m) ^ i * |a 0 - s|) := h1.trans h2
        _ = (r / m) ^ i * (r / m) * |a 0 - s| := by ring
  have hq : Tendsto (fun i => (r / m) ^ i * |a 0 - s|) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hm0.le)
      ((div_lt_one hm0).2 hm)
    simpa using this.mul_const |a 0 - s|
  have hz : Tendsto (fun i => a i - s) atTop (𝓝 0) := by
    have hq' : Tendsto (fun i => -((r / m) ^ i * |a 0 - s|)) atTop (𝓝 0) := by
      simpa using hq.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hq' hq
      (fun i => neg_le_of_abs_le (key i)) (fun i => le_of_abs_le (key i))
  exact tendsto_sub_nhds_zero_iff.1 hz

/-- **Below the unstable fixed point the iteration leaves the positive reals.** From
`a₀ < r < s`, some iterate is `≤ 0`: while positive, each step lowers `a` by at least
`(r − a₀)(s − r)/r > 0`. -/
theorem ls_mob_hits_nonpos {r s : ℝ} {a : ℕ → ℝ} (hr : 0 < r) (hrs : r < s)
    (ha : ∀ i, a (i + 1) = lsMob r s (a i)) (h0r : a 0 < r) :
    ∃ i, a i ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set δ := (r - a 0) * (s - r) / r with hδ
  have hδ0 : 0 < δ := div_pos (mul_pos (by linarith) (by linarith)) hr
  have key : ∀ i : ℕ, a i ≤ a 0 - i * δ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hai := hcon i
      have hle : a i ≤ a 0 := by nlinarith
      have h1 := ls_mob_sub_self (r := r) (s := s) hai.ne'
      have h2 : δ ≤ (a i - r) * (a i - s) / a i := by
        have e : (a i - r) * (a i - s) = (r - a i) * (s - a i) := by ring
        rw [e, hδ]
        calc (r - a 0) * (s - r) / r ≤ (r - a i) * (s - a i) / r := by
              apply div_le_div_of_nonneg_right _ hr.le
              exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
          _ ≤ (r - a i) * (s - a i) / a i :=
              div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) hai
                (by linarith)
      rw [ha]
      push_cast
      have h3 : lsMob r s (a i) = a i - (a i - r) * (a i - s) / a i := by
        rw [neg_div] at h1; linarith
      rw [h3]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (a 0 / δ)
  have := key n
  have h4 : a 0 < n * δ := by rwa [div_lt_iff₀ hδ0] at hn
  linarith [hcon n]

/-- **The fixed point `r` is unstable.** For `a ≠ r` near `r` (`0 < a < s`), `h(a)` is farther
from `r` than `a`: `|h(a) − r| = (s/a)|a − r| > |a − r|`. -/
theorem ls_mob_unstable_r {r s a : ℝ} (ha0 : 0 < a) (has : a < s) (har : a ≠ r) :
    |a - r| < |lsMob r s a - r| := by
  rw [ls_mob_sub_r ha0.ne', abs_div, abs_mul, abs_of_pos (ha0.trans has), abs_of_pos ha0]
  rw [lt_div_iff₀ ha0]
  have : 0 < |a - r| := abs_pos.2 (sub_ne_zero.2 har)
  nlinarith

/-- **The fixed point `s` is stable.** For `a > r > 0`, `a ≠ s`:
`|h(a) − s| = (r/a)|a − s| < |a − s|`. -/
theorem ls_mob_stable_s {r s a : ℝ} (hr : 0 < r) (har : r < a) (has : a ≠ s) :
    |lsMob r s a - s| < |a - s| := by
  have ha0 : 0 < a := hr.trans har
  rw [ls_mob_sub_s ha0.ne', abs_div, abs_mul, abs_of_pos hr, abs_of_pos ha0, div_lt_iff₀ ha0]
  have : 0 < |a - s| := abs_pos.2 (sub_ne_zero.2 has)
  nlinarith

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The two-period log-utility household

LS, Example 5 (p. 340), §9.4.1 (p. 344), §9.5.1 (p. 347), §9.8 (p. 359). Every log example of
Chapter 9 rests on one fact: with `ln c₁ + ln c₂` and budget `c₁ + αc₂ ≤ W` (`α > 0`, `W` the
wealth in date-1 goods), the unique optimum is `c₁ = W/2`, `c₂ = W/(2α)`. We prove it by AM–GM
(`4αc₁c₂ ≤ (c₁ + αc₂)² ≤ W²`), without calculus: `ls_log_argmax_iff`. With endowment
`(e₁, e₂)`, `W = e₁ + αe₂` and the saving function is `e₁ − c₁ = (e₁ − αe₂)/2`
(`ls_log_saving`): the offer curve `cᵢ = ½(yᵢ + αᵢy_{i+1})`, `c_{i+1} = cᵢ/αᵢ` of Example 5,
`s(α) = ½(w₁ − αw₂)` of §9.4.1, and `f(R) = ½(w₁ − w₂/R)` of §9.5.1 and §9.8.
-/

namespace LS.OverlappingGenerations

/-- AM–GM: on `x + αy ≤ W`, `xy ≤ (W/2)(W/(2α))`. -/
theorem ls_log_prod_le {W α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (hb : x + α * y ≤ W) : x * y ≤ W / 2 * (W / (2 * α)) := by
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  have h1 : (x + α * y) * (x + α * y) ≤ W * W := mul_self_le_mul_self (by positivity) hb
  nlinarith [sq_nonneg (x - α * y)]

/-- **The log household's optimum** (LS, pp. 340, 344). On the budget `x + αy ≤ W`, the bundle
`(x, y)` maximises `ln x + ln y` iff `x = W/2` and `y = W/(2α)`. -/
theorem ls_log_argmax_iff {W α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (hb : x + α * y ≤ W) :
    (∀ x' y', 0 < x' → 0 < y' → x' + α * y' ≤ W →
      Real.log x' + Real.log y' ≤ Real.log x + Real.log y) ↔
      x = W / 2 ∧ y = W / (2 * α) := by
  have hW : 0 < W := by nlinarith
  constructor
  · intro h
    have h1 := h (W / 2) (W / (2 * α)) (by positivity) (by positivity)
      (by field_simp; linarith)
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul hx.ne' hy.ne',
      Real.log_le_log_iff (by positivity) (by positivity)] at h1
    have h2 := ls_log_prod_le hα hx hy hb
    have he : x * y = W / 2 * (W / (2 * α)) := le_antisymm h2 h1
    have he' : 4 * α * (x * y) = W * W := by rw [he]; field_simp; ring
    have h3 : (x + α * y) * (x + α * y) ≤ W * W := mul_self_le_mul_self (by positivity) hb
    have h4 : (x - α * y) ^ 2 = 0 := by nlinarith [sq_nonneg (x - α * y)]
    have h5 : x = α * y := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h4]
    have h6 : x = W / 2 := by
      rw [h5] at he' hb
      have : (2 * (α * y) - W) * (2 * (α * y) + W) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h7 | h7
      · rw [h5]; linarith
      · nlinarith [mul_pos hα hy]
    refine ⟨h6, ?_⟩
    rw [h6] at h5
    field_simp
    linarith
  · rintro ⟨rfl, rfl⟩ x' y' hx' hy' hb'
    rw [← Real.log_mul hx'.ne' hy'.ne', ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (ls_log_prod_le hα hx' hy' hb')

/-- **The log saving function** (LS, (9.4.5), p. 344; (9.5.3), p. 345). With endowment
`(e₁, e₂)` and price `α` of second-period goods, the optimum is `c₁ = ½(e₁ + αe₂)`,
`c₂ = c₁/α`, and saving is `e₁ − c₁ = ½(e₁ − αe₂)`. -/
theorem ls_log_saving {e₁ e₂ α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (hb : x + α * y ≤ e₁ + α * e₂) :
    (∀ x' y', 0 < x' → 0 < y' → x' + α * y' ≤ e₁ + α * e₂ →
      Real.log x' + Real.log y' ≤ Real.log x + Real.log y) ↔
      x = (e₁ + α * e₂) / 2 ∧ y = x / α := by
  rw [ls_log_argmax_iff hα hx hy hb]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, h1]; field_simp
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, h1]; field_simp

/-- The saving of the log household: `e₁ − ½(e₁ + αe₂) = ½(e₁ − αe₂)`. -/
theorem ls_log_saving_eq (e₁ e₂ α : ℝ) : e₁ - (e₁ + α * e₂) / 2 = (e₁ - α * e₂) / 2 := by ring

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Endowments, preferences and time-0 trading

LS, §§9.1–9.2.3, pp. 332–336. Time `t = 1, 2, …`; agent `i ≥ 1` lives at `i` and `i + 1` with
utility `u(cᵢⁱ) + u(c_{i+1}ⁱ)` (9.1.1a); the initial old agent `0` lives at date 1 (9.1.1b).

**Conventions.** Book indexing throughout: functions `ℕ → ℝ` read at `t ≥ 1` only. Generation
`i`'s endowment is `yy i = yᵢⁱ` and `yo (i + 1) = y_{i+1}ⁱ`; `yo 1 = y₁⁰` is the initial old's.
Consumption is `cy i = cᵢⁱ` (young at `i`) and `co t = c_t^{t−1}` (old at `t`). Prices `q t = q_t⁰`.
**Period-1 free disposal** (p. 332): in `lsT0Equilibrium … T` markets clear with equality at
`t ≥ 2` but only with `≤` at `t = 1`, and the initial old consume `y₁⁰ + T`; `T = 0` is the book's
definition (the initial old's budget `q₁(c₁⁰ − y₁⁰) ≤ 0` forces `c₁⁰ = y₁⁰`, `ls_initial_old`),
`T > 0` a giveaway from the clearinghouse (footnote 5, p. 336; the converse proposition, p. 345).

Results. The household problem (`lsHouseholdOpt`); the first-order conditions (9.2.2) are
necessary (`eq_9_2_2`) and, for concave `u`, sufficient (`ls_opt_of_foc`); the budget binds
(`ls_budget_binds`); the offer curve (9.2.5) characterises the optimum (`eq_9_2_5`). For the
endowment (9.2.4): equilibrium H (`ls_equilibriumH`) with excess supply at `t = 1`
(`ls_equilibriumH_slack`); equilibrium L (`ls_equilibriumL`) with `α = u'(ε)/u'(1 − ε) > 1`
(`ls_alphaL_gt_one`); H Pareto dominates L (`ls_H_dominates_L`); the aggregate endowment has
infinite value at L's prices (`ls_L_infinite_value`); giving the unconsumed date-1 goods to the
initial old improves on H (`ls_H_giveaway`). Gale's equations (9.2.6) (`eq_9_2_6`) and the price
recursion `q_{i+1} = qᵢ u'(c_{i+1}ⁱ)/u'(cᵢⁱ)` (`ls_gale_price`).

**Correction** (p. 336). The book recovers prices from `qᵢ⁰ = u'(cᵢⁱ)`. That is wrong: (9.2.2)
gives `qᵢ⁰ = u'(cᵢⁱ)/μᵢ` with generation-specific multipliers, so only the ratios
`q_{i+1}/qᵢ = u'(c_{i+1}ⁱ)/u'(cᵢⁱ)` are determined (`ls_gale_price`). For the autarkic
equilibrium L with log utility, `qᵢ = u'(cᵢⁱ) = 1/(1 − ε)` is constant, and these prices do not
support the allocation (`ls_gale_price_counterexample`).

All general-`u` results take `u` concave (strictly where needed) with positive derivative `u'` on
`(0, ∞)`; log utility is an instance (`ls_log_hyps`, `ls_equilibriumH_log`, `ls_equilibriumL_log`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, §9.2, (9.2.1), p. 333: `(x, y) = (cᵢⁱ, c_{i+1}ⁱ)` solves household `i`'s problem at prices
`(q₁, q₂) = (qᵢ⁰, q_{i+1}⁰)` with endowment `(e₁, e₂)`: positive, affordable, and no affordable
positive bundle gives higher `u x' + u y'`. -/
def lsHouseholdOpt (u : ℝ → ℝ) (q₁ q₂ e₁ e₂ x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ q₁ * x + q₂ * y ≤ q₁ * e₁ + q₂ * e₂ ∧
    ∀ x' y', 0 < x' → 0 < y' → q₁ * x' + q₂ * y' ≤ q₁ * e₁ + q₂ * e₂ →
      u x' + u y' ≤ u x + u y

/-- LS, (9.2.3), p. 333: feasibility `cₜᵗ + cₜ^{t−1} ≤ yₜᵗ + yₜ^{t−1}` for all `t ≥ 1`. -/
def lsFeasible (yy yo cy co : ℕ → ℝ) : Prop := ∀ t ≥ 1, cy t + co t ≤ yy t + yo t

/-- LS, §9.2, p. 332: a time-0 competitive equilibrium in which the initial old consume
`y₁⁰ + T` (`T = 0`: the book's definition; `T > 0`: a giveaway), every household `i ≥ 1` optimises,
markets clear at every `t ≥ 2`, and the clearinghouse may throw goods away at `t = 1`. -/
def lsT0Equilibrium (u : ℝ → ℝ) (yy yo q cy co : ℕ → ℝ) (T : ℝ) : Prop :=
  (∀ t ≥ 1, 0 < q t) ∧ co 1 = yo 1 + T ∧
    (∀ i ≥ 1, lsHouseholdOpt u (q i) (q (i + 1)) (yy i) (yo (i + 1)) (cy i) (co (i + 1))) ∧
    (∀ t ≥ 2, cy t + co t = yy t + yo t) ∧ cy 1 + co 1 ≤ yy 1 + yo 1

/-- LS, p. 333: an allocation is stationary if `cᵢⁱ = c_y` and `c_{i+1}ⁱ = c_o` for all `i ≥ 1`
(`c₁⁰` is not restricted). -/
def lsStationary (cy co : ℕ → ℝ) (c_y c_o : ℝ) : Prop := ∀ i ≥ 1, cy i = c_y ∧ co (i + 1) = c_o

/-- LS, p. 337: the initial old's budget `q₁(c₁⁰ − y₁⁰) ≤ 0` has largest element `c₁⁰ = y₁⁰`. -/
theorem ls_initial_old {q y : ℝ} (hq : 0 < q) : IsGreatest {c | q * (c - y) ≤ 0} y :=
  ⟨by simp, fun c hc => by
    by_contra h
    push Not at h
    have : 0 < q * (c - y) := mul_pos hq (by linarith)
    exact absurd hc (not_le.2 this)⟩

/-- LS, (9.2.3), p. 333: an equilibrium allocation is feasible. -/
theorem eq_9_2_3_of_equilibrium {u : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {T : ℝ}
    (he : lsT0Equilibrium u yy yo q cy co T) : lsFeasible yy yo cy co := by
  intro t ht
  rcases Nat.lt_or_ge t 2 with h | h
  · obtain rfl : t = 1 := by omega
    exact he.2.2.2.2
  · exact (he.2.2.2.1 t h).le

/-- The tangent line of a concave function lies above it: `u z ≤ u x + u'(x)(z − x)`. -/
theorem ls_concave_tangent {u : ℝ → ℝ} {d x z : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hx : 0 < x) (hz : 0 < z) (hd : HasDerivAt u d x) : u z ≤ u x + d * (z - x) := by
  rcases lt_trichotomy x z with h | rfl | h
  · have := hc.slope_le_of_hasDerivAt hx hz h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := hc.le_slope_of_hasDerivAt hz hx h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-- **Sufficiency of the first-order conditions** (LS, (9.2.2), p. 333). With `u` concave,
a positive bundle on the budget line with `μq₁ = u'(x)`, `μq₂ = u'(y)`, `μ ≥ 0`, is optimal. -/
theorem ls_opt_of_foc {u u' : ℝ → ℝ} {q₁ q₂ e₁ e₂ x y μ : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hx : 0 < x) (hy : 0 < y) (hμ : 0 ≤ μ)
    (h1 : μ * q₁ = u' x) (h2 : μ * q₂ = u' y) (hb : q₁ * x + q₂ * y = q₁ * e₁ + q₂ * e₂) :
    lsHouseholdOpt u q₁ q₂ e₁ e₂ x y := by
  refine ⟨hx, hy, hb.le, fun x' y' hx' hy' hb' => ?_⟩
  have t1 := ls_concave_tangent hc hx hx' (hd x hx)
  have t2 := ls_concave_tangent hc hy hy' (hd y hy)
  rw [← h1] at t1
  rw [← h2] at t2
  have : μ * (q₁ * (x' - x) + q₂ * (y' - y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  nlinarith

/-- **Necessity of the first-order conditions** (LS, (9.2.2a)–(9.2.2b), p. 333). At an optimum
with `u` differentiable at `x`, `y` and `u'(x) > 0`, there is `μ > 0` with `μqᵢ⁰ = u'(cᵢⁱ)` and
`μq_{i+1}⁰ = u'(c_{i+1}ⁱ)`: perturbing along the budget line, `s ↦ u(x + q₂s) + u(y − q₁s)` has a
local maximum at `0`. -/
theorem eq_9_2_2 {u : ℝ → ℝ} {q₁ q₂ e₁ e₂ x y dx dy : ℝ} (hq₁ : 0 < q₁)
    (h : lsHouseholdOpt u q₁ q₂ e₁ e₂ x y) (hdx : HasDerivAt u dx x) (hdy : HasDerivAt u dy y)
    (hpos : 0 < dx) : ∃ μ, 0 < μ ∧ μ * q₁ = dx ∧ μ * q₂ = dy := by
  obtain ⟨hx, hy, hb, hopt⟩ := h
  set φ : ℝ → ℝ := fun s => u (x + q₂ * s) + u (y - q₁ * s) with hφ
  have e1 : Tendsto (fun s : ℝ => x + q₂ * s) (𝓝 0) (𝓝 x) := by
    have := (tendsto_const_nhds (x := x)).add ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul q₂)
    simpa using this
  have e2 : Tendsto (fun s : ℝ => y - q₁ * s) (𝓝 0) (𝓝 y) := by
    have := (tendsto_const_nhds (x := y)).sub ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul q₁)
    simpa using this
  have hmax : IsLocalMax φ 0 := by
    filter_upwards [e1.eventually (lt_mem_nhds hx), e2.eventually (lt_mem_nhds hy)] with s h1 h2
    have := hopt _ _ h1 h2 (by nlinarith)
    simpa [hφ] using this
  have d1 : HasDerivAt (fun s : ℝ => x + q₂ * s) q₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul q₂).const_add x
  have d2 : HasDerivAt (fun s : ℝ => y - q₁ * s) (-q₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul q₁).const_sub y
  have dφ : HasDerivAt φ (dx * q₂ + dy * (-q₁)) 0 :=
    (hdx.comp_of_eq 0 d1 (by simp)).add (hdy.comp_of_eq 0 d2 (by simp))
  have h0 := hmax.hasDerivAt_eq_zero dφ
  refine ⟨dx / q₁, div_pos hpos hq₁, by field_simp, ?_⟩
  field_simp
  linarith

/-- A function with positive derivative on `(0, ∞)` is strictly increasing there. -/
theorem ls_strictMonoOn_of_deriv {u u' : ℝ → ℝ} (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hp : ∀ c, 0 < c → 0 < u' c) : StrictMonoOn u (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun c hc => (hd c hc).continuousAt.continuousWithinAt
  · intro c hc
    rw [interior_Ioi] at hc
    rw [(hd c hc).deriv]
    exact hp c hc

/-- LS, p. 333: with `u` strictly increasing the budget binds at an optimum. -/
theorem ls_budget_binds {u : ℝ → ℝ} {q₁ q₂ e₁ e₂ x y : ℝ} (hu : StrictMonoOn u (Set.Ioi 0))
    (hq₁ : 0 < q₁) (h : lsHouseholdOpt u q₁ q₂ e₁ e₂ x y) :
    q₁ * x + q₂ * y = q₁ * e₁ + q₂ * e₂ := by
  obtain ⟨hx, hy, hb, hopt⟩ := h
  by_contra hne
  have hlt : q₁ * x + q₂ * y < q₁ * e₁ + q₂ * e₂ := lt_of_le_of_ne hb hne
  set δ := (q₁ * e₁ + q₂ * e₂ - (q₁ * x + q₂ * y)) / q₁ with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) hq₁
  have h1 := hopt (x + δ) y (by linarith) hy (by
    rw [hδ, mul_add, mul_div_cancel₀ _ hq₁.ne']; linarith)
  have h2 : u x < u (x + δ) := hu (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  linarith

/-- Prices can be normalised: `(q₁, q₂)` and `(1, q₂/q₁)` give the same problem. -/
theorem ls_householdOpt_normalise {u : ℝ → ℝ} {q₁ q₂ e₁ e₂ x y : ℝ} (hq₁ : 0 < q₁) :
    lsHouseholdOpt u q₁ q₂ e₁ e₂ x y ↔ lsHouseholdOpt u 1 (q₂ / q₁) e₁ e₂ x y := by
  have key : ∀ a b, q₁ * a + q₂ * b ≤ q₁ * e₁ + q₂ * e₂ ↔
      1 * a + q₂ / q₁ * b ≤ 1 * e₁ + q₂ / q₁ * e₂ := by
    intro a b
    rw [← mul_le_mul_iff_of_pos_left hq₁]
    constructor <;> intro h <;> [skip; skip] <;> (field_simp at h ⊢; linarith)
  unfold lsHouseholdOpt
  simp only [key]

/-- **The offer curve** (LS, (9.2.5), p. 335). With `u` concave, differentiable with `u' > 0`,
and `α = q_{i+1}⁰/qᵢ⁰ > 0`, the household's optimum is the solution of
`cᵢⁱ + αc_{i+1}ⁱ = yᵢⁱ + αy_{i+1}ⁱ` and `u'(c_{i+1}ⁱ)/u'(cᵢⁱ) = α`. -/
theorem eq_9_2_5 {u u' : ℝ → ℝ} {α e₁ e₂ x y : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c) :
    lsHouseholdOpt u 1 α e₁ e₂ x y ↔
      0 < x ∧ 0 < y ∧ x + α * y = e₁ + α * e₂ ∧ u' y / u' x = α := by
  constructor
  · intro h
    have hb := ls_budget_binds (ls_strictMonoOn_of_deriv hd hp) one_pos h
    obtain ⟨μ, hμ, h1, h2⟩ := eq_9_2_2 one_pos h (hd x h.1) (hd y h.2.1) (hp x h.1)
    refine ⟨h.1, h.2.1, by simpa using hb, ?_⟩
    rw [← h1, ← h2, mul_one, mul_div_cancel_left₀ _ hμ.ne']
  · rintro ⟨hx, hy, hb, hα⟩
    have hux := hp x hx
    refine ls_opt_of_foc hc hd hx hy hux.le (by ring) ?_ (by linarith)
    rw [← hα]; field_simp

/-- LS, (9.2.4), p. 333: young endowment `yᵢⁱ = 1 − ε`. -/
noncomputable def lsYoungEndow (ε : ℝ) : ℕ → ℝ := fun _ => 1 - ε

/-- LS, (9.2.4), p. 333: old endowment `y_{i+1}ⁱ = ε` (also `y₁⁰ = ε`). -/
noncomputable def lsOldEndow (ε : ℝ) : ℕ → ℝ := fun _ => ε

/-- Equilibrium H's old consumption: `c₁⁰ = ε` and `c_{i+1}ⁱ = ½`. -/
noncomputable def lsHOld (ε : ℝ) : ℕ → ℝ := fun t => if t ≤ 1 then ε else 1 / 2

/-- **Equilibrium H** (LS, p. 333). With `u` concave and `u' > 0`, `qₜ⁰ = 1`, `cᵢⁱ = c_{i+1}ⁱ = ½`,
`c₁⁰ = ε` is a time-0 equilibrium of (9.2.4). -/
theorem ls_equilibriumH {u u' : ℝ → ℝ} {ε : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c)
    (hε2 : ε < 1 / 2) :
    lsT0Equilibrium u (lsYoungEndow ε) (lsOldEndow ε) (fun _ => 1) (fun _ => 1 / 2)
      (lsHOld ε) 0 := by
  refine ⟨fun _ _ => one_pos, by simp [lsHOld, lsOldEndow], fun i hi => ?_, fun t ht => ?_, ?_⟩
  · have e : lsHOld ε (i + 1) = 1 / 2 := by simp [lsHOld]; omega
    rw [e]
    exact ls_opt_of_foc hc hd (by norm_num) (by norm_num) (hp _ (by norm_num)).le
      (mul_one _) (mul_one _) (by norm_num [lsYoungEndow, lsOldEndow])
  · have e : lsHOld ε t = 1 / 2 := by simp [lsHOld]; omega
    rw [e]; norm_num [lsYoungEndow, lsOldEndow]
  · simp [lsHOld, lsYoungEndow, lsOldEndow]; linarith

/-- LS, p. 334: in equilibrium H, (9.2.3) holds with strict inequality at `t = 1`. -/
theorem ls_equilibriumH_slack {ε : ℝ} (hε2 : ε < 1 / 2) :
    (fun _ : ℕ => (1 : ℝ) / 2) 1 + lsHOld ε 1 < lsYoungEndow ε 1 + lsOldEndow ε 1 := by
  simp [lsHOld, lsYoungEndow, lsOldEndow]; linarith

/-- LS, p. 334: with `u` strictly concave, `α = u'(ε)/u'(1 − ε) > 1` for `0 < ε < ½`. -/
theorem ls_alphaL_gt_one {u u' : ℝ → ℝ} {ε : ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) : 1 < u' ε / u' (1 - ε) := by
  have h1 : ε < 1 - ε := by linarith
  have h2 := hc.slope_lt_of_hasDerivAt (Set.mem_Ioi.2 hε) (Set.mem_Ioi.2 (by linarith)) h1
    (hd ε hε)
  have h3 := hc.lt_slope_of_hasDerivAt (Set.mem_Ioi.2 hε) (Set.mem_Ioi.2 (by linarith)) h1
    (hd (1 - ε) (by linarith))
  rw [one_lt_div (hp _ (by linarith))]
  linarith

/-- **Equilibrium L** (LS, p. 334). With `u` concave and `u' > 0`, autarky `cₜⁱ = yₜⁱ` with
`q₁⁰ = 1`, `q_{t+1}⁰/qₜ⁰ = α = u'(ε)/u'(1 − ε)` (`qₜ⁰ = α^{t−1}`) is a time-0 equilibrium. -/
theorem ls_equilibriumL {u u' : ℝ → ℝ} {ε : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) :
    lsT0Equilibrium u (lsYoungEndow ε) (lsOldEndow ε)
      (fun t => (u' ε / u' (1 - ε)) ^ (t - 1)) (lsYoungEndow ε) (lsOldEndow ε) 0 := by
  have hy : 0 < u' (1 - ε) := hp _ (by linarith)
  have hα : 0 < u' ε / u' (1 - ε) := div_pos (hp ε hε) hy
  refine ⟨fun t _ => pow_pos hα _, by simp [lsOldEndow], fun i hi => ?_, fun t _ => rfl, le_rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ls_opt_of_foc hc hd (by simp [lsYoungEndow]; linarith) (by simp [lsOldEndow]; linarith)
    (div_pos hy (pow_pos hα j)).le ?_ ?_ rfl
  · simp [lsYoungEndow]; field_simp
  · simp only [lsOldEndow]; rw [pow_succ]; field_simp

/-- **H Pareto dominates L** (LS, §9.2.2, p. 334). With `u` strictly concave every generation
`i ≥ 1` is strictly better off in H (`2u(½) > u(1 − ε) + u(ε)`); the initial old consume `ε` in
both. -/
theorem ls_H_dominates_L {u : ℝ → ℝ} {ε : ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    u (1 - ε) + u ε < u (1 / 2) + u (1 / 2) ∧ lsHOld ε 1 = lsOldEndow ε 1 := by
  refine ⟨?_, by simp [lsHOld, lsOldEndow]⟩
  have := hc.2 (Set.mem_Ioi.2 (show (0 : ℝ) < 1 - ε by linarith)) (Set.mem_Ioi.2 hε)
    (by linarith : (1 - ε) ≠ ε) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • (1 - ε) + (1 / 2 : ℝ) • ε = 1 / 2 := by simp [smul_eq_mul]; ring
  rw [e, smul_eq_mul, smul_eq_mul] at this
  linarith

/-- **L violates the finite-value hypothesis of the first welfare theorem** (LS, p. 334). At L's
prices `qₜ⁰ = α^{t−1}`, `α ≥ 1`, the value `Σₜ qₜ⁰(yₜᵗ + yₜ^{t−1})` of the aggregate endowment is
infinite. -/
theorem ls_L_infinite_value {α ε : ℝ} (hα : 1 ≤ α) :
    ¬ Summable (fun t : ℕ => α ^ (t - 1) * (lsYoungEndow ε t + lsOldEndow ε t)) := by
  intro hs
  have h := hs.tendsto_atTop_zero
  simp only [lsYoungEndow, lsOldEndow, sub_add_cancel, mul_one] at h
  have hge : ∀ t : ℕ, 1 ≤ α ^ (t - 1) := fun t => one_le_pow₀ hα
  have := ge_of_tendsto h (Eventually.of_forall hge)
  linarith

/-- LS, p. 334: equilibrium H leaves `½ − ε` of the date-1 good unconsumed; giving it to the
initial old (`c₁⁰ = ½`) is feasible, makes them strictly better off, and leaves every later
generation's allocation unchanged. -/
theorem ls_H_giveaway {ε : ℝ} (hε2 : ε < 1 / 2) :
    lsFeasible (lsYoungEndow ε) (lsOldEndow ε) (fun _ => 1 / 2) (fun _ => 1 / 2) ∧
      lsHOld ε 1 < 1 / 2 ∧ ∀ t ≥ 2, lsHOld ε t = 1 / 2 := by
  refine ⟨fun t _ => by norm_num [lsYoungEndow, lsOldEndow], by simp [lsHOld]; linarith,
    fun t ht => by simp [lsHOld]; omega⟩

/-- **Gale's machine** (LS, (9.2.6), p. 336). In an equilibrium, each `(cᵢⁱ, c_{i+1}ⁱ)` lies on the
offer curve at `αᵢ = q_{i+1}⁰/qᵢ⁰` (9.2.6a) and `cᵢⁱ + cᵢ^{i−1} = yᵢⁱ + yᵢ^{i−1}` for `i ≥ 2`
(9.2.6b). -/
theorem eq_9_2_6 {u u' : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {T : ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hp : ∀ c, 0 < c → 0 < u' c) (he : lsT0Equilibrium u yy yo q cy co T) :
    (∀ i ≥ 1, cy i + q (i + 1) / q i * co (i + 1) = yy i + q (i + 1) / q i * yo (i + 1) ∧
      u' (co (i + 1)) / u' (cy i) = q (i + 1) / q i) ∧
      ∀ i ≥ 2, cy i + co i = yy i + yo i := by
  refine ⟨fun i hi => ?_, he.2.2.2.1⟩
  have h := (ls_householdOpt_normalise (he.1 i hi)).1 (he.2.2.1 i hi)
  obtain ⟨-, -, h1, h2⟩ := (eq_9_2_5 hc hd hp).1 h
  exact ⟨h1, h2⟩

/-- **Equilibrium prices, corrected** (LS, p. 336). In an equilibrium
`q_{i+1}⁰ = qᵢ⁰ · u'(c_{i+1}ⁱ)/u'(cᵢⁱ)`: (9.2.2) determines price ratios, not `qᵢ⁰ = u'(cᵢⁱ)`. -/
theorem ls_gale_price {u u' : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {T : ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hp : ∀ c, 0 < c → 0 < u' c) (he : lsT0Equilibrium u yy yo q cy co T) :
    ∀ i ≥ 1, q (i + 1) = q i * (u' (co (i + 1)) / u' (cy i)) := by
  intro i hi
  rw [((eq_9_2_6 hc hd hp he).1 i hi).2]
  field_simp [(he.1 i hi).ne']

/-- Log utility satisfies the hypotheses: strictly concave on `(0, ∞)` with derivative
`c⁻¹ > 0`. -/
theorem ls_log_hyps :
    StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (∀ c : ℝ, 0 < c → HasDerivAt Real.log c⁻¹ c) ∧ ∀ c : ℝ, 0 < c → 0 < c⁻¹ :=
  ⟨strictConcaveOn_log_Ioi, fun _ hc => Real.hasDerivAt_log hc.ne', fun _ hc => inv_pos.2 hc⟩

/-- Equilibrium H for log utility (LS, p. 333). -/
theorem ls_equilibriumH_log {ε : ℝ} (hε2 : ε < 1 / 2) :
    lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) (fun _ => 1) (fun _ => 1 / 2)
      (lsHOld ε) 0 :=
  ls_equilibriumH ls_log_hyps.1.concaveOn ls_log_hyps.2.1 ls_log_hyps.2.2 hε2

/-- Equilibrium L for log utility (LS, p. 334): `α = u'(ε)/u'(1 − ε) = (1 − ε)/ε`. -/
theorem ls_equilibriumL_log {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε)
      (fun t => ((1 - ε) / ε) ^ (t - 1)) (lsYoungEndow ε) (lsOldEndow ε) 0 := by
  have h := ls_equilibriumL (u' := fun c => c⁻¹) ls_log_hyps.1.concaveOn ls_log_hyps.2.1
    ls_log_hyps.2.2 hε hε2
  have e : ε⁻¹ / (1 - ε)⁻¹ = (1 - ε) / ε := by field_simp
  simpa only [e] using h

/-- **The book's price formula fails** (LS, p. 336; correction). For log utility and the
autarkic allocation of equilibrium L, the prices `qᵢ⁰ = u'(cᵢⁱ) = 1/(1 − ε)` do not support it:
at `α = 1` the young demand `½ ≠ 1 − ε`. -/
theorem ls_gale_price_counterexample {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ¬ lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) (fun i => (lsYoungEndow ε i)⁻¹)
      (lsYoungEndow ε) (lsOldEndow ε) 0 := by
  intro he
  have hq : (0 : ℝ) < (1 - ε)⁻¹ := inv_pos.2 (by linarith)
  have h := (ls_householdOpt_normalise hq).1 (he.2.2.1 1 le_rfl)
  simp only [lsYoungEndow, lsOldEndow, div_self hq.ne'] at h
  obtain ⟨hx, hy, hb, hopt⟩ := h
  have := (ls_log_saving (e₁ := 1 - ε) (e₂ := ε) one_pos hx hy (by linarith)).1
    (fun x' y' hx' hy' hb' =>
    hopt x' y' hx' hy' (by linarith))
  linarith [this.1]

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Computing equilibria: Examples 2 and 5 (log utility)

LS, §9.2.4, Examples 1, 2 and 5, pp. 337–341. Log utility, endowment (9.2.4) `(1 − ε, ε)`,
`0 < ε < ½`. We allow an aggregate supply shifter `D` (`lsT0EquilibriumD`; `D = d` is the Lucas
tree of Example 3, `D = −g` the government of Example 4, both in `ExamplesTreeGovt`) and write
`αᵢ = q_{i+1}⁰/qᵢ⁰` (`lsAlpha`).

* **Characterisation** (`ls_log_equilibrium_iff`): an equilibrium is exactly a positive price
  sequence whose `αᵢ` satisfy (9.2.8) — equivalently (9.2.9), or (9.2.7) with `D` (`eq_9_2_8_iff`)
  — with the offer curve `cᵢⁱ = ½(1 − ε + αᵢε)`, `c_{i+1}ⁱ = cᵢⁱ/αᵢ`, and the date-1 constraint
  `½(1 − ε + α₁ε) + ε + T ≤ 1 + D`.
* **Example 5.** (9.2.9) is the Möbius map with fixed points `1` and `θ = (1 − ε)/ε`
  (`ls_eq_9_2_9_mob`). Every equilibrium has `αᵢ ≥ 1` (`ls_log_alpha_ge_one`) and
  `α₁ ≤ θ` (`ls_example5_alpha1_le`); conversely every `α₁ ∈ [1, θ]` starts an equilibrium
  (`ls_example5_equilibrium`); for `α₁ > 1`, `αᵢ → θ = u'(ε)/u'(1 − ε)` (`ls_example5_tendsto`,
  `ls_example5_theta_eq`); `αᵢ ≡ 1` is equilibrium H; `1` is unstable and `θ` stable
  (`ls_example5_stability`).
* **Example 2** (endowment `δ` "at `t = +∞`"): the initial old's wealth `q₁ε + δ lim qₜ` requires
  a finite limit (`lsEx2Equilibrium`). Every equilibrium has `qₜ⁰ = q₁⁰` and `δ ≤ ½ − ε`
  (`ls_example2_unique`); for `0 ≤ δ ≤ ½ − ε` it exists (`ls_example2_exists`).

**Corrections.**
1. (p. 341) "α₁ < 1 will not work because (9.2.8) implies that the tail of `{αᵢ}` is an unbounded
   negative sequence" is false: the true reason is that some `αᵢ ≤ 0` (`ls_example5_below_one`);
   with `ε = 1/5`, `α₁ = 19/20` the sequence is `15/19, −1/15, 65, …` and converges to `4`
   (`ls_example5_tail_counterexample`).
2. (p. 341) "So is any `αᵢ` sequence satisfying (9.2.8) and `α₁ ≥ 1`" omits `α₁ ≤ (1 − ε)/ε`:
   for `α₁ > (1 − ε)/ε` the young demand `c₁¹ > 1 − ε`, infeasible at date 1
   (`ls_example5_alpha1_le`, `ls_example5_above_theta`).
3. (p. 337) Example 2 with `δ = 1 − ε` has **no** equilibrium (`ls_example2_printed`): at
   `qₜ⁰ = 1` the initial old would consume `ε + δ = 1`, leaving nothing for the young, who demand
   `½`. The claim holds for `0 ≤ δ ≤ ½ − ε` (`ls_example2_exists`, `ls_example2_unique`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, Examples 3–4, pp. 338–340: a time-0 equilibrium in which the date-`t` aggregate supply is
`yₜᵗ + yₜ^{t−1} + D` (`D = d`: the tree's dividend; `D = −g`: government purchases), with
transfer `T` to the initial old and free disposal at `t = 1`. -/
def lsT0EquilibriumD (u : ℝ → ℝ) (yy yo q cy co : ℕ → ℝ) (T D : ℝ) : Prop :=
  (∀ t ≥ 1, 0 < q t) ∧ co 1 = yo 1 + T ∧
    (∀ i ≥ 1, lsHouseholdOpt u (q i) (q (i + 1)) (yy i) (yo (i + 1)) (cy i) (co (i + 1))) ∧
    (∀ t ≥ 2, cy t + co t = yy t + yo t + D) ∧ cy 1 + co 1 ≤ yy 1 + yo 1 + D

/-- With `D = 0`, `lsT0EquilibriumD` is the equilibrium of §9.2. -/
theorem ls_T0_eq_D_zero {u : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {T : ℝ} :
    lsT0EquilibriumD u yy yo q cy co T 0 ↔ lsT0Equilibrium u yy yo q cy co T := by
  simp [lsT0EquilibriumD, lsT0Equilibrium]

/-- LS, p. 335: `αᵢ = q_{i+1}⁰/qᵢ⁰`, the reciprocal of the gross interest rate. -/
noncomputable def lsAlpha (q : ℕ → ℝ) (i : ℕ) : ℝ := q (i + 1) / q i

/-- **The log offer curve** (LS, Example 5, p. 340): at prices `(q₁, q₂)`, `α = q₂/q₁`, the
optimum is `c₁ = ½(e₁ + αe₂)`, `c₂ = c₁/α`. -/
theorem ls_log_household {q₁ q₂ e₁ e₂ x y : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    lsHouseholdOpt Real.log q₁ q₂ e₁ e₂ x y ↔
      0 < x ∧ 0 < y ∧ x = (e₁ + q₂ / q₁ * e₂) / 2 ∧ y = x / (q₂ / q₁) := by
  rw [ls_householdOpt_normalise hq₁]
  have hα : 0 < q₂ / q₁ := div_pos hq₂ hq₁
  constructor
  · rintro ⟨hx, hy, hb, hopt⟩
    simp only [one_mul] at hb hopt
    exact ⟨hx, hy, (ls_log_saving hα hx hy hb).1 hopt⟩
  · rintro ⟨hx, hy, h1, h2⟩
    have hb : x + q₂ / q₁ * y = e₁ + q₂ / q₁ * e₂ := by
      rw [h2, mul_div_cancel₀ _ hα.ne', h1]; ring
    refine ⟨hx, hy, by simp only [one_mul]; exact hb.le, ?_⟩
    simp only [one_mul]
    exact (ls_log_saving hα hx hy hb.le).2 ⟨h1, h2⟩

/-- **(9.2.8) ⇔ (9.2.9), and (9.2.7)** (LS, pp. 340, 341). With offer curves, market clearing at
date `i`, `(1 − ε + α_{i−1}ε)/(2α_{i−1}) + ½(1 − ε + αᵢε) = 1 + D`, is equivalent to
`αᵢ = (1 + 2D)/ε − (ε⁻¹ − 1)/α_{i−1}`; `D = 0` is (9.2.8) ⇔ (9.2.9), `D = d` is (9.2.7). -/
theorem eq_9_2_8_iff {ε D a b : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    (1 - ε + a * ε) / (2 * a) + (1 - ε + b * ε) / 2 = 1 + D ↔
      b = (1 + 2 * D) / ε - (ε⁻¹ - 1) / a := by
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, (9.2.9), p. 340: `ε⁻¹ − (ε⁻¹ − 1)/a` is the Möbius map with fixed points `1` and
`θ = (1 − ε)/ε`. -/
theorem ls_eq_9_2_9_mob {ε a : ℝ} (hε : 0 < ε) :
    (1 + 2 * 0) / ε - (ε⁻¹ - 1) / a = lsMob 1 ((1 - ε) / ε) a := by
  unfold lsMob
  have : (ε⁻¹ - 1) = (1 - ε) / ε := by field_simp
  rw [this]
  field_simp
  ring

/-- **Characterisation of the log equilibria** (LS, Example 5, pp. 340–341, with the supply
shifter `D` of Examples 3–4). For `0 < ε < 1`: an equilibrium with transfer `T` is exactly a
positive price sequence and the offer-curve allocation such that the `αᵢ` satisfy
`α_{i+1} = (1 + 2D)/ε − (ε⁻¹ − 1)/αᵢ` for `i ≥ 1` and `½(1 − ε + α₁ε) + ε + T ≤ 1 + D`. -/
theorem ls_log_equilibrium_iff {ε T D : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co T D ↔
      (∀ t ≥ 1, 0 < q t) ∧ co 1 = ε + T ∧
        (∀ i ≥ 1, cy i = (1 - ε + lsAlpha q i * ε) / 2 ∧ co (i + 1) = cy i / lsAlpha q i) ∧
        (∀ i ≥ 1, lsAlpha q (i + 1) = (1 + 2 * D) / ε - (ε⁻¹ - 1) / lsAlpha q i) ∧
        (1 - ε + lsAlpha q 1 * ε) / 2 + ε + T ≤ 1 + D := by
  have hαpos : ∀ q : ℕ → ℝ, (∀ t ≥ 1, 0 < q t) → ∀ i ≥ 1, 0 < lsAlpha q i :=
    fun q hq i hi => div_pos (hq (i + 1) (by omega)) (hq i hi)
  constructor
  · rintro ⟨hq, hco, hopt, hmkt, h1⟩
    have hoc : ∀ i ≥ 1, cy i = (1 - ε + lsAlpha q i * ε) / 2 ∧ co (i + 1) = cy i / lsAlpha q i := by
      intro i hi
      obtain ⟨-, -, e1, e2⟩ := (ls_log_household (hq i hi) (hq (i + 1) (by omega))).1 (hopt i hi)
      exact ⟨by rw [e1]; simp [lsYoungEndow, lsOldEndow, lsAlpha], e2⟩
    refine ⟨hq, by simpa [lsOldEndow] using hco, hoc, fun i hi => ?_, ?_⟩
    · have hm := hmkt (i + 1) (by omega)
      rw [(hoc (i + 1) (by omega)).1, (hoc i hi).2, (hoc i hi).1] at hm
      simp only [lsYoungEndow, lsOldEndow] at hm
      refine (eq_9_2_8_iff hε (hαpos q hq i hi)).1 ?_
      have e : (1 - ε + lsAlpha q i * ε) / (2 * lsAlpha q i) =
          (1 - ε + lsAlpha q i * ε) / 2 / lsAlpha q i := by rw [div_div]
      linarith
    · rw [(hoc 1 le_rfl).1, hco] at h1
      simp only [lsYoungEndow, lsOldEndow] at h1
      linarith
  · rintro ⟨hq, hco, hoc, hrec, h1⟩
    refine ⟨hq, by simpa [lsOldEndow] using hco, fun i hi => ?_, fun t ht => ?_, ?_⟩
    · have hα := hαpos q hq i hi
      have hcy : 0 < cy i := by
        rw [(hoc i hi).1]; nlinarith
      refine (ls_log_household (hq i hi) (hq (i + 1) (by omega))).2
        ⟨hcy, by rw [(hoc i hi).2]; positivity, ?_, (hoc i hi).2⟩
      rw [(hoc i hi).1]; simp [lsYoungEndow, lsOldEndow, lsAlpha]
    · obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
      have hi : 1 ≤ i := by omega
      have hm := (eq_9_2_8_iff (D := D) hε (hαpos q hq i hi)).2 (hrec i hi)
      rw [(hoc (i + 1) (by omega)).1, (hoc i hi).2, (hoc i hi).1]
      simp only [lsYoungEndow, lsOldEndow]
      rw [← sub_eq_zero, ← sub_eq_zero.2 hm]
      field_simp; ring
    · rw [(hoc 1 le_rfl).1, hco]
      simp only [lsYoungEndow, lsOldEndow]
      linarith

/-- The `α` sequence shifted to start at index `0`, for the Möbius lemmas. -/
theorem ls_alpha_mob {ε : ℝ} {q : ℕ → ℝ} (hε : 0 < ε)
    (hrec : ∀ i ≥ 1, lsAlpha q (i + 1) = (1 + 2 * 0) / ε - (ε⁻¹ - 1) / lsAlpha q i) :
    ∀ k, lsAlpha q (k + 1 + 1) = lsMob 1 ((1 - ε) / ε) (lsAlpha q (k + 1)) := fun k => by
  rw [hrec (k + 1) (by omega), ls_eq_9_2_9_mob hε]

/-- **Corrected claim of Example 5** (LS, p. 341). If (9.2.9) holds and `α₁ < 1`, some
`αᵢ ≤ 0`: such a sequence cannot be an equilibrium `α` sequence. -/
theorem ls_example5_below_one {ε : ℝ} {α : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hrec : ∀ i ≥ 1, α (i + 1) = ε⁻¹ - (ε⁻¹ - 1) / α i) (h1 : α 1 < 1) :
    ∃ i ≥ 1, α i ≤ 0 := by
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have hm : ∀ k, α (k + 1 + 1) = lsMob 1 ((1 - ε) / ε) (α (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ← ls_eq_9_2_9_mob hε]; ring
  obtain ⟨k, hk⟩ := ls_mob_hits_nonpos (a := fun k => α (k + 1)) one_pos hθ hm h1
  exact ⟨k + 1, by omega, hk⟩

/-- **Every log equilibrium has `αᵢ ≥ 1`** (LS, p. 341). With `D = 0` and any transfer `T`:
`α₁ < 1` would make some `αᵢ ≤ 0`; and `α ≥ 1` is preserved by (9.2.9). -/
theorem ls_log_alpha_ge_one {ε T : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (he : lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co T) :
    ∀ i ≥ 1, 1 ≤ lsAlpha q i := by
  obtain ⟨hq, -, -, hrec, -⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 (ls_T0_eq_D_zero.2 he)
  have hpos : ∀ i ≥ 1, 0 < lsAlpha q i := fun i hi => div_pos (hq (i + 1) (by omega)) (hq i hi)
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have hm := ls_alpha_mob hε hrec
  have h1 : 1 ≤ lsAlpha q 1 := by
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := ls_mob_hits_nonpos (a := fun k => lsAlpha q (k + 1)) one_pos hθ hm h
    exact absurd (hpos (k + 1) (by omega)) (not_lt.2 hk)
  have key : ∀ k, 1 ≤ lsAlpha q (k + 1) := by
    intro k
    induction k with
    | zero => exact h1
    | succ k ih =>
      have hk0 : 0 < lsAlpha q (k + 1) := by linarith
      rw [hm k]
      have := ls_mob_sub_r (r := 1) (s := (1 - ε) / ε) hk0.ne'
      have : 0 ≤ (1 - ε) / ε * (lsAlpha q (k + 1) - 1) / lsAlpha q (k + 1) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hk0.le
      linarith
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact key k

/-- **The upper bound on `α₁`** (LS, p. 341; correction). With free disposal only at date 1 and
`c₁⁰ = ε`, an equilibrium has `α₁ ≤ θ = (1 − ε)/ε`: otherwise `c₁¹ = ½(1 − ε + α₁ε) > 1 − ε`. -/
theorem ls_example5_alpha1_le {ε : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (he : lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co 0) :
    lsAlpha q 1 ≤ (1 - ε) / ε := by
  obtain ⟨-, -, -, -, h1⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 (ls_T0_eq_D_zero.2 he)
  rw [le_div_iff₀ hε]
  linarith

/-- LS, p. 341 (correction): a sequence satisfying (9.2.9) with `α₁ > (1 − ε)/ε` (so `α₁ ≥ 1`)
is not an equilibrium. -/
theorem ls_example5_above_theta {ε : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (h1 : (1 - ε) / ε < lsAlpha q 1) :
    ¬ lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co 0 :=
  fun he => absurd (ls_example5_alpha1_le hε hε2 he) (not_le.2 h1)

/-- Prices built from an `α` sequence: `q₁ = 1`, `q_{t+1} = qₜαₜ`. -/
noncomputable def lsPricesOf (α : ℕ → ℝ) (t : ℕ) : ℝ := ∏ s ∈ Finset.Ico 1 t, α s

/-- `lsPricesOf α` has ratios `α`: `q_{t+1}/qₜ = αₜ` when `α > 0`. -/
theorem ls_pricesOf_alpha {α : ℕ → ℝ} (hα : ∀ s ≥ 1, 0 < α s) :
    (∀ t ≥ 1, 0 < lsPricesOf α t) ∧ ∀ t ≥ 1, lsAlpha (lsPricesOf α) t = α t := by
  have hpos : ∀ t ≥ 1, 0 < lsPricesOf α t := fun t _ =>
    Finset.prod_pos fun s hs => hα s (Finset.mem_Ico.1 hs).1
  refine ⟨hpos, fun t ht => ?_⟩
  unfold lsAlpha
  rw [lsPricesOf, Finset.prod_Ico_succ_top ht, ← lsPricesOf, mul_div_cancel_left₀ _ (hpos t ht).ne']

/-- **Example 5: every `α₁ ∈ [1, θ]` starts an equilibrium** (LS, pp. 337, 341). The sequence
from (9.2.9), prices `lsPricesOf α`, the offer-curve allocation and `c₁⁰ = ε` form an
equilibrium. (`α₁ = 1` gives equilibrium H, `α₁ = θ` equilibrium L.) -/
theorem ls_example5_equilibrium {ε : ℝ} {α : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hrec : ∀ i ≥ 1, α (i + 1) = ε⁻¹ - (ε⁻¹ - 1) / α i) (h1 : 1 ≤ α 1)
    (h2 : α 1 ≤ (1 - ε) / ε) :
    lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) (lsPricesOf α)
      (fun i => (1 - ε + α i * ε) / 2)
      (fun t => if t ≤ 1 then ε else (1 - ε + α (t - 1) * ε) / 2 / α (t - 1)) 0 := by
  have hm : ∀ k, α (k + 1 + 1) = lsMob 1 ((1 - ε) / ε) (α (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ← ls_eq_9_2_9_mob hε]; ring
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have hge : ∀ k, 1 ≤ α (k + 1) := by
    intro k
    induction k with
    | zero => exact h1
    | succ k ih =>
      have hk0 : 0 < α (k + 1) := by linarith
      rw [hm k]
      have := ls_mob_sub_r (r := 1) (s := (1 - ε) / ε) hk0.ne'
      have : 0 ≤ (1 - ε) / ε * (α (k + 1) - 1) / α (k + 1) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hk0.le
      linarith
  have hpos : ∀ s ≥ 1, 0 < α s := fun s hs => by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    linarith [hge k]
  obtain ⟨hq, hqα⟩ := ls_pricesOf_alpha hpos
  rw [← ls_T0_eq_D_zero, ls_log_equilibrium_iff hε (by linarith)]
  refine ⟨hq, by simp, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hqα i hi]
    refine ⟨rfl, ?_⟩
    simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
  · rw [hqα (i + 1) (by omega), hqα i hi, hrec i hi]; ring
  · rw [hqα 1 le_rfl]
    rw [le_div_iff₀ hε] at h2
    linarith

/-- LS, p. 341: for log utility `θ = (1 − ε)/ε = u'(ε)/u'(1 − ε)`. -/
theorem ls_example5_theta_eq {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) / ε = ε⁻¹ / (1 - ε)⁻¹ := by
  have : 1 - ε ≠ 0 := by linarith
  field_simp

/-- **Example 5: convergence to autarky** (LS, pp. 337, 341). In an equilibrium with `α₁ > 1`,
`αᵢ → (1 − ε)/ε`, the interest factor of the autarkic equilibrium L. -/
theorem ls_example5_tendsto {ε T : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (he : lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co T)
    (h1 : 1 < lsAlpha q 1) : Tendsto (lsAlpha q) atTop (𝓝 ((1 - ε) / ε)) := by
  obtain ⟨-, -, -, hrec, -⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 (ls_T0_eq_D_zero.2 he)
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have := ls_mob_tendsto (a := fun k => lsAlpha q (k + 1)) one_pos hθ (ls_alpha_mob hε hrec) h1
  exact (tendsto_add_atTop_iff_nat 1).1 this

/-- **Example 5: stability** (LS, p. 341). For (9.2.9), the equilibrium `α = 1` is unstable
(`|g(a) − 1| > |a − 1|` for `0 < a < θ`, `a ≠ 1`) and the autarkic `α = θ` is stable
(`|g(a) − θ| < |a − θ|` for `a > 1`, `a ≠ θ`). -/
theorem ls_example5_stability {ε a : ℝ} (hε : 0 < ε) :
    (0 < a → a < (1 - ε) / ε → a ≠ 1 →
      |a - 1| < |ε⁻¹ - (ε⁻¹ - 1) / a - 1|) ∧
    (1 < a → a ≠ (1 - ε) / ε →
      |ε⁻¹ - (ε⁻¹ - 1) / a - (1 - ε) / ε| < |a - (1 - ε) / ε|) := by
  have e : ε⁻¹ - (ε⁻¹ - 1) / a = lsMob 1 ((1 - ε) / ε) a := by
    rw [← ls_eq_9_2_9_mob hε]; ring
  rw [e]
  exact ⟨fun h0 h1 h2 => ls_mob_unstable_r h0 h1 h2, fun h1 h2 => ls_mob_stable_s one_pos h1 h2⟩

/-- **Counterexample to the printed reason** (LS, p. 341). With `ε = 1/5` and `α₁ = 19/20`,
(9.2.9) gives `α₂ = 15/19`, `α₃ = −1/15 < 0`, `α₄ = 65`, after which the sequence converges to
`(1 − ε)/ε = 4`: the tail is neither negative nor unbounded. -/
theorem ls_example5_tail_counterexample {α : ℕ → ℝ}
    (hrec : ∀ i ≥ 1, α (i + 1) = (1 / 5 : ℝ)⁻¹ - ((1 / 5 : ℝ)⁻¹ - 1) / α i)
    (h1 : α 1 = 19 / 20) :
    α 2 = 15 / 19 ∧ α 3 = -1 / 15 ∧ α 4 = 65 ∧ Tendsto α atTop (𝓝 4) := by
  have h2 : α 2 = 15 / 19 := by rw [hrec 1 le_rfl, h1]; norm_num
  have h3 : α 3 = -1 / 15 := by rw [hrec 2 (by norm_num), h2]; norm_num
  have h4 : α 4 = 65 := by rw [hrec 3 (by norm_num), h3]; norm_num
  refine ⟨h2, h3, h4, ?_⟩
  have hm : ∀ k, α (k + 1 + 4) = lsMob 1 4 (α (k + 4)) := fun k => by
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, hrec (k + 4) (by omega)]
    unfold lsMob; norm_num
  have := ls_mob_tendsto (a := fun k => α (k + 4)) one_pos (by norm_num) hm (by
    simp only [zero_add]; rw [h4]; norm_num)
  exact (tendsto_add_atTop_iff_nat 4).1 this

/-- LS, Example 2, p. 337: the economy with `δ` units "at `t = +∞`". The initial old's wealth is
`q₁⁰ε + δ lim qₜ⁰`; an equilibrium requires that limit to exist (finite wealth) and the initial
old to consume `ε + δ L/q₁⁰`. -/
def lsEx2Equilibrium (ε δ : ℝ) (q cy co : ℕ → ℝ) : Prop :=
  ∃ L, Tendsto q atTop (𝓝 L) ∧
    lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co (δ * L / q 1)

/-- Prices grow at least geometrically when every `αᵢ ≥ m`: `q_{k+1} ≥ q₁mᵏ`. -/
theorem ls_prices_ge_pow {q : ℕ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hq : ∀ t ≥ 1, 0 < q t)
    (hα : ∀ i ≥ 1, m ≤ lsAlpha q i) : ∀ k, q 1 * m ^ k ≤ q (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hq1 := hq (k + 1) (by omega)
    have e : q (k + 1 + 1) = q (k + 1) * lsAlpha q (k + 1) := by
      unfold lsAlpha; field_simp
    rw [e, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (hα (k + 1) (by omega)) hm hq1.le

/-- **Example 2: the only equilibrium has constant prices** (LS, p. 337, corrected). Every
equilibrium has `qₜ⁰ = q₁⁰` for all `t ≥ 1`, and then necessarily `δ ≤ ½ − ε`. -/
theorem ls_example2_unique {ε δ : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (he : lsEx2Equilibrium ε δ q cy co) :
    (∀ t ≥ 1, q t = q 1) ∧ δ ≤ 1 / 2 - ε := by
  obtain ⟨L, hL, he⟩ := he
  have hge := ls_log_alpha_ge_one hε hε2 he
  obtain ⟨hq, hco, -, hrec, h1⟩ := (ls_log_equilibrium_iff hε (by linarith)).1
    (ls_T0_eq_D_zero.2 he)
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have hα1 : lsAlpha q 1 = 1 := by
    by_contra hne
    have hgt : 1 < lsAlpha q 1 := lt_of_le_of_ne (hge 1 le_rfl) (Ne.symm hne)
    have hlow := ls_mob_lower (a := fun k => lsAlpha q (k + 1)) one_pos hθ (ls_alpha_mob hε hrec)
      hgt
    set m := min (lsAlpha q 1) ((1 - ε) / ε)
    have hm1 : 1 < m := lt_min hgt hθ
    have hgrow := ls_prices_ge_pow (by linarith) hq (fun i hi => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact hlow k)
    have hev1 : ∀ᶠ k in atTop, q (k + 1) < L + 1 :=
      ((tendsto_add_atTop_iff_nat 1).2 hL).eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ k : ℕ in atTop, (L + 1) / q 1 < m ^ k :=
      (tendsto_pow_atTop_atTop_of_one_lt hm1).eventually_gt_atTop _
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have := hgrow k
    rw [div_lt_iff₀ (hq 1 le_rfl)] at hk2
    linarith
  have hc : ∀ k, lsAlpha q (k + 1) = 1 :=
    ls_mob_const one_ne_zero (ls_alpha_mob hε hrec) hα1
  have hconst : ∀ t ≥ 1, q t = q 1 := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := hc k
      unfold lsAlpha at e
      rw [div_eq_one_iff_eq (hq (k + 1) (by omega)).ne'] at e
      rw [e, ih (by omega)]
  refine ⟨hconst, ?_⟩
  have hL1 : L = q 1 := by
    have : Tendsto q atTop (𝓝 (q 1)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun t ht => (hconst t ht).symm⟩)
    exact tendsto_nhds_unique hL this
  rw [hL1, mul_div_cancel_right₀ _ (hq 1 le_rfl).ne', hα1] at h1
  linarith

/-- **Example 2: existence for `δ ≤ ½ − ε`** (LS, p. 337, corrected). `qₜ⁰ = 1`,
`cᵢⁱ = c_{i+1}ⁱ = ½` and `c₁⁰ = ε + δ` is an equilibrium. -/
theorem ls_example2_exists {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : δ ≤ 1 / 2 - ε) :
    lsEx2Equilibrium ε δ (fun _ => 1) (fun _ => 1 / 2)
      (fun t => if t ≤ 1 then ε + δ else 1 / 2) := by
  refine ⟨1, tendsto_const_nhds, ?_⟩
  rw [← ls_T0_eq_D_zero, ls_log_equilibrium_iff hε (by linarith)]
  refine ⟨fun _ _ => one_pos, by simp, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [lsAlpha, div_one, show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte]
    norm_num
  · simp only [lsAlpha, div_one]; ring
  · simp only [lsAlpha, div_one, mul_one]; linarith

/-- **Example 2 as printed has no equilibrium** (LS, p. 337; correction). With
`δ = 1 − ε` there is no equilibrium: it would need `1 − ε ≤ ½ − ε`. -/
theorem ls_example2_printed {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ¬ ∃ q cy co, lsEx2Equilibrium ε (1 - ε) q cy co := by
  rintro ⟨q, cy, co, he⟩
  have := (ls_example2_unique hε hε2 he).2
  norm_num at this

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Examples 3 (a Lucas tree) and 4 (government purchases), log utility

LS, §9.2.4, Examples 3 and 4, pp. 338–340. Log utility and endowment (9.2.4). The equilibrium
interest factors satisfy (9.2.7), `αᵢ = (1 + 2D)/ε − (ε⁻¹ − 1)/α_{i−1}`, with `D = d` (tree) or
`D = −g` (government); stationary `α` solve `εα² − (1 + 2D)α + (1 − ε) = 0`
(`ls_stationary_quad`). Root counting for quadratics: `ls_quad_two_roots`, `ls_quad_one_root`,
`ls_quad_no_root`. A general sufficiency result: any positive solution of (9.2.7) meeting the
date-1 constraint is an equilibrium (`ls_log_equilibrium_of_alpha`).

* **Example 3.** For `d > 0` the stationary equation has roots `0 < r < 1 < s` (`ls_tree_roots`).
  In an equilibrium (`lsTreeEquilibrium`: the initial old own the tree, wealth
  `q₁⁰ε + dΣₜqₜ⁰`, which must be finite) `αᵢ = r` for all `i` (`ls_tree_unique`): `α₁ > r` drives
  `αᵢ → s > 1`, so `qₜ⁰` does not vanish and the old's wealth is infinite; `α₁ < r` makes some
  `αᵢ ≤ 0`. The stationary `α = r` is an equilibrium (`ls_tree_exists`). The tree's price is
  `p = d/(R − 1)`, `R = 1/r`, with `(p + d)/p = R` (`ls_tree_price`).
* **Example 4.** With `g > 0` every positive stationary `α` exceeds `1`
  (`ls_govt_stationary_gt_one`); there are two, `1 < r < s`, iff
  `g < (√(1 − ε) − √ε)²/2` (`ls_govt_threshold`, `ls_govt_two`); one at equality
  (`ls_govt_peak_unique`); none above (`ls_govt_none`). Every `α₁ ∈ [r, s]` starts an equilibrium
  (`ls_govt_continuum`), and every equilibrium with `α₁ > r` converges to `s`, the
  higher-`α` stationary equilibrium (`ls_govt_converge`).

**Corrections.**
1. (p. 339) "p = Σ_{t=1}^∞ qₜ⁰d, … p = d/(R − 1)": with the normalisation `q₁⁰ = 1` of
   equilibrium L, `Σ_{t≥1} qₜ⁰d = dR/(R − 1) = p + d` is the cum-dividend value; the
   ex-dividend price is `p = Σ_{t≥2} qₜ⁰d/q₁⁰ = d/(R − 1)` (`ls_tree_price`). (The printed
   formula holds if prices are normalised by `q₁⁰ = α`.)
2. (p. 340) "Now there are two stationary equilibria with α > 1" holds only for
   `g < (√(1 − ε) − √ε)²/2`; at equality there is exactly one (`ls_govt_peak_unique`), above it
   none (`ls_govt_none`). This is the Laffer-curve peak of §9.5.1.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **Two roots.** For `a, b, c > 0` with `b² > 4ac`, `ax² − bx + c = 0` has exactly the roots
`r = (b − √Δ)/(2a) < s = (b + √Δ)/(2a)`, both positive, with `r + s = b/a`, `rs = c/a`. -/
theorem ls_quad_two_roots {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hΔ : 4 * a * c < b ^ 2) :
    0 < (b - √(b ^ 2 - 4 * a * c)) / (2 * a) ∧
      (b - √(b ^ 2 - 4 * a * c)) / (2 * a) < (b + √(b ^ 2 - 4 * a * c)) / (2 * a) ∧
      (b - √(b ^ 2 - 4 * a * c)) / (2 * a) + (b + √(b ^ 2 - 4 * a * c)) / (2 * a) = b / a ∧
      (b - √(b ^ 2 - 4 * a * c)) / (2 * a) * ((b + √(b ^ 2 - 4 * a * c)) / (2 * a)) = c / a ∧
      ∀ x, a * x ^ 2 - b * x + c = 0 ↔
        x = (b - √(b ^ 2 - 4 * a * c)) / (2 * a) ∨ x = (b + √(b ^ 2 - 4 * a * c)) / (2 * a) := by
  set S := √(b ^ 2 - 4 * a * c) with hS
  have hS2 : S ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (by linarith)
  have hS0 : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hSb : S < b := by nlinarith
  have hsum : (b - S) / (2 * a) + (b + S) / (2 * a) = b / a := by field_simp; ring
  have hprod : (b - S) / (2 * a) * ((b + S) / (2 * a)) = c / a := by
    field_simp; nlinarith
  refine ⟨div_pos (by linarith) (by positivity), div_lt_div_of_pos_right (by linarith)
    (by positivity), hsum, hprod, fun x => ?_⟩
  have hfac : a * x ^ 2 - b * x + c = a * ((x - (b - S) / (2 * a)) * (x - (b + S) / (2 * a))) := by
    have e1 : (b - S) / (2 * a) + (b + S) / (2 * a) = b / a := hsum
    have e2 := hprod
    have : (x - (b - S) / (2 * a)) * (x - (b + S) / (2 * a)) =
        x ^ 2 - ((b - S) / (2 * a) + (b + S) / (2 * a)) * x +
          (b - S) / (2 * a) * ((b + S) / (2 * a)) := by ring
    rw [this, e1, e2]; field_simp
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [ha.ne']

/-- **One root.** For `a > 0` and `b² = 4ac`, `ax² − bx + c = 0` iff `x = b/(2a)`. -/
theorem ls_quad_one_root {a b c : ℝ} (ha : 0 < a) (hΔ : b ^ 2 = 4 * a * c) (x : ℝ) :
    a * x ^ 2 - b * x + c = 0 ↔ x = b / (2 * a) := by
  have e : a * x ^ 2 - b * x + c = a * (x - b / (2 * a)) ^ 2 := by
    have hc : c = b ^ 2 / (4 * a) := by field_simp; linarith
    rw [hc]; field_simp; ring
  rw [e, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  simp [ha.ne']

/-- **No root.** For `a > 0` and `b² < 4ac`, `ax² − bx + c > 0`. -/
theorem ls_quad_no_root {a b c : ℝ} (ha : 0 < a) (hΔ : b ^ 2 < 4 * a * c) (x : ℝ) :
    0 < a * x ^ 2 - b * x + c := by
  have e : a * x ^ 2 - b * x + c = a * (x - b / (2 * a)) ^ 2 + (4 * a * c - b ^ 2) / (4 * a) := by
    field_simp; ring
  rw [e]
  have : 0 < (4 * a * c - b ^ 2) / (4 * a) := div_pos (by linarith) (by positivity)
  have : 0 ≤ a * (x - b / (2 * a)) ^ 2 := by positivity
  linarith

/-- LS, (9.2.7), p. 340: the tree's interest-factor recursion is (9.2.8) with supply `1 + d`. -/
theorem eq_9_2_7 {ε d a b : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    (1 - ε + a * ε) / (2 * a) + (1 - ε + b * ε) / 2 = 1 + d ↔
      b = (1 + 2 * d) / ε - (ε⁻¹ - 1) / a :=
  eq_9_2_8_iff hε ha

/-- LS, pp. 339–340: `α ≠ 0` is a stationary solution of (9.2.7) iff
`εα² − (1 + 2D)α + (1 − ε) = 0`. -/
theorem ls_stationary_quad {ε D α : ℝ} (hε : 0 < ε) (hα : α ≠ 0) :
    α = (1 + 2 * D) / ε - (ε⁻¹ - 1) / α ↔ ε * α ^ 2 - (1 + 2 * D) * α + (1 - ε) = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun z => z * (ε * α)) h
    field_simp at h'
    linarith
  · intro h
    field_simp
    linarith

/-- (9.2.7) in Möbius form: if `r + s = (1 + 2D)/ε` and `rs = ε⁻¹ − 1`, the map is `lsMob r s`. -/
theorem ls_recursion_mob {ε D r s a : ℝ} (hsum : r + s = (1 + 2 * D) / ε)
    (hprod : r * s = ε⁻¹ - 1) : (1 + 2 * D) / ε - (ε⁻¹ - 1) / a = lsMob r s a := by
  unfold lsMob; rw [hsum, hprod]

/-- **Sufficiency for the log economies** (LS, pp. 337–340). Any `α` with `αᵢ > 0`, solving
(9.2.7) with supply shifter `D`, and meeting `½(1 − ε + α₁ε) + ε + T ≤ 1 + D`, gives an
equilibrium with prices `lsPricesOf α` and the offer-curve allocation. -/
theorem ls_log_equilibrium_of_alpha {ε T D : ℝ} {α : ℕ → ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hpos : ∀ i ≥ 1, 0 < α i)
    (hrec : ∀ i ≥ 1, α (i + 1) = (1 + 2 * D) / ε - (ε⁻¹ - 1) / α i)
    (h1 : (1 - ε + α 1 * ε) / 2 + ε + T ≤ 1 + D) :
    lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) (lsPricesOf α)
      (fun i => (1 - ε + α i * ε) / 2)
      (fun t => if t ≤ 1 then ε + T else (1 - ε + α (t - 1) * ε) / 2 / α (t - 1)) T D := by
  obtain ⟨hq, hqα⟩ := ls_pricesOf_alpha hpos
  rw [ls_log_equilibrium_iff hε hε1]
  refine ⟨hq, by simp, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hqα i hi]
    refine ⟨rfl, ?_⟩
    simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
  · rw [hqα (i + 1) (by omega), hqα i hi, hrec i hi]
  · rw [hqα 1 le_rfl]; exact h1

/-- **Example 3: the stationary roots** (LS, p. 339). For `d > 0`, `0 < ε < ½`, the equation
`εα² − (1 + 2d)α + (1 − ε) = 0` has roots `0 < r < 1 < s` with `r + s = (1 + 2d)/ε`,
`rs = ε⁻¹ − 1`, and no others. -/
theorem ls_tree_roots {ε d : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hd : 0 < d) :
    ∃ r s, 0 < r ∧ r < 1 ∧ 1 < s ∧ r + s = (1 + 2 * d) / ε ∧ r * s = ε⁻¹ - 1 ∧
      ∀ x, ε * x ^ 2 - (1 + 2 * d) * x + (1 - ε) = 0 ↔ x = r ∨ x = s := by
  obtain ⟨h0, hlt, hsum, hprod, hroots⟩ := ls_quad_two_roots (a := ε) (b := 1 + 2 * d)
    (c := 1 - ε) hε (by linarith) (by linarith) (by nlinarith)
  set r := (1 + 2 * d - √((1 + 2 * d) ^ 2 - 4 * ε * (1 - ε))) / (2 * ε)
  set s := (1 + 2 * d + √((1 + 2 * d) ^ 2 - 4 * ε * (1 - ε))) / (2 * ε)
  have hf1 : (1 - r) * (1 - s) < 0 := by
    have e : ε * ((1 - r) * (1 - s)) = ε * 1 ^ 2 - (1 + 2 * d) * 1 + (1 - ε) := by
      have : (1 - r) * (1 - s) = 1 - (r + s) + r * s := by ring
      rw [this, hsum, hprod]; field_simp
    have : ε * ((1 - r) * (1 - s)) < 0 := by rw [e]; linarith
    rcases mul_neg_iff.1 this with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.2 hε.le)
  have hr1 : r < 1 := by
    rcases (mul_neg_iff.1 hf1) with h | h
    · nlinarith [h.1, h.2]
    · linarith [h.1]
  have hs1 : 1 < s := by
    rcases (mul_neg_iff.1 hf1) with h | h
    · linarith [h.2]
    · linarith [h.1, h.2]
  refine ⟨r, s, h0, hr1, hs1, hsum, ?_, hroots⟩
  rw [hprod]; field_simp

/-- LS, Example 3, p. 338: the economy with a Lucas tree paying `d` at every `t ≥ 1`, owned by the
initial old: their wealth `q₁⁰ε + dΣₜqₜ⁰` must be finite and they consume `ε + dΣₜqₜ⁰/q₁⁰`;
the date-`t` supply is `1 + d`. -/
def lsTreeEquilibrium (ε d : ℝ) (q cy co : ℕ → ℝ) : Prop :=
  Summable (fun t => q (t + 1)) ∧
    lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co
      (d * (∑' t, q (t + 1)) / q 1) d

/-- **Example 3: uniqueness** (LS, p. 339). With the roots `0 < r < 1 < s`, every tree equilibrium
has `αᵢ = r` for all `i ≥ 1`: it is stationary with `α < 1`. -/
theorem ls_tree_unique {ε d r s : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hr : 0 < r) (hrs : r < 1) (hs : 1 < s) (hsum : r + s = (1 + 2 * d) / ε)
    (hprod : r * s = ε⁻¹ - 1) (he : lsTreeEquilibrium ε d q cy co) :
    ∀ i ≥ 1, lsAlpha q i = r := by
  obtain ⟨hsumq, he⟩ := he
  obtain ⟨hq, -, -, hrec, -⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 he
  have hm : ∀ k, lsAlpha q (k + 1 + 1) = lsMob r s (lsAlpha q (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ls_recursion_mob hsum hprod]
  have hpos : ∀ i ≥ 1, 0 < lsAlpha q i := fun i hi => div_pos (hq (i + 1) (by omega)) (hq i hi)
  have hα1 : lsAlpha q 1 = r := by
    rcases lt_trichotomy (lsAlpha q 1) r with h | h | h
    · obtain ⟨k, hk⟩ := ls_mob_hits_nonpos (a := fun k => lsAlpha q (k + 1)) hr (hrs.trans hs)
        hm h
      exact absurd (hpos (k + 1) (by omega)) (not_lt.2 hk)
    · exact h
    · exfalso
      have ht := ls_mob_tendsto (a := fun k => lsAlpha q (k + 1)) hr (hrs.trans hs) hm h
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hs))
      have hgrow : ∀ k, q (N + 1) ≤ q (N + 1 + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hqk := hq (N + 1 + k) (by omega)
          have h1 := hN (N + k) (by omega)
          have e : q (N + 1 + (k + 1)) = q (N + 1 + k) * lsAlpha q (N + k + 1) := by
            unfold lsAlpha
            rw [show N + k + 1 = N + 1 + k by ring, show N + 1 + (k + 1) = N + 1 + k + 1 by ring]
            field_simp
          rw [e]
          nlinarith
      have h0 := hsumq.tendsto_atTop_zero
      have hqN := hq (N + 1) (by omega)
      have hev : ∀ᶠ k in atTop, q (k + 1) < q (N + 1) := h0.eventually (gt_mem_nhds hqN)
      obtain ⟨k, hk⟩ := (hev.and (eventually_ge_atTop N)).exists
      have := hgrow (k - N)
      rw [show N + 1 + (k - N) = k + 1 by omega] at this
      linarith [hk.1]
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact ls_mob_const (a := fun k => lsAlpha q (k + 1)) hr.ne' hm hα1 k

/-- **Example 3: existence** (LS, p. 339). If `0 < r < 1` solves `εr² − (1 + 2d)r + (1 − ε) = 0`,
the stationary `α = r` (prices `qₜ⁰ = r^{t−1}`), the offer curve, and `c₁⁰ = ε + d/(1 − r)` form a
tree equilibrium; the date-1 market clears exactly. -/
theorem ls_tree_exists {ε d r : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hr : 0 < r) (hr1 : r < 1)
    (hquad : ε * r ^ 2 - (1 + 2 * d) * r + (1 - ε) = 0) :
    lsTreeEquilibrium ε d (lsPricesOf fun _ => r) (fun _ => (1 - ε + r * ε) / 2)
      (fun t => if t ≤ 1 then ε + d / (1 - r) else (1 - ε + r * ε) / 2 / r) := by
  have hq : ∀ t, lsPricesOf (fun _ => r) (t + 1) = r ^ t := fun t => by
    simp [lsPricesOf]
  have hsum : HasSum (fun t => lsPricesOf (fun _ => r) (t + 1)) (1 - r)⁻¹ := by
    simp only [hq]; exact hasSum_geometric_of_lt_one hr.le hr1
  have hT : d * (∑' t, lsPricesOf (fun _ => r) (t + 1)) / lsPricesOf (fun _ => r) 1 =
      d / (1 - r) := by
    rw [hsum.tsum_eq, hq 0, pow_zero, div_one, div_eq_mul_inv]
  refine ⟨hsum.summable, ?_⟩
  rw [hT]
  have hrec : ∀ i ≥ 1, (fun _ : ℕ => r) (i + 1) = (1 + 2 * d) / ε - (ε⁻¹ - 1) / r := fun i _ =>
    (ls_stationary_quad hε hr.ne').2 hquad
  have h1 : (1 - ε + r * ε) / 2 + ε + d / (1 - r) ≤ 1 + d := by
    have h1r : 0 < 1 - r := by linarith
    rw [← sub_nonneg]
    have e : 1 + d - ((1 - ε + r * ε) / 2 + ε + d / (1 - r)) =
        (2 * (1 - r) * (1 + d) - (1 - r) * (1 - ε + r * ε) - 2 * (1 - r) * ε - 2 * d) /
          (2 * (1 - r)) := by field_simp; ring
    rw [e]
    apply div_nonneg _ (by positivity)
    nlinarith
  have := ls_log_equilibrium_of_alpha (α := fun _ => r) (T := d / (1 - r)) hε (by linarith)
    (fun _ _ => hr) hrec h1
  simpa using this

/-- **The price of the tree** (LS, p. 339; correction). With `q₁⁰ = 1`, `qₜ⁰ = r^{t−1}`,
`R = 1/r > 1`: the ex-dividend price `p = Σ_{t≥2} qₜ⁰d = d/(R − 1)`, `(p + d)/p = R`; the printed
`Σ_{t≥1} qₜ⁰d` equals `dR/(R − 1) = p + d`. -/
theorem ls_tree_price {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hr1 : r < 1) :
    (∑' t : ℕ, r ^ (t + 1) * d) = d / (1 / r - 1) ∧
      (d / (1 / r - 1) + d) / (d / (1 / r - 1)) = 1 / r ∧
      (∑' t : ℕ, r ^ t * d) = d / (1 / r - 1) + d := by
  have hR : 0 < 1 / r - 1 := by rw [sub_pos, one_lt_div hr]; exact hr1
  have g1 : (∑' t : ℕ, r ^ t * d) = d / (1 - r) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr.le hr1]; field_simp
  have g2 : (∑' t : ℕ, r ^ (t + 1) * d) = r * d / (1 - r) := by
    simp only [pow_succ]
    rw [show (fun t : ℕ => r ^ t * r * d) = fun t => r ^ t * (r * d) by ext; ring,
      tsum_mul_right, tsum_geometric_of_lt_one hr.le hr1]
    field_simp
  have h1r : (1 : ℝ) - r ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [g2]; field_simp
  · field_simp; ring
  · rw [g1]; field_simp; ring_nf

/-- **Example 4: stationary `α` exceed one** (LS, p. 340). With `g > 0` and `0 < ε < ½`, every
positive root of `εα² − (1 − 2g)α + (1 − ε) = 0` satisfies `α > 1`. -/
theorem ls_govt_stationary_gt_one {ε g α : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hg : 0 < g)
    (hα : 0 < α) (h : ε * α ^ 2 - (1 + 2 * (-g)) * α + (1 - ε) = 0) : 1 < α := by
  by_contra hle
  push Not at hle
  have : 0 < (1 - α) * (1 - ε - ε * α) + 2 * g * α := by
    have h1 : 0 ≤ (1 - α) * (1 - ε - ε * α) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  nlinarith

/-- **Example 4: the threshold** (LS, p. 340). For `0 < ε < ½`:
`1 − 2g > 0 ∧ (1 − 2g)² > 4ε(1 − ε)` iff `g < (√(1 − ε) − √ε)²/2`. -/
theorem ls_govt_threshold {ε g : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    (0 < 1 - 2 * g ∧ 4 * ε * (1 - ε) < (1 - 2 * g) ^ 2) ↔
      g < (√(1 - ε) - √ε) ^ 2 / 2 := by
  have h1 : √(1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have h2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  set S := √(1 - ε) * √ε with hS
  have hS0 : 0 ≤ S := by positivity
  have hS2 : S ^ 2 = ε * (1 - ε) := by rw [hS, mul_pow, h1, h2]; ring
  have e : (√(1 - ε) - √ε) ^ 2 / 2 = (1 - 2 * S) / 2 := by
    have : (√(1 - ε) - √ε) ^ 2 = √(1 - ε) ^ 2 + √ε ^ 2 - 2 * S := by rw [hS]; ring
    rw [this, h1, h2]; ring
  rw [e]
  constructor
  · rintro ⟨hp, hq⟩
    have : 2 * S < 1 - 2 * g := by nlinarith
    linarith
  · intro h
    have h3 : 2 * S < 1 - 2 * g := by linarith
    exact ⟨by linarith, by nlinarith⟩

/-- **Example 4: two stationary equilibria** (LS, p. 340). For `0 < g` below the threshold there
are exactly two positive stationary `α`, `1 < r < s`, with `r + s = (1 − 2g)/ε`,
`rs = ε⁻¹ − 1`. -/
theorem ls_govt_two {ε g : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hg : 0 < g)
    (hth : g < (√(1 - ε) - √ε) ^ 2 / 2) :
    ∃ r s, 1 < r ∧ r < s ∧ r + s = (1 + 2 * (-g)) / ε ∧ r * s = ε⁻¹ - 1 ∧
      ∀ x, ε * x ^ 2 - (1 + 2 * (-g)) * x + (1 - ε) = 0 ↔ x = r ∨ x = s := by
  obtain ⟨hp, hΔ⟩ := (ls_govt_threshold hε hε2).2 hth
  have hb : 1 + 2 * (-g) = 1 - 2 * g := by ring
  rw [hb]
  obtain ⟨h0, hlt, hsum, hprod, hroots⟩ := ls_quad_two_roots (a := ε) (b := 1 - 2 * g)
    (c := 1 - ε) hε hp (by linarith) (by linarith)
  refine ⟨_, _, ?_, hlt, hsum, by rw [hprod]; field_simp, hroots⟩
  refine ls_govt_stationary_gt_one hε hε2 hg h0 ?_
  rw [hb]; exact (hroots _).2 (Or.inl rfl)

/-- **Example 4 at the peak: one stationary equilibrium** (LS, p. 340; correction). At
`g = (√(1 − ε) − √ε)²/2`, `α = (1 − 2g)/(2ε)` is the only stationary solution. -/
theorem ls_govt_peak_unique {ε g : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hg : g = (√(1 - ε) - √ε) ^ 2 / 2) (x : ℝ) :
    ε * x ^ 2 - (1 + 2 * (-g)) * x + (1 - ε) = 0 ↔ x = (1 + 2 * (-g)) / (2 * ε) := by
  have h1 : √(1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have h2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hΔ : (1 + 2 * (-g)) ^ 2 = 4 * ε * (1 - ε) := by
    have e : 1 + 2 * (-g) = 2 * (√(1 - ε) * √ε) := by
      rw [hg]
      have : (√(1 - ε) - √ε) ^ 2 = √(1 - ε) ^ 2 + √ε ^ 2 - 2 * (√(1 - ε) * √ε) := by ring
      rw [this, h1, h2]; ring
    rw [e, mul_pow, mul_pow, h1, h2]; ring
  exact ls_quad_one_root hε hΔ x

/-- **Example 4 above the peak: no stationary equilibrium** (LS, p. 340; correction). For
`g > (√(1 − ε) − √ε)²/2` there is no positive stationary `α`. -/
theorem ls_govt_none {ε g : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hg : (√(1 - ε) - √ε) ^ 2 / 2 < g) (x : ℝ) (hx : 0 < x) :
    ε * x ^ 2 - (1 + 2 * (-g)) * x + (1 - ε) ≠ 0 := by
  have h1 : √(1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have h2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  set S := √(1 - ε) * √ε with hS
  have hS0 : 0 ≤ S := by positivity
  have hS2 : S ^ 2 = ε * (1 - ε) := by rw [hS, mul_pow, h1, h2]; ring
  have e : (√(1 - ε) - √ε) ^ 2 / 2 = (1 - 2 * S) / 2 := by
    have : (√(1 - ε) - √ε) ^ 2 = √(1 - ε) ^ 2 + √ε ^ 2 - 2 * S := by rw [hS]; ring
    rw [this, h1, h2]; ring
  rw [e] at hg
  have hb : 1 - 2 * g < 2 * S := by linarith
  rcases le_or_gt (1 - 2 * g) 0 with hneg | hpos
  · have : 0 < ε * x ^ 2 - (1 + 2 * (-g)) * x + (1 - ε) := by nlinarith
    exact this.ne'
  · have hΔ : (1 + 2 * (-g)) ^ 2 < 4 * ε * (1 - ε) := by nlinarith
    exact (ls_quad_no_root hε hΔ x).ne'

/-- **Example 4: the continuum** (LS, p. 340). With the stationary roots `1 < r < s`, every
`α₁ ∈ [r, s]` and (9.2.7) with `D = −g` start an equilibrium (`T = 0`). -/
theorem ls_govt_continuum {ε g r s : ℝ} {α : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hr : 1 < r) (hrs : r < s) (hsum : r + s = (1 + 2 * (-g)) / ε) (hprod : r * s = ε⁻¹ - 1)
    (hrec : ∀ i ≥ 1, α (i + 1) = (1 + 2 * (-g)) / ε - (ε⁻¹ - 1) / α i)
    (h1 : r ≤ α 1) (h2 : α 1 ≤ s) :
    lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) (lsPricesOf α)
      (fun i => (1 - ε + α i * ε) / 2)
      (fun t => if t ≤ 1 then ε + 0 else (1 - ε + α (t - 1) * ε) / 2 / α (t - 1)) 0 (-g) := by
  have hr0 : 0 < r := by linarith
  have hm : ∀ k, α (k + 1 + 1) = lsMob r s (α (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ls_recursion_mob hsum hprod]
  have hb : ∀ k, r ≤ α (k + 1) := by
    rcases eq_or_lt_of_le h1 with h | h
    · exact fun k => (ls_mob_const (a := fun k => α (k + 1)) hr0.ne' hm h.symm k).ge
    · exact fun k => (ls_mob_between (a := fun k => α (k + 1)) hr0 hrs hm h h2 k).1.le
  have hpos : ∀ i ≥ 1, 0 < α i := fun i hi => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    linarith [hb k]
  refine ls_log_equilibrium_of_alpha hε (by linarith) hpos hrec ?_
  have hsε : s * ε = 1 - 2 * g - r * ε := by
    have := congrArg (· * ε) hsum
    field_simp at this
    linarith
  nlinarith

/-- **Example 4: convergence to the higher-`α` equilibrium** (LS, p. 340). In any equilibrium with
`α₁ > r`, `αᵢ → s`. -/
theorem ls_govt_converge {ε g r s T : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hr : 0 < r) (hrs : r < s) (hsum : r + s = (1 + 2 * (-g)) / ε) (hprod : r * s = ε⁻¹ - 1)
    (he : lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co T (-g))
    (h1 : r < lsAlpha q 1) : Tendsto (lsAlpha q) atTop (𝓝 s) := by
  obtain ⟨-, -, -, hrec, -⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 he
  have hm : ∀ k, lsAlpha q (k + 1 + 1) = lsMob r s (lsAlpha q (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ls_recursion_mob hsum hprod]
  exact (tendsto_add_atTop_iff_nat 1).1 (ls_mob_tendsto hr hrs hm h1)

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sequential trading with fiat money

LS, §§9.3–9.4, pp. 342–345 (Samuelson 1958). At date 1 the old hold `M > 0` units of
unbacked currency; each young agent buys currency `m ≥ 0` at price `1/pₜ` and spends it when old.

**Convention for `pₜ = +∞`.** We write the economy in terms of the *value of money*
`νₜ = 1/pₜ ≥ 0` (goods per unit of currency). Valued fiat money (`pₜ < +∞`) is `νₜ > 0`
(`lsMonetary`); the book's nonmonetary equilibrium `pₜ = +∞` is `νₜ = 0`. With `ν ≡ 0` currency
buys nothing and the equilibrium is autarky (`ls_nonmonetary_equilibrium`).

Results.
* The budget constraints (9.4.1)–(9.4.3) imply (9.4.4) (`eq_9_4_4`); with `m ≥ 0` the attainable
  set is (9.4.4) intersected with `cᵢⁱ ≤ yᵢⁱ` (`ls_money_budget_iff`); (9.4.4) with
  `p_{i+1}/pᵢ = q_{i+1}⁰/qᵢ⁰` is generation `i`'s part of (9.2.1) (`ls_9_4_4_iff_9_2_1`).
* `lsMoneyEquilibrium`: each young agent optimally holds the whole stock `M`; the allocation is
  feasible with no goods thrown away (`ls_money_feasible`).
* With `u` concave and increasing, an interior money holding is optimal iff the bundle is optimal
  in the time-0 problem at prices `qᵢ = pᵢ` (`ls_moneyOpt_iff_householdOpt`).
* Log utility, endowment `(w₁, w₂)`: the saving function `s(α) = ½(w₁ − αw₂)` (`ls_log_money_opt`);
  monetary equilibria are exactly the positive solutions of (9.4.7) (`ls_log_monetary_iff`,
  `eq_9_4_7`); these are `pₜ = 2M/(w₁(1 − w₂/w₁)) + c(w₁/w₂)ᵗ`, `c ≥ 0` (`eq_9_4_8`); `c = 0` is the
  unique stationary one (`ls_9_4_8_stationary`); `c > 0` gives uniformly higher prices and
  `1/pₜ → 0` (`ls_9_4_8_higher`).
* **Equivalence of equilibria** (§9.4.2): a time-0 equilibrium with `c₁¹ < y₁¹` is a monetary
  equilibrium with the same allocation for `i ≥ 1` (`ls_prop_T0_to_money`); conversely a monetary
  equilibrium is a time-0 equilibrium once the initial old receive the transfer `y₁¹ − c₁¹`
  (`ls_prop_money_to_T0`; the book leaves this proof to the reader).

Note: the book writes the positive solutions of (9.4.7) as (9.4.8) "for any scalar `c > 0`" and
then calls `c = 0` the stationary one; the set of positive solutions is `c ≥ 0`.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, (9.4.1)–(9.4.2), p. 342, in value-of-money form: holding `m` units of currency, bought at
value `ν₁` and sold at value `ν₂`. -/
def lsMoneyBudget (ν₁ ν₂ e₁ e₂ c₁ c₂ m : ℝ) : Prop :=
  0 ≤ m ∧ c₁ + ν₁ * m ≤ e₁ ∧ c₂ ≤ ν₂ * m + e₂

/-- LS, (9.4.4), p. 343: (9.4.1)–(9.4.3) with `ν = 1/p` imply
`cᵢⁱ + c_{i+1}ⁱ(p_{i+1}/pᵢ) ≤ yᵢⁱ + y_{i+1}ⁱ(p_{i+1}/pᵢ)`. -/
theorem eq_9_4_4 {p₁ p₂ e₁ e₂ c₁ c₂ m : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (h : lsMoneyBudget p₁⁻¹ p₂⁻¹ e₁ e₂ c₁ c₂ m) : c₁ + c₂ * (p₂ / p₁) ≤ e₁ + e₂ * (p₂ / p₁) := by
  obtain ⟨-, h1, h2⟩ := h
  have : c₂ * (p₂ / p₁) ≤ (p₂⁻¹ * m + e₂) * (p₂ / p₁) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have e : (p₂⁻¹ * m + e₂) * (p₂ / p₁) = p₁⁻¹ * m + e₂ * (p₂ / p₁) := by field_simp
  linarith

/-- LS, p. 343: the bundles attainable with some `m ≥ 0` are those satisfying (9.4.4) and
`cᵢⁱ ≤ yᵢⁱ` (no borrowing). -/
theorem ls_money_budget_iff {p₁ p₂ e₁ e₂ c₁ c₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    (∃ m, lsMoneyBudget p₁⁻¹ p₂⁻¹ e₁ e₂ c₁ c₂ m) ↔
      c₁ ≤ e₁ ∧ c₁ + c₂ * (p₂ / p₁) ≤ e₁ + e₂ * (p₂ / p₁) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨?_, eq_9_4_4 hp₁ hp₂ hm⟩
    have := hm.2.1
    have : 0 ≤ p₁⁻¹ * m := mul_nonneg (by positivity) hm.1
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨p₁ * (e₁ - c₁), mul_nonneg hp₁.le (by linarith), by field_simp; linarith, ?_⟩
    have h3 : c₂ * (p₂ / p₁) ≤ (e₁ - c₁) + e₂ * (p₂ / p₁) := by linarith
    have h4 : c₂ ≤ ((e₁ - c₁) + e₂ * (p₂ / p₁)) * (p₁ / p₂) := by
      have h5 := mul_le_mul_of_nonneg_right h3 (div_pos hp₁ hp₂).le
      have e : c₂ * (p₂ / p₁) * (p₁ / p₂) = c₂ := by field_simp
      linarith
    calc c₂ ≤ ((e₁ - c₁) + e₂ * (p₂ / p₁)) * (p₁ / p₂) := h4
      _ = p₂⁻¹ * (p₁ * (e₁ - c₁)) + e₂ := by field_simp

/-- LS, p. 343: with `p_{i+1}/pᵢ = q_{i+1}⁰/qᵢ⁰`, (9.4.4) is generation `i`'s budget (9.2.1). -/
theorem ls_9_4_4_iff_9_2_1 {p₁ p₂ q₁ q₂ e₁ e₂ c₁ c₂ : ℝ} (hq₁ : 0 < q₁)
    (hpq : p₂ / p₁ = q₂ / q₁) :
    c₁ + c₂ * (p₂ / p₁) ≤ e₁ + e₂ * (p₂ / p₁) ↔ q₁ * c₁ + q₂ * c₂ ≤ q₁ * e₁ + q₂ * e₂ := by
  rw [hpq, ← mul_le_mul_iff_of_pos_left hq₁]
  have e1 : q₁ * (c₁ + c₂ * (q₂ / q₁)) = q₁ * c₁ + q₂ * c₂ := by field_simp
  have e2 : q₁ * (e₁ + e₂ * (q₂ / q₁)) = q₁ * e₁ + q₂ * e₂ := by field_simp
  rw [e1, e2]

/-- LS, p. 342: holding `m` units of currency is optimal for a young agent with endowment
`(e₁, e₂)` when currency is worth `ν₁` today and `ν₂` tomorrow (consumption kept positive). -/
def lsMoneyOpt (u : ℝ → ℝ) (ν₁ ν₂ e₁ e₂ m : ℝ) : Prop :=
  0 ≤ m ∧ 0 < e₁ - ν₁ * m ∧ 0 < e₂ + ν₂ * m ∧
    ∀ m', 0 ≤ m' → 0 < e₁ - ν₁ * m' → 0 < e₂ + ν₂ * m' →
      u (e₁ - ν₁ * m') + u (e₂ + ν₂ * m') ≤ u (e₁ - ν₁ * m) + u (e₂ + ν₂ * m)

/-- LS, §9.4, p. 343: an equilibrium of the fiat money economy, with `νₜ = 1/pₜ ≥ 0`: every
young agent optimally holds the whole stock `M`, consuming `cᵢⁱ = yᵢⁱ − νᵢM`,
`c_{i+1}ⁱ = y_{i+1}ⁱ + ν_{i+1}M`; the initial old consume `y₁⁰ + ν₁M`. -/
def lsMoneyEquilibrium (u : ℝ → ℝ) (yy yo : ℕ → ℝ) (M : ℝ) (ν cy co : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 ≤ ν t) ∧ co 1 = yo 1 + ν 1 * M ∧
    ∀ i ≥ 1, lsMoneyOpt u (ν i) (ν (i + 1)) (yy i) (yo (i + 1)) M ∧
      cy i = yy i - ν i * M ∧ co (i + 1) = yo (i + 1) + ν (i + 1) * M

/-- LS, p. 343: fiat money is valued at every date, `pₜ = 1/νₜ < +∞`. -/
def lsMonetary (ν : ℕ → ℝ) : Prop := ∀ t ≥ 1, 0 < ν t

/-- LS, p. 344: a money equilibrium allocation is feasible and wastes nothing:
`cₜᵗ + cₜ^{t−1} = yₜᵗ + yₜ^{t−1}` for every `t ≥ 1`. -/
theorem ls_money_feasible {u : ℝ → ℝ} {yy yo ν cy co : ℕ → ℝ} {M : ℝ}
    (he : lsMoneyEquilibrium u yy yo M ν cy co) : ∀ t ≥ 1, cy t + co t = yy t + yo t := by
  intro t ht
  obtain ⟨-, hco1, h⟩ := he
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · obtain rfl : t = 1 := by omega
    rw [(h 1 le_rfl).2.1, hco1]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    rw [(h (i + 1) (by omega)).2.1, (h i (by omega)).2.2]; ring

/-- **The nonmonetary equilibrium** (LS, p. 343: `pₜ = +∞`, i.e. `νₜ = 0`). With worthless
currency every holding gives the endowment, and autarky is an equilibrium. -/
theorem ls_nonmonetary_equilibrium {u : ℝ → ℝ} {yy yo : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hyy : ∀ t, 0 < yy t) (hyo : ∀ t, 0 < yo t) :
    lsMoneyEquilibrium u yy yo M (fun _ => 0) yy yo := by
  refine ⟨fun _ _ => le_rfl, by simp, fun i _ => ⟨⟨hM, by simpa using hyy i, by simpa using hyo _,
    fun m' _ _ _ => by simp⟩, by simp, by simp⟩⟩

/-- **Interior money holdings solve the time-0 problem** (LS, §9.4.2, p. 344). With `u` concave
and strictly increasing on `(0, ∞)`, `ν₁, ν₂ > 0` and `m > 0`: holding `m` is optimal iff the
bundle `(e₁ − ν₁m, e₂ + ν₂m)` is optimal in the time-0 problem at prices `(1/ν₁, 1/ν₂)`. -/
theorem ls_moneyOpt_iff_householdOpt {u : ℝ → ℝ} {ν₁ ν₂ e₁ e₂ m : ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hu : StrictMonoOn u (Set.Ioi 0)) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hm : 0 < m) :
    lsMoneyOpt u ν₁ ν₂ e₁ e₂ m ↔
      lsHouseholdOpt u ν₁⁻¹ ν₂⁻¹ e₁ e₂ (e₁ - ν₁ * m) (e₂ + ν₂ * m) := by
  have hline : ∀ m' : ℝ, ν₁⁻¹ * (e₁ - ν₁ * m') + ν₂⁻¹ * (e₂ + ν₂ * m') =
      ν₁⁻¹ * e₁ + ν₂⁻¹ * e₂ := fun m' => by field_simp; ring
  constructor
  · rintro ⟨-, hx, hy, hopt⟩
    refine ⟨hx, hy, (hline m).le, fun x' y' hx' hy' hb' => ?_⟩
    by_contra hlt
    push Not at hlt
    -- a bundle `(x'', y'')` with `x'' < e₁`, affordable, and strictly better than the optimum
    obtain ⟨x'', y'', hx'', hy'', hxe, hb'', hU⟩ : ∃ x'' y'', 0 < x'' ∧ 0 < y'' ∧ x'' < e₁ ∧
        ν₁⁻¹ * x'' + ν₂⁻¹ * y'' ≤ ν₁⁻¹ * e₁ + ν₂⁻¹ * e₂ ∧
        u (e₁ - ν₁ * m) + u (e₂ + ν₂ * m) < u x'' + u y'' := by
      rcases lt_or_ge x' e₁ with hxe | hxe
      · exact ⟨x', y', hx', hy', hxe, hb', hlt⟩
      · set x := e₁ - ν₁ * m
        set y := e₂ + ν₂ * m
        have hxm : x < e₁ := by have := mul_pos hν₁ hm; simp only [x]; linarith
        set l := (e₁ - x) / (2 * (x' - x)) with hl
        have hl0 : 0 < l := div_pos (by linarith) (by linarith)
        have hl1 : l < 1 := by rw [hl, div_lt_one (by linarith)]; linarith
        have cx := hc.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hx') (by linarith : (0 : ℝ) ≤ 1 - l)
          hl0.le (by ring)
        have cy := hc.2 (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 hy') (by linarith : (0 : ℝ) ≤ 1 - l)
          hl0.le (by ring)
        simp only [smul_eq_mul] at cx cy
        refine ⟨(1 - l) * x + l * x', (1 - l) * y + l * y', by nlinarith, by nlinarith, ?_, ?_, ?_⟩
        · have hne : x' - x ≠ 0 := by linarith
          have : l * (x' - x) = (e₁ - x) / 2 := by rw [hl]; field_simp
          nlinarith
        · have h1 := hline m
          nlinarith [mul_le_mul_of_nonneg_left hb' hl0.le]
        · nlinarith
    -- convert it into a money holding
    have hm'' : 0 < (e₁ - x'') / ν₁ := div_pos (by linarith) hν₁
    have hy3 : y'' ≤ e₂ + ν₂ * ((e₁ - x'') / ν₁) := by
      have : ν₂⁻¹ * y'' ≤ ν₂⁻¹ * (e₂ + ν₂ * ((e₁ - x'') / ν₁)) := by
        have e : ν₂⁻¹ * (e₂ + ν₂ * ((e₁ - x'') / ν₁)) = ν₂⁻¹ * e₂ + ν₁⁻¹ * (e₁ - x'') := by
          field_simp
        rw [e]; linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hx3 : e₁ - ν₁ * ((e₁ - x'') / ν₁) = x'' := by field_simp; ring
    have h4 := hopt _ hm''.le (by rw [hx3]; exact hx'') (by linarith)
    rw [hx3] at h4
    have h5 : u y'' ≤ u (e₂ + ν₂ * ((e₁ - x'') / ν₁)) :=
      hu.monotoneOn (Set.mem_Ioi.2 hy'') (Set.mem_Ioi.2 (by linarith)) hy3
    linarith
  · rintro ⟨hx, hy, -, hopt⟩
    exact ⟨hm.le, hx, hy, fun m' _ hx' hy' => hopt _ _ hx' hy' (hline m').le⟩

/-- **The log saving function** (LS, (9.4.5), p. 344). With log utility, `ν₁, ν₂ > 0` and
`m > 0`: holding `m` is optimal iff real balances equal saving, `ν₁m = ½(e₁ − αe₂)` with
`α = ν₁/ν₂ = p_{i+1}/pᵢ`. -/
theorem ls_log_money_opt {ν₁ ν₂ e₁ e₂ m : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hm : 0 < m)
    (he₂ : 0 < e₂) :
    lsMoneyOpt Real.log ν₁ ν₂ e₁ e₂ m ↔ ν₁ * m = (e₁ - ν₁ / ν₂ * e₂) / 2 := by
  rw [ls_moneyOpt_iff_householdOpt ls_log_hyps.1.concaveOn
    (ls_strictMonoOn_of_deriv ls_log_hyps.2.1 ls_log_hyps.2.2) hν₁ hν₂ hm,
    ls_log_household (inv_pos.2 hν₁) (inv_pos.2 hν₂)]
  have hr : ν₂⁻¹ / ν₁⁻¹ = ν₁ / ν₂ := by field_simp
  rw [hr]
  constructor
  · rintro ⟨-, -, h1, -⟩
    linarith
  · intro h
    have hx : e₁ - ν₁ * m = (e₁ + ν₁ / ν₂ * e₂) / 2 := by linarith
    refine ⟨?_, by have := mul_pos hν₂ hm; linarith, hx, ?_⟩
    · rw [hx]
      have := mul_pos hν₁ hm
      have : 0 < ν₁ / ν₂ * e₂ := by positivity
      linarith
    · rw [hx]
      have : ν₂ * m = ν₂ / ν₁ * (ν₁ * m) := by field_simp
      rw [this, h]
      field_simp
      ring

/-- LS, (9.4.6a)–(9.4.7), p. 344: for `pₜ, p_{t+1} > 0`, `M/pₜ = ½(w₁ − w₂p_{t+1}/pₜ)` iff
`pₜ = 2M/w₁ + (w₂/w₁)p_{t+1}`. -/
theorem eq_9_4_7 {M w₁ w₂ p₁ p₂ : ℝ} (hw₁ : 0 < w₁) (hp₁ : 0 < p₁) :
    M / p₁ = (w₁ - p₂ / p₁ * w₂) / 2 ↔ p₁ = 2 * M / w₁ + w₂ / w₁ * p₂ := by
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    have h' : p₁ * w₁ = 2 * M + w₂ * p₂ := by rw [h]; field_simp
    field_simp
    linarith

/-- **Monetary equilibria of the log economy** (LS, (9.4.6)–(9.4.7), p. 344). With endowment
`(w₁, w₂)`, `w₁, w₂ > 0`, and `M > 0`, positive prices `p` with `ν = 1/p` and the allocation
`cᵢⁱ = w₁ − M/pᵢ`, `c_{t}^{t−1} = w₂ + M/pₜ` form a monetary equilibrium iff `p` solves (9.4.7). -/
theorem ls_log_monetary_iff {M w₁ w₂ : ℝ} {p : ℕ → ℝ} (hM : 0 < M) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hp : ∀ t ≥ 1, 0 < p t) :
    lsMoneyEquilibrium Real.log (fun _ => w₁) (fun _ => w₂) M (fun t => (p t)⁻¹)
        (fun i => w₁ - (p i)⁻¹ * M) (fun t => w₂ + (p t)⁻¹ * M) ↔
      ∀ t ≥ 1, p t = 2 * M / w₁ + w₂ / w₁ * p (t + 1) := by
  constructor
  · rintro ⟨-, -, h⟩ t ht
    have h1 := (ls_log_money_opt (inv_pos.2 (hp t ht)) (inv_pos.2 (hp (t + 1) (by omega))) hM
      hw₂).1 (h t ht).1
    refine (eq_9_4_7 hw₁ (hp t ht)).1 ?_
    have e : (p t)⁻¹ / (p (t + 1))⁻¹ = p (t + 1) / p t := by field_simp
    rw [e] at h1
    rw [div_eq_inv_mul]
    exact h1
  · intro h
    refine ⟨fun t ht => (inv_pos.2 (hp t ht)).le, rfl, fun i hi => ⟨?_, rfl, rfl⟩⟩
    have hpi := hp i hi
    have hpi1 := hp (i + 1) (by omega)
    refine (ls_log_money_opt (inv_pos.2 hpi) (inv_pos.2 hpi1) hM hw₂).2 ?_
    have e : (p i)⁻¹ / (p (i + 1))⁻¹ = p (i + 1) / p i := by field_simp
    rw [e, ← div_eq_inv_mul]
    exact (eq_9_4_7 hw₁ hpi).2 (h i hi)

/-- **(9.4.8): all positive solutions** (LS, p. 344). For `w₁ > w₂ > 0`, `M > 0`, a sequence is a
positive solution of (9.4.7) iff `pₜ = 2M/(w₁(1 − w₂/w₁)) + c(w₁/w₂)ᵗ` for some `c ≥ 0`. -/
theorem eq_9_4_8 {M w₁ w₂ : ℝ} {p : ℕ → ℝ} (hM : 0 < M) (hw : w₂ < w₁) (hw₂ : 0 < w₂) :
    ((∀ t ≥ 1, 0 < p t) ∧ ∀ t ≥ 1, p t = 2 * M / w₁ + w₂ / w₁ * p (t + 1)) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1, p t = 2 * M / (w₁ * (1 - w₂ / w₁)) + c * (w₁ / w₂) ^ t := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  set P := 2 * M / (w₁ * (1 - w₂ / w₁)) with hP
  have hP' : P = 2 * M / (w₁ - w₂) := by rw [hP]; congr 1; field_simp
  have hPpos : 0 < P := by rw [hP']; exact div_pos (by positivity) (by linarith)
  have hne : w₁ - w₂ ≠ 0 := by linarith
  have hfix : P = 2 * M / w₁ + w₂ / w₁ * P := by
    rw [hP']; field_simp; ring
  have hρ : 1 < w₁ / w₂ := by rw [one_lt_div hw₂]; exact hw
  constructor
  · rintro ⟨hpos, hrec⟩
    refine ⟨(p 1 - P) * (w₂ / w₁), ?_, ?_⟩
    · by_contra hneg
      push Not at hneg
      -- `pₜ − P = (p₁ − P)(w₁/w₂)^{t−1} → −∞`
      have key : ∀ k, p (k + 1) - P = (p 1 - P) * (w₁ / w₂) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 := hrec (k + 1) (by omega)
          have : p (k + 1 + 1) - P = w₁ / w₂ * (p (k + 1) - P) := by
            rw [h1] at ih ⊢
            field_simp at hfix ⊢
            nlinarith
          rw [this, ih, pow_succ]; ring
      have hd : p 1 - P < 0 := by
        have : 0 < w₂ / w₁ := by positivity
        by_contra h; push Not at h; nlinarith
      have hev := (tendsto_pow_atTop_atTop_of_one_lt hρ).eventually_gt_atTop (P / (P - p 1))
      obtain ⟨k, hk⟩ := hev.exists
      have h2 := key k
      have h3 := hpos (k + 1) (by omega)
      rw [div_lt_iff₀ (by linarith)] at hk
      nlinarith
    · intro t ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      induction k with
      | zero =>
        have : w₂ / w₁ * (w₁ / w₂) ^ (0 + 1) = 1 := by rw [zero_add, pow_one]; field_simp
        rw [mul_assoc, this]; ring
      | succ k ih =>
        have h1 := hrec (k + 1) (by omega)
        have ih' := ih (by omega)
        have e : p (k + 1 + 1) = w₁ / w₂ * (p (k + 1) - 2 * M / w₁) := by
          rw [h1]; field_simp; ring
        have h2 : 2 * M / w₁ = P - w₂ / w₁ * P := by linarith
        have hρ1 : w₁ / w₂ * (w₂ / w₁) = 1 := by field_simp
        rw [e, ih', h2]
        calc w₁ / w₂ * (P + (p 1 - P) * (w₂ / w₁) * (w₁ / w₂) ^ (k + 1) - (P - w₂ / w₁ * P))
            = (w₁ / w₂ * (w₂ / w₁)) * P +
                (p 1 - P) * (w₂ / w₁) * ((w₁ / w₂) ^ (k + 1) * (w₁ / w₂)) := by ring
          _ = P + (p 1 - P) * (w₂ / w₁) * (w₁ / w₂) ^ (k + 1 + 1) := by
            rw [hρ1, ← pow_succ]; ring
  · rintro ⟨c, hc, h⟩
    refine ⟨fun t ht => by rw [h t ht]; positivity, fun t ht => ?_⟩
    rw [h t ht, h (t + 1) (by omega), pow_succ]
    have : w₂ / w₁ * (c * ((w₁ / w₂) ^ t * (w₁ / w₂))) = c * (w₁ / w₂) ^ t := by
      field_simp
    linarith [hfix]

/-- LS, p. 344: `c = 0` is the unique stationary solution of (9.4.7):
a constant positive solution equals `2M/(w₁ − w₂)`. -/
theorem ls_9_4_8_stationary {M w₁ w₂ p : ℝ} (hw : w₂ < w₁) (hw₂ : 0 < w₂)
    (h : p = 2 * M / w₁ + w₂ / w₁ * p) : p = 2 * M / (w₁ * (1 - w₂ / w₁)) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have : w₁ * (1 - w₂ / w₁) = w₁ - w₂ := by field_simp
  rw [this, eq_div_iff (by linarith)]
  field_simp at h
  linarith

/-- LS, p. 344: solutions with `c > 0` have uniformly higher price levels than the stationary one,
and the value of currency `1/pₜ` tends to zero. -/
theorem ls_9_4_8_higher {M w₁ w₂ c : ℝ} (hM : 0 < M) (hw : w₂ < w₁) (hw₂ : 0 < w₂)
    (hc : 0 < c) :
    (∀ t : ℕ, 2 * M / (w₁ * (1 - w₂ / w₁)) <
        2 * M / (w₁ * (1 - w₂ / w₁)) + c * (w₁ / w₂) ^ t) ∧
      Tendsto (fun t : ℕ => (2 * M / (w₁ * (1 - w₂ / w₁)) + c * (w₁ / w₂) ^ t)⁻¹) atTop (𝓝 0) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hρ : 1 < w₁ / w₂ := by rw [one_lt_div hw₂]; exact hw
  have hP : 0 < 2 * M / (w₁ * (1 - w₂ / w₁)) := by
    have : 0 < 1 - w₂ / w₁ := by rw [sub_pos, div_lt_one hw₁]; exact hw
    positivity
  refine ⟨fun t => by
    have := mul_pos hc (pow_pos (div_pos hw₁ hw₂) t)
    linarith, ?_⟩
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop hc)

/-- **Proposition (time 0 ⇒ money)** (LS, §9.4.2, p. 344). Let `(q, c)` be a time-0 equilibrium
with `u` strictly increasing and `c₁¹ < y₁¹`, and `M > 0`. With `pᵢ = (M/(y₁¹ − c₁¹))qᵢ/q₁`
(value `νᵢ = 1/pᵢ`) the allocation is a monetary equilibrium for `i ≥ 1`; the initial old
consume `y₁⁰ + (y₁¹ − c₁¹)`. -/
theorem ls_prop_T0_to_money {u : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {M : ℝ}
    (hu : StrictMonoOn u (Set.Ioi 0)) (hM : 0 < M)
    (he : lsT0Equilibrium u yy yo q cy co 0) (h1 : cy 1 < yy 1) :
    lsMonetary (fun t => (yy 1 - cy 1) * q 1 / (M * q t)) ∧
      lsMoneyEquilibrium u yy yo M (fun t => (yy 1 - cy 1) * q 1 / (M * q t)) cy
        (fun t => if t ≤ 1 then yo 1 + (yy 1 - cy 1) else co t) := by
  obtain ⟨hq, hco1, hopt, hmkt, -⟩ := he
  have hbind : ∀ i ≥ 1, q i * cy i + q (i + 1) * co (i + 1) = q i * yy i + q (i + 1) * yo (i + 1) :=
    fun i hi => ls_budget_binds hu (hq i hi) (hopt i hi)
  set K := q 1 * (yy 1 - cy 1) with hK
  -- the value of saving is the same for every generation
  have hsave : ∀ i ≥ 1, q i * (yy i - cy i) = K := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := hbind (k + 1) (by omega)
      have h2 := hmkt (k + 1 + 1) (by omega)
      rw [← ih (by omega)]
      linear_combination h1 - q (k + 1 + 1) * h2
  set ν := fun t => (yy 1 - cy 1) * q 1 / (M * q t) with hν
  have hνpos : ∀ t ≥ 1, 0 < ν t := fun t ht =>
    div_pos (mul_pos (by linarith) (hq 1 le_rfl)) (mul_pos hM (hq t ht))
  have hνM : ∀ t ≥ 1, ν t * M = K / q t := fun t ht => by
    simp only [hν, hK]; field_simp [(hq t ht).ne']
  refine ⟨hνpos, fun t ht => (hνpos t ht).le, ?_, fun i hi => ?_⟩
  · simp only [le_refl, ↓reduceIte]
    rw [hνM 1 le_rfl, hK]; field_simp [(hq 1 le_rfl).ne']
  · have hcy : cy i = yy i - ν i * M := by
      rw [hνM i hi, ← hsave i hi]; field_simp [(hq i hi).ne']; ring
    have hco : co (i + 1) = yo (i + 1) + ν (i + 1) * M := by
      rw [hνM (i + 1) (by omega), ← hsave i hi]
      have := hbind i hi
      field_simp [(hq (i + 1) (by omega)).ne']
      linarith
    simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte]
    refine ⟨⟨hM.le, by rw [← hcy]; exact (hopt i hi).1, by rw [← hco]; exact (hopt i hi).2.1,
      fun m' _ hx hy => ?_⟩, hcy, hco⟩
    rw [← hcy, ← hco]
    refine (hopt i hi).2.2.2 _ _ hx hy ?_
    have e1 : q i * (ν i * m') = K / M * m' := by
      rw [show q i * (ν i * m') = q i * (ν i * M) / M * m' by field_simp, hνM i hi]
      field_simp [(hq i hi).ne']
    have e2 : q (i + 1) * (ν (i + 1) * m') = K / M * m' := by
      rw [show q (i + 1) * (ν (i + 1) * m') = q (i + 1) * (ν (i + 1) * M) / M * m' by field_simp,
        hνM (i + 1) (by omega)]
      field_simp [(hq (i + 1) (by omega)).ne']
    nlinarith

/-- **Proposition (money ⇒ time 0)** (LS, §9.4.2, p. 345; the book leaves the proof to the
reader). With `u` concave and strictly increasing, a monetary equilibrium (`ν > 0`, `M > 0`) is a
time-0 equilibrium at prices `qₜ⁰ = pₜ = 1/νₜ` once the clearinghouse transfers
`y₁¹ − c₁¹ = ν₁M` to the initial old; the date-1 market then clears exactly. -/
theorem ls_prop_money_to_T0 {u : ℝ → ℝ} {yy yo ν cy co : ℕ → ℝ} {M : ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hu : StrictMonoOn u (Set.Ioi 0)) (hM : 0 < M)
    (hν : lsMonetary ν) (he : lsMoneyEquilibrium u yy yo M ν cy co) :
    lsT0Equilibrium u yy yo (fun t => (ν t)⁻¹) cy co (yy 1 - cy 1) ∧ yy 1 - cy 1 = ν 1 * M := by
  obtain ⟨-, hco1, h⟩ := he
  have hT : yy 1 - cy 1 = ν 1 * M := by rw [(h 1 le_rfl).2.1]; ring
  have hfeas := ls_money_feasible ⟨fun t ht => (hν t ht).le, hco1, h⟩
  refine ⟨⟨fun t ht => inv_pos.2 (hν t ht), by rw [hco1, hT], fun i hi => ?_,
    fun t ht => hfeas t (by omega), (hfeas 1 le_rfl).le⟩, hT⟩
  obtain ⟨hopt, hcy, hco⟩ := h i hi
  rw [hcy, hco]
  exact (ls_moneyOpt_iff_householdOpt hc hu (hν i hi) (hν (i + 1) (by omega)) hM).1 hopt

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Deficit finance and the inflation-tax Laffer curve

LS, §9.5, pp. 345–348. Constant population; each young agent is endowed with `(w₁, w₂)` and
taxed `(τ₁, τ₂)`; the government prints money to finance the per-capita deficit
`d = g − τ₁ − τ₂`, `Mₜ − M_{t−1} = pₜd` (9.5.1). With `pₜ = +∞` (value of money `0`), (9.5.1)
reads `g = τ₁ + τ₂` (9.5.2) (`eq_9_5_2`).

* `lsDeficitEquilibrium` (the book's definition, p. 346) for a saving function `f`; it implies the
  difference equation (9.5.4) (`eq_9_5_4`), and conversely any solution of (9.5.4) with
  `f(Rₜ) > 0` is an equilibrium (`ls_deficit_of_9_5_4`). Stationary solutions: (9.5.5)
  (`eq_9_5_5`).
* Log utility: `f(R) = ½(w₁ − τ₁) − (w₂ − τ₂)/(2R)` (`eq_9_5_3_log`). Write `a = w₁ − τ₁`,
  `b = w₂ − τ₂`, `a > b > 0`. The Laffer curve `f(R)(1 − R)` has maximum `(√a − √b)²/2`, attained
  only at `R = √b/√a` (`ls_laffer_max`). For `0 < d` below the peak there are exactly two
  stationary `R`, both in `(b/a, 1)` (`ls_laffer_two`); at the peak exactly one
  (`ls_laffer_peak_unique`); above it none (`ls_laffer_none`).
* Dynamics (p. 347): in `uₜ = 1/Rₜ` (9.5.4a) is the Möbius map with fixed points `1/R̄ < 1/R̲`
  (`ls_deficit_log_recursion`). Every positive solution has `R₁ ≤ R̄`; `R₁ = R̄` stays there;
  every `R₁ < R̄` converges to the low-return (high-inflation, "bad Laffer curve") `R̲`
  (`ls_deficit_dynamics`); every `R₁ ∈ [R̲, R̄)` gives a positive solution (`ls_deficit_continuum`).

**Correction** (p. 347). "If there is one solution for equation (9.5.5a), then there are at least
two" fails at the peak of the Laffer curve, `d = (√a − √b)²/2`, where `R = √(b/a)` is the unique
solution (`ls_laffer_peak_unique`); e.g. `a = 4`, `b = 1`, `d = ½`: only `R = ½`
(`ls_laffer_counterexample`). It holds for `0 < d` below the peak.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, (9.5.2), p. 345: with `pₜ = +∞` (value of money `ν = 0`), the real form
`ν(Mₜ − M_{t−1}) = g − τ₁ − τ₂` of (9.5.1) says `g = τ₁ + τ₂`. -/
theorem eq_9_5_2 {ΔM g τ₁ τ₂ : ℝ} (h : 0 * ΔM = g - τ₁ - τ₂) : g = τ₁ + τ₂ := by
  linarith

/-- LS, (9.5.3), p. 345, log utility: for `R > 0` and saving `s > 0`, `s` maximises
`ln(w₁ − τ₁ − s) + ln(w₂ − τ₂ + Rs)` over `s ≥ 0` iff `s = ½(w₁ − τ₁) − (w₂ − τ₂)/(2R)`. -/
theorem eq_9_5_3_log {a b R s : ℝ} (hb : 0 < b) (hR : 0 < R) (hs : 0 < s) :
    lsMoneyOpt Real.log 1 R a b s ↔ s = a / 2 - b / (2 * R) := by
  rw [ls_log_money_opt one_pos hR hs hb]
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp

/-- LS, p. 346: an equilibrium with valued fiat currency for the saving function `f`: positive
`Mₜ, pₜ` (`t ≥ 1`) with `Mₜ/pₜ = f(Rₜ)`, `Rₜ = pₜ/p_{t+1}`, and (9.5.1), from `M₀`. -/
def lsDeficitEquilibrium (f : ℝ → ℝ) (d M₀ : ℝ) (M p : ℕ → ℝ) : Prop :=
  M 0 = M₀ ∧ (∀ t ≥ 1, 0 < M t ∧ 0 < p t) ∧ (∀ t ≥ 1, M t / p t = f (p t / p (t + 1))) ∧
    ∀ t ≥ 1, M t - M (t - 1) = p t * d

/-- **(9.5.4)** (LS, p. 346). In an equilibrium, `f(R₁) = M₀/p₁ + d` and
`f(Rₜ) = f(R_{t−1})R_{t−1} + d` for `t ≥ 2`. -/
theorem eq_9_5_4 {f : ℝ → ℝ} {d M₀ : ℝ} {M p : ℕ → ℝ}
    (he : lsDeficitEquilibrium f d M₀ M p) :
    f (p 1 / p 2) = M₀ / p 1 + d ∧
      ∀ t ≥ 2, f (p t / p (t + 1)) = f (p (t - 1) / p t) * (p (t - 1) / p t) + d := by
  obtain ⟨hM0, hpos, hf, hb⟩ := he
  refine ⟨?_, fun t ht => ?_⟩
  · rw [← hf 1 le_rfl, ← hM0]
    have := hb 1 le_rfl
    have hp := (hpos 1 le_rfl).2
    simp only [Nat.sub_self] at this
    field_simp
    linarith
  · have hp := (hpos t (by omega)).2
    have hp' := (hpos (t - 1) (by omega)).2
    have hf1 := hf (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at hf1
    rw [← hf t (by omega), ← hf1]
    have := hb t (by omega)
    field_simp
    linarith

/-- **Converse of (9.5.4)** (LS, p. 346). Given `p₁ > 0` and `R` with `Rₜ > 0`, `f(Rₜ) > 0`,
`f(R₁) = M₀/p₁ + d` and `f(Rₜ) = f(R_{t−1})R_{t−1} + d`, the prices `p_{t+1} = pₜ/Rₜ` and
`Mₜ = pₜf(Rₜ)` form an equilibrium. -/
theorem ls_deficit_of_9_5_4 {f : ℝ → ℝ} {d M₀ p₁ : ℝ} {R : ℕ → ℝ} (hp₁ : 0 < p₁)
    (hR : ∀ t ≥ 1, 0 < R t) (hfpos : ∀ t ≥ 1, 0 < f (R t)) (h1 : f (R 1) = M₀ / p₁ + d)
    (h2 : ∀ t ≥ 2, f (R t) = f (R (t - 1)) * R (t - 1) + d) :
    lsDeficitEquilibrium f d M₀
      (fun t => if t = 0 then M₀ else p₁ / (∏ s ∈ Finset.Ico 1 t, R s) * f (R t))
      (fun t => p₁ / ∏ s ∈ Finset.Ico 1 t, R s) := by
  have hP : ∀ t, 0 < ∏ s ∈ Finset.Ico 1 t, R s :=
    fun t => Finset.prod_pos fun s hs => hR s (Finset.mem_Ico.1 hs).1
  have hsucc : ∀ t ≥ 1, ∏ s ∈ Finset.Ico 1 (t + 1), R s = (∏ s ∈ Finset.Ico 1 t, R s) * R t :=
    fun t ht => Finset.prod_Ico_succ_top ht _
  refine ⟨by simp, fun t ht => ⟨?_, div_pos hp₁ (hP t)⟩, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [show t ≠ 0 by omega, ↓reduceIte]
    exact mul_pos (div_pos hp₁ (hP t)) (hfpos t ht)
  · simp only [show t ≠ 0 by omega, ↓reduceIte]
    rw [hsucc t ht]
    have := hP t
    have := hR t ht
    field_simp
  · simp only [show t ≠ 0 by omega, ↓reduceIte]
    rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      simp only [Nat.sub_self, ↓reduceIte, Finset.Ico_self, Finset.prod_empty, div_one]
      rw [h1]; field_simp; ring
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel, show k ≠ 0 by omega, ↓reduceIte]
      rw [hsucc k (by omega), h2 (k + 1) h, Nat.add_sub_cancel]
      have := hP k
      have := hR k (by omega)
      field_simp
      ring

/-- **(9.5.5)** (LS, p. 347). A constant `Rₜ = R` solves (9.5.4) iff `f(R)(1 − R) = d` and
`f(R) = M₀/p₁ + d`. -/
theorem eq_9_5_5 {f : ℝ → ℝ} {d M₀ p₁ R : ℝ} :
    (f R = M₀ / p₁ + d ∧ f R = f R * R + d) ↔ f R * (1 - R) = d ∧ f R = M₀ / p₁ + d := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩

/-- The log Laffer curve: `½(a − b/R)(1 − R) = ½((√a − √b)² − (√a R − √b)²/R)`. -/
theorem ls_laffer_identity {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R) :
    (a / 2 - b / (2 * R)) * (1 - R) =
      ((√a - √b) ^ 2 - (√a * R - √b) ^ 2 / R) / 2 := by
  have h1 : √a ^ 2 = a := Real.sq_sqrt ha
  have h2 : √b ^ 2 = b := Real.sq_sqrt hb
  have key : (a * R - b) * (1 - R) = R * (√a - √b) ^ 2 - (√a * R - √b) ^ 2 := by
    linear_combination (R ^ 2 - R) * h1 + (1 - R) * h2
  calc (a / 2 - b / (2 * R)) * (1 - R) = (a * R - b) * (1 - R) / (2 * R) := by
        field_simp
    _ = (R * (√a - √b) ^ 2 - (√a * R - √b) ^ 2) / (2 * R) := by rw [key]
    _ = ((√a - √b) ^ 2 - (√a * R - √b) ^ 2 / R) / 2 := by field_simp

/-- **The peak of the Laffer curve** (LS, §9.5.1, Figure 9.5.1, p. 347). For log utility,
`f(R)(1 − R) ≤ (√a − √b)²/2` for all `R > 0`, with equality iff `R = √b/√a`. -/
theorem ls_laffer_max {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 < R) :
    (a / 2 - b / (2 * R)) * (1 - R) ≤ (√a - √b) ^ 2 / 2 ∧
      ((a / 2 - b / (2 * R)) * (1 - R) = (√a - √b) ^ 2 / 2 ↔ R = √b / √a) := by
  rw [ls_laffer_identity ha.le hb hR]
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hq : 0 ≤ (√a * R - √b) ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h0 : (√a * R - √b) ^ 2 / R = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0
      field_simp; linarith
    · exact absurd h0 hR.ne'
  · intro h
    rw [h]
    field_simp
    ring

/-- (9.5.5a) for log utility: for `R > 0`, `f(R)(1 − R) = d` iff `aR² − (a + b − 2d)R + b = 0`. -/
theorem ls_laffer_quad {a b d R : ℝ} (hR : 0 < R) :
    (a / 2 - b / (2 * R)) * (1 - R) = d ↔ a * R ^ 2 - (a + b - 2 * d) * R + b = 0 := by
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- **Two stationary equilibria below the peak** (LS, §9.5.1, p. 347). For `a > b > 0` and
`0 < d < (√a − √b)²/2` there are exactly two positive solutions `R̲ < R̄` of (9.5.5a), both in
`(b/a, 1)` (so `f(R) > 0`: money is valued), with `R̲ + R̄ = (a + b − 2d)/a`, `R̲R̄ = b/a`. -/
theorem ls_laffer_two {a b d : ℝ} (hab : b < a) (hb : 0 < b) (hd : 0 < d)
    (hdp : d < (√a - √b) ^ 2 / 2) :
    ∃ Rl Rh, 0 < Rl ∧ Rl < Rh ∧ Rl + Rh = (a + b - 2 * d) / a ∧ Rl * Rh = b / a ∧
      (∀ R, 0 < R → ((a / 2 - b / (2 * R)) * (1 - R) = d ↔ R = Rl ∨ R = Rh)) ∧
      b / a < Rl ∧ Rh < 1 := by
  have ha : 0 < a := hb.trans hab
  have h1 : √a ^ 2 = a := Real.sq_sqrt ha.le
  have h2 : √b ^ 2 = b := Real.sq_sqrt hb.le
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hsa : √b < √a := Real.sqrt_lt_sqrt hb.le hab
  have hpk : (√a - √b) ^ 2 = a + b - 2 * (√a * √b) := by nlinarith
  have hc : 2 * (√a * √b) < a + b - 2 * d := by linarith
  have hΔ : 4 * a * b < (a + b - 2 * d) ^ 2 := by
    have : (2 * (√a * √b)) ^ 2 = 4 * a * b := by rw [mul_pow, mul_pow, h1, h2]; ring
    nlinarith [mul_pos (Real.sqrt_pos.2 ha) hsb]
  obtain ⟨h0, hlt, hsum, hprod, hroots⟩ := ls_quad_two_roots ha
    (by nlinarith [mul_pos (Real.sqrt_pos.2 ha) hsb]) hb hΔ
  set Rl := (a + b - 2 * d - √((a + b - 2 * d) ^ 2 - 4 * a * b)) / (2 * a)
  set Rh := (a + b - 2 * d + √((a + b - 2 * d) ^ 2 - 4 * a * b)) / (2 * a)
  have hroot : ∀ R, 0 < R → ((a / 2 - b / (2 * R)) * (1 - R) = d ↔ R = Rl ∨ R = Rh) :=
    fun R hR => (ls_laffer_quad hR).trans (hroots R)
  -- a positive root with `d > 0` lies in `(b/a, 1)`
  have hin : ∀ R, 0 < R → (a / 2 - b / (2 * R)) * (1 - R) = d → b / a < R ∧ R < 1 := by
    intro R hR h
    have hf : a / 2 - b / (2 * R) = (a * R - b) / (2 * R) := by field_simp
    rw [hf] at h
    have hpos : 0 < (a * R - b) * (1 - R) := by
      have : (a * R - b) / (2 * R) * (1 - R) * (2 * R) = (a * R - b) * (1 - R) := by
        field_simp
      nlinarith
    rcases (mul_pos_iff.1 hpos) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨by rw [div_lt_iff₀ ha]; linarith, by linarith⟩
    · exfalso; nlinarith
  have hRh0 : 0 < Rh := h0.trans hlt
  refine ⟨Rl, Rh, h0, hlt, hsum, hprod, hroot, (hin Rl h0 ((hroot Rl h0).2 (Or.inl rfl))).1,
    (hin Rh hRh0 ((hroot Rh hRh0).2 (Or.inr rfl))).2⟩

/-- **The peak: exactly one stationary equilibrium** (LS, p. 347; correction). At
`d = (√a − √b)²/2` the only positive solution of (9.5.5a) is `R = √b/√a`. -/
theorem ls_laffer_peak_unique {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 < R) :
    (a / 2 - b / (2 * R)) * (1 - R) = (√a - √b) ^ 2 / 2 ↔ R = √b / √a :=
  (ls_laffer_max ha hb hR).2

/-- **Above the peak: no stationary equilibrium** (LS, p. 347). -/
theorem ls_laffer_none {a b d R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 < R)
    (hd : (√a - √b) ^ 2 / 2 < d) : (a / 2 - b / (2 * R)) * (1 - R) ≠ d := by
  have := (ls_laffer_max ha hb hR).1
  intro h; linarith

/-- **Counterexample to "if one solution, then at least two"** (LS, p. 347). With
`w₁ − τ₁ = 4`, `w₂ − τ₂ = 1` and `d = ½`, (9.5.5a) has the single positive solution `R = ½`. -/
theorem ls_laffer_counterexample (R : ℝ) (hR : 0 < R) :
    ((4 : ℝ) / 2 - 1 / (2 * R)) * (1 - R) = 1 / 2 ↔ R = 1 / 2 := by
  have h := ls_laffer_peak_unique (a := 4) (b := 1) (R := R) (by norm_num) (by norm_num) hR
  have e1 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e1, Real.sqrt_one] at h
  norm_num at h ⊢
  exact h

/-- **(9.5.4a) for log utility** (LS, p. 347). For `R_{t−1}, Rₜ > 0`,
`f(Rₜ) = f(R_{t−1})R_{t−1} + d` iff `1/Rₜ = (a + b − 2d)/b − (a/b)R_{t−1}`. -/
theorem ls_deficit_log_recursion {a b d R₀ R₁ : ℝ} (hb : 0 < b) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    a / 2 - b / (2 * R₁) = (a / 2 - b / (2 * R₀)) * R₀ + d ↔
      1 / R₁ = (a + b - 2 * d) / b - a / b * R₀ := by
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h
    have : b / R₁ = a + b - 2 * d - a * R₀ := by
      rw [div_eq_mul_one_div, h]; field_simp
    field_simp
    have e : b = (a + b - 2 * d - a * R₀) * R₁ := by
      field_simp at this; linarith
    nlinarith

/-- **Dynamics of (9.5.4a)** (LS, p. 347). Let `0 < R̲ < R̄` be the stationary solutions
(`R̲ + R̄ = (a + b − 2d)/a`, `R̲R̄ = b/a`) and `R` a positive solution of the log (9.5.4a). Then
`R₁ ≤ R̄`; if `R₁ = R̄` then `Rₜ = R̄` for all `t`; if `R₁ < R̄` then `Rₜ → R̲`. -/
theorem ls_deficit_dynamics {a b d Rl Rh : ℝ} {R : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < Rl) (hlh : Rl < Rh) (hsum : Rl + Rh = (a + b - 2 * d) / a) (hprod : Rl * Rh = b / a)
    (hpos : ∀ t ≥ 1, 0 < R t)
    (hrec : ∀ t ≥ 1, a / 2 - b / (2 * R (t + 1)) = (a / 2 - b / (2 * R t)) * R t + d) :
    R 1 ≤ Rh ∧ (R 1 = Rh → ∀ t ≥ 1, R t = Rh) ∧ (R 1 < Rh → Tendsto R atTop (𝓝 Rl)) := by
  have hh : 0 < Rh := hl.trans hlh
  -- `uₜ = 1/R_{t+1}` follows the Möbius map with fixed points `1/R̄ < 1/R̲`
  set u : ℕ → ℝ := fun k => 1 / R (k + 1) with hu
  have hr : 0 < 1 / Rh := by positivity
  have hrs : 1 / Rh < 1 / Rl := one_div_lt_one_div_of_lt hl hlh
  have hs2 : 1 / Rh + 1 / Rl = (a + b - 2 * d) / b := by
    have : 1 / Rh + 1 / Rl = (Rl + Rh) / (Rl * Rh) := by field_simp
    rw [this, hsum, hprod]; field_simp
  have hp2 : 1 / Rh * (1 / Rl) = a / b := by
    rw [one_div_mul_one_div, mul_comm Rh, hprod]; field_simp
  have hm : ∀ k, u (k + 1) = lsMob (1 / Rh) (1 / Rl) (u k) := by
    intro k
    have h1 := (ls_deficit_log_recursion hb (hpos (k + 1) (by omega)) (hpos (k + 1 + 1)
      (by omega))).1 (hrec (k + 1) (by omega))
    simp only [hu]
    rw [h1]
    unfold lsMob
    rw [hs2, hp2]
    field_simp
  have hupos : ∀ k, 0 < u k := fun k => by simp only [hu]; exact one_div_pos.2 (hpos _ (by omega))
  have hle : R 1 ≤ Rh := by
    by_contra hgt
    push Not at hgt
    have h0 : u 0 < 1 / Rh := by simp only [hu]; exact one_div_lt_one_div_of_lt hh hgt
    obtain ⟨k, hk⟩ := ls_mob_hits_nonpos hr hrs hm h0
    exact absurd (hupos k) (not_lt.2 hk)
  refine ⟨hle, fun h t ht => ?_, fun h => ?_⟩
  · have h0 : u 0 = 1 / Rh := by simp only [hu]; rw [zero_add, h]
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have := ls_mob_const hr.ne' hm h0 k
    simp only [hu] at this
    rw [one_div, one_div, inv_inj] at this
    exact this
  · have h0 : 1 / Rh < u 0 := by simp only [hu]; exact one_div_lt_one_div_of_lt (hpos 1 le_rfl) h
    have ht := ls_mob_tendsto hr hrs hm h0
    have ht' : Tendsto (fun k => 1 / u k) atTop (𝓝 (1 / (1 / Rl))) :=
      tendsto_const_nhds.div ht (one_div_pos.2 hl).ne'
    have e : ∀ k, 1 / u k = R (k + 1) := fun k => by simp only [hu]; rw [one_div_one_div]
    simp only [e, one_div_one_div] at ht'
    exact (tendsto_add_atTop_iff_nat 1).1 ht'

/-- **The continuum of solutions** (LS, p. 347). With the stationary solutions `R̲ < R̄` as in
`ls_deficit_dynamics`, every `R₁ ∈ [R̲, R̄)` starts a solution of the log (9.5.4a) that stays in
`[R̲, R̄)`, hence is positive. -/
theorem ls_deficit_continuum {a b d Rl Rh : ℝ} {R : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < Rl) (hlh : Rl < Rh) (hsum : Rl + Rh = (a + b - 2 * d) / a) (hprod : Rl * Rh = b / a)
    (hrec : ∀ t ≥ 1, 1 / R (t + 1) = (a + b - 2 * d) / b - a / b * R t)
    (h1 : Rl ≤ R 1) (h2 : R 1 < Rh) : ∀ t ≥ 1, Rl ≤ R t ∧ R t < Rh := by
  have hh : 0 < Rh := hl.trans hlh
  set u : ℕ → ℝ := fun k => 1 / R (k + 1) with hu
  have hr : 0 < 1 / Rh := by positivity
  have hrs : 1 / Rh < 1 / Rl := one_div_lt_one_div_of_lt hl hlh
  have hs2 : 1 / Rh + 1 / Rl = (a + b - 2 * d) / b := by
    have : 1 / Rh + 1 / Rl = (Rl + Rh) / (Rl * Rh) := by field_simp
    rw [this, hsum, hprod]; field_simp
  have hp2 : 1 / Rh * (1 / Rl) = a / b := by
    rw [one_div_mul_one_div, mul_comm Rh, hprod]; field_simp
  have key : ∀ k, 1 / Rh < u k ∧ u k ≤ 1 / Rl ∧ 0 < R (k + 1) := by
    intro k
    induction k with
    | zero =>
      have hR1 : 0 < R 1 := hl.trans_le h1
      exact ⟨by simp only [hu]; exact one_div_lt_one_div_of_lt hR1 h2,
        by simp only [hu]; exact one_div_le_one_div_of_le hl h1, hR1⟩
    | succ k ih =>
      have hk0 : 0 < u k := hr.trans ih.1
      have hm : u (k + 1) = lsMob (1 / Rh) (1 / Rl) (u k) := by
        simp only [hu]
        rw [hrec (k + 1) (by omega)]
        unfold lsMob
        rw [hs2, hp2]
        simp only [hu] at hk0 ⊢
        field_simp
      have h3 := ls_mob_sub_s (r := 1 / Rh) (s := 1 / Rl) hk0.ne'
      have h4 := ls_mob_sub_r (r := 1 / Rh) (s := 1 / Rl) hk0.ne'
      have h5 : 1 / Rh * (u k - 1 / Rl) / u k ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith [ih.2.1]))
          hk0.le
      have h6 : 0 < 1 / Rl * (u k - 1 / Rh) / u k :=
        div_pos (mul_pos (hr.trans hrs) (by linarith [ih.1])) hk0
      have hu1 : 1 / Rh < u (k + 1) := by rw [hm]; linarith
      have hu2 : u (k + 1) ≤ 1 / Rl := by rw [hm]; linarith
      have hpos : 0 < R (k + 1 + 1) := by
        have : 0 < u (k + 1) := hr.trans hu1
        simp only [hu] at this
        exact one_div_pos.1 this
      exact ⟨hu1, hu2, hpos⟩
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨k1, k2, k3⟩ := key k
  simp only [hu] at k1 k2
  refine ⟨?_, ?_⟩
  · rwa [one_div_le_one_div k3 hl] at k2
  · rwa [one_div_lt_one_div hh k3] at k1

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equivalent setups: money, indexed bonds, time-0 debt

LS, §9.6, pp. 348–351. One young agent per date, endowment `(yₜᵗ, y_{t+1}ᵗ)`, government purchases
`gₜ`.

* Money-financed deficits (`lsMoneyFinanced`, (9.6.1)) and bond-financed deficits
  (`lsBondFinanced`, (9.6.2)). Setting `Bₜ = M_{t−1}/pₜ`, `Rₜ = pₜ/p_{t+1}` turns a money
  equilibrium into a bond equilibrium with the same allocation (`ls_money_to_bonds`; for `u`
  concave and increasing, so that the unrestricted bond choice agrees with the `M̃ ≥ 0` choice).
* Time-0 version: the saving problem with `qₜ⁰/q_{t+1}⁰ = Rₜ` is the bond problem
  (`ls_bondOpt_iff_saveOpt`); (9.6.4) is (9.6.2b) multiplied by `qₜ⁰` (`eq_9_6_4`); solving it
  forward with `q_{1+T}⁰B_{1+T} → 0` gives (9.6.3) (`eq_9_6_3`), so `Σ qₜ⁰gₜ > 0` forces
  `B₁ᵍ < 0` (`ls_9_6_3_neg`).
* Growth (§9.6.2): with `Nₜ = nN_{t−1}`, the money budget becomes (9.6.5) (`eq_9_6_5`); a steady
  state with `g = 0` has `R = n` (`ls_growth_steady_state`); the bond budget becomes
  `B_{t+1}/Rₜ = n⁻¹Bₜ + gₜ − τₜᵗ − n⁻¹τₜ^{t−1}` (`ls_bond_growth`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, (9.6.1), p. 348: an equilibrium with money-financed deficits: positive `Mₜ, pₜ`, each
`Mₜ` optimal for the young (holding `M̃ ≥ 0`), and `Mₜ − M_{t−1} = pₜgₜ` from `M₀`. -/
def lsMoneyFinanced (u : ℝ → ℝ) (yy yo g M p : ℕ → ℝ) : Prop :=
  0 < M 0 ∧ (∀ t ≥ 1, 0 < p t ∧ 0 < M t) ∧
    (∀ t ≥ 1, lsMoneyOpt u (p t)⁻¹ (p (t + 1))⁻¹ (yy t) (yo (t + 1)) (M t)) ∧
    ∀ t ≥ 1, M t - M (t - 1) = p t * g t

/-- LS, (9.6.2a), p. 349: `B` maximises `u(e₁ − B̃/R) + u(e₂ + B̃)` over all `B̃` (consumption
kept positive). -/
def lsBondOpt (u : ℝ → ℝ) (R e₁ e₂ B : ℝ) : Prop :=
  0 < e₁ - B / R ∧ 0 < e₂ + B ∧
    ∀ B', 0 < e₁ - B' / R → 0 < e₂ + B' →
      u (e₁ - B' / R) + u (e₂ + B') ≤ u (e₁ - B / R) + u (e₂ + B)

/-- LS, (9.6.2), p. 349: an equilibrium with bond-financed deficits: `B₁ ≥ 0`, `Rₜ > 0`, each
`B_{t+1}` optimal, and `B_{t+1}/Rₜ = Bₜ + gₜ`. -/
def lsBondFinanced (u : ℝ → ℝ) (yy yo g B R : ℕ → ℝ) : Prop :=
  0 ≤ B 1 ∧ (∀ t ≥ 1, 0 < R t) ∧ (∀ t ≥ 1, lsBondOpt u (R t) (yy t) (yo (t + 1)) (B (t + 1))) ∧
    ∀ t ≥ 1, B (t + 1) / R t = B t + g t

/-- **Money-financed ⇒ bond-financed** (LS, p. 349). With `u` concave and strictly increasing,
`Bₜ = M_{t−1}/pₜ` and `Rₜ = pₜ/p_{t+1}` turn a money equilibrium into a bond equilibrium with the
same consumption: `yₜᵗ − B_{t+1}/Rₜ = yₜᵗ − Mₜ/pₜ`, `y_{t+1}ᵗ + B_{t+1} = y_{t+1}ᵗ + Mₜ/p_{t+1}`. -/
theorem ls_money_to_bonds {u : ℝ → ℝ} {yy yo g M p : ℕ → ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hu : StrictMonoOn u (Set.Ioi 0))
    (he : lsMoneyFinanced u yy yo g M p) :
    lsBondFinanced u yy yo g (fun t => M (t - 1) / p t) (fun t => p t / p (t + 1)) ∧
      ∀ t ≥ 1, yy t - M t / p (t + 1) / (p t / p (t + 1)) = yy t - (p t)⁻¹ * M t ∧
        yo (t + 1) + M t / p (t + 1) = yo (t + 1) + (p (t + 1))⁻¹ * M t := by
  obtain ⟨hM0, hpos, hopt, hb⟩ := he
  have hB : ∀ t ≥ 1, M t / p (t + 1) / (p t / p (t + 1)) = (p t)⁻¹ * M t := fun t ht => by
    have := (hpos t ht).1
    have := (hpos (t + 1) (by omega)).1
    field_simp
  refine ⟨⟨?_, fun t ht => div_pos (hpos t ht).1 (hpos (t + 1) (by omega)).1, fun t ht => ?_,
    fun t ht => ?_⟩, fun t ht => ⟨by rw [hB t ht], by rw [div_eq_inv_mul]⟩⟩
  · simp only [Nat.sub_self]; exact div_nonneg hM0.le (hpos 1 le_rfl).1.le
  · simp only [Nat.add_sub_cancel]
    have hp := (hpos t ht).1
    have hp1 := (hpos (t + 1) (by omega)).1
    have h0 := (ls_moneyOpt_iff_householdOpt hc hu (inv_pos.2 hp) (inv_pos.2 hp1)
      (hpos t ht).2).1 (hopt t ht)
    obtain ⟨hx, hy, -, hmax⟩ := h0
    rw [inv_inv, inv_inv] at hmax
    refine ⟨by rw [hB t ht]; exact hx, by rw [div_eq_inv_mul]; exact hy, fun B' h1 h2 => ?_⟩
    have e2 : M t / p (t + 1) = (p (t + 1))⁻¹ * M t := div_eq_inv_mul _ _
    rw [hB t ht, e2]
    refine hmax _ _ h1 h2 ?_
    have : p t * (B' / (p t / p (t + 1))) = p (t + 1) * B' := by field_simp
    nlinarith
  · simp only [Nat.add_sub_cancel]
    rw [hB t ht]
    have := hb t ht
    have hp := (hpos t ht).1
    field_simp
    linarith

/-- LS, p. 349: the time-0 saving problem `max u(yₜ − s̃) + u(y_{t+1} + Rs̃)` with
`R = qₜ⁰/q_{t+1}⁰`. -/
def lsSaveOpt (u : ℝ → ℝ) (R e₁ e₂ s : ℝ) : Prop :=
  0 < e₁ - s ∧ 0 < e₂ + R * s ∧
    ∀ s', 0 < e₁ - s' → 0 < e₂ + R * s' →
      u (e₁ - s') + u (e₂ + R * s') ≤ u (e₁ - s) + u (e₂ + R * s)

/-- LS, p. 349: the time-0 condition (a) is the bond condition (9.6.2a) under `s = B/R`. -/
theorem ls_bondOpt_iff_saveOpt {u : ℝ → ℝ} {R e₁ e₂ B : ℝ} (hR : 0 < R) :
    lsBondOpt u R e₁ e₂ B ↔ lsSaveOpt u R e₁ e₂ (B / R) := by
  have e : ∀ x, R * (x / R) = x := fun x => by field_simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by rw [e]; exact h2, fun s' h4 h5 => ?_⟩
    rw [e]
    have := h3 (R * s') (by rwa [mul_div_cancel_left₀ _ hR.ne']) h5
    rwa [mul_div_cancel_left₀ _ hR.ne'] at this
  · rintro ⟨h1, h2, h3⟩
    rw [e] at h2 h3
    exact ⟨h1, h2, fun B' h4 h5 => by
      have := h3 (B' / R) h4 (by rw [e]; exact h5)
      rwa [e] at this⟩

/-- LS, (9.6.4), p. 350: with `Rₜ = qₜ⁰/q_{t+1}⁰`, `q_{t+1}⁰B_{t+1} = qₜ⁰Bₜ + qₜ⁰gₜ` is (9.6.2b). -/
theorem eq_9_6_4 {q₀ q₁ B₀ B₁ g : ℝ} (hq₀ : 0 < q₀) :
    q₁ * B₁ = q₀ * B₀ + q₀ * g ↔ B₁ / (q₀ / q₁) = B₀ + g := by
  constructor
  · intro h; field_simp; linarith
  · intro h; field_simp at h; linarith

/-- **(9.6.3) from (9.6.4)** (LS, p. 350). If `q_{t+1}⁰B_{t+1} = qₜ⁰Bₜ + qₜ⁰gₜ` for all `t ≥ 1`,
`Σₜ qₜ⁰gₜ` converges and `q_{1+T}⁰B_{1+T} → 0`, then `q₁⁰B₁ᵍ + Σ_{t≥1} qₜ⁰gₜ = 0`. -/
theorem eq_9_6_3 {q B g : ℕ → ℝ} (h : ∀ t ≥ 1, q (t + 1) * B (t + 1) = q t * B t + q t * g t)
    (hs : Summable fun t => q (t + 1) * g (t + 1))
    (htv : Tendsto (fun T => q (1 + T) * B (1 + T)) atTop (𝓝 0)) :
    q 1 * B 1 + ∑' t, q (t + 1) * g (t + 1) = 0 := by
  have tel : ∀ T, q (1 + T) * B (1 + T) =
      q 1 * B 1 + ∑ t ∈ Finset.range T, q (t + 1) * g (t + 1) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, show 1 + (T + 1) = (1 + T) + 1 by ring, h (1 + T) (by omega),
        ih, show 1 + T = T + 1 by ring]
      ring
  have h2 : Tendsto (fun T => q 1 * B 1 + ∑ t ∈ Finset.range T, q (t + 1) * g (t + 1)) atTop
      (𝓝 (q 1 * B 1 + ∑' t, q (t + 1) * g (t + 1))) :=
    tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat
  simp only [← tel] at h2
  exact tendsto_nhds_unique h2 htv

/-- LS, p. 350: when `Σₜ qₜ⁰gₜ > 0`, (9.6.3) forces `B₁ᵍ < 0`. -/
theorem ls_9_6_3_neg {q₁ B₁ S : ℝ} (hq : 0 < q₁) (h : q₁ * B₁ + S = 0) (hS : 0 < S) : B₁ < 0 := by
  by_contra hB
  push Not at hB
  nlinarith

/-- **(9.6.5)** (LS, p. 350). With `Nₜ = nN_{t−1} > 0` and prices positive, the aggregate money
budget `NₜMₜ − N_{t−1}M_{t−1} = Nₜpₜg` is `(Mₜ/p_{t+1})(p_{t+1}/pₜ) = n⁻¹M_{t−1}/pₜ + g`. -/
theorem eq_9_6_5 {N₀ N₁ n M₀ M₁ p₁ p₂ g : ℝ} (hN₀ : 0 < N₀) (hn : 0 < n) (hN : N₁ = n * N₀)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    N₁ * M₁ - N₀ * M₀ = N₁ * p₁ * g ↔ M₁ / p₂ * (p₂ / p₁) = n⁻¹ * M₀ / p₁ + g := by
  subst hN
  constructor
  · intro h; field_simp; nlinarith
  · intro h
    field_simp at h
    have : n * N₀ * M₁ - N₀ * M₀ = n * N₀ * p₁ * g ↔ N₀ * (n * M₁ - M₀ - n * p₁ * g) = 0 := by
      constructor <;> intro h' <;> linarith
    rw [this]
    have h3 : n * M₁ - M₀ - n * p₁ * g = 0 := by linarith
    rw [h3, mul_zero]

/-- LS, p. 350: in a steady state of (9.6.5) with `g = 0` and constant positive real balances
`m = Mₜ/pₜ`, the gross return `R = p_{t−1}/pₜ` equals `n`. -/
theorem ls_growth_steady_state {n m R : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : m = n⁻¹ * (m * R) + 0) : R = n := by
  field_simp at h
  nlinarith

/-- **Bond budget with growth and taxes** (LS, p. 350). With aggregate debt `D_t = N_{t−1}Bₜ`,
`Nₜ = nN_{t−1}`, the budget `D_{t+1}/Rₜ = Dₜ + Nₜgₜ − Nₜτₜᵗ − N_{t−1}τₜ^{t−1}` is
`B_{t+1}/Rₜ = n⁻¹Bₜ + gₜ − τₜᵗ − n⁻¹τₜ^{t−1}` (`τ = 0` gives the untaxed case). -/
theorem ls_bond_growth {N₀ n B₀ B₁ R g τy τo : ℝ} (hN₀ : 0 < N₀) (hn : 0 < n) :
    n * N₀ * B₁ / R = N₀ * B₀ + n * N₀ * g - n * N₀ * τy - N₀ * τo ↔
      B₁ / R = n⁻¹ * B₀ + g - τy - n⁻¹ * τo := by
  have hk : 0 < n * N₀ := mul_pos hn hN₀
  constructor
  · intro h
    have : B₁ / R = (n * N₀ * B₁ / R) / (n * N₀) := by field_simp
    rw [this, h]; field_simp
  · intro h
    have : n * N₀ * B₁ / R = n * N₀ * (B₁ / R) := by ring
    rw [this, h]; field_simp

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimality and the existence of monetary equilibria (Wallace 1980)

LS, §9.7, pp. 351–358. Population `Nₜ = nN_{t−1}`, endowment `(y₁, y₂)` when young and old,
money `Mₜ = zM_{t−1}` with lump-sum transfers to the old, utility `u(c₁, c₂)` with marginal rate
of substitution `θ = u₁/u₂`, `θ_aut = θ(y₁, y₂)`.

**Hypotheses and departures.** For a general `u` we work with the two objects the book's proofs
use, as explicit hypotheses with a proved log-utility instance:
* the MRS `θ`, strictly decreasing in `c₁` and strictly increasing in `c₂` (the book derives the
  inequality in (9.7.4) from normality of both goods; we assume this monotonicity), continuous,
  and `θ(c₁, y₂) → ∞` as `c₁ → 0`; a monetary equilibrium (`lsWallaceMonetary`) is defined by its
  first-order characterisation (9.7.4)–(9.7.5) in real balances `m̂ₜ`; for log utility the
  first-order condition is equivalent to household optimality (`ls_wallace_log_foc`);
* for optimality, the indifference curve `c₂ = h(c₁)` through a stationary bundle `b`, strictly
  convex with slope `−θ(b)` at `b` (the book's `h'' > 0`, `h' = −θ`).

Results.
* (9.7.5) (`eq_9_7_5`); the inequality in (9.7.4) (`eq_9_7_4_ineq`); (9.7.6) (`eq_9_7_6`).
* **Proposition 1**: a monetary equilibrium exists iff `θ_aut z < n` (`ls_wallace_existence`);
  the stationary `m̂` is unique (`ls_wallace_mhat_unique`). Our necessity proof needs no case
  split: `m̂_{t+1}/m̂ₜ` is bounded below by `zθ(y₁ − m̂₁, y₂ + nm̂₁)/n > 1`.
* (9.7.9) with `f` strictly increasing, positive, `f → 0` (`eq_9_7_9`); (9.7.10)–(9.7.12)
  (`eq_9_7_12`); (9.7.15)–(9.7.17) (`eq_9_7_15`, `eq_9_7_17`).
* The stationary optimality criterion: with `b` on the feasibility line and `θ(b)` the slope of
  its indifference curve, the stationary allocation `b` (initial old `b₂`) is Pareto optimal iff
  `θ(b) ≥ n` (`ls_wallace_stationary_optimal_iff`).
* **Proposition 2**: autarky is optimal iff `θ_aut ≥ n` (`ls_wallace_autarky_optimal_iff`).
* **Proposition 3**: given `θ_aut z < n`, the `m̂` equilibrium is optimal iff `z ≤ 1`
  (`ls_wallace_mhat_optimal_iff`). (The book proves necessity by revealed preference against the
  best point of (9.7.15); we use the same perturbation as in Proposition 2's necessity.)
* Log utility: all hypotheses hold (`ls_log_theta_hyps`, `ls_log_indiff`); the propositions read
  `y₂z < ny₁`, `y₂/y₁ ≥ n`, `z ≤ 1` (`ls_wallace_log_existence`, `ls_wallace_log_optimal_iff`);
  Wallace's remarks (p. 357): optimal with inflation (`ls_wallace_example_inflation`), nonoptimal
  with constant prices (`ls_wallace_example_constant_prices`), and with `z = 1` a monetary
  equilibrium exists iff autarky is nonoptimal (`ls_wallace_log_z_one`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, (9.7.5), p. 352: with `M_{t+1} = zMₜ`, `N_{t+1} = nNₜ` and `m̂ₜ = Mₜ/(Nₜpₜ)`,
`pₜ/p_{t+1} = (n/z)(m̂_{t+1}/m̂ₜ)`. -/
theorem eq_9_7_5 {z n M₀ N₀ p₀ p₁ : ℝ} (hz : 0 < z) (hn : 0 < n) (hM : 0 < M₀) (hN : 0 < N₀)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    p₀ / p₁ = n * ((z * M₀) / ((n * N₀) * p₁)) / (z * (M₀ / (N₀ * p₀))) := by
  field_simp

/-- LS, (9.7.4), p. 352: a monetary equilibrium in real balances `m̂ₜ ∈ (0, y₁)`: the first-order
condition `θ(y₁ − m̂ₜ, y₂ + nm̂_{t+1}) = pₜ/p_{t+1}` with the return (9.7.5). -/
def lsWallaceMonetary (θ : ℝ → ℝ → ℝ) (n z y₁ y₂ : ℝ) (m : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 < m t ∧ m t < y₁) ∧
    ∀ t ≥ 1, θ (y₁ - m t) (y₂ + n * m (t + 1)) = n * m (t + 1) / (z * m t)

/-- **The inequality in (9.7.4)** (LS, p. 352). If `θ` decreases in `c₁` and increases in `c₂`,
any `c₁ < y₁`, `c₂ > y₂` has `θ(c₁, c₂) > θ_aut`. -/
theorem eq_9_7_4_ineq {θ : ℝ → ℝ → ℝ} {y₁ y₂ c₁ c₂ : ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hy₂ : 0 < y₂)
    (h1 : 0 < c₁) (h1' : c₁ < y₁) (h2 : y₂ < c₂) : θ y₁ y₂ < θ c₁ c₂ :=
  (hθ2 y₁ y₂ c₂ (h1.trans h1') hy₂ h2).trans (hθ1 c₁ y₁ c₂ h1 h1' (hy₂.trans h2))

/-- Weak monotonicity of `θ` from the strict hypotheses. -/
theorem ls_theta_mono {θ : ℝ → ℝ → ℝ} (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') {a a' b b' : ℝ} (ha : 0 < a)
    (haa : a ≤ a') (hb : 0 < b) (hbb : b ≤ b') : θ a' b ≤ θ a b' := by
  have h1 : θ a' b ≤ θ a b := by
    rcases eq_or_lt_of_le haa with h | h
    · rw [h]
    · exact (hθ1 a a' b ha h hb).le
  have h2 : θ a b ≤ θ a b' := by
    rcases eq_or_lt_of_le hbb with h | h
    · rw [h]
    · exact (hθ2 a b b' ha hb h).le
  exact h1.trans h2

/-- **(9.7.6)** (LS, p. 352). In a monetary equilibrium `m̂_{t+1}/m̂ₜ > zθ_aut/n`. -/
theorem eq_9_7_6 {θ : ℝ → ℝ → ℝ} {n z y₁ y₂ : ℝ} {m : ℕ → ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hz : 0 < z)
    (hy₂ : 0 < y₂) (he : lsWallaceMonetary θ n z y₁ y₂ m) :
    ∀ t ≥ 1, z * θ y₁ y₂ / n < m (t + 1) / m t := by
  intro t ht
  obtain ⟨hm, hfoc⟩ := he
  have hmt := hm t ht
  have hmt1 := hm (t + 1) (by omega)
  have hi := eq_9_7_4_ineq (y₁ := y₁) (y₂ := y₂) (c₁ := y₁ - m t) (c₂ := y₂ + n * m (t + 1))
    hθ1 hθ2 hy₂
    (by linarith [hmt.2]) (by linarith [hmt.1]) (by nlinarith [hmt1.1])
  rw [hfoc t ht, lt_div_iff₀ (mul_pos hz hmt.1)] at hi
  rw [div_lt_div_iff₀ hn hmt.1]
  linarith

/-- **Proposition 1, necessity** (LS, pp. 352–353). If a monetary equilibrium exists then
`θ_aut z < n`. -/
theorem ls_wallace_necessity {θ : ℝ → ℝ → ℝ} {n z y₁ y₂ : ℝ} {m : ℕ → ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hz : 0 < z)
    (hy₂ : 0 < y₂) (he : lsWallaceMonetary θ n z y₁ y₂ m) : θ y₁ y₂ * z < n := by
  by_contra hge
  push Not at hge
  obtain ⟨hm, hfoc⟩ := he
  have h6 := eq_9_7_6 hθ1 hθ2 hn hz hy₂ ⟨hm, hfoc⟩
  have hge1 : 1 ≤ z * θ y₁ y₂ / n := by rw [le_div_iff₀ hn]; linarith
  -- real balances increase
  have hinc : ∀ t ≥ 1, m t < m (t + 1) := fun t ht => by
    have := h6 t ht
    have hmt := (hm t ht).1
    rw [lt_div_iff₀ hmt] at this
    nlinarith
  have hge_m1 : ∀ k, m 1 ≤ m (k + 1) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hinc (k + 1) (by omega)).le
  -- a uniform growth factor `ρ > 1`
  have hm1 := hm 1 le_rfl
  set K := θ (y₁ - m 1) (y₂ + n * m 1) with hK
  have hKa : θ y₁ y₂ < K := eq_9_7_4_ineq hθ1 hθ2 hy₂ (by linarith) (by linarith)
    (by nlinarith)
  set ρ := z * K / n with hρ
  have hρ1 : 1 < ρ := by
    rw [hρ, lt_div_iff₀ hn]; nlinarith
  have hstep : ∀ k, ρ * m (k + 1) ≤ m (k + 1 + 1) := by
    intro k
    have hmk := hm (k + 1) (by omega)
    have hθk : K ≤ θ (y₁ - m (k + 1)) (y₂ + n * m (k + 1 + 1)) := by
      refine ls_theta_mono hθ1 hθ2 (by linarith [hmk.2]) (by linarith [hge_m1 k]) (by nlinarith)
        ?_
      have := hge_m1 (k + 1)
      nlinarith
    rw [hfoc (k + 1) (by omega)] at hθk
    rw [le_div_iff₀ (mul_pos hz hmk.1)] at hθk
    rw [hρ]
    have : z * K / n * m (k + 1) = (K * (z * m (k + 1))) / n := by ring
    rw [this, div_le_iff₀ hn]
    linarith
  have hpow : ∀ k, ρ ^ k * m 1 ≤ m (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ρ ^ (k + 1) * m 1 = ρ * (ρ ^ k * m 1) := by ring
        _ ≤ ρ * m (k + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ m (k + 1 + 1) := hstep k
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ1).eventually_gt_atTop
    (y₁ / m 1)).exists
  rw [div_lt_iff₀ hm1.1] at hk
  linarith [hpow k, (hm (k + 1) (by omega)).2]

/-- **Proposition 1, sufficiency: the `m̂` equilibrium** (LS, p. 353). If `θ_aut z < n`, there is
`m̂ ∈ (0, y₁)` with `θ(y₁ − m̂, y₂ + nm̂) = n/z`, and constant real balances `m̂` form a monetary
equilibrium. -/
theorem ls_wallace_sufficiency {θ : ℝ → ℝ → ℝ} {n z y₁ y₂ : ℝ}
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hz : 0 < z)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcont : ContinuousOn (fun x => θ (y₁ - x) (y₂ + n * x)) (Set.Ico 0 y₁))
    (hinf : ∀ K, ∃ δ > 0, ∀ c, 0 < c → c < δ → K < θ c y₂) (h : θ y₁ y₂ * z < n) :
    ∃ mh, 0 < mh ∧ mh < y₁ ∧ θ (y₁ - mh) (y₂ + n * mh) = n / z ∧
      lsWallaceMonetary θ n z y₁ y₂ (fun _ => mh) := by
  obtain ⟨δ, hδ, hK⟩ := hinf (n / z)
  set c := min δ y₁ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcδ : c < δ := by have := min_le_left δ y₁; rw [hc]; linarith
  have hcy : c < y₁ := by have := min_le_right δ y₁; rw [hc]; linarith
  set x₁ := y₁ - c
  have hx₁ : 0 ≤ x₁ := by simp only [x₁]; linarith
  have hθx₁ : n / z < θ (y₁ - x₁) (y₂ + n * x₁) := by
    have h1 := hK c hc0 hcδ
    have e : y₁ - x₁ = c := by simp only [x₁]; ring
    rw [e]
    rcases eq_or_lt_of_le (show y₂ ≤ y₂ + n * x₁ by nlinarith) with h2 | h2
    · rw [← h2]; exact h1
    · exact h1.trans (hθ2 c y₂ _ hc0 hy₂ h2)
  have hθ0 : θ (y₁ - 0) (y₂ + n * 0) < n / z := by
    simp only [sub_zero, mul_zero, add_zero]
    rw [lt_div_iff₀ hz]; exact h
  have hivt := intermediate_value_Icc hx₁ (hcont.mono (fun x hx => ⟨hx.1, by
    simp only [x₁] at hx; linarith [hx.2]⟩))
  obtain ⟨mh, ⟨hm0, hm1⟩, hmh⟩ := hivt ⟨hθ0.le, hθx₁.le⟩
  simp only at hmh
  have hmh0 : 0 < mh := by
    rcases eq_or_lt_of_le hm0 with h0 | h0
    · rw [← h0] at hmh; linarith
    · exact h0
  have hmy : mh < y₁ := by simp only [x₁] at hm1; linarith
  refine ⟨mh, hmh0, hmy, hmh, fun t _ => ⟨hmh0, hmy⟩, fun t _ => ?_⟩
  simp only
  rw [hmh]
  field_simp

/-- **Proposition 1** (LS, p. 352). Under the hypotheses on `θ`, a monetary equilibrium exists iff
`θ_aut z < n`. -/
theorem ls_wallace_existence {θ : ℝ → ℝ → ℝ} {n z y₁ y₂ : ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hz : 0 < z)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcont : ContinuousOn (fun x => θ (y₁ - x) (y₂ + n * x)) (Set.Ico 0 y₁))
    (hinf : ∀ K, ∃ δ > 0, ∀ c, 0 < c → c < δ → K < θ c y₂) :
    (∃ m, lsWallaceMonetary θ n z y₁ y₂ m) ↔ θ y₁ y₂ * z < n := by
  constructor
  · rintro ⟨m, hm⟩; exact ls_wallace_necessity hθ1 hθ2 hn hz hy₂ hm
  · intro h
    obtain ⟨mh, -, -, -, hm⟩ := ls_wallace_sufficiency hθ2 hn hz hy₁ hy₂ hcont hinf h
    exact ⟨_, hm⟩

/-- LS, p. 353: the MRS is strictly increasing in `m̂` along the feasibility line, so the
stationary `m̂` is unique. -/
theorem ls_wallace_mhat_unique {θ : ℝ → ℝ → ℝ} {n y₁ y₂ m₁ m₂ v : ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hy₂ : 0 < y₂)
    (h1 : 0 < m₁ ∧ m₁ < y₁) (h2 : 0 < m₂ ∧ m₂ < y₁)
    (e1 : θ (y₁ - m₁) (y₂ + n * m₁) = v) (e2 : θ (y₁ - m₂) (y₂ + n * m₂) = v) : m₁ = m₂ := by
  have key : ∀ a b, 0 < a → a < b → b < y₁ → θ (y₁ - a) (y₂ + n * a) < θ (y₁ - b) (y₂ + n * b) :=
    fun a b ha hab hb => (hθ1 (y₁ - b) (y₁ - a) (y₂ + n * a) (by linarith) (by linarith)
      (by nlinarith)).trans (hθ2 _ _ _ (by linarith) (by nlinarith) (by nlinarith))
  rcases lt_trichotomy m₁ m₂ with h | h | h
  · have := key _ _ h1.1 h h2.2; linarith
  · exact h
  · have := key _ _ h2.1 h h1.2; linarith

/-- LS, (9.7.7), p. 354: feasibility `nc_tᵗ + c_t^{t−1} ≤ ny₁ + y₂` with positive consumption;
`c₀` is the initial old's consumption, `(c₁ t, c₂ t)` generation `t`'s. -/
def lsWFeasible (n y₁ y₂ c₀ : ℝ) (c₁ c₂ : ℕ → ℝ) : Prop :=
  0 < c₀ ∧ (∀ t ≥ 1, 0 < c₁ t ∧ 0 < c₂ t) ∧ n * c₁ 1 + c₀ ≤ n * y₁ + y₂ ∧
    ∀ t ≥ 1, n * c₁ (t + 1) + c₂ t ≤ n * y₁ + y₂

/-- LS, p. 354: Pareto optimality (the initial old's welfare is increasing in `c₁⁰`). -/
def lsWParetoOptimal (u : ℝ → ℝ → ℝ) (n y₁ y₂ c₀ : ℝ) (c₁ c₂ : ℕ → ℝ) : Prop :=
  lsWFeasible n y₁ y₂ c₀ c₁ c₂ ∧
    ¬ ∃ d₀ d₁ d₂, lsWFeasible n y₁ y₂ d₀ d₁ d₂ ∧ c₀ ≤ d₀ ∧
      (∀ t ≥ 1, u (c₁ t) (c₂ t) ≤ u (d₁ t) (d₂ t)) ∧
      (c₀ < d₀ ∨ ∃ t ≥ 1, u (c₁ t) (c₂ t) < u (d₁ t) (d₂ t))

/-- LS, (9.7.15), p. 356: stationary feasibility `nc₁ + c₂ ≤ ny₁ + y₂` is
`c₁ + c₂/n ≤ y₁ + y₂/n`. -/
theorem eq_9_7_15 {n y₁ y₂ c₁ c₂ : ℝ} (hn : 0 < n) :
    n * c₁ + c₂ ≤ n * y₁ + y₂ ↔ c₁ + c₂ / n ≤ y₁ + y₂ / n := by
  constructor
  · intro h
    have : c₁ + c₂ / n = (n * c₁ + c₂) / n := by field_simp
    rw [this, div_le_iff₀ hn]
    have : (y₁ + y₂ / n) * n = n * y₁ + y₂ := by field_simp
    linarith
  · intro h
    have h' := mul_le_mul_of_nonneg_left h hn.le
    have e1 : n * (c₁ + c₂ / n) = n * c₁ + c₂ := by field_simp
    have e2 : n * (y₁ + y₂ / n) = n * y₁ + y₂ := by field_simp
    linarith

/-- **(9.7.16)–(9.7.17)** (LS, pp. 356–357). Consolidating (9.7.1)–(9.7.2) with real balances
`x = mₜᵗ/pₜ`, the stationary return `pₜ/p_{t+1} = n/z`, `zMₜ = M_{t+1}`, `N_{t+1} = nNₜ` and
`M_{t+1}/(p_{t+1}N_{t+1}) = m̂` gives `c₁ + (z/n)c₂ ≤ y₁ + (z/n)y₂ + (z − 1)m̂`. -/
theorem eq_9_7_17 {n z y₁ y₂ c₁ c₂ x Mt Nt pt1 mh : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hN : 0 < Nt) (hp : 0 < pt1) (h1 : c₁ + x ≤ y₁)
    (h2 : c₂ ≤ y₂ + x * (n / z) + (z - 1) * Mt / (Nt * pt1))
    (hm : z * Mt / (pt1 * (n * Nt)) = mh) :
    c₁ + z / n * c₂ ≤ y₁ + z / n * y₂ + z / n * ((z - 1) * Mt / (Nt * pt1)) ∧
      c₁ + z / n * c₂ ≤ y₁ + z / n * y₂ + (z - 1) * mh := by
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ z / n)
  have e : z / n * (x * (n / z)) = x := by field_simp
  have h16 : c₁ + z / n * c₂ ≤ y₁ + z / n * y₂ + z / n * ((z - 1) * Mt / (Nt * pt1)) := by
    nlinarith
  refine ⟨h16, ?_⟩
  have e2 : z / n * ((z - 1) * Mt / (Nt * pt1)) = (z - 1) * mh := by
    rw [← hm]; field_simp
  linarith

/-- The tangent inequality for a strictly convex indifference curve: for `0 < c < b₁`,
`h(c) > b₂ + θ(b₁ − c)` when `h(b₁) = b₂`, `h'(b₁) = −θ`. -/
theorem ls_indiff_tangent {h : ℝ → ℝ} {b₁ b₂ θb c : ℝ} (hconv : StrictConvexOn ℝ (Set.Ioi 0) h)
    (hd : HasDerivAt h (-θb) b₁) (hhb : h b₁ = b₂) (hc : 0 < c) (hcb : c < b₁) :
    b₂ + θb * (b₁ - c) < h c := by
  have := hconv.slope_lt_of_hasDerivAt (Set.mem_Ioi.2 hc) (Set.mem_Ioi.2 (hc.trans hcb)) hcb hd
  rw [slope_def_field, hhb, div_lt_iff₀ (by linarith)] at this
  linarith

/-- **(9.7.9)** (LS, p. 355). With `f(e) = (h(b₁ − e) − h(b₁))/e + h'(b₁)`:
`h(c₁) = h(b₁) + (b₁ − c₁)[−h'(b₁) + f(b₁ − c₁)]` for `c₁ ≠ b₁`; `f` is strictly increasing and
positive on `(0, b₁)`, and `f(e) → 0` as `e → 0⁺` (the book's `f(0) = 0`). -/
theorem eq_9_7_9 {h : ℝ → ℝ} {b₁ b₂ θb : ℝ} (hb₁ : 0 < b₁)
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) h) (hd : HasDerivAt h (-θb) b₁) (hhb : h b₁ = b₂) :
    (∀ c, c ≠ b₁ → h c = h b₁ + (b₁ - c) * (-(-θb) + ((h (b₁ - (b₁ - c)) - b₂) /
        (b₁ - c) - θb))) ∧
      StrictMonoOn (fun e => (h (b₁ - e) - b₂) / e - θb) (Set.Ioo 0 b₁) ∧
      (∀ e ∈ Set.Ioo 0 b₁, 0 < (h (b₁ - e) - b₂) / e - θb) ∧
      Tendsto (fun e => (h (b₁ - e) - b₂) / e - θb) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun c hc => ?_, fun e he e' he' hee => ?_, fun e he => ?_, ?_⟩
  · have : b₁ - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    rw [sub_sub_cancel, hhb]
    field_simp
    ring
  · simp only
    have h1 := hconv.secant_strict_mono (a := b₁) (x := b₁ - e') (y := b₁ - e)
      (Set.mem_Ioi.2 hb₁) (Set.mem_Ioi.2 (by linarith [he'.2])) (Set.mem_Ioi.2 (by linarith [he.2]))
      (by linarith [he'.1]) (by linarith [he.1]) (by linarith)
    rw [hhb, show b₁ - e' - b₁ = -e' by ring, show b₁ - e - b₁ = -e by ring, div_neg, div_neg]
      at h1
    linarith
  · have := ls_indiff_tangent hconv hd hhb (show 0 < b₁ - e by linarith [he.2])
      (by linarith [he.1])
    rw [sub_pos, lt_div_iff₀ he.1]
    linarith
  · have hs := hasDerivAt_iff_tendsto_slope.1 hd
    have hmap : Tendsto (fun e : ℝ => b₁ - e) (𝓝[>] 0) (𝓝[≠] b₁) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun e : ℝ => b₁ - e) (𝓝 0) (𝓝 b₁) := by
          simpa using (tendsto_const_nhds (x := b₁)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with e he
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_self]
        exact ne_of_gt he
    have h2 := (hs.comp hmap).neg.sub_const θb
    simp only [neg_neg, sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    simp only [Function.comp, slope_def_field, hhb, show b₁ - e - b₁ = -e by ring, div_neg,
      neg_neg]

/-- **(9.7.10)–(9.7.12)** (LS, p. 355). If generation `t` is no worse off than at `b`
(`h(c₁) ≤ c₂`) and the date-`(t+1)` feasibility holds, `ε = b₁ − c₁ ∈ (0, b₁)` and
`ε' = b₁ − c₁'`, then `nε' ≥ ε[θ + f(ε)]`. -/
theorem eq_9_7_12 {h : ℝ → ℝ} {n y₁ y₂ b₁ b₂ θb c₁ c₂ c₁' : ℝ}
    (hline : n * b₁ + b₂ = n * y₁ + y₂) (hε : 0 < b₁ - c₁) (hU : h c₁ ≤ c₂)
    (hf : n * c₁' + c₂ ≤ n * y₁ + y₂) :
    (b₁ - c₁) * (θb + ((h (b₁ - (b₁ - c₁)) - b₂) / (b₁ - c₁) - θb)) ≤ n * (b₁ - c₁') := by
  rw [sub_sub_cancel]
  have : (b₁ - c₁) * (θb + ((h c₁ - b₂) / (b₁ - c₁) - θb)) = h c₁ - b₂ := by
    field_simp; ring
  rw [this]
  linarith

/-- **The stationary optimality criterion** (LS, pp. 354–357). Let `b = (b₁, b₂) > 0` lie on the
feasibility line, `h` its indifference curve (strictly convex, `h(b₁) = b₂`, slope `−θ_b < 0`).
Then the stationary allocation `b` (the initial old consuming `b₂`) is Pareto optimal iff
`θ_b ≥ n`. -/
theorem ls_wallace_stationary_optimal_iff {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {n y₁ y₂ b₁ b₂ θb : ℝ} (hn : 0 < n) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hline : n * b₁ + b₂ = n * y₁ + y₂)
    (hh1 : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ → (u b₁ b₂ ≤ u c₁ c₂ ↔ h c₁ ≤ c₂))
    (hh2 : ∀ c₁, 0 < c₁ → 0 < h c₁ → u c₁ (h c₁) = u b₁ b₂) (hhb : h b₁ = b₂)
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) h) (hd : HasDerivAt h (-θb) b₁) (hθb : 0 < θb) :
    lsWParetoOptimal u n y₁ y₂ b₂ (fun _ => b₁) (fun _ => b₂) ↔ n ≤ θb := by
  have hfeas : lsWFeasible n y₁ y₂ b₂ (fun _ => b₁) (fun _ => b₂) :=
    ⟨hb₂, fun _ _ => ⟨hb₁, hb₂⟩, hline.le, fun _ _ => hline.le⟩
  have htan : ∀ c, 0 < c → c ≤ b₁ → b₂ + θb * (b₁ - c) ≤ h c := fun c hc hcb => by
    rcases eq_or_lt_of_le hcb with h' | h'
    · rw [h', hhb]; simp
    · exact (ls_indiff_tangent hconv hd hhb hc h').le
  constructor
  · -- necessity: if `θ_b < n`, move along the indifference curve
    intro hPO
    by_contra hlt
    push Not at hlt
    have hs := hasDerivAt_iff_tendsto_slope.1 hd
    have hev : ∀ᶠ x in 𝓝[≠] b₁, -n < slope h b₁ x := hs.eventually (lt_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set e := min δ b₁ / 2 with he_def
    have he0 : 0 < e := by positivity
    have heδ : e < δ := by have := min_le_left δ b₁; rw [he_def]; linarith
    have heb : e < b₁ := by have := min_le_right δ b₁; rw [he_def]; linarith
    have hd1 : dist (b₁ - e) b₁ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith : b₁ - e - b₁ < 0)]; linarith
    have hne : b₁ - e ∈ ({b₁}ᶜ : Set ℝ) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; intro h'; linarith
    have hsl := hball hd1 hne
    rw [slope_def_field, hhb, show b₁ - e - b₁ = -e by ring, div_neg, neg_lt_neg_iff,
      div_lt_iff₀ he0] at hsl
    have hc2 : 0 < h (b₁ - e) := by
      have := htan (b₁ - e) (by linarith) (by linarith)
      nlinarith
    have hne0 : 0 < n * e := mul_pos hn he0
    apply hPO.2
    refine ⟨b₂ + n * e, fun _ => b₁ - e, fun _ => h (b₁ - e), ⟨by positivity,
      fun _ _ => ⟨by linarith, hc2⟩, by linarith, fun _ _ => by linarith⟩, by linarith,
      fun t _ => ?_, Or.inl (by linarith)⟩
    simp only
    rw [hh2 _ (by linarith) hc2]
  · -- sufficiency: a dominating allocation would need unbounded `ε`
    intro hle
    refine ⟨hfeas, ?_⟩
    rintro ⟨d₀, d₁, d₂, ⟨hd₀, hpos, hf1, hft⟩, h0, hU, hstrict⟩
    simp only at h0 hU hstrict
    set ε : ℕ → ℝ := fun t => b₁ - d₁ t with hε
    have hεlt : ∀ t ≥ 1, ε t < b₁ := fun t ht => by simp only [hε]; linarith [(hpos t ht).1]
    have hgen : ∀ t ≥ 1, h (d₁ t) ≤ d₂ t :=
      fun t ht => (hh1 _ _ (hpos t ht).1 (hpos t ht).2).1 (hU t ht)
    have hnext : ∀ t ≥ 1, d₂ t - b₂ ≤ n * ε (t + 1) := fun t ht => by
      simp only [hε]; linarith [hft t ht]
    have hfirst : d₀ - b₂ ≤ n * ε 1 := by simp only [hε]; linarith
    have hstep : ∀ t ≥ 1, 0 ≤ ε t → θb * ε t ≤ n * ε (t + 1) := fun t ht h0' => by
      have := htan (d₁ t) (hpos t ht).1 (by simp only [hε] at h0'; linarith)
      have := hgen t ht
      have := hnext t ht
      simp only [hε] at *
      linarith
    have hnn : ∀ k, 0 ≤ ε (k + 1) := by
      intro k
      induction k with
      | zero =>
        have : 0 ≤ n * ε 1 := by linarith
        exact nonneg_of_mul_nonneg_right (by linarith) hn
      | succ k ih =>
        have := hstep (k + 1) (by omega) ih
        exact nonneg_of_mul_nonneg_right (by nlinarith) hn
    have hmono : ∀ k, ε (k + 1) ≤ ε (k + 1 + 1) := fun k => by
      have := hstep (k + 1) (by omega) (hnn k)
      have : n * ε (k + 1) ≤ θb * ε (k + 1) := mul_le_mul_of_nonneg_right hle (hnn k)
      nlinarith
    -- some `ε_s > 0`
    obtain ⟨s, hs⟩ : ∃ s, 0 < ε (s + 1) := by
      rcases hstrict with h0' | ⟨t, ht, hlt⟩
      · have : 0 < n * ε 1 := by linarith
        exact ⟨0, pos_of_mul_pos_right this hn.le⟩
      · have hgt : h (d₁ t) < d₂ t := by
          rcases eq_or_lt_of_le (hgen t ht) with he | he
          · exfalso
            have := hh2 (d₁ t) (hpos t ht).1 (he ▸ (hpos t ht).2)
            rw [he] at this
            linarith
          · exact he
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        refine ⟨k + 1, ?_⟩
        have hk0 : 0 ≤ b₁ - d₁ (k + 1) := hnn k
        have h1 := htan (d₁ (k + 1)) (hpos (k + 1) ht).1 (by linarith)
        have h2 : d₂ (k + 1) - b₂ ≤ n * (b₁ - d₁ (k + 1 + 1)) := hnext (k + 1) ht
        have h3 : 0 ≤ θb * (b₁ - d₁ (k + 1)) := mul_nonneg hθb.le hk0
        have : 0 < n * (b₁ - d₁ (k + 1 + 1)) := by linarith
        exact pos_of_mul_pos_right this hn.le
    -- geometric growth from `s` on
    have hge_s : ∀ k, ε (s + 1) ≤ ε (s + 1 + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => exact ih.trans (by rw [show s + 1 + (k + 1) = s + k + 1 + 1 by ring,
          show s + 1 + k = s + k + 1 by ring]; exact hmono (s + k))
    set es := ε (s + 1)
    have hesb : es < b₁ := hεlt (s + 1) (by omega)
    set F := (h (b₁ - es) - b₂) / es with hF
    have hFθ : θb < F := by
      have := ls_indiff_tangent hconv hd hhb (show 0 < b₁ - es by linarith) (by linarith)
      rw [hF, lt_div_iff₀ hs]; linarith
    have hFmono : ∀ e, es ≤ e → e < b₁ → F ≤ (h (b₁ - e) - b₂) / e := fun e hse heb => by
      rcases eq_or_lt_of_le hse with h' | h'
      · rw [hF, h']
      · have h1 := hconv.secant_strict_mono (a := b₁) (x := b₁ - e) (y := b₁ - es)
          (Set.mem_Ioi.2 hb₁) (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
          (by linarith) (by linarith) (by linarith)
        rw [hhb, show b₁ - e - b₁ = -e by ring, show b₁ - es - b₁ = -es by ring, div_neg,
          div_neg] at h1
        rw [hF]; linarith
    set ρ := F / n with hρ
    have hρ1 : 1 < ρ := by rw [hρ, lt_div_iff₀ hn]; linarith
    have hgrow : ∀ k, ρ * ε (s + 1 + k) ≤ ε (s + 1 + k + 1) := by
      intro k
      have hek := hge_s k
      have hlt := hεlt (s + 1 + k) (by omega)
      have hepos : 0 < ε (s + 1 + k) := hs.trans_le hek
      have h1 := hFmono _ hek hlt
      have h2 := hgen (s + 1 + k) (by omega)
      have h3 := hnext (s + 1 + k) (by omega)
      have e1 : b₁ - ε (s + 1 + k) = d₁ (s + 1 + k) := by simp only [hε]; ring
      rw [e1, le_div_iff₀ hepos] at h1
      rw [hρ, div_mul_eq_mul_div, div_le_iff₀ hn]
      nlinarith
    have hpow : ∀ k, ρ ^ k * es ≤ ε (s + 1 + k) := by
      intro k
      induction k with
      | zero => simp [es]
      | succ k ih =>
        calc ρ ^ (k + 1) * es = ρ * (ρ ^ k * es) := by ring
          _ ≤ ρ * ε (s + 1 + k) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ ε (s + 1 + k + 1) := hgrow k
          _ = ε (s + 1 + (k + 1)) := by ring_nf
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ1).eventually_gt_atTop
      (b₁ / es)).exists
    rw [div_lt_iff₀ hs] at hk
    linarith [hpow k, hεlt (s + 1 + k) (by omega)]

/-- **Proposition 2** (LS, p. 354). Autarky (`c = (y₁, y₂)`, initial old `y₂`) is Pareto optimal
iff `θ_aut ≥ n`, `θ_aut` the slope of the indifference curve through the endowment. -/
theorem ls_wallace_autarky_optimal_iff {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {n y₁ y₂ θa : ℝ}
    (hn : 0 < n) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hh1 : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ → (u y₁ y₂ ≤ u c₁ c₂ ↔ h c₁ ≤ c₂))
    (hh2 : ∀ c₁, 0 < c₁ → 0 < h c₁ → u c₁ (h c₁) = u y₁ y₂) (hhb : h y₁ = y₂)
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) h) (hd : HasDerivAt h (-θa) y₁) (hθa : 0 < θa) :
    lsWParetoOptimal u n y₁ y₂ y₂ (fun _ => y₁) (fun _ => y₂) ↔ n ≤ θa :=
  ls_wallace_stationary_optimal_iff hn hy₁ hy₂ rfl hh1 hh2 hhb hconv hd hθa

/-- **Proposition 3** (LS, p. 356). Let `m̂ ∈ (0, y₁)` be the stationary monetary equilibrium,
`θ(ĉ) = n/z` at `ĉ = (y₁ − m̂, y₂ + nm̂)` (the initial old consume `y₂ + nm̂`), and `h` the
indifference curve through `ĉ` with slope `−θ(ĉ)`. Then the `m̂` equilibrium is Pareto optimal iff
`z ≤ 1`. -/
theorem ls_wallace_mhat_optimal_iff {u : ℝ → ℝ → ℝ} {θ : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {n z y₁ y₂ mh : ℝ} (hn : 0 < n) (hz : 0 < z) (hy₂ : 0 < y₂) (hm0 : 0 < mh) (hm1 : mh < y₁)
    (hfoc : θ (y₁ - mh) (y₂ + n * mh) = n / z)
    (hh1 : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ →
      (u (y₁ - mh) (y₂ + n * mh) ≤ u c₁ c₂ ↔ h c₁ ≤ c₂))
    (hh2 : ∀ c₁, 0 < c₁ → 0 < h c₁ → u c₁ (h c₁) = u (y₁ - mh) (y₂ + n * mh))
    (hhb : h (y₁ - mh) = y₂ + n * mh) (hconv : StrictConvexOn ℝ (Set.Ioi 0) h)
    (hd : HasDerivAt h (-θ (y₁ - mh) (y₂ + n * mh)) (y₁ - mh)) :
    lsWParetoOptimal u n y₁ y₂ (y₂ + n * mh) (fun _ => y₁ - mh) (fun _ => y₂ + n * mh) ↔
      z ≤ 1 := by
  rw [hfoc] at hd
  rw [ls_wallace_stationary_optimal_iff hn (by linarith) (by positivity) (by ring) hh1 hh2 hhb
    hconv hd (by positivity), le_div_iff₀ hz]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Log utility: the MRS hypotheses** (LS, p. 351). `θ(c₁, c₂) = c₂/c₁` decreases in `c₁`,
increases in `c₂`, is continuous along the feasibility line on `[0, y₁)`, and tends to `∞` as
`c₁ → 0`. -/
theorem ls_log_theta_hyps {n y₁ y₂ : ℝ} (hy₂ : 0 < y₂) :
    (∀ a a' b : ℝ, 0 < a → a < a' → 0 < b → b / a' < b / a) ∧
      (∀ a b b' : ℝ, 0 < a → 0 < b → b < b' → b / a < b' / a) ∧
      ContinuousOn (fun x => (y₂ + n * x) / (y₁ - x)) (Set.Ico 0 y₁) ∧
      ∀ K, ∃ δ > 0, ∀ c, 0 < c → c < δ → K < y₂ / c := by
  refine ⟨fun a a' b ha haa hb => div_lt_div_of_pos_left hb ha haa,
    fun a b b' ha _ hbb => div_lt_div_of_pos_right hbb ha, ?_, fun K => ?_⟩
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx; exact (sub_pos.2 hx.2).ne'
  · refine ⟨y₂ / (|K| + 1), by positivity, fun c hc hcδ => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hcδ
    rw [lt_div_iff₀ hc]
    have : K ≤ |K| := le_abs_self K
    nlinarith [abs_nonneg K]

/-- **Log utility: the indifference curve** through `b > 0` is `h(c) = b₁b₂/c`, strictly convex
with slope `−b₂/b₁ = −θ(b)` at `b₁`. -/
theorem ls_log_indiff {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      (Real.log b₁ + Real.log b₂ ≤ Real.log c₁ + Real.log c₂ ↔ b₁ * b₂ / c₁ ≤ c₂)) ∧
      (∀ c₁ : ℝ, 0 < c₁ → 0 < b₁ * b₂ / c₁ →
        Real.log c₁ + Real.log (b₁ * b₂ / c₁) = Real.log b₁ + Real.log b₂) ∧
      b₁ * b₂ / b₁ = b₂ ∧ StrictConvexOn ℝ (Set.Ioi 0) (fun c => b₁ * b₂ / c) ∧
      HasDerivAt (fun c => b₁ * b₂ / c) (-(b₂ / b₁)) b₁ := by
  have hK : 0 < b₁ * b₂ := mul_pos hb₁ hb₂
  refine ⟨fun c₁ c₂ h1 h2 => ?_, fun c₁ h1 _ => ?_, by field_simp, ?_, ?_⟩
  · rw [← Real.log_mul hb₁.ne' hb₂.ne', ← Real.log_mul h1.ne' h2.ne',
      Real.log_le_log_iff hK (mul_pos h1 h2), div_le_iff₀ h1, mul_comm c₂]
  · rw [← Real.log_mul h1.ne' (by positivity), ← Real.log_mul hb₁.ne' hb₂.ne']
    congr 1; field_simp
  · refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    simp only [Set.mem_Ioi, smul_eq_mul] at *
    have hxy' : 0 < (x - y) ^ 2 := by positivity
    rw [show a * (b₁ * b₂ / x) + b * (b₁ * b₂ / y) = b₁ * b₂ * (a / x + b / y) by ring,
      show b₁ * b₂ / (a * x + b * y) = b₁ * b₂ * (1 / (a * x + b * y)) by ring]
    apply mul_lt_mul_of_pos_left _ hK
    have hs : 0 < a * x + b * y := by positivity
    rw [div_lt_iff₀ hs]
    have : (a / x + b / y) * (a * x + b * y) = a ^ 2 + b ^ 2 + a * b * (x / y + y / x) := by
      field_simp; ring
    rw [this]
    have : 2 < x / y + y / x := by
      rw [div_add_div _ _ hy.ne' hx.ne', lt_div_iff₀ (by positivity)]
      nlinarith
    have hab2 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
    nlinarith [mul_pos ha hb]
  · have := (hasDerivAt_inv hb₁.ne').const_mul (b₁ * b₂)
    convert this using 1
    · ext c; simp [div_eq_mul_inv]
    · field_simp

/-- **Log utility: the stationary criterion** (LS, pp. 354–357). For `u = ln c₁ + ln c₂`, a
positive stationary bundle on the feasibility line is Pareto optimal iff `b₂/b₁ ≥ n`. -/
theorem ls_wallace_log_optimal_iff {n y₁ y₂ b₁ b₂ : ℝ} (hn : 0 < n) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hline : n * b₁ + b₂ = n * y₁ + y₂) :
    lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) n y₁ y₂ b₂ (fun _ => b₁)
      (fun _ => b₂) ↔ n ≤ b₂ / b₁ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ls_log_indiff hb₁ hb₂
  exact ls_wallace_stationary_optimal_iff hn hb₁ hb₂ hline h1 h2 h3 h4 h5 (by positivity)

/-- **Proposition 1 for log utility** (LS, p. 352): a monetary equilibrium exists iff
`(y₂/y₁)z < n`. -/
theorem ls_wallace_log_existence {n z y₁ y₂ : ℝ} (hn : 0 < n) (hz : 0 < z) (hy₁ : 0 < y₁)
    (hy₂ : 0 < y₂) :
    (∃ m, lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) n z y₁ y₂ m) ↔ y₂ / y₁ * z < n := by
  obtain ⟨h1, h2, h3, h4⟩ := ls_log_theta_hyps (n := n) (y₁ := y₁) hy₂
  exact ls_wallace_existence h1 h2 hn hz hy₁ hy₂ h3 h4

/-- **The log first-order condition** (LS, (9.7.4), p. 352). For log utility, gross return
`R = pₜ/p_{t+1} > 0`, transfer `τ` with `y₂ + τ > 0`, and real balances `x > 0`: holding `x` is
optimal (over `x' ≥ 0`) iff `θ(y₁ − x, y₂ + τ + Rx) = R`. -/
theorem ls_wallace_log_foc {y₁ y₂ τ R x : ℝ} (hR : 0 < R) (hx : 0 < x) (hτ : 0 < y₂ + τ)
    (hc : 0 < y₁ - x) :
    lsMoneyOpt Real.log 1 R y₁ (y₂ + τ) x ↔ (y₂ + τ + R * x) / (y₁ - x) = R := by
  rw [ls_log_money_opt one_pos hR hx hτ, div_eq_iff hc.ne']
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- **Wallace's first remark** (LS, p. 357): an optimal monetary equilibrium with positive
inflation. Log utility, `y = (1, ¼)`, `n = ½`, `z = ¾` (`θ_aut < n < z ≤ 1`): `m̂ = 5/14` is the
stationary equilibrium, it is Pareto optimal, and `p_{t+1}/pₜ = z/n = 3/2 > 1`. -/
theorem ls_wallace_example_inflation :
    lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) (1 / 2) (3 / 4) 1 (1 / 4) (fun _ => 5 / 14) ∧
      lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) (1 / 2) 1 (1 / 4)
        (1 / 4 + 1 / 2 * (5 / 14)) (fun _ => 1 - 5 / 14) (fun _ => 1 / 4 + 1 / 2 * (5 / 14)) ∧
      (1 : ℝ) < (3 / 4) / (1 / 2) ∧ (1 / 4 : ℝ) / 1 < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4 := by
  refine ⟨⟨fun _ _ => by norm_num, fun _ _ => by norm_num⟩,
    (ls_wallace_log_optimal_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num), by norm_num, by norm_num, by norm_num⟩

/-- **Wallace's second remark** (LS, p. 357): a nonoptimal monetary equilibrium with a constant
price level. Log utility, `y = (1, ½)`, `z = n = 2 > 1 > θ_aut`: `m̂ = 1/6` is the stationary
equilibrium, `pₜ/p_{t+1} = n/z = 1`, and it is not Pareto optimal. -/
theorem ls_wallace_example_constant_prices :
    lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) 2 2 1 (1 / 2) (fun _ => 1 / 6) ∧
      ¬ lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) 2 1 (1 / 2)
        (1 / 2 + 2 * (1 / 6)) (fun _ => 1 - 1 / 6) (fun _ => 1 / 2 + 2 * (1 / 6)) ∧
      (2 : ℝ) / 2 = 1 := by
  refine ⟨⟨fun _ _ => by norm_num, fun _ _ => by norm_num⟩, ?_, by norm_num⟩
  rw [ls_wallace_log_optimal_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- **With `z = 1`** (LS, p. 356; log utility): a monetary equilibrium exists iff the
nonmonetary equilibrium (autarky) is not Pareto optimal. -/
theorem ls_wallace_log_z_one {n y₁ y₂ : ℝ} (hn : 0 < n) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (∃ m, lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) n 1 y₁ y₂ m) ↔
      ¬ lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) n y₁ y₂ y₂ (fun _ => y₁)
        (fun _ => y₂) := by
  rw [ls_wallace_log_existence hn one_pos hy₁ hy₂,
    ls_wallace_log_optimal_iff hn hy₁ hy₂ rfl, mul_one, not_le]

/-- **With `z ≤ 1`** (LS, p. 357; log utility): whenever autarky is nonoptimal, the stationary
`m̂` equilibrium exists and is Pareto optimal. -/
theorem ls_wallace_log_z_le_one {n z y₁ y₂ : ℝ} (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hna : ¬ lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) n y₁ y₂ y₂
      (fun _ => y₁) (fun _ => y₂)) :
    ∃ mh, 0 < mh ∧ mh < y₁ ∧ lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) n z y₁ y₂ (fun _ => mh) ∧
      lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) n y₁ y₂ (y₂ + n * mh)
        (fun _ => y₁ - mh) (fun _ => y₂ + n * mh) := by
  rw [ls_wallace_log_optimal_iff hn hy₁ hy₂ rfl, not_le] at hna
  obtain ⟨h1, h2, h3, h4⟩ := ls_log_theta_hyps (n := n) (y₁ := y₁) hy₂
  have hex : y₂ / y₁ * z < n := by
    have : y₂ / y₁ * z ≤ y₂ / y₁ := mul_le_of_le_one_right (by positivity) hz1
    linarith
  obtain ⟨mh, hm0, hm1, hfoc, hm⟩ := ls_wallace_sufficiency h2 hn hz hy₁ hy₂ h3 h4 hex
  refine ⟨mh, hm0, hm1, hm, ?_⟩
  rw [ls_wallace_log_optimal_iff hn (by linarith) (by positivity) (by ring), hfoc,
    le_div_iff₀ hz]
  nlinarith

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Balasko–Shell criterion

LS, §9.7.1, (9.7.18), pp. 358–359. Balasko and Shell (1980): in the constant-population
overlapping-generations endowment economy, an allocation in which every young agent at `t` has
marginal rate of substitution `1 + rₜ` and all endowments are consumed is Pareto optimal iff
`Σₜ Πₛ₌₁ᵗ (1 + rₛ) = +∞`.

The theorem is proved in the dependency `AKMMWelfare` (`AKMM.Welfare.bs_balasko_shell`, AKMM
§6.4.1) for an Arrow–Debreu equilibrium with one-period prices `qₜ` (date-`t + 1` goods in
date-`t` goods), under curvature conditions that bound indifference curves away from linear and
kinked ones (the book's "neither flat parts nor kinks"). Here we restate it in the book's form:
with `1 + rₜ = 1/qₜ` (by the first-order conditions, the common MRS),
`1/(q₀⋯q_{t−1}) = Πₛ<ₜ (1 + rₛ)` (`ls_inv_seqPrice`), so optimality is equivalent to the
divergence of `Σₜ Πₛ<ₜ(1 + rₛ)` (`eq_9_7_18`); the log-utility instance with endowments in
`[m, M]` (`eq_9_7_18_log`). (The book's sum starts at `t = 1` with `Πₛ₌₁ᵗ`; shifting the index
changes neither convergence nor the conclusion.)

The book's closing remark (p. 359) that, "by applying the Balasko–Shell criterion … or
generalizations of it that allow for a positive net growth rate of population", only
high-return monetary equilibria are optimal is not formalised (the growth generalisation is
beyond the text; for stationary allocations it is `ls_wallace_stationary_optimal_iff`).
-/

namespace LS.OverlappingGenerations

open AKMM.CompetitiveEquilibrium AKMM.Welfare

/-- `1/(q₀⋯q_{t−1}) = Πₛ<ₜ 1/qₛ`. -/
theorem ls_inv_seqPrice (q : ℕ → ℝ) (t : ℕ) :
    1 / seqPrice q t = ∏ s ∈ Finset.range t, (1 / q s) := by
  simp [seqPrice, Finset.prod_inv_distrib]

/-- **The Balasko–Shell criterion (9.7.18)** (LS, p. 359), from `AKMM.Welfare.bs_balasko_shell`.
For an equilibrium satisfying the curvature conditions, with `1 + rₜ = 1/qₜ`, the allocation is
Pareto optimal iff `Σₜ Πₛ<ₜ (1 + rₛ)` diverges. -/
theorem eq_9_7_18 {U : ℕ → ℝ → ℝ → ℝ}
    (hU : ∀ t x x' y, 0 < x → x < x' → 0 < y → U t x y < U t x' y) {ωy ωo q cy co r : ℕ → ℝ}
    {a A δ : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hδ : 0 < δ) (hq : ∀ t, 0 < q t)
    (he : ogADEquilibrium U ωy ωo q cy co) (hcurv : bsCurvBelow U ωy ωo q cy co a)
    (hδc : ∀ t, δ < cy t) (hflat : bsCurvAbove U q cy co A δ) (hr : ∀ t, 1 + r t = 1 / q t) :
    ogParetoOptimal U ωy ωo cy co ↔ ¬ Summable fun t => ∏ s ∈ Finset.range t, (1 + r s) := by
  have e : (fun t => ∏ s ∈ Finset.range t, (1 + r s)) = fun t => 1 / seqPrice q t := by
    ext t; rw [ls_inv_seqPrice]; simp only [hr]
  rw [e]
  exact bs_balasko_shell hU ha hA hδ hq he hcurv hδc hflat

/-- **(9.7.18) for log utility** (LS, p. 359). With `ln c_y + ln c_o`, endowments in `[m, M]`,
`m > 0`, every sequential equilibrium of the endowment economy is Pareto optimal iff
`Σₜ Πₛ<ₜ (1 + rₛ)` diverges, `1 + rₜ = 1/qₜ`. -/
theorem eq_9_7_18_log {ωy ωo cy co a q r : ℕ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hωy : ∀ t, m ≤ ωy t ∧ ωy t ≤ M) (hωo : ∀ t, m ≤ ωo t ∧ ωo t ≤ M) (hq : ∀ t, 0 < q t)
    (he : IsOGEndowEquilibrium 0 Real.log 1 ωy ωo cy co a q) (hr : ∀ t, 1 + r t = 1 / q t) :
    ogParetoOptimal ogLogU ωy ωo cy co ↔
      ¬ Summable fun t => ∏ s ∈ Finset.range t, (1 + r s) := by
  have e : (fun t => ∏ s ∈ Finset.range t, (1 + r s)) = fun t => 1 / seqPrice q t := by
    ext t; rw [ls_inv_seqPrice]; simp only [hr]
  rw [e]
  exact bs_log_equilibrium hm hωy hωo hq he

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Within-generation heterogeneity and the real bills doctrine

LS, §9.8, pp. 359–364 (Sargent and Wallace 1982, Smith 1988). Each generation has `J` groups of
`Nⱼ` agents with endowments `(w₁(j), w₂(j))` and log utility; consumption loans are allowed, so
saving may be negative.

* The log saving function `f(R, j) = ½(w₁(j) − w₂(j)/R)` (`ls_het_saving_log`); lenders
  `(α, 0)` save `α/2`, borrowers `(0, β)` save `−β/(2R)` (`ls_het_example_savings`).
* Nonmonetary equilibrium: aggregate saving zero; in the two-group example
  `R = N₂β/(N₁α)` (`ls_het_nonmonetary_log`).
* Stationary monetary equilibrium (9.8.1): a positive price level exists iff
  `Σⱼ Nⱼf(1, j) > 0`, and then `p = H/Σⱼ Nⱼf(1, j)` (`eq_9_8_1`); the two-group form
  `½N₁α = ½N₂β/R + H/p` (`ls_het_9_8_1_log`).
* Nonstationary equilibria (§9.8.3): the two-group equilibrium condition is (9.4.7) with
  `w₁ = N₁α`, `w₂ = N₂β`, `M = H` (`ls_het_9_4_7`); if a stationary equilibrium exists
  (`N₁α > N₂β`) the positive solutions are `p* + c(N₁α/(N₂β))ᵗ`, `c ≥ 0`, all but `c = 0` with
  the real value of currency `H/pₜ → 0` (`ls_het_continuum`). (The book leaves this to the reader.)
* **The real bills doctrine** (§9.8.4): (9.8.2) with `L₀ = 0` gives `Lₜ = (Hₜ − H₀)/pₜ` (9.8.5)
  (`eq_9_8_5`); (9.8.3) is (9.8.4) (`eq_9_8_4`) and, given (9.8.2), equivalent to (9.8.6)
  (`ls_real_bills_irrelevance`): open market operations in private IOUs are irrelevant.

Note: the proposition speaks of "positive sequences `{Lₜ, Hₜ}_{t=0}^∞`", but `L₀ = 0`; the
formal statement needs only (9.8.2) and `L₀ = 0`.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **The log saving function with borrowing** (LS, p. 359). For `R > 0` and a saving `s` with
positive consumption `(e₁ − s, e₂ + Rs)`, `s` is optimal (over all real `s'`) iff
`s = ½(e₁ − e₂/R)`. -/
theorem ls_het_saving_log {R e₁ e₂ s : ℝ} (hR : 0 < R) (h1 : 0 < e₁ - s) (h2 : 0 < e₂ + R * s) :
    lsSaveOpt Real.log R e₁ e₂ s ↔ s = e₁ / 2 - e₂ / (2 * R) := by
  set W := e₁ + R⁻¹ * e₂ with hW
  have hα : 0 < R⁻¹ := inv_pos.2 hR
  have hline : ∀ s', (e₁ - s') + R⁻¹ * (e₂ + R * s') = W := fun s' => by
    rw [hW]; field_simp; ring
  have hW0 : 0 < W := by
    rw [← hline s]; have : 0 < R⁻¹ * (e₂ + R * s) := mul_pos hα h2; linarith
  -- the global optimum on `x + R⁻¹y ≤ W`
  have hstar := (ls_log_argmax_iff (W := W) hα (x := W / 2) (y := W / (2 * R⁻¹))
    (by positivity) (by positivity) (by field_simp; linarith)).2 ⟨rfl, rfl⟩
  constructor
  · rintro ⟨-, -, hopt⟩
    have hs' : W / (2 * R⁻¹) = e₂ + R * (e₁ - W / 2) := by
      rw [hW]; field_simp; ring
    have h3 := hopt (e₁ - W / 2) (by rw [sub_sub_cancel]; positivity)
      (by rw [← hs']; positivity)
    rw [sub_sub_cancel, ← hs'] at h3
    have hall : ∀ x' y', 0 < x' → 0 < y' → x' + R⁻¹ * y' ≤ W →
        Real.log x' + Real.log y' ≤ Real.log (e₁ - s) + Real.log (e₂ + R * s) :=
      fun x' y' hx' hy' hb' => (hstar x' y' hx' hy' hb').trans h3
    have := ((ls_log_argmax_iff hα h1 h2 (hline s).le).1 hall).1
    rw [hW] at this
    field_simp at this ⊢
    linarith
  · intro hs
    have hx : e₁ - s = W / 2 := by rw [hs, hW]; field_simp; ring
    have hy : e₂ + R * s = W / (2 * R⁻¹) := by rw [hs, hW]; field_simp; ring
    refine ⟨h1, h2, fun s' h1' h2' => ?_⟩
    rw [hx, hy]
    exact hstar _ _ h1' h2' (hline s').le

/-- LS, p. 360: lenders `(α, 0)` save `α/2`; borrowers `(0, β)` save `−β/(2R)`. -/
theorem ls_het_example_savings (α β R : ℝ) :
    α / 2 - 0 / (2 * R) = α / 2 ∧ 0 / 2 - β / (2 * R) = -(β / (2 * R)) := by
  constructor <;> ring

/-- **The nonmonetary equilibrium of the two-group example** (LS, §9.8.1, p. 360). Aggregate
saving `N₁α/2 − N₂β/(2R) = 0` iff `R = N₂β/(N₁α)`. -/
theorem ls_het_nonmonetary_log {N₁ N₂ α β R : ℝ} (hN₁ : 0 < N₁) (hα : 0 < α) (hR : 0 < R) :
    N₁ * (α / 2) + N₂ * (-(β / (2 * R))) = 0 ↔ R = N₂ * β / (N₁ * α) := by
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h
    have e : N₂ * β = R * (N₁ * α) := by rw [h]; field_simp
    have e2 : N₂ * (-(β / (2 * R))) = -(N₂ * β) / (2 * R) := by ring
    rw [e2, e]; field_simp; ring

/-- **(9.8.1)** (LS, p. 361). With currency `H > 0` and stationary aggregate saving
`S = Σⱼ Nⱼf(1, j)`, a positive price level with `S = H/p` exists iff `S > 0`, and it is
`p = H/S`. -/
theorem eq_9_8_1 {S H : ℝ} (hH : 0 < H) :
    ((∃ p, 0 < p ∧ S = H / p) ↔ 0 < S) ∧ ∀ p, 0 < p → S = H / p → p = H / S := by
  refine ⟨⟨fun ⟨p, hp, h⟩ => h ▸ div_pos hH hp, fun h => ⟨H / S, div_pos hH h, by
    field_simp⟩⟩, fun p hp h => ?_⟩
  rw [h]; field_simp

/-- LS, p. 361: for the two-group log economy the aggregate saving is `½(N₁α − N₂β/R)`, and the
equilibrium condition `Σⱼ Nⱼf(R, j) = H/p` reads `½N₁α = ½N₂β/R + H/p`. -/
theorem ls_het_9_8_1_log {N₁ N₂ α β R H p : ℝ} :
    N₁ * (α / 2 - 0 / (2 * R)) + N₂ * (0 / 2 - β / (2 * R)) = (N₁ * α - N₂ * β / R) / 2 ∧
      ((N₁ * α - N₂ * β / R) / 2 = H / p ↔ N₁ * α / 2 = N₂ * β / R / 2 + H / p) := by
  refine ⟨by ring, ?_⟩
  constructor <;> intro h <;> linarith

/-- LS, §9.8.3, p. 362: for prices `pₜ, p_{t+1} > 0` the two-group equilibrium condition
`½(N₁α − N₂βp_{t+1}/pₜ) = H/pₜ` is (9.4.7) with `w₁ = N₁α`, `w₂ = N₂β`, `M = H`. -/
theorem ls_het_9_4_7 {N₁ N₂ α β H p₁ p₂ : ℝ} (hw : 0 < N₁ * α) (hp₁ : 0 < p₁) :
    (N₁ * α - N₂ * β * (p₂ / p₁)) / 2 = H / p₁ ↔
      p₁ = 2 * H / (N₁ * α) + N₂ * β / (N₁ * α) * p₂ := by
  rw [← eq_9_4_7 (M := H) (w₂ := N₂ * β) (p₂ := p₂) hw hp₁]
  have e : (N₁ * α - N₂ * β * (p₂ / p₁)) / 2 = (N₁ * α - p₂ / p₁ * (N₂ * β)) / 2 := by ring
  rw [e, eq_comm]

/-- **The continuum of nonstationary equilibria** (LS, §9.8.3, p. 362). If `N₁α > N₂β > 0` and
`H > 0`, positive price sequences solving the two-group equilibrium condition are exactly
`pₜ = 2H/(N₁α(1 − N₂β/(N₁α))) + c(N₁α/(N₂β))ᵗ` with `c ≥ 0`; for `c > 0` the real value of
currency `H/pₜ` tends to zero. -/
theorem ls_het_continuum {N₁ N₂ α β H : ℝ} {p : ℕ → ℝ} (hH : 0 < H) (hw : N₂ * β < N₁ * α)
    (hw₂ : 0 < N₂ * β) :
    (((∀ t ≥ 1, 0 < p t) ∧
        ∀ t ≥ 1, (N₁ * α - N₂ * β * (p (t + 1) / p t)) / 2 = H / p t) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1,
        p t = 2 * H / (N₁ * α * (1 - N₂ * β / (N₁ * α))) + c * (N₁ * α / (N₂ * β)) ^ t) ∧
      ∀ c, 0 < c → Tendsto (fun t : ℕ =>
        H / (2 * H / (N₁ * α * (1 - N₂ * β / (N₁ * α))) + c * (N₁ * α / (N₂ * β)) ^ t)) atTop
        (𝓝 0) := by
  have hw₁ : 0 < N₁ * α := hw₂.trans hw
  refine ⟨?_, fun c hc => ?_⟩
  · rw [← eq_9_4_8 hH hw hw₂]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, fun t ht => (ls_het_9_4_7 hw₁ (hp t ht)).1 (h t ht)⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, fun t ht => (ls_het_9_4_7 hw₁ (hp t ht)).2 (h t ht)⟩
  · have := (ls_9_4_8_higher hH hw hw₂ hc).2
    simpa [div_eq_mul_inv] using this.const_mul H

/-- **(9.8.5)** (LS, p. 363). If `Lₜ = R_{t−1}L_{t−1} + (Hₜ − H_{t−1})/pₜ` with
`R_{t−1} = p_{t−1}/pₜ`, `pₜ > 0` for `t ≥ 1`, and `L₀ = 0`, then `Lₜ = (Hₜ − H₀)/pₜ`. -/
theorem eq_9_8_5 {L H p : ℕ → ℝ} (hp : ∀ t ≥ 1, 0 < p t) (hL0 : L 0 = 0)
    (h : ∀ t ≥ 1, L t = p (t - 1) / p t * L (t - 1) + (H t - H (t - 1)) / p t) :
    ∀ t ≥ 1, L t = (H t - H 0) / p t := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  induction k with
  | zero => rw [h 1 le_rfl]; simp [hL0]
  | succ k ih =>
    rw [h (k + 1 + 1) (by omega), Nat.add_sub_cancel, ih (by omega)]
    have := hp (k + 1) (by omega)
    have := hp (k + 1 + 1) (by omega)
    field_simp
    ring

/-- **(9.8.3) ⇔ (9.8.4)** (LS, p. 363): `H_{t−1}/pₜ + (Hₜ − H_{t−1})/pₜ = Hₜ/pₜ`. -/
theorem eq_9_8_4 {S L H₀ H₁ p : ℝ} :
    S + L = H₀ / p + (H₁ - H₀) / p ↔ S + L = H₁ / p := by
  have : H₀ / p + (H₁ - H₀) / p = H₁ / p := by ring
  rw [this]

/-- **Irrelevance of open market operations** (LS, pp. 363–364). Let `(L, H)` satisfy (9.8.2)
with `L₀ = 0` at positive prices `p`. Then at each `t ≥ 1` the loan-market condition (9.8.3),
`Sₜ + Lₜ = H_{t−1}/pₜ + (Hₜ − H_{t−1})/pₜ`, holds iff (9.8.6) `Sₜ = H₀/pₜ` holds: the
equilibrium condition of the economy without open market operations, whatever the sequence `L`. -/
theorem ls_real_bills_irrelevance {L H p S : ℕ → ℝ} (hp : ∀ t ≥ 1, 0 < p t) (hL0 : L 0 = 0)
    (h : ∀ t ≥ 1, L t = p (t - 1) / p t * L (t - 1) + (H t - H (t - 1)) / p t) :
    ∀ t ≥ 1, (S t + L t = H (t - 1) / p t + (H t - H (t - 1)) / p t ↔ S t = H 0 / p t) := by
  intro t ht
  rw [eq_9_8_4, eq_9_8_5 hp hL0 h t ht]
  constructor
  · intro h'; have : (H t - H 0) / p t = H t / p t - H 0 / p t := by ring
    linarith
  · intro h'; rw [h']; ring

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A gift-giving equilibrium

LS, §9.9, pp. 364–365 (Kandori 1992, Smith 1992). Endowment `(1 − ε, ε)`, `0 < ε < ½`; the young
person at `i` gives `sᵢ ≥ 0` to the old, so generation `i` gets `u(1 − ε − sᵢ) + u(ε + s_{i+1})`
(9.9.1). The state `vᵢ ∈ {v̄, v̲}` (`true`, `false`) summarises history: the expected gift is
`½ − ε` in state `v̄` and `0` otherwise (9.9.2a); the next state is `v̄` iff the state is `v̄` and
the expected gift was made (9.9.2b).

Each young person moves once and their payoff depends only on their own gift and the next gift,
which (all later generations conforming) depends only on the current state and own gift; so a
system of expectations is a subgame-perfect equilibrium iff conforming is optimal in every state
(the one-shot deviation property). We prove exactly that (`ls_gift_subgame_perfect`), with the
strict incentive in state `v̄` (`ls_gift_strict`), the promised utilities `v̄ = 2u(½)`,
`v̲ = u(1 − ε) + u(ε)` (`ls_gift_values`), and that conformity keeps the state constant
(`ls_gift_transition`): `v₁ ≠ v̄` gives the autarky equilibrium, `v₁ = v̄` the gift equilibrium
with the allocation of equilibrium H.
-/

namespace LS.OverlappingGenerations

/-- LS, (9.9.2a), p. 364: the expected gift in state `v` (`true` = `v̄`). -/
noncomputable def lsGift (ε : ℝ) (v : Bool) : ℝ := if v then 1 / 2 - ε else 0

/-- LS, (9.9.2b), p. 365: the next state is `v̄` iff the state is `v̄` and the gift was `½ − ε`. -/
noncomputable def lsGiftNext (ε : ℝ) (v : Bool) (s : ℝ) : Bool :=
  if v = true ∧ s = 1 / 2 - ε then true else false

/-- LS, (9.9.1), p. 364: the payoff of a young person in state `v` who gives `s`, when the next
generation conforms to (9.9.2). -/
noncomputable def lsGiftPayoff (u : ℝ → ℝ) (ε : ℝ) (v : Bool) (s : ℝ) : ℝ :=
  u (1 - ε - s) + u (ε + lsGift ε (lsGiftNext ε v s))

/-- LS, p. 365: conforming keeps the state: `v_{i+1} = vᵢ`. -/
theorem ls_gift_transition {ε : ℝ} (v : Bool) :
    lsGiftNext ε v (lsGift ε v) = v := by
  cases v
  · simp [lsGiftNext, lsGift]
  · simp [lsGiftNext, lsGift]

/-- **The promised utilities** (LS, p. 365). Conforming in state `v̄` yields `v̄ = 2u(½)`; in
state `v̲`, `v̲ = u(1 − ε) + u(ε)`. -/
theorem ls_gift_values {u : ℝ → ℝ} {ε : ℝ} :
    lsGiftPayoff u ε true (lsGift ε true) = u (1 / 2) + u (1 / 2) ∧
      lsGiftPayoff u ε false (lsGift ε false) = u (1 - ε) + u ε := by
  have h1 := ls_gift_transition (ε := ε) true
  have h2 := ls_gift_transition (ε := ε) false
  unfold lsGiftPayoff
  rw [h1, h2]
  simp only [lsGift, ↓reduceIte]
  constructor
  · congr 1 <;> congr 1 <;> ring
  · simp

/-- **Both systems of expectations are subgame perfect** (LS, p. 365). With `u` strictly concave
and strictly increasing on `(0, ∞)`: in either state, no gift `s ∈ [0, 1 − ε)` does better than
conforming. -/
theorem ls_gift_subgame_perfect {u : ℝ → ℝ} {ε : ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hu : StrictMonoOn u (Set.Ioi 0)) (hε : 0 < ε) (hε2 : ε < 1 / 2) (v : Bool) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1 - ε) :
    lsGiftPayoff u ε v s ≤ lsGiftPayoff u ε v (lsGift ε v) := by
  have hmono : u (1 - ε - s) ≤ u (1 - ε) :=
    hu.monotoneOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  have hHL := (ls_H_dominates_L hc hε hε2).1
  obtain ⟨hv1, hv2⟩ := ls_gift_values (u := u) (ε := ε)
  cases v
  · rw [hv2]
    unfold lsGiftPayoff
    simp only [lsGiftNext, Bool.false_eq_true, false_and, ↓reduceIte, lsGift, add_zero]
    linarith
  · rw [hv1]
    unfold lsGiftPayoff
    by_cases hs : s = 1 / 2 - ε
    · rw [hs, ← hv1]; rfl
    · simp only [lsGiftNext, hs, and_false, ↓reduceIte, lsGift, Bool.false_eq_true, add_zero]
      linarith

/-- LS, p. 365: in state `v̄` every deviation is strictly worse: `s ≠ ½ − ε` gives less than
`v̄`, because the next generation then gives nothing. -/
theorem ls_gift_strict {u : ℝ → ℝ} {ε : ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hu : StrictMonoOn u (Set.Ioi 0)) (hε : 0 < ε) (hε2 : ε < 1 / 2) (s : ℝ) (hs0 : 0 ≤ s)
    (hs1 : s < 1 - ε) (hs : s ≠ 1 / 2 - ε) :
    lsGiftPayoff u ε true s < lsGiftPayoff u ε true (lsGift ε true) := by
  have hmono : u (1 - ε - s) ≤ u (1 - ε) :=
    hu.monotoneOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  have hHL := (ls_H_dominates_L hc hε hε2).1
  rw [(ls_gift_values (u := u) (ε := ε)).1]
  unfold lsGiftPayoff
  simp only [lsGiftNext, hs, and_false, ↓reduceIte, lsGift, Bool.false_eq_true, add_zero]
  linarith

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 9.1: a CRRA overlapping generations economy with fiat money

LS, Exercise 9.1, pp. 366–367. Constant population, endowment `(w₁, w₂)` with `0 < w₂ < w₁`,
utility `u(c) = c^{1−γ}/(1 − γ)` (`ln c` at `γ = 1`, `lsCRRA`), currency stock `M` held by the
initial old. We work per capita: `M` is the stock per young agent (the book's `M/N`).

* Preliminaries: `lsCRRA` is strictly concave on `(0, ∞)` with derivative `c^{−γ} > 0`
  (`ls_crra_hyps`); for any concave `u` with `u' > 0`, an interior money holding is optimal iff
  `ν_{t+1}u′(c_{t+1}) = νₜu′(cₜ)` (`ls_ex_money_foc`).
* (a) The saving function at gross return `R` is `s(R) = (R^{1/γ}w₁ − w₂)/(R + R^{1/γ})`
  (`exercise_9_1_a`).
* (b) Equilibria with valued currency are the sequences of real balances `xₜ = νₜM ∈ (0, w₁)` with
  `x_{t+1}(w₂ + x_{t+1})^{−γ} = xₜ(w₁ − xₜ)^{−γ}` (`exercise_9_1_b`).
* (c)–(d) The unique stationary equilibrium has `x = (w₁ − w₂)/2`, i.e. `p = 2M/(w₁ − w₂)` and
  return `R = 1`, for every `γ > 0` (`exercise_9_1_d`).
* (e) For `γ = 1` the equilibria are `pₜ = 2M/(w₁ − w₂) + c(w₁/w₂)ᵗ`, `c ≥ 0`
  (`exercise_9_1_e_log`); for every `γ > 0` every `x₁ ∈ (0, (w₁ − w₂)/2]` starts an equilibrium
  (by the intermediate value theorem, `exercise_9_1_e`): a continuum.
* (f) Along any equilibrium with `xₜ → 0` the return on currency tends to the autarky marginal
  rate `u′(w₁)/u′(w₂) = (w₂/w₁)^γ < 1` (`exercise_9_1_f_limit`); for `0 < γ ≤ 1` every
  nonstationary equilibrium has `xₜ ↓ 0` (`exercise_9_1_f`).

Departure: for `γ > 1` the map `y ↦ y(w₂ + y)^{−γ}` is not monotone; the convergence `xₜ → 0`
of (f) is proved for `γ ≤ 1`, the limit of the return for every `γ` once `xₜ → 0`.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, Exercise 9.1, p. 366: CRRA utility `u(c) = c^{1−γ}/(1 − γ)`, with `u(c) = ln c` at
`γ = 1`. -/
noncomputable def lsCRRA (γ c : ℝ) : ℝ := if γ = 1 then Real.log c else c ^ (1 - γ) / (1 - γ)

/-- At `γ = 1` CRRA utility is `ln`. -/
theorem ls_crra_one : lsCRRA 1 = Real.log := by
  funext c; simp [lsCRRA]

/-- The derivative of CRRA utility is `c^{−γ}`. -/
theorem ls_crra_hasDerivAt (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (lsCRRA γ) (c ^ (-γ)) c := by
  by_cases h : γ = 1
  · subst h
    rw [ls_crra_one, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hc.ne'
  · have e : lsCRRA γ = fun x => x ^ (1 - γ) / (1 - γ) := by funext x; simp [lsCRRA, h]
    rw [e]
    have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).div_const (1 - γ)
    convert this using 1
    rw [show 1 - γ - 1 = -γ by ring]
    field_simp

/-- **CRRA utility satisfies the standing hypotheses** (LS, Exercise 9.1): for `γ > 0` it is
strictly concave on `(0, ∞)`, with derivative `c^{−γ} > 0`. -/
theorem ls_crra_hyps {γ : ℝ} (hγ : 0 < γ) :
    StrictConcaveOn ℝ (Set.Ioi 0) (lsCRRA γ) ∧
      (∀ c : ℝ, 0 < c → HasDerivAt (lsCRRA γ) (c ^ (-γ)) c) ∧
      ∀ c : ℝ, 0 < c → 0 < c ^ (-γ) := by
  refine ⟨?_, fun c hc => ls_crra_hasDerivAt γ hc, fun c hc => Real.rpow_pos_of_pos hc _⟩
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
  · exact fun c hc => (ls_crra_hasDerivAt γ hc).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro a ha b hb hab
    rw [(ls_crra_hasDerivAt γ ha).deriv, (ls_crra_hasDerivAt γ hb).deriv]
    exact Real.rpow_lt_rpow_of_neg ha hab (by linarith)

/-- `x ↦ x^{−γ}` is injective on `(0, ∞)` for `γ > 0`. -/
theorem ls_rpow_neg_inj {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (h : a ^ (-γ) = b ^ (-γ)) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Real.rpow_lt_rpow_of_neg ha hab (by linarith)).ne'
  · exact hab
  · exact absurd h (Real.rpow_lt_rpow_of_neg hb hab (by linarith)).ne

/-- **The first-order condition for money holdings** (LS, §9.4 and Exercise 9.1). For `u`
concave with `u′ > 0` on `(0, ∞)`, `ν₁, ν₂ > 0` and `m > 0`, holding `m` is optimal iff
consumption is positive and `ν₂u′(e₂ + ν₂m) = ν₁u′(e₁ − ν₁m)`. -/
theorem ls_ex_money_foc {u u' : ℝ → ℝ} {ν₁ ν₂ e₁ e₂ m : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hm : 0 < m) :
    lsMoneyOpt u ν₁ ν₂ e₁ e₂ m ↔
      0 < e₁ - ν₁ * m ∧ 0 < e₂ + ν₂ * m ∧ ν₂ * u' (e₂ + ν₂ * m) = ν₁ * u' (e₁ - ν₁ * m) := by
  rw [ls_moneyOpt_iff_householdOpt hc (ls_strictMonoOn_of_deriv hd hp) hν₁ hν₂ hm,
    ls_householdOpt_normalise (inv_pos.2 hν₁), eq_9_2_5 hc hd hp]
  have hr : ν₂⁻¹ / ν₁⁻¹ = ν₁ / ν₂ := by field_simp
  rw [hr]
  constructor
  · rintro ⟨hx, hy, -, h⟩
    have hux := hp _ hx
    refine ⟨hx, hy, ?_⟩
    rw [div_eq_div_iff hux.ne' hν₂.ne'] at h
    linarith
  · rintro ⟨hx, hy, h⟩
    have hux := hp _ hx
    refine ⟨hx, hy, by field_simp; ring, ?_⟩
    rw [div_eq_div_iff hux.ne' hν₂.ne']
    linarith

/-- **Exercise 9.1(a): the saving function** (LS, p. 367). With CRRA utility, `γ > 0`, gross
return `R > 0` on currency and an interior saving `s > 0`, `s` is optimal iff
`s = (R^{1/γ}w₁ − w₂)/(R + R^{1/γ})`. -/
theorem exercise_9_1_a {γ R w₁ w₂ s : ℝ} (hγ : 0 < γ) (hR : 0 < R) (hs : 0 < s)
    (h1 : 0 < w₁ - s) (h2 : 0 < w₂ + R * s) :
    lsMoneyOpt (lsCRRA γ) 1 R w₁ w₂ s ↔
      s = (R ^ (1 / γ) * w₁ - w₂) / (R + R ^ (1 / γ)) := by
  obtain ⟨hc, hd, hp⟩ := ls_crra_hyps hγ
  rw [ls_ex_money_foc hc.concaveOn hd hp one_pos hR hs]
  simp only [one_mul]
  have hK : 0 < R ^ (1 / γ) := Real.rpow_pos_of_pos hR _
  have hKγ : (R ^ (1 / γ)) ^ (-γ) = R⁻¹ := by
    rw [← Real.rpow_mul hR.le, show 1 / γ * -γ = -1 by field_simp, Real.rpow_neg_one]
  -- the condition `R(w₂ + Rs)^{−γ} = (w₁ − s)^{−γ}` is `w₂ + Rs = R^{1/γ}(w₁ − s)`
  have key : R * (w₂ + R * s) ^ (-γ) = (w₁ - s) ^ (-γ) ↔
      w₂ + R * s = R ^ (1 / γ) * (w₁ - s) := by
    have e : (R ^ (1 / γ) * (w₁ - s)) ^ (-γ) = R⁻¹ * (w₁ - s) ^ (-γ) := by
      rw [Real.mul_rpow hK.le h1.le, hKγ]
    constructor
    · intro h
      refine ls_rpow_neg_inj hγ h2 (by positivity) ?_
      rw [e, ← h]; field_simp
    · intro h
      rw [h, e]; field_simp
  rw [key]
  have hden : 0 < R + R ^ (1 / γ) := by positivity
  constructor
  · rintro ⟨-, -, h⟩
    rw [eq_div_iff hden.ne']
    linarith
  · intro h
    refine ⟨h1, h2, ?_⟩
    rw [eq_div_iff hden.ne'] at h
    linarith

/-- LS, Exercise 9.1(b), p. 367: an equilibrium with valued fiat currency is a money equilibrium
of the CRRA economy (`lsMoneyEquilibrium`) with `νₜ > 0` for all `t ≥ 1`. -/
def lsEx91Equilibrium (γ w₁ w₂ M : ℝ) (ν cy co : ℕ → ℝ) : Prop :=
  lsMoneyEquilibrium (lsCRRA γ) (fun _ => w₁) (fun _ => w₂) M ν cy co ∧ lsMonetary ν

/-- LS, Exercise 9.1(c), p. 367: a stationary equilibrium with valued fiat currency has a
constant value of currency. -/
def lsEx91Stationary (γ w₁ w₂ M : ℝ) (ν cy co : ℕ → ℝ) : Prop :=
  lsEx91Equilibrium γ w₁ w₂ M ν cy co ∧ ∀ t ≥ 1, ν t = ν 1

/-- **Exercise 9.1(b): equilibria in real balances** (LS, p. 367). For `γ, M > 0` and positive
values of currency `ν`, with the money-equilibrium allocation, `ν` is an equilibrium iff the
real balances `xₜ = νₜM` satisfy `xₜ < w₁`, `w₂ + x_{t+1} > 0` and
`x_{t+1}(w₂ + x_{t+1})^{−γ} = xₜ(w₁ − xₜ)^{−γ}`. -/
theorem exercise_9_1_b {γ w₁ w₂ M : ℝ} {ν : ℕ → ℝ} (hγ : 0 < γ) (hM : 0 < M)
    (hν : ∀ t ≥ 1, 0 < ν t) :
    lsEx91Equilibrium γ w₁ w₂ M ν (fun i => w₁ - ν i * M) (fun t => w₂ + ν t * M) ↔
      ∀ t ≥ 1, 0 < w₁ - ν t * M ∧ 0 < w₂ + ν (t + 1) * M ∧
        ν (t + 1) * M * (w₂ + ν (t + 1) * M) ^ (-γ) = ν t * M * (w₁ - ν t * M) ^ (-γ) := by
  obtain ⟨hc, hd, hp⟩ := ls_crra_hyps hγ
  have foc := fun t (ht : t ≥ 1) => ls_ex_money_foc (e₁ := w₁) (e₂ := w₂) hc.concaveOn hd hp
    (hν t ht) (hν (t + 1) (by omega)) hM
  constructor
  · rintro ⟨⟨-, -, h⟩, -⟩ t ht
    obtain ⟨h1, h2, h3⟩ := (foc t ht).1 (h t ht).1
    refine ⟨h1, by simpa [mul_comm] using h2, ?_⟩
    rw [mul_comm (ν (t + 1)) M] at h3 ⊢
    rw [mul_comm (ν t) M]
    calc M * ν (t + 1) * (w₂ + M * ν (t + 1)) ^ (-γ)
        = M * (ν (t + 1) * (w₂ + M * ν (t + 1)) ^ (-γ)) := by ring
      _ = M * (ν t * (w₁ - ν t * M) ^ (-γ)) := by rw [h3]
      _ = M * ν t * (w₁ - M * ν t) ^ (-γ) := by rw [mul_comm (ν t) M]; ring
  · intro h
    refine ⟨⟨fun t ht => (hν t ht).le, rfl, fun i hi => ⟨(foc i hi).2 ⟨(h i hi).1, ?_, ?_⟩,
      rfl, rfl⟩⟩, hν⟩
    · simpa [mul_comm] using (h i hi).2.1
    · have h3 := (h i hi).2.2
      have e1 : ν (i + 1) * M * (w₂ + ν (i + 1) * M) ^ (-γ) =
          M * (ν (i + 1) * (w₂ + M * ν (i + 1)) ^ (-γ)) := by rw [mul_comm M (ν (i + 1))]; ring
      have e2 : ν i * M * (w₁ - ν i * M) ^ (-γ) = M * (ν i * (w₁ - ν i * M) ^ (-γ)) := by ring
      rw [e1, e2] at h3
      have := mul_left_cancel₀ hM.ne' h3
      rw [mul_comm M (ν (i + 1))] at this
      exact this

/-- **Exercise 9.1(c)–(d): the stationary equilibrium** (LS, p. 367). For `γ, M > 0` and
`0 < w₂ < w₁`, the constant value of currency `ν = (w₁ − w₂)/(2M)` (price level
`p = 2M/(w₁ − w₂)`, return `1`, consumption `((w₁ + w₂)/2, (w₁ + w₂)/2)`) is a stationary
equilibrium, and every stationary equilibrium has this value of currency. -/
theorem exercise_9_1_d {γ w₁ w₂ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    lsEx91Stationary γ w₁ w₂ M (fun _ => (w₁ - w₂) / (2 * M)) (fun _ => (w₁ + w₂) / 2)
        (fun _ => (w₁ + w₂) / 2) ∧
      ∀ ν : ℕ → ℝ, lsEx91Stationary γ w₁ w₂ M ν (fun i => w₁ - ν i * M)
        (fun t => w₂ + ν t * M) → ∀ t ≥ 1, ν t = (w₁ - w₂) / (2 * M) := by
  have hx : (w₁ - w₂) / (2 * M) * M = (w₁ - w₂) / 2 := by field_simp
  have hν0 : 0 < (w₁ - w₂) / (2 * M) := div_pos (by linarith) (by positivity)
  constructor
  · have key := (exercise_9_1_b (w₁ := w₁) (w₂ := w₂) (ν := fun _ => (w₁ - w₂) / (2 * M)) hγ hM
      (fun _ _ => hν0)).2 fun t _ => by
        simp only [hx]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [show w₂ + (w₁ - w₂) / 2 = w₁ - (w₁ - w₂) / 2 by ring]
    have e1 : (fun i : ℕ => w₁ - (fun _ : ℕ => (w₁ - w₂) / (2 * M)) i * M) =
        fun _ => (w₁ + w₂) / 2 := by funext i; simp only [hx]; ring
    have e2 : (fun t : ℕ => w₂ + (fun _ : ℕ => (w₁ - w₂) / (2 * M)) t * M) =
        fun _ => (w₁ + w₂) / 2 := by funext i; simp only [hx]; ring
    rw [e1, e2] at key
    exact ⟨key, fun _ _ => rfl⟩
  · rintro ν ⟨he, hst⟩ t ht
    have hν := he.2
    have h := (exercise_9_1_b hγ hM hν).1 he 1 le_rfl
    rw [hst 2 (by omega)] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hx0 : 0 < ν 1 * M := mul_pos (hν 1 le_rfl) hM
    have h4 := mul_left_cancel₀ hx0.ne' h3
    have h5 := ls_rpow_neg_inj hγ h2 h1 h4
    rw [hst t ht, eq_div_iff (by positivity)]
    linarith

/-- **Exercise 9.1(e), log utility** (LS, p. 367). With `γ = 1`, `0 < w₂ < w₁`, `M > 0`, positive
price levels `p` with the money-equilibrium allocation form an equilibrium iff
`pₜ = 2M/(w₁(1 − w₂/w₁)) + c(w₁/w₂)ᵗ` for some `c ≥ 0`: a one-parameter continuum. -/
theorem exercise_9_1_e_log {w₁ w₂ M : ℝ} {p : ℕ → ℝ} (hM : 0 < M) (hw₂ : 0 < w₂) (hw : w₂ < w₁)
    (hp : ∀ t ≥ 1, 0 < p t) :
    lsEx91Equilibrium 1 w₁ w₂ M (fun t => (p t)⁻¹) (fun i => w₁ - (p i)⁻¹ * M)
        (fun t => w₂ + (p t)⁻¹ * M) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1, p t = 2 * M / (w₁ * (1 - w₂ / w₁)) + c * (w₁ / w₂) ^ t := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  unfold lsEx91Equilibrium
  rw [ls_crra_one, ls_log_monetary_iff hM hw₁ hw₂ hp, ← eq_9_4_8 hM hw hw₂]
  constructor
  · rintro ⟨h, -⟩; exact ⟨hp, h⟩
  · rintro ⟨-, h⟩; exact ⟨h, fun t ht => inv_pos.2 (hp t ht)⟩

/-- The young's "offer" map `B(y) = y(w₂ + y)^{−γ}` is strictly increasing on `[0, ∞)` for
`0 < γ ≤ 1` and `w₂ > 0`. -/
theorem ls_ex91_B_strictMono {γ w₂ : ℝ} (hγ1 : γ ≤ 1) (hw₂ : 0 < w₂) :
    StrictMonoOn (fun y : ℝ => y * (w₂ + y) ^ (-γ)) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only
  have hb0 : 0 < b := ha.trans_lt hab
  have hwa : 0 < w₂ + a := by linarith
  have hwb : 0 < w₂ + b := by linarith
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact mul_pos hb0 (Real.rpow_pos_of_pos hwb _)
  · -- `a/b < (w₂ + a)/(w₂ + b) ≤ ((w₂ + a)/(w₂ + b))^γ`
    set r := (w₂ + a) / (w₂ + b) with hr
    have hr0 : 0 < r := div_pos hwa hwb
    have hr1 : r ≤ 1 := by rw [hr, div_le_one hwb]; linarith
    have hrγ : r ≤ r ^ γ := by
      have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hγ1
      rwa [Real.rpow_one] at this
    have hab' : a / b < r := by
      rw [hr, div_lt_div_iff₀ hb0 hwb]; nlinarith
    have e : (w₂ + a) ^ (-γ) = (w₂ + b) ^ (-γ) * (r ^ γ)⁻¹ := by
      rw [hr, Real.div_rpow hwa.le hwb.le, Real.rpow_neg hwa.le, Real.rpow_neg hwb.le]
      have : 0 < (w₂ + b) ^ γ := Real.rpow_pos_of_pos hwb _
      field_simp
    rw [e]
    have hpos : 0 < (w₂ + b) ^ (-γ) := Real.rpow_pos_of_pos hwb _
    have hrγ0 : 0 < r ^ γ := Real.rpow_pos_of_pos hr0 _
    have : a * (r ^ γ)⁻¹ < b := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hrγ0]
      have : a < b * r := by rw [div_lt_iff₀ hb0] at hab'; linarith
      nlinarith
    calc a * ((w₂ + b) ^ (-γ) * (r ^ γ)⁻¹) = (a * (r ^ γ)⁻¹) * (w₂ + b) ^ (-γ) := by ring
      _ < b * (w₂ + b) ^ (-γ) := mul_lt_mul_of_pos_right this hpos

/-- For `0 < x < (w₁ − w₂)/2`: `x(w₁ − x)^{−γ} < x(w₂ + x)^{−γ}` (the old are poorer than the
young at the stationary point only from `x = (w₁ − w₂)/2` on). -/
theorem ls_ex91_A_lt_B {γ w₁ w₂ x : ℝ} (hγ : 0 < γ) (hw₂ : 0 < w₂) (hx : 0 < x)
    (hxs : x < (w₁ - w₂) / 2) : x * (w₁ - x) ^ (-γ) < x * (w₂ + x) ^ (-γ) :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)) hx

/-- **Exercise 9.1(e): a continuum of equilibria** (LS, p. 367). For `γ > 0`, `M > 0` and
`w₂ > 0`, every initial real balance `x₁ ∈ (0, (w₁ − w₂)/2]` starts an equilibrium with valued
currency: there is `ν` with `ν₁M = x₁`. -/
theorem exercise_9_1_e {γ w₁ w₂ M x₁ : ℝ} (hγ : 0 < γ) (hM : 0 < M)
    (hw₂ : 0 < w₂) (hx₁ : 0 < x₁) (hx₁s : x₁ ≤ (w₁ - w₂) / 2) :
    ∃ ν : ℕ → ℝ, ν 1 * M = x₁ ∧
      lsEx91Equilibrium γ w₁ w₂ M ν (fun i => w₁ - ν i * M) (fun t => w₂ + ν t * M) := by
  set B : ℝ → ℝ := fun y => y * (w₂ + y) ^ (-γ) with hB
  set A : ℝ → ℝ := fun x => x * (w₁ - x) ^ (-γ) with hA
  -- one step: from `x ∈ (0, x*]` to `y ∈ (0, x]` with `B y = A x`
  have step : ∀ x, 0 < x ∧ x ≤ (w₁ - w₂) / 2 → ∃ y, (0 < y ∧ y ≤ x) ∧ B y = A x := by
    rintro x ⟨hx, hxs⟩
    have hcont : ContinuousOn B (Set.Icc 0 x) := by
      intro y hy
      have : 0 < w₂ + y := by linarith [hy.1]
      exact (continuousAt_id.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl this.ne'))).continuousWithinAt
    have hAx : A x ≤ B x := by
      rcases hxs.lt_or_eq with h | h
      · exact (ls_ex91_A_lt_B hγ hw₂ hx h).le
      · simp only [hA, hB]; rw [show w₁ - x = w₂ + x by rw [h]; ring]
    have hA0 : 0 < A x := mul_pos hx (Real.rpow_pos_of_pos (by linarith) _)
    obtain ⟨y, hy, hBy⟩ := intermediate_value_Icc hx.le hcont
      ⟨by simp only [hB, zero_mul]; exact hA0.le, hAx⟩
    refine ⟨y, ⟨?_, hy.2⟩, hBy⟩
    rcases hy.1.eq_or_lt with h | h
    · rw [← h] at hBy; simp only [hB, zero_mul] at hBy; linarith
    · exact h
  choose! nx hnx using step
  set x : ℕ → ℝ := fun k => nx^[k] x₁ with hxdef
  have hinv : ∀ k, 0 < x k ∧ x k ≤ (w₁ - w₂) / 2 := by
    intro k
    induction k with
    | zero => exact ⟨hx₁, hx₁s⟩
    | succ k ih =>
      have h := (hnx (x k) ih).1
      simp only [hxdef, Function.iterate_succ_apply'] at h ⊢
      exact ⟨h.1, h.2.trans ih.2⟩
  have hrec : ∀ k, B (x (k + 1)) = A (x k) := by
    intro k
    have h := (hnx (x k) (hinv k)).2
    simp only [hxdef, Function.iterate_succ_apply'] at h ⊢
    exact h
  refine ⟨fun t => x (t - 1) / M, by simp only [Nat.sub_self]; field_simp; rfl, ?_⟩
  have hν : ∀ t ≥ 1, 0 < x (t - 1) / M := fun t _ => div_pos (hinv _).1 hM
  refine (exercise_9_1_b hγ hM hν).2 fun t ht => ?_
  have e : ∀ k, x k / M * M = x k := fun k => by field_simp
  simp only [e, show t + 1 - 1 = t - 1 + 1 by omega]
  have h1 := hinv (t - 1)
  have h2 := hinv (t - 1 + 1)
  refine ⟨by linarith, by linarith, ?_⟩
  exact hrec (t - 1)

/-- **Exercise 9.1(f): the limiting return** (LS, p. 367). For `γ > 0` and `0 < w₂ < w₁`, along
any positive sequence of real balances with `x_{t+1}(w₂ + x_{t+1})^{−γ} = xₜ(w₁ − xₜ)^{−γ}` and
`xₜ → 0`, the gross return on currency `x_{t+1}/xₜ = ν_{t+1}/νₜ` tends to
`u′(w₁)/u′(w₂) = (w₂/w₁)^γ < 1`. -/
theorem exercise_9_1_f_limit {γ w₁ w₂ : ℝ} {x : ℕ → ℝ} (hγ : 0 < γ) (hw₂ : 0 < w₂)
    (hw : w₂ < w₁) (hx : ∀ k, 0 < x k ∧ x k < w₁)
    (hrec : ∀ k, x (k + 1) * (w₂ + x (k + 1)) ^ (-γ) = x k * (w₁ - x k) ^ (-γ))
    (hlim : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun k => x (k + 1) / x k) atTop (𝓝 ((w₂ / w₁) ^ γ)) ∧ (w₂ / w₁) ^ γ < 1 := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have e : ∀ k, x (k + 1) / x k = (w₁ - x k) ^ (-γ) / (w₂ + x (k + 1)) ^ (-γ) := by
    intro k
    have h1 := (hx k).1
    have h2 : 0 < (w₂ + x (k + 1)) ^ (-γ) := Real.rpow_pos_of_pos (by linarith [(hx (k+1)).1]) _
    rw [div_eq_div_iff h1.ne' h2.ne', hrec k]; ring
  simp only [e]
  have l1 : Tendsto (fun k => (w₁ - x k) ^ (-γ)) atTop (𝓝 (w₁ ^ (-γ))) := by
    have := (tendsto_const_nhds (x := w₁)).sub hlim
    rw [sub_zero] at this
    exact this.rpow_const (Or.inl hw₁.ne')
  have l2 : Tendsto (fun k => (w₂ + x (k + 1)) ^ (-γ)) atTop (𝓝 (w₂ ^ (-γ))) := by
    have := (tendsto_const_nhds (x := w₂)).add ((tendsto_add_atTop_iff_nat 1).2 hlim)
    rw [add_zero] at this
    exact this.rpow_const (Or.inl hw₂.ne')
  have hlimv : w₁ ^ (-γ) / w₂ ^ (-γ) = (w₂ / w₁) ^ γ := by
    rw [Real.rpow_neg hw₁.le, Real.rpow_neg hw₂.le, Real.div_rpow hw₂.le hw₁.le]
    have := Real.rpow_pos_of_pos hw₁ γ
    have := Real.rpow_pos_of_pos hw₂ γ
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← hlimv]
    exact l1.div l2 (Real.rpow_pos_of_pos hw₂ _).ne'
  · exact Real.rpow_lt_one (by positivity) (by rw [div_lt_one hw₁]; exact hw) hγ

/-- **Exercise 9.1(f): nonstationary equilibria** (LS, p. 367). For `0 < γ ≤ 1` and
`0 < w₂ < w₁`, every equilibrium path of real balances starting below the stationary value,
`x₁ < (w₁ − w₂)/2`, decreases to `0`, and its return on currency tends to `(w₂/w₁)^γ`. -/
theorem exercise_9_1_f {γ w₁ w₂ : ℝ} {x : ℕ → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hw₂ : 0 < w₂)
    (hw : w₂ < w₁) (hx : ∀ k, 0 < x k ∧ x k < w₁)
    (hrec : ∀ k, x (k + 1) * (w₂ + x (k + 1)) ^ (-γ) = x k * (w₁ - x k) ^ (-γ))
    (h0 : x 0 < (w₁ - w₂) / 2) :
    StrictAnti x ∧ Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun k => x (k + 1) / x k) atTop (𝓝 ((w₂ / w₁) ^ γ)) := by
  have hB := ls_ex91_B_strictMono hγ1 hw₂
  -- below the stationary value the sequence decreases
  have hdec : ∀ k, x (k + 1) < x k ∧ x k < (w₁ - w₂) / 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, h0⟩
      by_contra hge
      push Not at hge
      have h1 := hB (Set.mem_Ici.2 (hx 0).1.le) (Set.mem_Ici.2 (hx 1).1.le)
      have h2 := ls_ex91_A_lt_B hγ hw₂ (hx 0).1 h0
      rcases hge.lt_or_eq with h | h
      · have := h1 h; simp only at this; linarith [hrec 0]
      · have h3 := hrec 0
        rw [← h] at h3; linarith
    | succ k ih =>
      have hlt : x (k + 1) < (w₁ - w₂) / 2 := ih.1.trans ih.2
      refine ⟨?_, hlt⟩
      by_contra hge
      push Not at hge
      have h1 := hB (Set.mem_Ici.2 (hx (k + 1)).1.le) (Set.mem_Ici.2 (hx (k + 2)).1.le)
      have h2 := ls_ex91_A_lt_B hγ hw₂ (hx (k + 1)).1 hlt
      rcases hge.lt_or_eq with h | h
      · have := h1 h; simp only at this; linarith [hrec (k + 1)]
      · have h3 := hrec (k + 1)
        rw [← h] at h3; linarith
  have hanti : StrictAnti x := strictAnti_nat_of_succ_lt fun k => (hdec k).1
  have hbdd : BddBelow (Set.range x) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hx k).1.le⟩
  have hL := tendsto_atTop_ciInf hanti.antitone hbdd
  set L := ⨅ k, x k with hLdef
  have hL0 : 0 ≤ L := le_ciInf fun k => (hx k).1.le
  have hLx : L < (w₁ - w₂) / 2 := (ciInf_le hbdd 0).trans_lt h0
  have hLzero : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
    have l1 : Tendsto (fun k => x k * (w₁ - x k) ^ (-γ)) atTop (𝓝 (L * (w₁ - L) ^ (-γ))) :=
      hL.mul (((tendsto_const_nhds (x := w₁)).sub hL).rpow_const (Or.inl (by linarith)))
    have hL1 := (tendsto_add_atTop_iff_nat 1).2 hL
    have l2 : Tendsto (fun k => x (k + 1) * (w₂ + x (k + 1)) ^ (-γ)) atTop
        (𝓝 (L * (w₂ + L) ^ (-γ))) :=
      hL1.mul (((tendsto_const_nhds (x := w₂)).add hL1).rpow_const (Or.inl (by linarith)))
    simp only [hrec] at l2
    have heq := tendsto_nhds_unique l2 l1
    have h3 := mul_left_cancel₀ hLpos.ne' heq
    have h4 := ls_rpow_neg_inj hγ (by linarith) (by linarith) h3
    linarith
  rw [hLzero] at hL
  exact ⟨hanti, hL, (exercise_9_1_f_limit hγ hw₂ hw hx hrec hL).1⟩

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 9.2 (two types) and 9.3 (fiat money and a tree)

LS, Exercises 9.2–9.3, pp. 367–368.

**Exercise 9.2.** Half of each generation is endowed with `(w₁, 0)` ("lenders", type A), half
with `(0, w₂)` ("borrowers", type B), `0 < w₂ < w₁`, log utility; currency `M` per head. All
quantities are per head of the generation.
* (a) Saving functions `s_A(R) = w₁/2`, `s_B(R) = −w₂/(2R)` (`exercise_9_2_a`).
* (b) The unique equilibrium without valued currency has `R = w₂/w₁`, and every young agent
  consumes `(w₁/2, w₂/2)` (`exercise_9_2_b`).
* (c)–(d) `lsEx92Equilibrium`; the equilibria with valued currency are exactly
  `pₜ = 4M/(w₁ − w₂) + c(w₁/w₂)ᵗ`, `c ≥ 0` (`exercise_9_2_d`).
* (e) The unique stationary one is `p = 4M/(w₁ − w₂)` (`exercise_9_2_e`).
* (f) The equilibria are **not** Pareto ranked: a lower `c` gives a higher return
  `Rₜ = pₜ/p_{t+1}` at every date (`ls_ex_return_order`), which every lender and the initial
  money holders strictly prefer and every borrower strictly dislikes; the nonmonetary equilibrium
  (`R = w₂/w₁`, below every monetary return) is the borrowers' favourite (`exercise_9_2_f`).

**Exercise 9.3.** (a) With a tree paying `d > 0` forever there is no equilibrium with valued
fiat currency, whatever the preferences (`exercise_9_3_a`): if both assets are held their
returns are equal, real balances grow at that return and stay below the young's endowment, so
the tree's price relative to real balances, `aₜ/mₜ = a_{t+1}/m_{t+1} + d/m_{t+1}`, would exceed
every multiple of `d/W`. (b) Without fiat currency, with log utility and `w₁ + w₂ = 1`, the
economy is Example 3: a unique equilibrium, stationary with interest factor `R = 1/r > 1`
(`exercise_9_3_b`). (c) is an optional numerical illustration (not formalised).

Departure: in 9.3(b) we take log utility (Exercise 9.1's `γ = 1`) and normalise
`w₁ + w₂ = 1`, as in Example 3.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **Exercise 9.2(a): saving functions** (LS, p. 367). At gross return `R > 0` (with consumption
loans), a lender `(w₁, 0)` optimally saves `w₁/2` and a borrower `(0, w₂)` optimally saves
`−w₂/(2R)` (whenever the candidate keeps consumption positive). -/
theorem exercise_9_2_a {R w₁ w₂ s : ℝ} (hR : 0 < R) :
    (0 < w₁ - s → 0 < 0 + R * s → (lsSaveOpt Real.log R w₁ 0 s ↔ s = w₁ / 2)) ∧
      (0 < 0 - s → 0 < w₂ + R * s → (lsSaveOpt Real.log R 0 w₂ s ↔ s = -(w₂ / (2 * R)))) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [ls_het_saving_log hR h1 h2]; simp
  · rw [ls_het_saving_log hR h1 h2]; ring_nf

/-- **Exercise 9.2(b): the equilibrium without valued currency** (LS, p. 367). Per head, the loan
market clears, `½(w₁/2) + ½(−w₂/(2R)) = 0`, iff `R = w₂/w₁`; there every young agent consumes
`(w₁/2, w₂/2)`: the lender `(w₁ − w₁/2, R·w₁/2)`, the borrower `(w₂/(2R), w₂ − w₂/2)`. -/
theorem exercise_9_2_b {R w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hR : 0 < R) :
    ((1 / 2 : ℝ) * (w₁ / 2) + 1 / 2 * (-(w₂ / (2 * R))) = 0 ↔ R = w₂ / w₁) ∧
      (R = w₂ / w₁ → R * (w₁ / 2) = w₂ / 2 ∧ w₂ / (2 * R) = w₁ / 2) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [ls_het_nonmonetary_log (by norm_num) hw₁ hR]
    constructor <;> intro h <;> [rw [h]; rw [h]] <;> field_simp
  · rw [h]; constructor <;> field_simp

/-- LS, Exercise 9.2(c), p. 367: an equilibrium with valued fiat currency: positive prices, and at
each `t ≥ 1` optimal savings `s_A, s_B` of the two types at the return `Rₜ = pₜ/p_{t+1}` whose
per-head sum equals real balances `M/pₜ`. -/
def lsEx92Equilibrium (w₁ w₂ M : ℝ) (p sA sB : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 < p t) ∧ ∀ t ≥ 1,
    lsSaveOpt Real.log (p t / p (t + 1)) w₁ 0 (sA t) ∧
      lsSaveOpt Real.log (p t / p (t + 1)) 0 w₂ (sB t) ∧ (sA t + sB t) / 2 = M / p t

/-- **Exercise 9.2(d): all equilibria with valued currency** (LS, p. 367). For `M > 0`,
`0 < w₂ < w₁`: positive prices `p` support an equilibrium (with the optimal savings) iff
`pₜ = 4M/(w₁ − w₂) + c(w₁/w₂)ᵗ` for some `c ≥ 0`. -/
theorem exercise_9_2_d {w₁ w₂ M : ℝ} {p : ℕ → ℝ} (hM : 0 < M) (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    (∃ sA sB, lsEx92Equilibrium w₁ w₂ M p sA sB) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1, p t = 4 * M / (w₁ - w₂) + c * (w₁ / w₂) ^ t := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hconst : 2 * (2 * M) / (w₁ * (1 - w₂ / w₁)) = 4 * M / (w₁ - w₂) := by
    have : w₁ * (1 - w₂ / w₁) = w₁ - w₂ := by field_simp
    rw [this]; ring
  have h2M : (0 : ℝ) < 2 * M := by positivity
  -- the per-date market condition is (9.4.7) with currency `2M`
  have step : ∀ a b : ℝ, 0 < a → 0 < b →
      ((w₁ / 2 + -(w₂ / (2 * (a / b)))) / 2 = M / a ↔ a = 2 * (2 * M) / w₁ + w₂ / w₁ * b) := by
    intro a b ha hb
    rw [← eq_9_4_7 hw₁ ha]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
  rw [← hconst, ← eq_9_4_8 h2M hw hw₂]
  constructor
  · rintro ⟨sA, sB, hp, h⟩
    refine ⟨hp, fun t ht => ?_⟩
    obtain ⟨hA, hB, hm⟩ := h t ht
    have hR : 0 < p t / p (t + 1) := div_pos (hp t ht) (hp (t + 1) (by omega))
    have eA := ((exercise_9_2_a (w₂ := w₂) hR).1 hA.1 hA.2.1).1 hA
    have eB := ((exercise_9_2_a (w₁ := w₁) hR).2 hB.1 hB.2.1).1 hB
    rw [eA, eB] at hm
    exact (step _ _ (hp t ht) (hp (t + 1) (by omega))).1 hm
  · rintro ⟨hp, h⟩
    refine ⟨fun _ => w₁ / 2, fun t => -(w₂ / (2 * (p t / p (t + 1)))), hp, fun t ht => ?_⟩
    have hpt := hp t ht
    have hpt1 := hp (t + 1) (by omega)
    have hR : 0 < p t / p (t + 1) := div_pos hpt hpt1
    refine ⟨((exercise_9_2_a (w₂ := w₂) hR).1 (by linarith) (by positivity)).2 rfl,
      ((exercise_9_2_a (w₁ := w₁) hR).2 (by
        have : 0 < w₂ / (2 * (p t / p (t + 1))) := by positivity
        linarith) (by field_simp; linarith)).2 rfl,
      (step _ _ hpt hpt1).2 (h t ht)⟩

/-- **Exercise 9.2(e): the unique stationary equilibrium** (LS, p. 367). A constant price level
`p > 0` solves the equilibrium condition `p = 4M/w₁ + (w₂/w₁)p` iff `p = 4M/(w₁ − w₂)`. -/
theorem exercise_9_2_e {w₁ w₂ M p : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    p = 2 * (2 * M) / w₁ + w₂ / w₁ * p ↔ p = 4 * M / (w₁ - w₂) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hne : w₁ - w₂ ≠ 0 := by linarith
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **The return ordering** (Exercises 9.2(f), 9.5(e)). For `P > 0`, `ρ > 1` and `0 ≤ c < c'`,
the gross return `pₜ/p_{t+1}` along `pₜ = P + cρᵗ` exceeds that along `P + c'ρᵗ`, and every such
return exceeds `1/ρ`. -/
theorem ls_ex_return_order {P ρ c c' : ℝ} (hP : 0 < P) (hρ : 1 < ρ) (hc : 0 ≤ c) (hcc : c < c')
    (t : ℕ) :
    (P + c' * ρ ^ t) / (P + c' * ρ ^ (t + 1)) < (P + c * ρ ^ t) / (P + c * ρ ^ (t + 1)) ∧
      1 / ρ < (P + c * ρ ^ t) / (P + c * ρ ^ (t + 1)) := by
  have hρ0 : 0 < ρ := by linarith
  have ht : 0 < ρ ^ t := pow_pos hρ0 t
  have ht1 : ρ ^ t < ρ ^ (t + 1) := pow_lt_pow_right₀ hρ (by omega)
  have hc' : 0 < c' := hc.trans_lt hcc
  have d1 : 0 < P + c * ρ ^ (t + 1) := by positivity
  have d2 : 0 < P + c' * ρ ^ (t + 1) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ d2 d1]
    nlinarith [mul_pos (mul_pos hP (sub_pos.2 hcc)) (sub_pos.2 ht1)]
  · rw [div_lt_div_iff₀ hρ0 d1, pow_succ]
    nlinarith [mul_nonneg hc ht.le]

/-- **Exercise 9.2(f): the Pareto ranking** (LS, p. 367). Along `pₜ = P + cρᵗ` (`P = 4M/(w₁ − w₂)`,
`ρ = w₁/w₂`) a lender consumes `(w₁/2, Rₜw₁/2)` and a borrower `(w₂/(2Rₜ), w₂/2)`,
`Rₜ = pₜ/p_{t+1}`;
the initial money holders consume `M/p₁` on top of their goods. For `0 ≤ c < c'`: every lender
and the initial money holders strictly prefer `c`, every borrower strictly prefers `c'`, and the
nonmonetary return `w₂/w₁` lies below every monetary return. So the equilibria are not Pareto
ranked. -/
theorem exercise_9_2_f {w₁ w₂ M c c' : ℝ} (hM : 0 < M) (hw₂ : 0 < w₂) (hw : w₂ < w₁)
    (hc : 0 ≤ c) (hcc : c < c') :
    let P := 4 * M / (w₁ - w₂)
    let ρ := w₁ / w₂
    let R := fun (k : ℝ) (t : ℕ) => (P + k * ρ ^ t) / (P + k * ρ ^ (t + 1))
    (∀ t, Real.log (w₁ / 2) + Real.log (R c' t * (w₁ / 2)) <
        Real.log (w₁ / 2) + Real.log (R c t * (w₁ / 2))) ∧
      (∀ t, Real.log (w₂ / (2 * R c t)) + Real.log (w₂ / 2) <
        Real.log (w₂ / (2 * R c' t)) + Real.log (w₂ / 2)) ∧
      M / (P + c' * ρ ^ 1) < M / (P + c * ρ ^ 1) ∧ ∀ t, w₂ / w₁ < R c t := by
  intro P ρ R
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hP : 0 < P := div_pos (by positivity) (by linarith)
  have hρ : 1 < ρ := by rw [one_lt_div hw₂]; exact hw
  have hρ0 : 0 < ρ := by linarith
  have hord := fun t => ls_ex_return_order hP hρ hc hcc t
  have hc' : 0 < c' := hc.trans_lt hcc
  have hRpos : ∀ k, 0 ≤ k → ∀ t, 0 < R k t := fun k hk t => by
    simp only [R]; positivity
  refine ⟨fun t => ?_, fun t => ?_, ?_, fun t => ?_⟩
  · have := Real.log_lt_log (by have := hRpos c' hc'.le t; positivity)
      (mul_lt_mul_of_pos_right (hord t).1 (by positivity : (0 : ℝ) < w₁ / 2))
    linarith
  · have h1 := hRpos c hc t
    have h2 := hRpos c' hc'.le t
    have := Real.log_lt_log (by positivity)
      (div_lt_div_of_pos_left hw₂ (by positivity) (mul_lt_mul_of_pos_left (hord t).1 two_pos))
    linarith
  · apply div_lt_div_of_pos_left hM (by positivity)
    nlinarith
  · have := (hord t).2
    simp only [ρ, one_div_div] at this
    exact this

/-- **Exercise 9.3(a): no equilibrium with valued fiat currency** (LS, p. 368). Let real balances
`mₜ > 0` and the (ex-dividend) tree price `aₜ ≥ 0` both be held, with common gross return `Rₜ`:
currency, a constant stock, gives `m_{t+1} = Rₜmₜ`, the tree gives `aₜRₜ = a_{t+1} + d`, and the
young's total saving `mₜ + aₜ` is at most their endowment `W`. If `d > 0` this is impossible. -/
theorem exercise_9_3_a {d W : ℝ} {m a R : ℕ → ℝ} (hd : 0 < d) (hm : ∀ t, 0 < m t)
    (ha : ∀ t, 0 ≤ a t) (hmR : ∀ t, m (t + 1) = R t * m t) (haR : ∀ t, a t * R t = a (t + 1) + d)
    (hW : ∀ t, m t + a t ≤ W) : False := by
  -- `aₜ/mₜ = a_{t+1}/m_{t+1} + d/m_{t+1}` and `m_{t+1} ≤ W`
  have hW0 : 0 < W := by linarith [hm 0, ha 0, hW 0]
  have hrel : ∀ t, a t / m t = a (t + 1) / m (t + 1) + d / m (t + 1) := by
    intro t
    have h1 := hm t
    have h2 := hm (t + 1)
    have hR : R t = m (t + 1) / m t := by rw [hmR t]; field_simp
    have := haR t
    rw [hR] at this
    field_simp at this ⊢
    linarith
  have hstep : ∀ t, d / W ≤ d / m (t + 1) := fun t =>
    div_le_div_of_nonneg_left hd.le (hm _) (by linarith [ha (t + 1), hW (t + 1)])
  have hbound : ∀ k : ℕ, a 0 / m 0 ≥ k * (d / W) + a k / m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hrel k] at ih
      have := hstep k
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (a 0 / m 0 / (d / W))
  have h1 := hbound k
  have h2 : 0 ≤ a k / m k := div_nonneg (ha k) (hm k).le
  have hdW : 0 < d / W := div_pos hd hW0
  rw [div_lt_iff₀ hdW] at hk
  linarith

/-- **Exercise 9.3(b): equilibria without valued fiat currency** (LS, p. 368). With log utility,
`0 < w₂ < w₁`, `w₁ + w₂ = 1` and a tree paying `d > 0`, there is `r ∈ (0, 1)` such that the
stationary allocation with interest factor `r` (gross interest `1/r > 1`) is an equilibrium and
every equilibrium has `αᵢ = r` for all `i ≥ 1`: the equilibrium is unique and stationary. -/
theorem exercise_9_3_b {w₁ w₂ d : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) (hsum : w₁ + w₂ = 1)
    (hd : 0 < d) :
    ∃ r, 0 < r ∧ r < 1 ∧
      lsTreeEquilibrium w₂ d (lsPricesOf fun _ => r) (fun _ => (1 - w₂ + r * w₂) / 2)
        (fun t => if t ≤ 1 then w₂ + d / (1 - r) else (1 - w₂ + r * w₂) / 2 / r) ∧
      ∀ q cy co, lsTreeEquilibrium w₂ d q cy co → ∀ i ≥ 1, lsAlpha q i = r := by
  have hε2 : w₂ < 1 / 2 := by linarith
  obtain ⟨r, s, hr, hr1, hs, hrs, hprod, hroots⟩ := ls_tree_roots hw₂ hε2 hd
  exact ⟨r, hr, hr1, ls_tree_exists hw₂ hε2 hr hr1 ((hroots r).2 (Or.inl rfl)),
    fun q cy co he => ls_tree_unique hw₂ hε2 hr hr1 hs hrs hprod he⟩

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 9.4 and 9.5: log utility with population growth

LS, Exercises 9.4–9.5, p. 368. `Nₜ = N₀nᵗ` young are born at `t`, each endowed with `(w₁, w₂)`,
`0 < w₂ < w₁`, log utility; the initial old hold the currency stock `M`, so each young agent at
`t` holds `M/Nₜ` (`lsEx94Equilibrium`, with value of currency `νₜ = 1/pₜ`).

* 9.4(a), 9.5(a): currency without value (`ν ≡ 0`) is an equilibrium (autarky); its interest rate,
  at which the log saving `½(w₁ − w₂/R)` is zero, is `R = w₂/w₁` (`exercise_9_4_a`).
* 9.4(b): for `n ≥ 1` the stationary equilibrium has real balances per young
  `½(w₁ − w₂/n)`, return on currency `n`, and the price level falling at rate `n`
  (`exercise_9_4_b`).
* 9.5(b)–(c): with `Pₜ = Nₜpₜ`, the equilibrium condition is (9.4.7) with `w₂/n` in place of
  `w₂` (`ls_ex95_step`). If `w₂ < nw₁` the equilibria are `Pₜ = P* + c(nw₁/w₂)ᵗ`, `c ≥ 0`
  (`exercise_9_5_c`); if `nw₁ ≤ w₂` there is none (`exercise_9_5_c_none`, from
  `ls_ex_947_none`).
* 9.5(d): the return on currency `ν_{t+1}/νₜ` equals `n` in the stationary equilibrium and tends
  to the autarky rate `w₂/w₁` in every equilibrium with `c > 0` (`exercise_9_5_d`).
* 9.5(e): the equilibria **are** Pareto ranked: a lower `c` raises every generation's return
  above `w₂/w₁`, where utility is increasing in the return (`ls_ex_log_value_mono`), and raises
  the initial old's consumption (`exercise_9_5_e`); the stationary equilibrium is best.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, Exercises 9.4–9.5, p. 368: an equilibrium of the log economy with population
`Nₜ = N₀nᵗ`: values of currency `νₜ ≥ 0` at which each young agent optimally holds `M/Nₜ`. -/
def lsEx94Equilibrium (w₁ w₂ M N₀ n : ℝ) (ν : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 ≤ ν t) ∧ ∀ t ≥ 1, lsMoneyOpt Real.log (ν t) (ν (t + 1)) w₁ w₂ (M / (N₀ * n ^ t))

/-- **Exercise 9.4(a)** (LS, p. 368). With `w₁, w₂ > 0` and `M/Nₜ ≥ 0`, worthless currency is an
equilibrium (every agent consumes the endowment); at gross interest `R > 0` the log saving
`½(w₁ − w₂/R)` is zero iff `R = w₂/w₁`, the autarky interest rate. -/
theorem exercise_9_4_a {w₁ w₂ M N₀ n R : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hM : 0 ≤ M)
    (hN₀ : 0 < N₀) (hn : 0 < n) (hR : 0 < R) :
    lsEx94Equilibrium w₁ w₂ M N₀ n (fun _ => 0) ∧ (w₁ / 2 - w₂ / (2 * R) = 0 ↔ R = w₂ / w₁) := by
  refine ⟨⟨fun _ _ => le_rfl, fun t _ => ⟨div_nonneg hM (by positivity), by simpa using hw₁,
    by simpa using hw₂, fun _ _ _ _ => by simp⟩⟩, ?_⟩
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **The equilibrium condition with growth** (LS, Exercise 9.5, p. 368). For `pₜ, p_{t+1} > 0`,
holding `M/Nₜ` at values `1/pₜ, 1/p_{t+1}` is optimal iff `Pₜ = Nₜpₜ` satisfies
`Pₜ = 2M/w₁ + ((w₂/n)/w₁)P_{t+1}`. -/
theorem ls_ex95_step {w₁ w₂ M N₀ n a b : ℝ} {t : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hM : 0 < M)
    (hN₀ : 0 < N₀) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    lsMoneyOpt Real.log a⁻¹ b⁻¹ w₁ w₂ (M / (N₀ * n ^ t)) ↔
      N₀ * n ^ t * a = 2 * M / w₁ + w₂ / n / w₁ * (N₀ * n ^ (t + 1) * b) := by
  have hNt : 0 < N₀ * n ^ t := by positivity
  rw [ls_log_money_opt (inv_pos.2 ha) (inv_pos.2 hb) (div_pos hM hNt) hw₂,
    ← eq_9_4_7 hw₁ (by positivity : 0 < N₀ * n ^ t * a)]
  have e1 : a⁻¹ * (M / (N₀ * n ^ t)) = M / (N₀ * n ^ t * a) := by field_simp
  have e2 : a⁻¹ / b⁻¹ * w₂ = N₀ * n ^ (t + 1) * b / (N₀ * n ^ t * a) * (w₂ / n) := by
    rw [pow_succ]; field_simp
  rw [e1, e2]

/-- **Exercise 9.4(b): the stationary monetary equilibrium** (LS, p. 368). For `n ≥ 1`,
`0 < w₂ < w₁`, `M, N₀ > 0`: the value of currency `νₜ = xNₜ/M` with constant real balances per
young `x = ½(w₁ − w₂/n) > 0` is an equilibrium; its return on currency is `ν_{t+1}/νₜ = n`. -/
theorem exercise_9_4_b {w₁ w₂ M N₀ n : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) (hM : 0 < M)
    (hN₀ : 0 < N₀) (hn : 1 ≤ n) :
    0 < (w₁ - w₂ / n) / 2 ∧
      lsEx94Equilibrium w₁ w₂ M N₀ n (fun t => (w₁ - w₂ / n) / 2 * (N₀ * n ^ t) / M) ∧
      ∀ t, (w₁ - w₂ / n) / 2 * (N₀ * n ^ (t + 1)) / M /
        ((w₁ - w₂ / n) / 2 * (N₀ * n ^ t) / M) = n := by
  have hn0 : 0 < n := by linarith
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hx : 0 < (w₁ - w₂ / n) / 2 := by
    have : w₂ / n ≤ w₂ := div_le_self hw₂.le hn
    linarith
  have hne : w₁ * n - w₂ ≠ 0 := by nlinarith
  refine ⟨hx, ⟨fun t _ => by positivity, fun t _ => ?_⟩, fun t => ?_⟩
  · have hν : ∀ k : ℕ, 0 < (w₁ - w₂ / n) / 2 * (N₀ * n ^ k) / M := fun k => by positivity
    have hm : 0 < M / (N₀ * n ^ t) := by positivity
    rw [ls_log_money_opt (hν t) (hν (t + 1)) hm hw₂]
    have e1 : (w₁ - w₂ / n) / 2 * (N₀ * n ^ t) / M * (M / (N₀ * n ^ t)) = (w₁ - w₂ / n) / 2 := by
      field_simp
    have e2 : (w₁ - w₂ / n) / 2 * (N₀ * n ^ t) / M / ((w₁ - w₂ / n) / 2 * (N₀ * n ^ (t + 1)) / M)
        = 1 / n := by
      rw [pow_succ]; field_simp
    rw [e1, e2]
    ring
  · rw [pow_succ]
    field_simp

/-- **No positive solution of (9.4.7) when `w₂ ≥ w₁`** (LS, Exercises 9.5, 9.9, 9.10). For `M > 0`
and `0 < w₁ ≤ w₂`, no sequence with `Pₜ > 0` (`t ≥ 1`) solves `Pₜ = 2M/w₁ + (w₂/w₁)P_{t+1}`. -/
theorem ls_ex_947_none {M w₁ w₂ : ℝ} {P : ℕ → ℝ} (hM : 0 < M) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂)
    (hpos : ∀ t ≥ 1, 0 < P t) (hrec : ∀ t ≥ 1, P t = 2 * M / w₁ + w₂ / w₁ * P (t + 1)) :
    False := by
  have hw₂ : 0 < w₂ := hw₁.trans_le hw
  have hρ : 1 ≤ w₂ / w₁ := by rw [le_div_iff₀ hw₁]; linarith
  -- each step lowers `P` by at least `2M/w₁`
  have hdrop : ∀ k : ℕ, P (k + 1) ≤ P 1 - k * (2 * M / w₁) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hrec (k + 1) (by omega)
      have h2 := hpos (k + 1 + 1) (by omega)
      have : P (k + 1 + 1) ≤ w₂ / w₁ * P (k + 1 + 1) := by nlinarith
      push_cast
      linarith
  have hd : 0 < 2 * M / w₁ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (P 1 / (2 * M / w₁))
  rw [div_lt_iff₀ hd] at hk
  have := hdrop k
  have := hpos (k + 1) (by omega)
  linarith

/-- **Exercise 9.5(c): all equilibria with valued currency** (LS, p. 368). For `M, N₀, n > 0` and
`0 < w₂ < nw₁`, positive prices `p` are an equilibrium iff `Pₜ = N₀nᵗpₜ` equals
`2M/(w₁(1 − (w₂/n)/w₁)) + c(w₁/(w₂/n))ᵗ` for some `c ≥ 0`. -/
theorem exercise_9_5_c {w₁ w₂ M N₀ n : ℝ} {p : ℕ → ℝ} (hw₂ : 0 < w₂) (hM : 0 < M)
    (hN₀ : 0 < N₀) (hn : 0 < n) (hw : w₂ / n < w₁) (hp : ∀ t ≥ 1, 0 < p t) :
    lsEx94Equilibrium w₁ w₂ M N₀ n (fun t => (p t)⁻¹) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1, N₀ * n ^ t * p t =
        2 * M / (w₁ * (1 - w₂ / n / w₁)) + c * (w₁ / (w₂ / n)) ^ t := by
  have hw₂n : 0 < w₂ / n := div_pos hw₂ hn
  have hw₁ : 0 < w₁ := hw₂n.trans hw
  rw [← eq_9_4_8 (p := fun t => N₀ * n ^ t * p t) hM hw hw₂n]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun t ht => by have := hp t ht; positivity, fun t ht => ?_⟩
    exact (ls_ex95_step hw₁ hw₂ hM hN₀ hn (hp t ht) (hp (t + 1) (by omega))).1 (h t ht)
  · rintro ⟨-, h⟩
    exact ⟨fun t ht => (inv_pos.2 (hp t ht)).le, fun t ht =>
      (ls_ex95_step hw₁ hw₂ hM hN₀ hn (hp t ht) (hp (t + 1) (by omega))).2 (h t ht)⟩

/-- **Exercise 9.5(c): no valued currency when `nw₁ ≤ w₂`** (LS, p. 368). -/
theorem exercise_9_5_c_none {w₁ w₂ M N₀ n : ℝ} {p : ℕ → ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hM : 0 < M) (hN₀ : 0 < N₀) (hn : 0 < n) (hw : w₁ ≤ w₂ / n) (hp : ∀ t ≥ 1, 0 < p t) :
    ¬ lsEx94Equilibrium w₁ w₂ M N₀ n (fun t => (p t)⁻¹) := by
  rintro ⟨-, h⟩
  exact ls_ex_947_none (P := fun t => N₀ * n ^ t * p t) hM hw₁ hw
    (fun t ht => by have := hp t ht; positivity) fun t ht =>
      (ls_ex95_step hw₁ hw₂ hM hN₀ hn (hp t ht) (hp (t + 1) (by omega))).1 (h t ht)

/-- **Exercise 9.5(d): limiting returns** (LS, p. 368). Along `Pₜ = P + cρᵗ` with `ρ = nw₁/w₂ > 1`
(so `ρ = w₁/(w₂/n)`), the return on currency is `ν_{t+1}/νₜ = pₜ/p_{t+1} = nPₜ/P_{t+1}`. It is
`n` for `c = 0` and tends to the autarky interest rate `n/ρ = w₂/w₁` for every `c > 0`. -/
theorem exercise_9_5_d {w₁ w₂ n P c : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    (hρ : 1 < n * w₁ / w₂) (hP : 0 < P) (hc : 0 < c) :
    (∀ t : ℕ, n * ((P + 0 * (n * w₁ / w₂) ^ t) / (P + 0 * (n * w₁ / w₂) ^ (t + 1))) = n) ∧
      Tendsto (fun t : ℕ => n * ((P + c * (n * w₁ / w₂) ^ t) /
        (P + c * (n * w₁ / w₂) ^ (t + 1)))) atTop (𝓝 (w₂ / w₁)) := by
  refine ⟨fun t => by rw [zero_mul, zero_mul, add_zero, div_self hP.ne', mul_one], ?_⟩
  have key : ∀ ρ : ℝ, 1 < ρ → Tendsto (fun t : ℕ => n * ((P + c * ρ ^ t) /
      (P + c * ρ ^ (t + 1)))) atTop (𝓝 (n * ((0 + c) / (0 + c * ρ)))) := by
    intro ρ hρ1
    have hρ0 : 0 < ρ := by linarith
    have e : ∀ t : ℕ, n * ((P + c * ρ ^ t) / (P + c * ρ ^ (t + 1))) =
        n * ((P * (1 / ρ) ^ t + c) / (P * (1 / ρ) ^ t + c * ρ)) := by
      intro t
      have : 0 < ρ ^ t := pow_pos hρ0 t
      rw [one_div_pow, pow_succ]
      field_simp
    simp only [e]
    have h0 : Tendsto (fun t : ℕ => P * (1 / ρ) ^ t) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / ρ)
        ((div_lt_one hρ0).2 hρ1)
      simpa using this.const_mul P
    exact ((h0.add tendsto_const_nhds).div (h0.add tendsto_const_nhds)
      (by positivity)).const_mul n
  have hlim : n * ((0 + c) / (0 + c * (n * w₁ / w₂))) = w₂ / w₁ := by field_simp; ring
  rw [← hlim]
  exact key _ hρ

/-- **Utility rises with the return** (LS, Exercise 9.5(e)). With log utility and endowment
`(w₁, w₂)`, the optimum at gross return `R` is `c₁ = ½(w₁ + w₂/R)`, `c₂ = Rc₁`; for
`w₂/w₁ ≤ R < R'` (nonnegative saving) the utility at `R` is strictly below that at `R'`. -/
theorem ls_ex_log_value_mono {w₁ w₂ R R' : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hR : w₂ / w₁ ≤ R)
    (hRR : R < R') :
    Real.log ((w₁ + w₂ / R) / 2) + Real.log (R * ((w₁ + w₂ / R) / 2)) <
      Real.log ((w₁ + w₂ / R') / 2) + Real.log (R' * ((w₁ + w₂ / R') / 2)) := by
  have hR0 : 0 < R := (div_pos hw₂ hw₁).trans_le hR
  have hR'0 : 0 < R' := hR0.trans hRR
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_lt_log (by positivity)
  have hRw : w₂ ≤ R * w₁ := by rwa [div_le_iff₀ hw₁] at hR
  have e : ∀ r, 0 < r → (w₁ + w₂ / r) / 2 * (r * ((w₁ + w₂ / r) / 2)) =
      (r * w₁ + w₂) ^ 2 / (4 * r) := fun r hr => by field_simp; ring
  rw [e R hR0, e R' hR'0, div_lt_div_iff₀ (by positivity) (by positivity)]
  -- `R(R'w₁ + w₂)² − R'(Rw₁ + w₂)² = (R' − R)(RR'w₁² − w₂²)`
  have key : (R * w₁ + w₂) ^ 2 * (4 * R') < (R' * w₁ + w₂) ^ 2 * (4 * R) ↔
      0 < (R' - R) * (R * R' * w₁ ^ 2 - w₂ ^ 2) := by
    constructor <;> intro h <;> nlinarith
  rw [key]
  apply mul_pos (by linarith)
  have : w₂ * w₂ < (R * w₁) * (R' * w₁) :=
    mul_lt_mul' hRw (by nlinarith) hw₂.le (by positivity)
  nlinarith

/-- **Exercise 9.5(e): the Pareto ranking** (LS, p. 369). For `0 < w₂ < w₁`, `n, M, N₀ > 0` with
`ρ = nw₁/w₂ > 1`, `P = 2M/(w₁(1 − (w₂/n)/w₁))` and `0 ≤ c < c'`: generation `t`'s return
`Rₜ(k) = nPₜ(k)/P_{t+1}(k)`, `Pₜ(k) = P + kρᵗ`, is higher under `c`, both exceed `w₂/w₁`, so
every generation is strictly better off under `c`; so are the initial old, who consume
`w₂ + M/(N₀p₁) = w₂ + nM/P₁`. The stationary equilibrium `c = 0` Pareto dominates all others. -/
theorem exercise_9_5_e {w₁ w₂ n M c c' : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    (hM : 0 < M) (hρ : 1 < n * w₁ / w₂) (hc : 0 ≤ c) (hcc : c < c') :
    let ρ := n * w₁ / w₂
    let P := 2 * M / (w₁ * (1 - w₂ / n / w₁))
    let R := fun (k : ℝ) (t : ℕ) => n * ((P + k * ρ ^ t) / (P + k * ρ ^ (t + 1)))
    let U := fun r : ℝ => Real.log ((w₁ + w₂ / r) / 2) + Real.log (r * ((w₁ + w₂ / r) / 2))
    (∀ t, w₂ / w₁ < R c' t ∧ R c' t < R c t ∧ U (R c' t) < U (R c t)) ∧
      w₂ + n * M / (P + c' * ρ ^ 1) < w₂ + n * M / (P + c * ρ ^ 1) := by
  intro ρ P R U
  have hρ0 : 0 < ρ := by linarith
  have hwn : w₂ / n < w₁ := by
    rw [div_lt_iff₀ hn]; rw [lt_div_iff₀ hw₂] at hρ; linarith
  have hP : 0 < P := by
    have : 0 < 1 - w₂ / n / w₁ := by rw [sub_pos, div_lt_one hw₁]; exact hwn
    positivity
  have hc' : 0 < c' := hc.trans_lt hcc
  have h1 := fun t => ls_ex_return_order hP hρ hc hcc t
  have h2 := fun t => ls_ex_return_order hP hρ hc'.le (lt_add_one c') t
  have hlow : n * (1 / ρ) = w₂ / w₁ := by simp only [ρ]; field_simp
  refine ⟨fun t => ?_, ?_⟩
  · have a1 : w₂ / w₁ < R c' t := by
      rw [← hlow]; exact mul_lt_mul_of_pos_left (h2 t).2 hn
    have a2 : R c' t < R c t := mul_lt_mul_of_pos_left (h1 t).1 hn
    exact ⟨a1, a2, ls_ex_log_value_mono hw₁ hw₂ a1.le a2⟩
  · have : n * M / (P + c' * ρ ^ 1) < n * M / (P + c * ρ ^ 1) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
    linarith

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 9.6: exchange-rate (in)determinacy

LS, Exercise 9.6, pp. 369–370 (Kareken–Wallace with storage and indexed bonds). In each of two
countries `N` poor `(α, 0)` and `N` rich agents are born each period, log utility. Poor agents can
hold only the two currencies; the rich store or lend at `R > 1`. Prices `pᵢ(t)`, values of
currency `1/pᵢ(t)`.

* (a) The poor's portfolio problem (`lsEx96PoorOpt`); a currency with a strictly lower return
  is not held (`ls_ex96_dominated`, `ls_ex96_poorOpt_comm`); with equal returns a poor agent's
  optimal real balances are `α/2` whatever the split (`ls_ex96_poor_saving`), so the currency
  markets clear iff `H₁(t)/p₁(t) + H₂(t)/p₂(t) = A := Nα` (`lsEx96Currency`).
* (b) If both currencies are valued and held, their returns are equal and the exchange rate
  `p₁(t)/p₂(t)` is constant (`exercise_9_6_b`, using `kw_e_constant` from AKMM §17.4.1).
* (c) Policy `Gᵢ, Tᵢ` fixed, `Bᵢ = 0`: money finances the deficits `dᵢ = Gᵢ − Tᵢ`. For
  `dᵢ ≥ 0`, `d₁ + d₂ < A`, every exchange rate `e > 0` is an equilibrium exchange rate
  (`exercise_9_6_c`): it is indeterminate.
* (d) Policy `Gᵢ, Tᵢ`, `Hᵢ(t) = Hᵢ(1)`, `Bᵢ(t) = Bᵢ(1)`: if `B₁(1) ≠ 0`, the date-1 budget pins
  `p₁(1) = (H₁(1) − H₁(0))/(−RB₁(1))`, the price levels are constant, and all equilibria have the
  same prices, hence the same exchange rate (`exercise_9_6_d`). **Correction**: if
  `B₁(1) = B₂(1) = 0` the policy is (c) with zero deficits and the exchange rate is
  indeterminate (`exercise_9_6_d_zero_debt`).
* (e) **Correction**: with only `s₁`, `G₁`, `B₂(t) = B₂(1)`, `G₂` exogenous (taxes, country 1's
  debt and country 2's money adjusting), the exchange rate is not determinate: for every `e > 0`
  there is an equilibrium with exchange rate `e` (`exercise_9_6_e_counterexample`).

The rich never hold currency in these equilibria: its return is below `1 < R`.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, Exercise 9.6(a), p. 370: holdings `(m₁, m₂) ≥ 0` of the two currencies, bought at values
`ν₁, ν₂` and sold at `ν₁′, ν₂′`, are optimal for a poor agent `(α, 0)` with log utility
(consumption kept positive). -/
def lsEx96PoorOpt (α ν₁ ν₂ ν₁' ν₂' m₁ m₂ : ℝ) : Prop :=
  0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 < α - ν₁ * m₁ - ν₂ * m₂ ∧ 0 < ν₁' * m₁ + ν₂' * m₂ ∧
    ∀ m₁' m₂', 0 ≤ m₁' → 0 ≤ m₂' → 0 < α - ν₁ * m₁' - ν₂ * m₂' → 0 < ν₁' * m₁' + ν₂' * m₂' →
      Real.log (α - ν₁ * m₁' - ν₂ * m₂') + Real.log (ν₁' * m₁' + ν₂' * m₂') ≤
        Real.log (α - ν₁ * m₁ - ν₂ * m₂) + Real.log (ν₁' * m₁ + ν₂' * m₂)

/-- The poor's problem is symmetric in the two currencies. -/
theorem ls_ex96_poorOpt_comm {α ν₁ ν₂ ν₁' ν₂' m₁ m₂ : ℝ} :
    lsEx96PoorOpt α ν₁ ν₂ ν₁' ν₂' m₁ m₂ ↔ lsEx96PoorOpt α ν₂ ν₁ ν₂' ν₁' m₂ m₁ := by
  have e1 : ∀ a b, α - ν₁ * a - ν₂ * b = α - ν₂ * b - ν₁ * a := fun a b => by ring
  have e2 : ∀ a b, ν₁' * a + ν₂' * b = ν₂' * b + ν₁' * a := fun a b => by ring
  unfold lsEx96PoorOpt
  simp only [e1, e2]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h3, h4, fun a b ha hb hc hd => h5 b a hb ha hc hd⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h3, h4, fun a b ha hb hc hd => h5 b a hb ha hc hd⟩

/-- **A dominated currency is not held** (LS, Exercise 9.6(b)). If currency 1 has a strictly lower
return, `ν₁′/ν₁ < ν₂′/ν₂`, holding `m₁ > 0` is not optimal: converting it into currency 2 keeps
young consumption and raises old consumption. -/
theorem ls_ex96_dominated {α ν₁ ν₂ ν₁' ν₂' m₁ m₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hret : ν₁' / ν₁ < ν₂' / ν₂) (hm₁ : 0 < m₁) : ¬ lsEx96PoorOpt α ν₁ ν₂ ν₁' ν₂' m₁ m₂ := by
  rintro ⟨-, hm₂, hy, ho, h⟩
  set m₂' := m₂ + ν₁ * m₁ / ν₂ with hm₂'
  have hy' : α - ν₁ * 0 - ν₂ * m₂' = α - ν₁ * m₁ - ν₂ * m₂ := by rw [hm₂']; field_simp; ring
  have hgain : ν₁' * m₁ + ν₂' * m₂ < ν₁' * 0 + ν₂' * m₂' := by
    rw [div_lt_div_iff₀ hν₁ hν₂] at hret
    have h1 : ν₁' * m₁ < ν₂' * (ν₁ * m₁) / ν₂ := by rw [lt_div_iff₀ hν₂]; nlinarith
    have e : ν₁' * 0 + ν₂' * m₂' = ν₂' * m₂ + ν₂' * (ν₁ * m₁) / ν₂ := by rw [hm₂']; ring
    rw [e]; linarith
  have := h 0 m₂' le_rfl (by positivity) (by rw [hy']; exact hy) (ho.trans hgain)
  rw [hy'] at this
  have := Real.log_lt_log ho hgain
  linarith

/-- **The poor's saving with equal returns** (LS, Exercise 9.6). If both currencies return
`R > 0` (`νᵢ′ = Rνᵢ`, `νᵢ > 0`) and `m₁, m₂ ≥ 0`, the portfolio is optimal iff its real value is
`ν₁m₁ + ν₂m₂ = α/2`. -/
theorem ls_ex96_poor_saving {α ν₁ ν₂ R m₁ m₂ : ℝ} (hα : 0 < α) (hν₁ : 0 < ν₁)
    (hR : 0 < R) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    lsEx96PoorOpt α ν₁ ν₂ (R * ν₁) (R * ν₂) m₁ m₂ ↔ ν₁ * m₁ + ν₂ * m₂ = α / 2 := by
  have e1 : ∀ a b, α - ν₁ * a - ν₂ * b = α - (ν₁ * a + ν₂ * b) := fun a b => by ring
  have e2 : ∀ a b, R * ν₁ * a + R * ν₂ * b = R * (ν₁ * a + ν₂ * b) := fun a b => by ring
  -- `log(α − x) + log(Rx)` is maximised on `(0, α)` exactly at `x = α/2`
  have amgm : ∀ x, (α - x) * x ≤ α / 2 * (α / 2) := fun x => by nlinarith [sq_nonneg (x - α / 2)]
  have hU : ∀ x, 0 < α - x → 0 < x →
      Real.log (α - x) + Real.log (R * x) = Real.log ((α - x) * x) + Real.log R := by
    intro x h1 h2
    rw [Real.log_mul h1.ne' h2.ne', Real.log_mul hR.ne' h2.ne']; ring
  unfold lsEx96PoorOpt
  simp only [e1, e2]
  constructor
  · rintro ⟨-, -, hy, ho, h⟩
    set x := ν₁ * m₁ + ν₂ * m₂
    have hx : 0 < x := pos_of_mul_pos_right ho hR.le
    have ex : ν₁ * (α / 2 / ν₁) + ν₂ * 0 = α / 2 := by rw [mul_zero, add_zero]; field_simp
    have hstar := h (α / 2 / ν₁) 0 (by positivity) le_rfl (by rw [ex]; linarith)
      (by rw [ex]; positivity)
    rw [ex, hU (α / 2) (by linarith) (by positivity), hU x hy hx] at hstar
    have h3 : α / 2 * (α / 2) ≤ (α - x) * x := by
      have := Real.log_le_log_iff (mul_pos (by linarith) (by linarith)) (by nlinarith) |>.1
        (by linarith :
        Real.log ((α - α / 2) * (α / 2)) ≤ Real.log ((α - x) * x))
      nlinarith
    nlinarith [sq_nonneg (x - α / 2)]
  · intro hx
    rw [hx]
    refine ⟨hm₁, hm₂, by linarith, by positivity, fun a b _ _ hy ho => ?_⟩
    set x := ν₁ * a + ν₂ * b
    have hx0 : 0 < x := pos_of_mul_pos_right ho hR.le
    rw [hU x hy hx0, hU (α / 2) (by linarith) (by positivity)]
    have := Real.log_le_log (by nlinarith) (amgm x)
    rw [show α - α / 2 = α / 2 by ring]
    linarith

/-- LS, Exercise 9.6(a), p. 370: the currency markets of an equilibrium with two valued
currencies, for `t ≥ 1`: positive prices and stocks, the poor's total real balances
`H₁(t)/p₁(t) + H₂(t)/p₂(t) = A` (`A = Nα`: `2N` poor saving `α/2` each), and equal returns
`p₁(t)/p₁(t+1) = p₂(t)/p₂(t+1)`. -/
def lsEx96Currency (A : ℝ) (p₁ p₂ H₁ H₂ : ℕ → ℝ) : Prop :=
  ∀ t ≥ 1, 0 < p₁ t ∧ 0 < p₂ t ∧ 0 < H₁ t ∧ 0 < H₂ t ∧ H₁ t / p₁ t + H₂ t / p₂ t = A ∧
    p₁ t / p₁ (t + 1) = p₂ t / p₂ (t + 1)

/-- **Exercise 9.6(b): a constant exchange rate** (LS, p. 370). If at every date both currencies
are valued and a poor agent optimally holds positive amounts of both (as clearing both markets
requires), the returns are equal and the exchange rate `p₁(t)/p₂(t) = ν₂(t)/ν₁(t)` is constant. -/
theorem exercise_9_6_b {α : ℝ} {ν₁ ν₂ m₁ m₂ : ℕ → ℝ} (hν₁ : ∀ t, 0 < ν₁ t) (hν₂ : ∀ t, 0 < ν₂ t)
    (hm₁ : ∀ t, 0 < m₁ t) (hm₂ : ∀ t, 0 < m₂ t)
    (hopt : ∀ t, lsEx96PoorOpt α (ν₁ t) (ν₂ t) (ν₁ (t + 1)) (ν₂ (t + 1)) (m₁ t) (m₂ t)) :
    (∀ t, ν₁ (t + 1) / ν₁ t = ν₂ (t + 1) / ν₂ t) ∧ ∀ t, ν₂ t / ν₁ t = ν₂ 0 / ν₁ 0 := by
  have heq : ∀ t, ν₁ (t + 1) / ν₁ t = ν₂ (t + 1) / ν₂ t := by
    intro t
    rcases lt_trichotomy (ν₁ (t + 1) / ν₁ t) (ν₂ (t + 1) / ν₂ t) with h | h | h
    · exact absurd (hopt t) (ls_ex96_dominated (hν₁ t) (hν₂ t) h (hm₁ t))
    · exact h
    · exact absurd (ls_ex96_poorOpt_comm.1 (hopt t)) (ls_ex96_dominated (hν₂ t) (hν₁ t) h (hm₂ t))
  exact ⟨heq, AKMM.Money.kw_e_constant hν₂ hν₁ fun t => (heq t).symm⟩

/-- **Exercise 9.6(c): the exchange rate is indeterminate** (LS, p. 370). With `Bᵢ = 0` and
constant deficits `dᵢ = Gᵢ − Tᵢ ≥ 0` financed by money, `Hᵢ(t) − Hᵢ(t−1) = pᵢ(t)dᵢ`, initial
stocks `Hᵢ(0) > 0`, poor demand `A > d₁ + d₂` and `R > 1`: for every `e > 0` there is an
equilibrium with exchange rate `p₁(t)/p₂(t) = e` for all `t`, in which the return on currency is
below `R` (so the rich do not hold it). -/
theorem exercise_9_6_c {A d₁ d₂ H₁₀ H₂₀ R e : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hA : d₁ + d₂ < A) (hH₁ : 0 < H₁₀) (hH₂ : 0 < H₂₀) (hR : 1 < R) (he : 0 < e) :
    ∃ p₁ p₂ H₁ H₂ : ℕ → ℝ, lsEx96Currency A p₁ p₂ H₁ H₂ ∧ H₁ 0 = H₁₀ ∧ H₂ 0 = H₂₀ ∧
      (∀ t ≥ 1, H₁ t - H₁ (t - 1) = p₁ t * d₁ ∧ H₂ t - H₂ (t - 1) = p₂ t * d₂) ∧
      (∀ t, p₁ t / p₂ t = e) ∧ ∀ t, p₁ t / p₁ (t + 1) < R := by
  obtain ⟨D, hD⟩ : ∃ D, D = d₁ + d₂ := ⟨_, rfl⟩
  have hA0 : 0 < A := by linarith
  have hAD : 0 < A - D := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = A / (A - D) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hA0 hAD
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hAD]; linarith
  have hρA : (A - D) * ρ = A := by rw [hρ]; field_simp
  obtain ⟨π, hπ⟩ : ∃ π, π = (H₁₀ + e * H₂₀) / A := ⟨_, rfl⟩
  have hπ0 : 0 < π := by rw [hπ]; positivity
  have hH : H₁₀ + e * H₂₀ = π * A := by rw [hπ]; field_simp
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun t => ∑ s ∈ Finset.range t, ρ ^ (s + 1) := ⟨_, rfl⟩
  have hS0 : ∀ t, 0 ≤ S t := fun t => by
    rw [hS]; exact Finset.sum_nonneg fun s _ => by positivity
  have hSs : ∀ k, S (k + 1) = S k + ρ ^ (k + 1) := fun k => by
    rw [hS]; exact Finset.sum_range_succ _ _
  have hSz : S 0 = 0 := by rw [hS]; exact Finset.sum_range_zero _
  -- `A + D·S(t) = Aρᵗ`
  have hgeo : ∀ t : ℕ, A + D * S t = A * ρ ^ t := by
    intro t
    induction t with
    | zero => rw [hSz]; ring
    | succ t ih =>
      rw [hSs, mul_add, ← add_assoc, ih]
      linear_combination (-(ρ ^ t)) * hρA
  refine ⟨fun t => π * ρ ^ t, fun t => π * ρ ^ t / e, fun t => H₁₀ + d₁ * (π * S t),
    fun t => H₂₀ + d₂ * (π * S t) / e, fun t _ => ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩,
    by beta_reduce; rw [hSz]; ring, by beta_reduce; rw [hSz]; ring,
    fun t ht => ⟨?_, ?_⟩, fun t => by field_simp, fun t => ?_⟩
  · have := hS0 t; beta_reduce; positivity
  · have := hS0 t; beta_reduce; positivity
  · have hp : 0 < π * ρ ^ t := by positivity
    have e2 : (H₂₀ + d₂ * (π * S t) / e) / (π * ρ ^ t / e) =
        (e * H₂₀ + d₂ * (π * S t)) / (π * ρ ^ t) := by field_simp
    rw [e2, ← add_div, div_eq_iff hp.ne']
    linear_combination hH + π * hgeo t - π * S t * hD
  · beta_reduce; rw [pow_succ]; field_simp
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel, hSs]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel, hSs]; ring
  · have : π * ρ ^ t / (π * ρ ^ (t + 1)) = 1 / ρ := by rw [pow_succ]; field_simp
    rw [this]
    calc 1 / ρ ≤ 1 := by rw [div_le_one hρ0]; exact hρ1
      _ < R := hR

/-- **Exercise 9.6(d): the exchange rate is determinate** (LS, p. 370). Policy: `Hᵢ(t) = Hᵢ(1)`
and `Bᵢ(t) = Bᵢ(1) =: Bᵢ` for `t ≥ 1`; the budgets (1) are
`G₁ = B₁ + (H₁(1) − H₁(0))/p₁(1) + T₁` at `t = 1` and `G₁ + RB₁ = B₁ + T₁` at `t ≥ 2`. If
`R > 0` and `B₁ ≠ 0`, any two equilibria with this policy have the same price levels, hence the
same exchange rate; in each, `p₁(t) = (H₁(0) − H₁(1))/(RB₁)` for all `t ≥ 1`. -/
theorem exercise_9_6_d {A R G₁ T₁ B₁ H₁₀ H₁₁ H₂₁ : ℝ} {p₁ p₂ p₁' p₂' : ℕ → ℝ} (hA : 0 < A)
    (hR : 0 < R) (hB : B₁ ≠ 0) (hbud2 : G₁ + R * B₁ = B₁ + T₁)
    (he : lsEx96Currency A p₁ p₂ (fun _ => H₁₁) (fun _ => H₂₁))
    (hb1 : G₁ = B₁ + (H₁₁ - H₁₀) / p₁ 1 + T₁)
    (he' : lsEx96Currency A p₁' p₂' (fun _ => H₁₁) (fun _ => H₂₁))
    (hb1' : G₁ = B₁ + (H₁₁ - H₁₀) / p₁' 1 + T₁) :
    (∀ t ≥ 1, p₁ t = (H₁₀ - H₁₁) / (R * B₁)) ∧ ∀ t ≥ 1, p₁ t = p₁' t ∧ p₂ t = p₂' t := by
  -- with constant stocks and equal returns, prices are constant
  have hconst : ∀ (q₁ q₂ : ℕ → ℝ), lsEx96Currency A q₁ q₂ (fun _ => H₁₁) (fun _ => H₂₁) →
      ∀ t ≥ 1, q₁ t = q₁ 1 ∧ q₂ t = q₂ 1 := by
    intro q₁ q₂ hq t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      obtain ⟨a1, a2, -, -, m1, r1⟩ := hq (k + 1) (by omega)
      obtain ⟨b1, b2, -, -, m2, -⟩ := hq (k + 1 + 1) (by omega)
      obtain ⟨i1, i2⟩ := ih (by omega)
      -- `q₂(k+2) = q₂(k+1)·q₁(k+2)/q₁(k+1)`, so the market at `k + 2` is the one at `k + 1`
      -- scaled by `q₁(k+1)/q₁(k+2)`
      have hr : q₂ (k + 1 + 1) = q₂ (k + 1) * (q₁ (k + 1 + 1) / q₁ (k + 1)) := by
        rw [div_eq_div_iff b1.ne' b2.ne'] at r1; field_simp; linarith
      have hscale : H₁₁ / q₁ (k + 1 + 1) + H₂₁ / q₂ (k + 1 + 1) =
          (H₁₁ / q₁ (k + 1) + H₂₁ / q₂ (k + 1)) * (q₁ (k + 1) / q₁ (k + 1 + 1)) := by
        rw [hr]; field_simp
      rw [m1, m2] at hscale
      have h1 : q₁ (k + 1 + 1) = q₁ (k + 1) := by
        have : q₁ (k + 1) / q₁ (k + 1 + 1) = 1 := by
          have := mul_left_cancel₀ hA.ne' (hscale.symm.trans (mul_one A).symm)
          exact this
        rw [div_eq_one_iff_eq b1.ne'] at this; exact this.symm
      refine ⟨h1.trans i1, ?_⟩
      rw [hr, h1, div_self a1.ne', mul_one, i2]
  have hGT : G₁ - T₁ = B₁ - R * B₁ := by linarith
  have hRB : R * B₁ ≠ 0 := mul_ne_zero hR.ne' hB
  have hp1 : ∀ (q₁ : ℕ → ℝ), 0 < q₁ 1 → G₁ = B₁ + (H₁₁ - H₁₀) / q₁ 1 + T₁ →
      q₁ 1 = (H₁₀ - H₁₁) / (R * B₁) := by
    intro q₁ hq h
    have : (H₁₁ - H₁₀) / q₁ 1 = -(R * B₁) := by linarith
    rw [eq_div_iff hRB]
    field_simp at this
    linarith
  have c := hconst p₁ p₂ he
  have c' := hconst p₁' p₂' he'
  have e1 := hp1 p₁ (he 1 le_rfl).1 hb1
  have e1' := hp1 p₁' (he' 1 le_rfl).1 hb1'
  refine ⟨fun t ht => (c t ht).1.trans e1, fun t ht => ⟨?_, ?_⟩⟩
  · rw [(c t ht).1, (c' t ht).1, e1, e1']
  · rw [(c t ht).2, (c' t ht).2]
    obtain ⟨-, a2, -, h2, m, -⟩ := he 1 le_rfl
    obtain ⟨-, b2, -, -, m', -⟩ := he' 1 le_rfl
    have hsame : H₂₁ / p₂ 1 = H₂₁ / p₂' 1 := by
      have : p₁ 1 = p₁' 1 := e1.trans e1'.symm
      simp only at m m'
      rw [this] at m
      linarith
    rw [div_eq_div_iff a2.ne' b2.ne'] at hsame
    exact (mul_left_cancel₀ h2.ne' (by linarith : H₂₁ * p₂ 1 = H₂₁ * p₂' 1))

/-- **Exercise 9.6(d) without debt: indeterminacy** (LS, p. 370; correction). If
`B₁(1) = B₂(1) = 0` the budgets force `Gᵢ = Tᵢ` and `Hᵢ(t) = Hᵢ(0)`; then for every `e > 0` there
is an equilibrium with constant money stocks and exchange rate `e`. -/
theorem exercise_9_6_d_zero_debt {A H₁₀ H₂₀ R e : ℝ} (hA : 0 < A) (hH₁ : 0 < H₁₀)
    (hH₂ : 0 < H₂₀) (hR : 1 < R) (he : 0 < e) :
    ∃ p₁ p₂ : ℕ → ℝ, lsEx96Currency A p₁ p₂ (fun _ => H₁₀) (fun _ => H₂₀) ∧
      ∀ t, p₁ t / p₂ t = e := by
  obtain ⟨p₁, p₂, H₁, H₂, hc, h10, h20, hb, he', -⟩ :=
    exercise_9_6_c (A := A) le_rfl le_rfl (by simpa using hA) hH₁ hH₂ hR he
  have hH : ∀ t, H₁ t = H₁₀ ∧ H₂ t = H₂₀ := by
    intro t
    induction t with
    | zero => exact ⟨h10, h20⟩
    | succ t ih =>
      have := hb (t + 1) (by omega)
      simp only [mul_zero, Nat.add_sub_cancel] at this
      exact ⟨by linarith [ih.1, this.1], by linarith [ih.2, this.2]⟩
  refine ⟨p₁, p₂, fun t ht => ?_, he'⟩
  have := hc t ht
  rw [(hH t).1, (hH t).2] at this
  exact this

/-- **Exercise 9.6(e): counterexample to determinacy** (LS, p. 370; correction). Policy as printed:
country 1 fixes real seigniorage `s₁ = (H₁(t) − H₁(t−1))/p₁(t)` for `t ≥ 2` and `G₁`; country 2
fixes `B₂(t) = B₂(1)` (here `0`) and `G₂`; taxes (and country 1's debt, here `0`) adjust. For
`0 < s₁ < A/2` and every `e > 0` there is an equilibrium with exchange rate `e`: real balances
`2s₁` and `A − 2s₁`, prices `pᵢ(t) ∝ 2ᵗ`, and taxes read off the budgets (1). -/
theorem exercise_9_6_e_counterexample {A s₁ G₁ G₂ R H₁₀ H₂₀ e : ℝ} (hs : 0 < s₁)
    (hsA : s₁ < A / 2) (he : 0 < e) :
    ∃ p₁ p₂ H₁ H₂ T₁ T₂ : ℕ → ℝ, lsEx96Currency A p₁ p₂ H₁ H₂ ∧ H₁ 0 = H₁₀ ∧ H₂ 0 = H₂₀ ∧
      (∀ t ≥ 2, (H₁ t - H₁ (t - 1)) / p₁ t = s₁) ∧
      (∀ t ≥ 1, G₁ + R * 0 = 0 + (H₁ t - H₁ (t - 1)) / p₁ t + T₁ t ∧
        G₂ + R * 0 = 0 + (H₂ t - H₂ (t - 1)) / p₂ t + T₂ t) ∧
      (∀ t, p₁ t / p₂ t = e) ∧ ∀ t, p₁ t / p₁ (t + 1) = 1 / 2 := by
  set p₁ : ℕ → ℝ := fun t => 2 ^ t with hp₁
  set p₂ : ℕ → ℝ := fun t => 2 ^ t / e with hp₂
  set H₁ : ℕ → ℝ := fun t => if t = 0 then H₁₀ else 2 * s₁ * p₁ t with hH₁
  set H₂ : ℕ → ℝ := fun t => if t = 0 then H₂₀ else (A - 2 * s₁) * p₂ t with hH₂
  refine ⟨p₁, p₂, H₁, H₂, fun t => G₁ - (H₁ t - H₁ (t - 1)) / p₁ t,
    fun t => G₂ - (H₂ t - H₂ (t - 1)) / p₂ t, fun t ht => ?_, by simp [hH₁], by simp [hH₂],
    fun t ht => ?_, fun t _ => ⟨by ring, by ring⟩, fun t => ?_, fun t => ?_⟩
  · have ht0 : t ≠ 0 := by omega
    have hA2 : 0 < A - 2 * s₁ := by linarith
    simp only [hH₁, hH₂, hp₁, hp₂, ht0, ↓reduceIte]
    refine ⟨by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
    · field_simp; ring
    · rw [pow_succ]; field_simp
  · have ht0 : t ≠ 0 := by omega
    have ht1 : t - 1 ≠ 0 := by omega
    simp only [hH₁, hp₁, ht0, ht1, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring
  · simp only [hp₁, hp₂]; field_simp
  · simp only [hp₁, pow_succ]; field_simp

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 9.7 (credit controls) and 9.8 (inside money and real bills)

LS, Exercises 9.7–9.8, pp. 370–373. Log utility throughout; quantities per head.

**Exercise 9.7.** Half of each generation is endowed with `(y, 0)` (lenders), half with `(0, y)`
(borrowers); currency `H` per head. This is Exercise 9.2's economy with `w₁ = w₂ = y`
(`lsEx92Equilibrium`).
* (a)–(b) Without valued currency the loan market clears at `R = 1` and everybody consumes
  `(y/2, y/2)` (`exercise_9_7_b`); the initial old consume nothing.
* (c)–(d) There is **no** equilibrium with valued currency (`exercise_9_7_d`): the equilibrium
  condition is `pₜ = 4H/y + p_{t+1}` (`ls_ex97_step`), whose positive solutions would fall by
  `4H/y` each period (`ls_ex_947_none`).
* (e) Under the borrowing limit `l(1 + r) ≥ −y/4` the borrower borrows `y/(4R)` whatever
  `R > 0` (`ls_ex97_borrow`); without valued currency `R = 1/2`, lenders consume `(y/2, y/4)`,
  borrowers `(y/2, 3y/4)` (`exercise_9_7_e`).
* (f) With the limit there is a quantity-theory equilibrium `p = qH`, `q = 8/y`, return on
  currency and loans `1`; lenders consume `(y/2, y/2)`, borrowers `(y/4, 3y/4)`, the initial old
  `y/8` (`exercise_9_7_f`); it is the only constant-price equilibrium.
* (g) Lenders are indifferent between economies b and f, borrowers strictly prefer b, the initial
  old strictly prefer f (`exercise_9_7_g`).

**Exercise 9.8.** `N₁` agents `(y, 0)`, `N₂` agents `(0, Y)`, currency `H₀`.
* (a) Without valued currency `1 + r = N₂Y/(N₁y)` (`exercise_9_8_a`).
* (b) If `1 + r > 1` (`N₂Y > N₁y`) no constant price level `p = qH₀` is an equilibrium
  (`exercise_9_8_b`).
* (c) If `N₂Y < N₁y`, `p = qH₀` with `q = 2/(N₁y − N₂Y)` is one (`exercise_9_8_c`); it is not
  Pareto superior: the borrowers `(0, Y)` are strictly worse off than at `R = N₂Y/(N₁y)`
  (`exercise_9_8_c_pareto`).
* (d)(i) Government purchases of `L_g` loans financed by inside money `M_I(t) = L_gp(t)` leave the
  stationary price level at `p̄ = qH₀`, and the inside money stock is self-financing at `R = 1`
  (`exercise_9_8_d`). Parts (d)(ii)–(iii) ask for explanations (not formalised; see the real bills
  irrelevance theorem `ls_real_bills_irrelevance` of §9.8).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **Exercise 9.7(a)–(b): the equilibrium without valued currency** (LS, p. 371). Per head the
loan market `½(y/2) + ½(−y/(2R)) = 0` clears iff `R = 1`; lenders consume `(y − y/2, R·y/2)` and
borrowers `(y/(2R), y − y/2)`, i.e. everybody `(y/2, y/2)`. -/
theorem exercise_9_7_b {y R : ℝ} (hy : 0 < y) (hR : 0 < R) :
    ((1 / 2 : ℝ) * (y / 2) + 1 / 2 * (-(y / (2 * R))) = 0 ↔ R = 1) ∧
      (R = 1 → y - y / 2 = y / 2 ∧ R * (y / 2) = y / 2 ∧ y / (2 * R) = y / 2) := by
  refine ⟨?_, fun h => by subst h; refine ⟨by ring, by ring, by ring⟩⟩
  rw [(exercise_9_2_b hy hy hR).1, div_self hy.ne']

/-- LS, Exercise 9.7(c), p. 371: in an equilibrium of the lender–borrower economy with endowments
`(w₁, 0)`, `(0, w₂)` (`w₁, w₂ > 0`) and currency `M > 0`, prices solve
`pₜ = 2(2M)/w₁ + (w₂/w₁)p_{t+1}`. -/
theorem ls_ex97_step {w₁ w₂ M : ℝ} {p sA sB : ℕ → ℝ} (hw₁ : 0 < w₁)
    (he : lsEx92Equilibrium w₁ w₂ M p sA sB) :
    ∀ t ≥ 1, p t = 2 * (2 * M) / w₁ + w₂ / w₁ * p (t + 1) := by
  obtain ⟨hp, h⟩ := he
  intro t ht
  obtain ⟨hA, hB, hm⟩ := h t ht
  have hpt := hp t ht
  have hpt1 := hp (t + 1) (by omega)
  have hR : 0 < p t / p (t + 1) := div_pos hpt hpt1
  have eA := ((exercise_9_2_a (w₂ := w₂) hR).1 hA.1 hA.2.1).1 hA
  have eB := ((exercise_9_2_a (w₁ := w₁) hR).2 hB.1 hB.2.1).1 hB
  rw [eA, eB] at hm
  rw [← eq_9_4_7 hw₁ hpt]
  field_simp at hm ⊢
  linarith

/-- **Exercise 9.7(d): no equilibrium with valued currency** (LS, p. 371). For `y, H > 0` the
economy with lenders `(y, 0)` and borrowers `(0, y)` has no equilibrium with valued currency. -/
theorem exercise_9_7_d {y H : ℝ} (hy : 0 < y) (hH : 0 < H) :
    ¬ ∃ p sA sB, lsEx92Equilibrium y y H p sA sB := by
  rintro ⟨p, sA, sB, he⟩
  exact ls_ex_947_none (M := 2 * H) (by positivity) hy le_rfl he.1 (ls_ex97_step hy he)

/-- LS, Exercise 9.7(e), p. 371: a borrower `(0, y)` facing the limit `R·s ≥ −y/4` on repayments
optimally saves `s < 0` (borrows `−s`). -/
def lsEx97BorrowOpt (R y s : ℝ) : Prop :=
  0 < 0 - s ∧ 0 < y + R * s ∧ -(y / 4) ≤ R * s ∧
    ∀ s', 0 < 0 - s' → 0 < y + R * s' → -(y / 4) ≤ R * s' →
      Real.log (0 - s') + Real.log (y + R * s') ≤ Real.log (0 - s) + Real.log (y + R * s)

/-- **Exercise 9.7(e): the borrowing limit binds** (LS, p. 371). For `R, y > 0` the constrained
borrower's optimum is `s = −y/(4R)`: he repays exactly `y/4` (unconstrained he would repay `y/2`)
and consumes `(y/(4R), 3y/4)`. -/
theorem ls_ex97_borrow {R y s : ℝ} (hR : 0 < R) (hy : 0 < y) :
    lsEx97BorrowOpt R y s ↔ s = -(y / (4 * R)) := by
  -- with repayment `x = −Rs ∈ (0, y/4]`, utility is `log(x(y − x)) − log R`
  have hU : ∀ s', 0 < 0 - s' → 0 < y + R * s' →
      Real.log (0 - s') + Real.log (y + R * s') =
        Real.log ((-(R * s')) * (y + R * s')) - Real.log R := by
    intro s' h1 h2
    have : 0 - s' = (-(R * s')) / R := by field_simp; ring
    rw [this, Real.log_div (by nlinarith) hR.ne', Real.log_mul (by nlinarith) h2.ne']
    ring
  have key : ∀ x, 0 < x → x ≤ y / 4 → x * (y - x) ≤ y / 4 * (3 * y / 4) := by
    intro x hx hx4; nlinarith
  have hstar : 0 < 0 - -(y / (4 * R)) ∧ 0 < y + R * -(y / (4 * R)) ∧
      -(y / 4) ≤ R * -(y / (4 * R)) := by
    refine ⟨by have : 0 < y / (4 * R) := by positivity
               linarith, ?_, ?_⟩
    · have : R * -(y / (4 * R)) = -(y / 4) := by field_simp
      rw [this]; linarith
    · have : R * -(y / (4 * R)) = -(y / 4) := by field_simp
      rw [this]
  have e4 : R * -(y / (4 * R)) = -(y / 4) := by field_simp
  constructor
  · rintro ⟨h1, h2, h3, h⟩
    have h4 := h _ hstar.1 hstar.2.1 hstar.2.2
    rw [hU _ h1 h2, hU _ hstar.1 hstar.2.1, e4] at h4
    have h5 : Real.log ((-(-(y / 4))) * (y + -(y / 4))) ≤ Real.log ((-(R * s)) * (y + R * s)) :=
      by linarith
    have hx : 0 < -(R * s) := by nlinarith
    rw [Real.log_le_log_iff (by nlinarith) (mul_pos hx h2)] at h5
    have h6 := key (-(R * s)) hx (by linarith)
    -- equality forces `x = y/4`
    have h7 : (y / 4 - -(R * s)) * (3 * y / 4 - -(R * s)) = 0 := by nlinarith
    rcases mul_eq_zero.1 h7 with h8 | h8
    · rw [eq_neg_iff_add_eq_zero]; field_simp; nlinarith
    · nlinarith
  · intro hs
    subst hs
    refine ⟨hstar.1, hstar.2.1, hstar.2.2, fun s' h1 h2 h3 => ?_⟩
    rw [hU _ h1 h2, hU _ hstar.1 hstar.2.1, e4]
    have hx : 0 < -(R * s') := by nlinarith
    have hk := key (-(R * s')) hx (by linarith)
    rw [show y - -(R * s') = y + R * s' by ring] at hk
    have := Real.log_le_log (mul_pos hx h2) hk
    have e : -(-(y / 4)) * (y + -(y / 4)) = y / 4 * (3 * y / 4) := by ring
    rw [e]
    linarith

/-- **Exercise 9.7(e): the equilibrium without valued currency under the limit** (LS, p. 371).
Lenders save `y/2`, borrowers `−y/(4R)`; the loan market `½(y/2) + ½(−y/(4R)) = 0` clears iff
`R = 1/2`. Then lenders consume `(y/2, Ry/2) = (y/2, y/4)` and borrowers
`(y/(4R), 3y/4) = (y/2, 3y/4)`. -/
theorem exercise_9_7_e {y R : ℝ} (hy : 0 < y) (hR : 0 < R) :
    ((1 / 2 : ℝ) * (y / 2) + 1 / 2 * (-(y / (4 * R))) = 0 ↔ R = 1 / 2) ∧
      (R = 1 / 2 → R * (y / 2) = y / 4 ∧ y / (4 * R) = y / 2 ∧
        y + R * -(y / (4 * R)) = 3 * y / 4) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · field_simp at h
    rcases mul_eq_zero.1 (by linarith : y * (4 * R - 2) = 0) with h0 | h0 <;> linarith
  · subst h; field_simp; ring
  · subst h; refine ⟨by ring, by field_simp; ring, by field_simp; ring⟩

/-- LS, Exercise 9.7(f), p. 371: an equilibrium with valued currency under the borrowing limit:
positive prices; lenders' optimal saving `sA`, borrowers' constrained optimum `sB` at
`Rₜ = pₜ/p_{t+1}`; per-head saving equals real balances `H/pₜ`. -/
def lsEx97Equilibrium (y H : ℝ) (p sA sB : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 < p t) ∧ ∀ t ≥ 1,
    lsSaveOpt Real.log (p t / p (t + 1)) y 0 (sA t) ∧ lsEx97BorrowOpt (p t / p (t + 1)) y (sB t) ∧
      (sA t + sB t) / 2 = H / p t

/-- **Exercise 9.7(f): the quantity-theory equilibrium** (LS, p. 371). For `y, H > 0` the constant
price level `p = qH`, `q = 8/y`, with savings `y/2` and `−y/4`, is an equilibrium; return on
currency and loans `1`; lenders consume `(y/2, y/2)`, borrowers `(y/4, 3y/4)`, the initial old
`H/p = y/8`. Every constant-price equilibrium has `p = 8H/y`. -/
theorem exercise_9_7_f {y H : ℝ} (hy : 0 < y) (hH : 0 < H) :
    lsEx97Equilibrium y H (fun _ => 8 / y * H) (fun _ => y / 2) (fun _ => -(y / 4)) ∧
      H / (8 / y * H) = y / 8 ∧
      ∀ p : ℝ, (∃ sA sB, lsEx97Equilibrium y H (fun _ => p) sA sB) → p = 8 / y * H := by
  have hp : 0 < 8 / y * H := by positivity
  refine ⟨⟨fun _ _ => hp, fun t _ => ⟨?_, ?_, ?_⟩⟩, by field_simp, ?_⟩
  · rw [div_self hp.ne']
    exact ((exercise_9_2_a (w₂ := y) one_pos).1 (by linarith) (by linarith)).2 rfl
  · rw [div_self hp.ne', ls_ex97_borrow one_pos hy]; ring
  · field_simp; ring
  · rintro p ⟨sA, sB, hpos, h⟩
    obtain ⟨hA, hB, hm⟩ := h 1 le_rfl
    have hp1 := hpos 1 le_rfl
    simp only at hA hB hm hp1
    rw [div_self hp1.ne'] at hA hB
    have eA := ((exercise_9_2_a (w₂ := y) one_pos).1 hA.1 hA.2.1).1 hA
    have eB := (ls_ex97_borrow one_pos hy).1 hB
    rw [eA, eB] at hm
    field_simp at hm ⊢
    linarith

/-- **Exercise 9.7(g): welfare** (LS, p. 371). Lenders get `(y/2, y/2)` in both economies b and f;
borrowers get `(y/2, y/2)` in b and `(y/4, 3y/4)` in f, strictly worse; the initial old get `0` in
b and `y/8 > 0` in f. -/
theorem exercise_9_7_g {y : ℝ} (hy : 0 < y) :
    Real.log (y / 4) + Real.log (3 * y / 4) < Real.log (y / 2) + Real.log (y / 2) ∧
      (0 : ℝ) < y / 8 := by
  refine ⟨?_, by positivity⟩
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity)
    (by positivity)]
  exact Real.log_lt_log (by positivity) (by nlinarith)

/-- **Exercise 9.8(a)** (LS, p. 372). Without valued currency the loan market
`N₁(y/2) + N₂(−Y/(2R)) = 0` clears iff `1 + r = R = N₂Y/(N₁y)`. -/
theorem exercise_9_8_a {N₁ N₂ y Y R : ℝ} (hN₁ : 0 < N₁) (hy : 0 < y) (hR : 0 < R) :
    N₁ * (y / 2) + N₂ * (-(Y / (2 * R))) = 0 ↔ R = N₂ * Y / (N₁ * y) :=
  ls_het_nonmonetary_log hN₁ hy hR

/-- **Exercise 9.8(b): no quantity-theory equilibrium when `1 + r > 1`** (LS, p. 372). A constant
price level gives return `1`, where the optimal savings are `y/2` and `−Y/2`; if `N₂Y > N₁y` the
aggregate saving `N₁y/2 − N₂Y/2` is negative and cannot equal real balances `H₀/p > 0`. -/
theorem exercise_9_8_b {N₁ N₂ y Y H₀ p s₁ s₂ : ℝ} (hH : 0 < H₀)
    (hp : 0 < p) (hr : N₁ * y < N₂ * Y) (h₁ : lsSaveOpt Real.log 1 y 0 s₁)
    (h₂ : lsSaveOpt Real.log 1 0 Y s₂) : N₁ * s₁ + N₂ * s₂ ≠ H₀ / p := by
  have e1 := ((exercise_9_2_a (w₂ := Y) one_pos).1 h₁.1 h₁.2.1).1 h₁
  have e2 := ((exercise_9_2_a (w₁ := y) one_pos).2 h₂.1 h₂.2.1).1 h₂
  rw [e1, e2]
  have : 0 < H₀ / p := div_pos hH hp
  intro h
  nlinarith

/-- **Exercise 9.8(c): the quantity-theory equilibrium** (LS, p. 372). If `N₂Y < N₁y` the constant
price level `p = qH₀`, `q = 2/(N₁y − N₂Y)`, clears the market at return `1`:
`N₁(y/2) + N₂(−Y/2) = H₀/p`; it is the only constant price level that does. -/
theorem exercise_9_8_c {N₁ N₂ y Y H₀ : ℝ} (hH : 0 < H₀) (hr : N₂ * Y < N₁ * y) :
    N₁ * (y / 2) + N₂ * (-(Y / 2)) = H₀ / (2 / (N₁ * y - N₂ * Y) * H₀) ∧
      ∀ p, 0 < p → N₁ * (y / 2) + N₂ * (-(Y / 2)) = H₀ / p → p = 2 / (N₁ * y - N₂ * Y) * H₀ := by
  have hd : 0 < N₁ * y - N₂ * Y := by linarith
  refine ⟨by field_simp; ring, fun p hp h => ?_⟩
  field_simp at h ⊢
  linarith

/-- **Exercise 9.8(c): not Pareto superior** (LS, p. 372). A borrower `(0, Y)` consumes
`(Y/(2R), Y/2)`; for `0 < R < 1` (the nonmonetary `1 + r < 1`) he is strictly better off than at
the monetary return `1`. -/
theorem exercise_9_8_c_pareto {Y R : ℝ} (hY : 0 < Y) (hR : 0 < R) (hR1 : R < 1) :
    Real.log (Y / (2 * 1)) + Real.log (Y / 2) < Real.log (Y / (2 * R)) + Real.log (Y / 2) := by
  have := Real.log_lt_log (by positivity)
    (div_lt_div_of_pos_left hY (by positivity) (by linarith : 2 * R < 2 * 1))
  linarith

/-- **Exercise 9.8(d)(i): inside money is not inflationary** (LS, p. 372). The government holds
`L_g` of private loans and issues inside money `M_I = L_gp`. At a constant price level (return
`1`) the private sector's net saving must equal its net holdings of government paper,
`S = (H₀ + M_I)/p − L_g`; this is `S = H₀/p`, so the price level of part (c) is unchanged; and the
government budget `M_I(t) − M_I(t−1) = p(L_g − 1·L_g)` holds with `M_I` constant. -/
theorem exercise_9_8_d {S H₀ Lg p : ℝ} (hp : 0 < p) :
    (S = (H₀ + Lg * p) / p - Lg ↔ S = H₀ / p) ∧ Lg * p - Lg * p = p * (Lg - 1 * Lg) := by
  refine ⟨?_, by ring⟩
  have : (H₀ + Lg * p) / p - Lg = H₀ / p := by field_simp; ring
  rw [this]

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 9.9 (social security and the price level) and 9.10 (seigniorage)

LS, Exercises 9.9–9.10, pp. 373–375. Log utility.

**Exercise 9.9.** Each young agent is endowed with `(y, 0)`; currency `m` per young agent (the
book's `H/N`).
* (a) Economy I has exactly one equilibrium with valued currency: `νₜ = y/(2m)`, i.e.
  `p = 2m/y` (`exercise_9_9_a`), since the young save `y/2` whatever the return
  (`ls_ex99_saving`).
* (b) With social security `τ ∈ (0, y)` the effective endowment is `(y − τ, τ)`; an equilibrium
  with valued currency exists iff `τ < y/2` (`exercise_9_9_b`).
* (c) It is not unique: the equilibria are `pₜ = 2m/(y − 2τ) + c((y − τ)/τ)ᵗ`, `c ≥ 0`
  (`exercise_9_9_c`).
* (d) The stationary one is unique, `p = 2m/(y − 2τ)`, and the price level rises (the value of
  currency falls) with the size `τ` of the system (`exercise_9_9_d`).

**Exercise 9.10.** `N₁` lenders `(α, 0)`, `N₂` borrowers `(0, β)`; write `a = N₁α`, `b = N₂β`,
`b < a`. Money grows as `H(t) = zH(t−1)`, `z ≥ 1`, and finances `Gₜ = (H(t) − H(t−1))/p(t)`.
* (a) Without valued currency `R = b/a < 1` (`exercise_9_10_a`).
* (b) That equilibrium is not Pareto optimal: a transfer `δ = α(1 − R)/4` from every young lender
  to the old lenders (the initial old receive the first one) makes every lender generation and
  the initial old strictly better off, the borrowers unaffected (`exercise_9_10_b`).
* (c) If `1/z > b/a` there is a continuum: `p(t) = zᵗ(P* + c(a/(bz))ᵗ)`, `c ≥ 0`
  (`exercise_9_10_c`).
* (d) The stationary one is the quantity theory `p(t) = qH(t)`, `q = 2/(a − bz)`, with return
  `1/z` on currency and loans (`exercise_9_10_d`).
* (e) If `1/z ≤ b/a` there is no equilibrium with valued currency (`exercise_9_10_e`).
* (f) Stationary seigniorage `G(z) = (1 − 1/z)(a − bz)/2` is a Laffer curve in `1/z`, maximised
  exactly at `z* = √a/√b`, which lies strictly between `1` and the largest admissible value
  `a/b` (`exercise_9_10_f`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **The saving of a young agent `(y, 0)`** (LS, Exercise 9.9). With log utility, values of
currency `ν₁, ν₂ > 0` and `m > 0`, holding `m` is optimal iff real balances are `ν₁m = y/2`,
whatever the return. -/
theorem ls_ex99_saving {y ν₁ ν₂ m : ℝ} (hy : 0 < y) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hm : 0 < m) :
    lsMoneyOpt Real.log ν₁ ν₂ y 0 m ↔ ν₁ * m = y / 2 := by
  have hU : ∀ m', 0 < y - ν₁ * m' → 0 < 0 + ν₂ * m' →
      Real.log (y - ν₁ * m') + Real.log (0 + ν₂ * m') =
        Real.log ((y - ν₁ * m') * (ν₁ * m')) + Real.log (ν₂ / ν₁) := by
    intro m' h1 h2
    have hm' : 0 < m' := by nlinarith
    rw [zero_add, Real.log_mul h1.ne' (by positivity), Real.log_div hν₂.ne' hν₁.ne',
      Real.log_mul hν₂.ne' hm'.ne', Real.log_mul hν₁.ne' hm'.ne']
    ring
  have amgm : ∀ x : ℝ, (y - x) * x ≤ y / 2 * (y / 2) := fun x => by
    nlinarith [sq_nonneg (x - y / 2)]
  have hstar : y - ν₁ * (y / 2 / ν₁) = y / 2 ∧ ν₁ * (y / 2 / ν₁) = y / 2 :=
    ⟨by field_simp; ring, by field_simp⟩
  constructor
  · rintro ⟨-, h1, h2, h⟩
    have h3 := h (y / 2 / ν₁) (by positivity) (by rw [hstar.1]; positivity)
      (by rw [zero_add]; positivity)
    rw [hU _ (by rw [hstar.1]; positivity) (by rw [zero_add]; positivity), hU m h1 h2,
      hstar.1, hstar.2] at h3
    have h4 : Real.log (y / 2 * (y / 2)) ≤ Real.log ((y - ν₁ * m) * (ν₁ * m)) := by linarith
    rw [Real.log_le_log_iff (by positivity) (mul_pos h1 (by positivity))] at h4
    nlinarith [sq_nonneg (ν₁ * m - y / 2)]
  · intro h
    refine ⟨hm.le, by rw [h]; linarith, by rw [zero_add]; positivity, fun m' _ h1 h2 => ?_⟩
    rw [hU m' h1 h2, hU m (by rw [h]; linarith) (by rw [zero_add]; positivity), h]
    have := Real.log_le_log (mul_pos h1 (by nlinarith)) (amgm (ν₁ * m'))
    rw [show y - y / 2 = y / 2 by ring]
    linarith

/-- **Exercise 9.9(a): economy I** (LS, p. 373). For `y, m > 0`, `ν` is an equilibrium with valued
currency (with the money-equilibrium allocation) iff `νₜ = y/(2m)` for all `t ≥ 1`: it exists and
is unique, with price level `p = 2m/y`. -/
theorem exercise_9_9_a {y m : ℝ} {ν : ℕ → ℝ} (hy : 0 < y) (hm : 0 < m) :
    (lsMoneyEquilibrium Real.log (fun _ => y) (fun _ => 0) m ν (fun i => y - ν i * m)
        (fun t => 0 + ν t * m) ∧ lsMonetary ν) ↔ ∀ t ≥ 1, ν t = y / (2 * m) := by
  have hν0 : 0 < y / (2 * m) := by positivity
  constructor
  · rintro ⟨⟨-, -, h⟩, hν⟩ t ht
    have := (ls_ex99_saving hy (hν t ht) (hν (t + 1) (by omega)) hm).1 (h t ht).1
    rw [eq_div_iff (by positivity)]
    linarith
  · intro h
    have hν : ∀ t ≥ 1, 0 < ν t := fun t ht => by rw [h t ht]; exact hν0
    refine ⟨⟨fun t ht => (hν t ht).le, rfl, fun i hi => ⟨?_, rfl, rfl⟩⟩, hν⟩
    refine (ls_ex99_saving hy (hν i hi) (hν (i + 1) (by omega)) hm).2 ?_
    rw [h i hi]; field_simp

/-- **Exercise 9.9(b)–(c): economy II** (LS, p. 373). With social security `τ ∈ (0, y)` and
`m > 0`, positive prices `p` are an equilibrium with valued currency iff
`pₜ = 2m/((y − τ)(1 − τ/(y − τ))) + c((y − τ)/τ)ᵗ` for some `c ≥ 0`, provided `τ < y/2`. -/
theorem exercise_9_9_c {y τ m : ℝ} {p : ℕ → ℝ} (hτ : 0 < τ) (hτ2 : τ < y / 2) (hm : 0 < m)
    (hp : ∀ t ≥ 1, 0 < p t) :
    lsMoneyEquilibrium Real.log (fun _ => y - τ) (fun _ => τ) m (fun t => (p t)⁻¹)
        (fun i => y - τ - (p i)⁻¹ * m) (fun t => τ + (p t)⁻¹ * m) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1,
        p t = 2 * m / ((y - τ) * (1 - τ / (y - τ))) + c * ((y - τ) / τ) ^ t := by
  rw [ls_log_monetary_iff hm (by linarith) hτ hp, ← eq_9_4_8 hm (by linarith) hτ]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

/-- **Exercise 9.9(b): existence iff `τ < y/2`** (LS, p. 373). For `τ ∈ (0, y)` and `m > 0`, an
equilibrium of economy II with valued currency exists iff `τ < y/2`. -/
theorem exercise_9_9_b {y τ m : ℝ} (hτ : 0 < τ) (hτy : τ < y) (hm : 0 < m) :
    (∃ p : ℕ → ℝ, (∀ t ≥ 1, 0 < p t) ∧
      lsMoneyEquilibrium Real.log (fun _ => y - τ) (fun _ => τ) m (fun t => (p t)⁻¹)
        (fun i => y - τ - (p i)⁻¹ * m) (fun t => τ + (p t)⁻¹ * m)) ↔ τ < y / 2 := by
  constructor
  · rintro ⟨p, hp, he⟩
    by_contra hge
    push Not at hge
    have hrec := (ls_log_monetary_iff hm (by linarith) hτ hp).1 he
    exact ls_ex_947_none hm (by linarith) (by linarith) hp hrec
  · intro hτ2
    have hpos : 0 < 2 * m / ((y - τ) * (1 - τ / (y - τ))) := by
      have : (y - τ) * (1 - τ / (y - τ)) = y - 2 * τ := by
        field_simp [(by linarith : y - τ ≠ 0)]; ring
      rw [this]; exact div_pos (by positivity) (by linarith)
    refine ⟨fun _ => 2 * m / ((y - τ) * (1 - τ / (y - τ))), fun _ _ => hpos, ?_⟩
    exact (exercise_9_9_c hτ hτ2 hm fun _ _ => hpos).2 ⟨0, le_rfl, fun t _ => by ring⟩

/-- **Exercise 9.9(d): the stationary equilibrium and the size of social security** (LS, p. 373).
For `0 < τ < y/2` the stationary price level is `2m/((y − τ)(1 − τ/(y − τ))) = 2m/(y − 2τ)`; it is
strictly increasing in `τ` on `[0, y/2)` (economy I is `τ = 0`). -/
theorem exercise_9_9_d {y τ τ' m : ℝ} (hm : 0 < m) (hτ : 0 ≤ τ) (hττ : τ < τ') (hτ2 : τ' < y / 2) :
    2 * m / ((y - τ') * (1 - τ' / (y - τ'))) = 2 * m / (y - 2 * τ') ∧
      2 * m / (y - 2 * τ) < 2 * m / (y - 2 * τ') := by
  refine ⟨?_, div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)⟩
  have : (y - τ') * (1 - τ' / (y - τ')) = y - 2 * τ' := by
    field_simp [(by linarith : y - τ' ≠ 0)]; ring
  rw [this]

/-- **Exercise 9.10(a)** (LS, p. 374). Without valued currency the gross interest rate is
`R = N₂β/(N₁α)`, below `1` by assumption. -/
theorem exercise_9_10_a {N₁ N₂ α β R : ℝ} (hN₁ : 0 < N₁) (hα : 0 < α) (hR : 0 < R)
    (hb : N₂ * β < N₁ * α) :
    (N₁ * (α / 2) + N₂ * (-(β / (2 * R))) = 0 ↔ R = N₂ * β / (N₁ * α)) ∧
      N₂ * β / (N₁ * α) < 1 :=
  ⟨ls_het_nonmonetary_log hN₁ hα hR, by rw [div_lt_one (by positivity)]; exact hb⟩

/-- **Exercise 9.10(b): the equilibrium without valued currency is not Pareto optimal** (LS,
p. 374). Lenders consume `(α/2, Rα/2)` with `R < 1`. Let every young lender hand
`δ = α(1 − R)/4 > 0` to the old lenders (the initial old receive the first transfer): each
period's resources are unchanged, borrowers are unaffected, the initial old gain `δ`, and every
lender generation is strictly better off. -/
theorem exercise_9_10_b {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (hR1 : R < 1) :
    0 < α * (1 - R) / 4 ∧ 0 < α / 2 - α * (1 - R) / 4 ∧
      (α / 2 - α * (1 - R) / 4) + (R * (α / 2) + α * (1 - R) / 4) = α / 2 + R * (α / 2) ∧
      Real.log (α / 2) + Real.log (R * (α / 2)) <
        Real.log (α / 2 - α * (1 - R) / 4) + Real.log (R * (α / 2) + α * (1 - R) / 4) := by
  have hδ : 0 < α * (1 - R) / 4 := by have : 0 < 1 - R := by linarith
                                      positivity
  refine ⟨hδ, by nlinarith, by ring, ?_⟩
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by nlinarith) (by positivity)]
  apply Real.log_lt_log (by positivity)
  -- `(α/2 − δ)(Rα/2 + δ) − (α/2)(Rα/2) = δ(α(1 − R)/2 − δ) = δ²`
  nlinarith [mul_pos hδ hδ]

/-- **Exercise 9.10(c): a continuum of equilibria** (LS, p. 374). With `H(t) = zᵗH₀`, `H₀ > 0`,
`z > 0`, and `0 < bz < a` (i.e. `1/z > b/a`), positive prices `p` clear the market,
`(a − b·p(t+1)/p(t))/2 = H(t)/p(t)`, at every `t ≥ 1` iff
`p(t)/zᵗ = 2H₀/(a(1 − bz/a)) + c(a/(bz))ᵗ` for some `c ≥ 0`. -/
theorem exercise_9_10_c {a b z H₀ : ℝ} {p : ℕ → ℝ} (hb : 0 < b) (hz : 0 < z) (hbz : b * z < a)
    (hH : 0 < H₀) (hp : ∀ t ≥ 1, 0 < p t) :
    (∀ t ≥ 1, (a - b * (p (t + 1) / p t)) / 2 = z ^ t * H₀ / p t) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1,
        p t / z ^ t = 2 * H₀ / (a * (1 - b * z / a)) + c * (a / (b * z)) ^ t := by
  have ha : 0 < a := (mul_pos hb hz).trans hbz
  rw [← eq_9_4_8 (p := fun t => p t / z ^ t) hH hbz (by positivity)]
  have step : ∀ t ≥ 1, ((a - b * (p (t + 1) / p t)) / 2 = z ^ t * H₀ / p t ↔
      p t / z ^ t = 2 * H₀ / a + b * z / a * (p (t + 1) / z ^ (t + 1))) := by
    intro t ht
    have hpt := hp t ht
    rw [← eq_9_4_7 ha (by positivity : 0 < p t / z ^ t)]
    have e1 : H₀ / (p t / z ^ t) = z ^ t * H₀ / p t := by field_simp
    have e2 : p (t + 1) / z ^ (t + 1) / (p t / z ^ t) * (b * z) = b * (p (t + 1) / p t) := by
      rw [pow_succ]; field_simp
    rw [e1, e2, eq_comm]
  constructor
  · intro h
    exact ⟨fun t ht => by have := hp t ht; positivity, fun t ht => (step t ht).1 (h t ht)⟩
  · rintro ⟨-, h⟩ t ht
    exact (step t ht).2 (h t ht)

/-- **Exercise 9.10(d): the quantity theory** (LS, p. 375). With `0 < bz < a`, the stationary
equilibrium `p(t) = qH(t)`, `q = 2/(a − bz)`, clears every market, its return on currency (and on
consumption loans) is `p(t)/p(t+1) = 1/z`, and it is the `c = 0` member of the continuum. -/
theorem exercise_9_10_d {a b z H₀ : ℝ} (hb : 0 < b) (hz : 0 < z) (hbz : b * z < a) (hH : 0 < H₀)
    (t : ℕ) :
    (a - b * (2 / (a - b * z) * (z ^ (t + 1) * H₀) / (2 / (a - b * z) * (z ^ t * H₀)))) / 2 =
        z ^ t * H₀ / (2 / (a - b * z) * (z ^ t * H₀)) ∧
      2 / (a - b * z) * (z ^ t * H₀) / (2 / (a - b * z) * (z ^ (t + 1) * H₀)) = 1 / z ∧
      2 / (a - b * z) * (z ^ t * H₀) / z ^ t = 2 * H₀ / (a * (1 - b * z / a)) + 0 := by
  have hd : 0 < a - b * z := by linarith
  have hzt : 0 < z ^ t := pow_pos hz t
  have ha : a ≠ 0 := ((mul_pos hb hz).trans hbz).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_succ]; field_simp
  · rw [pow_succ]; field_simp
  · rw [add_zero]
    have : a * (1 - b * z / a) = a - b * z := by field_simp
    rw [this]; field_simp

/-- **Exercise 9.10(e): no valued currency when `1/z ≤ b/a`** (LS, p. 375). If `0 < a ≤ bz`, no
positive price sequence clears the markets. -/
theorem exercise_9_10_e {a b z H₀ : ℝ} {p : ℕ → ℝ} (ha : 0 < a) (hz : 0 < z) (hbz : a ≤ b * z)
    (hH : 0 < H₀) (hp : ∀ t ≥ 1, 0 < p t)
    (h : ∀ t ≥ 1, (a - b * (p (t + 1) / p t)) / 2 = z ^ t * H₀ / p t) : False := by
  refine ls_ex_947_none (P := fun t => p t / z ^ t) hH ha hbz
    (fun t ht => by have := hp t ht; positivity) fun t ht => ?_
  have hpt := hp t ht
  rw [← eq_9_4_7 ha (by positivity : 0 < p t / z ^ t)]
  have e1 : H₀ / (p t / z ^ t) = z ^ t * H₀ / p t := by field_simp
  have e2 : p (t + 1) / z ^ (t + 1) / (p t / z ^ t) * (b * z) = b * (p (t + 1) / p t) := by
    rw [pow_succ]; field_simp
  rw [e1, e2]
  exact (h t ht).symm

/-- **Exercise 9.10(f): the seigniorage-maximising growth rate** (LS, p. 375). For `0 < b < a`,
stationary seigniorage `G(z) = (1 − 1/z)(a − bz)/2` satisfies `G(z) ≤ (√a − √b)²/2` for all
`z > 0`, with equality iff `z = √a/√b`; and `1 < √a/√b < a/b`: the maximiser is admissible and
strictly below the largest growth rate `a/b` compatible with valued currency. -/
theorem exercise_9_10_f {a b z : ℝ} (hb : 0 < b) (hab : b < a) (hz : 0 < z) :
    (1 - 1 / z) * ((a - b * z) / 2) ≤ (√a - √b) ^ 2 / 2 ∧
      ((1 - 1 / z) * ((a - b * z) / 2) = (√a - √b) ^ 2 / 2 ↔ z = √a / √b) ∧
      1 < √a / √b ∧ √a / √b < a / b := by
  have ha : 0 < a := hb.trans hab
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hlt : √b < √a := Real.sqrt_lt_sqrt hb.le hab
  have e : (1 - 1 / z) * ((a - b * z) / 2) = (a / 2 - b / (2 * (1 / z))) * (1 - 1 / z) := by
    field_simp
  obtain ⟨h1, h2⟩ := ls_laffer_max ha hb.le (one_div_pos.2 hz)
  rw [e]
  refine ⟨h1, h2.trans ?_, by rw [one_lt_div hsb]; exact hlt, ?_⟩
  · rw [one_div, inv_eq_iff_eq_inv, inv_div]
  · rw [div_lt_div_iff₀ hsb hb]
    have h3 : √a * √a = a := Real.mul_self_sqrt ha.le
    have h4 : √b * √b = b := Real.mul_self_sqrt hb.le
    nlinarith [mul_pos hsa hsb]

end LS.OverlappingGenerations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 9.11 (unpleasant monetarist arithmetic), 9.12 (Grandmont–Hall), 9.13 (BKW)

LS, Exercises 9.11–9.13, pp. 375–378.

**Exercise 9.11.** Demand for real balances `g(R)`, `R` the return on currency; Laffer curve
`h(R) = g(R)(1 − R)`, positive on `(R̲, 1)`, `≤ 0` for `R ≤ R̲` and `R ≥ 1`, increasing on
`[R̲, R_m]`, decreasing on `[R_m, 1]`, continuous; bonds pay `R₂ > 1`.
* A stationary equilibrium with `B(t) = B`, `M(t)p(t) = g(R)` satisfies
  `h(R) = D + B(R₂ − 1)` (`exercise_9_11_stationary`).
* (a) For `B = 0` and `0 < D < h(R_m)` there are exactly two stationary equilibria
  (`exercise_9_11_a`, from `ls_ex911_two`).
* (b) Every `0 < B < (h(R_m) − D)/(R₂ − 1)` also gives (two) stationary equilibria
  (`exercise_9_11_b`).
* (c) Among stationary equilibria on the side `R ≥ R_m` of the Laffer curve (the assumption on
  Laffer-curve effects), a lower `B` gives a higher return and a strictly lower inflation rate
  `1/R` (`exercise_9_11_c`).
* The hypotheses hold for `g(R) = R − ½`, `h(R) = (R − ½)(1 − R)`, `R̲ = ½`, `R_m = ¾`
  (`ls_ex911_instance`).

**Exercise 9.12.** With aggregate saving `f` strictly increasing, `f(1) > 0`, `p̄ = H(0)/f(1)` and
interest on currency, the unique equilibrium with valued currency has `1 + r(t) = 1`,
`p(t) = p̄`, `H(t) = H(0)` (`exercise_9_12`); log saving is an instance (`ls_ex912_instance`).

**Exercise 9.13.** Endowment `(w₁, w₂)`, `0 < w₂ < w₁`, log utility, purchases `g` per young
financed by money creation: §9.5 with `τ = 0`, `d = g`.
* (a)–(b) Stationary equilibria solve `f(R)(1 − R) = g`, `f(R) = w₁/2 − w₂/(2R) > 0`; for
  `0 < g < (√w₁ − √w₂)²/2` one exists (`exercise_9_13_b`).
* (c) Below the peak there is always a second one (`exercise_9_13_c`). **Correction**: at the
  peak `g = (√w₁ − √w₂)²/2` there is exactly one (`exercise_9_13_c_counterexample`).
* (d) Every young generation prefers the high-return stationary equilibrium
  (`exercise_9_13_d`).
* (e) With bonds paying `R`, minimum `F = s = f(R)` and `B = s`, the stationary forced-saving
  equilibrium exists whenever a monetary one does (`exercise_9_13_e`).
* (f) The utility-maximising scheme is `B* = F = (w₁ − w₂ + g)/2`,
  `1 + r₂ = (w₁ − w₂ − g)/(w₁ − w₂ + g)`, giving `c₁ = c₂ = (w₁ + w₂ − g)/2`; the minimum binds and
  agents prefer it to not saving (`exercise_9_13_f`, `exercise_9_13_f_participation`).
* (g) It maximises utility among all stationary allocations leaving `g` to the government
  (`exercise_9_13_g`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **Exercise 9.11: stationary equilibria** (LS, p. 375). If `M(t−1)p(t−1) = M(t)p(t) = g`,
`p(t) = Rp(t−1)`, and the budget (2) holds with `B(t) = B(t−1) = B`, then
`g(1 − R) = D + B(R₂ − 1)`. -/
theorem exercise_9_11_stationary {g R D B R₂ M₀ M₁ p₀ p₁ : ℝ} (hp : p₁ = R * p₀)
    (h₀ : M₀ * p₀ = g) (h₁ : M₁ * p₁ = g) (hbud : D = p₁ * (M₁ - M₀) + B - B * R₂) :
    g * (1 - R) = D + B * (R₂ - 1) := by
  have : p₁ * M₀ = R * g := by rw [hp, ← h₀]; ring
  rw [hbud]
  nlinarith

/-- **Two solutions on a hump-shaped Laffer curve** (LS, Exercise 9.11). Let `h` be continuous on
`[R̲, 1]`, `h ≤ 0` for `0 < R ≤ R̲` and `R ≥ 1`, strictly increasing on `[R̲, R_m]` and strictly
decreasing on `[R_m, 1]`. For `0 < K < h(R_m)`, `h(R) = K` has exactly two positive solutions
`R̲ < R₁ < R_m < R₂ < 1`. -/
theorem ls_ex911_two {h : ℝ → ℝ} {Rl Rm K : ℝ} (hRl : 0 < Rl) (hlm : Rl < Rm) (hm1 : Rm < 1)
    (hc : ContinuousOn h (Set.Icc Rl 1)) (hout : ∀ R, 0 < R → (R ≤ Rl ∨ 1 ≤ R) → h R ≤ 0)
    (hinc : StrictMonoOn h (Set.Icc Rl Rm)) (hdec : StrictAntiOn h (Set.Icc Rm 1))
    (hK : 0 < K) (hKm : K < h Rm) :
    ∃ R₁ R₂, Rl < R₁ ∧ R₁ < Rm ∧ Rm < R₂ ∧ R₂ < 1 ∧ h R₁ = K ∧ h R₂ = K ∧
      ∀ R, 0 < R → h R = K → R = R₁ ∨ R = R₂ := by
  have hl : h Rl ≤ 0 := hout Rl hRl (Or.inl le_rfl)
  have h1 : h 1 ≤ 0 := hout 1 one_pos (Or.inr le_rfl)
  obtain ⟨R₁, hR₁, e₁⟩ := intermediate_value_Icc hlm.le (hc.mono (Set.Icc_subset_Icc le_rfl
    hm1.le)) ⟨by linarith, hKm.le⟩
  obtain ⟨R₂, hR₂, e₂⟩ := intermediate_value_Icc' hm1.le (hc.mono (Set.Icc_subset_Icc hlm.le
    le_rfl)) ⟨by linarith, hKm.le⟩
  have a1 : Rl < R₁ := lt_of_le_of_ne hR₁.1 (by rintro rfl; linarith)
  have a2 : R₁ < Rm := lt_of_le_of_ne hR₁.2 (by rintro rfl; linarith)
  have a3 : Rm < R₂ := lt_of_le_of_ne hR₂.1 (by rintro rfl; linarith)
  have a4 : R₂ < 1 := lt_of_le_of_ne hR₂.2 (by rintro rfl; linarith)
  refine ⟨R₁, R₂, a1, a2, a3, a4, e₁, e₂, fun R hR hRK => ?_⟩
  have hin : Rl < R ∧ R < 1 := by
    by_contra hn
    rw [not_and_or, not_lt, not_lt] at hn
    have := hout R hR hn
    linarith
  rcases le_total R Rm with hle | hle
  · left
    exact hinc.injOn ⟨hin.1.le, hle⟩ ⟨a1.le, a2.le⟩ (hRK.trans e₁.symm)
  · right
    exact hdec.injOn ⟨hle, hin.2.le⟩ ⟨a3.le, a4.le⟩ (hRK.trans e₂.symm)

/-- **Exercise 9.11(a): two stationary equilibria with `B = 0`** (LS, p. 375). Under the Laffer
curve hypotheses and `0 < D < h(R_m)`, `h(R) = D` has exactly two positive solutions. -/
theorem exercise_9_11_a {h : ℝ → ℝ} {Rl Rm D : ℝ} (hRl : 0 < Rl) (hlm : Rl < Rm) (hm1 : Rm < 1)
    (hc : ContinuousOn h (Set.Icc Rl 1)) (hout : ∀ R, 0 < R → (R ≤ Rl ∨ 1 ≤ R) → h R ≤ 0)
    (hinc : StrictMonoOn h (Set.Icc Rl Rm)) (hdec : StrictAntiOn h (Set.Icc Rm 1))
    (hD : 0 < D) (hDm : D < h Rm) :
    ∃ R₁ R₂, R₁ < R₂ ∧ h R₁ = D + 0 * (R₂ - 1) ∧ h R₂ = D + 0 * (R₂ - 1) ∧
      ∀ R, 0 < R → h R = D → R = R₁ ∨ R = R₂ := by
  obtain ⟨R₁, R₂, -, a2, a3, -, e₁, e₂, huniq⟩ := ls_ex911_two hRl hlm hm1 hc hout hinc hdec hD hDm
  exact ⟨R₁, R₂, a2.trans a3, by rw [e₁]; ring, by rw [e₂]; ring, huniq⟩

/-- **Exercise 9.11(b): stationary equilibria with bonds** (LS, p. 376). For `R₂ > 1` and
`0 < B < (h(R_m) − D)/(R₂ − 1)`, `h(R) = D + B(R₂ − 1)` has two positive solutions: stationary
equilibria with `B(t) = B > 0`. -/
theorem exercise_9_11_b {h : ℝ → ℝ} {Rl Rm D B R₂ : ℝ} (hRl : 0 < Rl) (hlm : Rl < Rm)
    (hm1 : Rm < 1) (hc : ContinuousOn h (Set.Icc Rl 1))
    (hout : ∀ R, 0 < R → (R ≤ Rl ∨ 1 ≤ R) → h R ≤ 0) (hinc : StrictMonoOn h (Set.Icc Rl Rm))
    (hdec : StrictAntiOn h (Set.Icc Rm 1)) (hD : 0 < D) (hR₂ : 1 < R₂) (hB : 0 < B)
    (hBm : B < (h Rm - D) / (R₂ - 1)) :
    ∃ R₁ R₂', R₁ < R₂' ∧ h R₁ = D + B * (R₂ - 1) ∧ h R₂' = D + B * (R₂ - 1) := by
  have hK : D + B * (R₂ - 1) < h Rm := by
    rw [lt_div_iff₀ (by linarith)] at hBm; linarith
  obtain ⟨R₁, R₂', -, a2, a3, -, e₁, e₂, -⟩ :=
    ls_ex911_two hRl hlm hm1 hc hout hinc hdec (by nlinarith) hK
  exact ⟨R₁, R₂', a2.trans a3, e₁, e₂⟩

/-- **Exercise 9.11(c): looser money today, lower inflation** (LS, p. 376). On the side
`R ∈ [R_m, 1]` of the Laffer curve (where `h` is strictly decreasing), if `R` and `R'` are
stationary with debt `B < B'` (`R₂ > 1`), then `R' < R` and the inflation rate
`p(t)/p(t+1) = 1/R` is strictly lower with less debt. -/
theorem exercise_9_11_c {h : ℝ → ℝ} {Rm D B B' R₂ R R' : ℝ} (hRm : 0 < Rm)
    (hdec : StrictAntiOn h (Set.Icc Rm 1)) (hR : R ∈ Set.Icc Rm 1) (hR' : R' ∈ Set.Icc Rm 1)
    (hR₂ : 1 < R₂) (hBB : B < B') (he : h R = D + B * (R₂ - 1)) (he' : h R' = D + B' * (R₂ - 1)) :
    R' < R ∧ 1 / R < 1 / R' := by
  have hlt : h R < h R' := by rw [he, he']; nlinarith
  have hRR : R' < R := by
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h1 | h1
    · have := hdec hR hR' h1; linarith
    · rw [h1] at hlt; exact lt_irrefl _ hlt
  exact ⟨hRR, one_div_lt_one_div_of_lt (hRm.trans_le hR'.1) hRR⟩

/-- **An instance of the Laffer-curve hypotheses** (LS, Exercise 9.11). `g(R) = R − ½` gives
`h(R) = (R − ½)(1 − R)`, with `R̲ = ½`, `R_m = ¾`, `h(R_m) = 1/16`: continuous, `> 0` on `(½, 1)`,
`≤ 0` elsewhere, strictly increasing on `[½, ¾]` and strictly decreasing on `[¾, 1]`. -/
theorem ls_ex911_instance :
    ContinuousOn (fun R : ℝ => (R - 1 / 2) * (1 - R)) (Set.Icc (1 / 2) 1) ∧
      (∀ R : ℝ, 0 < R → (R ≤ 1 / 2 ∨ 1 ≤ R) → (R - 1 / 2) * (1 - R) ≤ 0) ∧
      (∀ R : ℝ, 1 / 2 < R → R < 1 → 0 < (R - 1 / 2) * (1 - R)) ∧
      StrictMonoOn (fun R : ℝ => (R - 1 / 2) * (1 - R)) (Set.Icc (1 / 2) (3 / 4)) ∧
      StrictAntiOn (fun R : ℝ => (R - 1 / 2) * (1 - R)) (Set.Icc (3 / 4) 1) ∧
      ((3 : ℝ) / 4 - 1 / 2) * (1 - 3 / 4) = 1 / 16 := by
  refine ⟨by fun_prop, fun R _ hR => ?_, fun R h1 h2 => mul_pos (by linarith) (by linarith),
    fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, by norm_num⟩
  · rcases hR with hR | hR
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · simp only [Set.mem_Icc] at ha hb
    nlinarith
  · simp only [Set.mem_Icc] at ha hb
    nlinarith

/-- LS, Exercise 9.12(a), p. 377: an equilibrium with valued currency in the Grandmont–Hall
economy: `H(1) = H(0)`; for `t ≥ 1`, `0 < p(t) < ∞`, `1 + r(t) > 0` equals the real return on
currency `(1 + r(t))p(t)/p̄`; the budget
`H(t+1) − H(t) = [(1 + r(t))p(t+1)/p̄ − 1]H(t)`; and `f(1 + r(t)) = H(t)/p(t)`. -/
def lsEx912Equilibrium (f : ℝ → ℝ) (H₀ pbar : ℝ) (R p H : ℕ → ℝ) : Prop :=
  H 1 = H₀ ∧ ∀ t ≥ 1, 0 < p t ∧ 0 < R t ∧ R t = R t * p t / pbar ∧
    H (t + 1) - H t = (R t * p (t + 1) / pbar - 1) * H t ∧ f (R t) = H t / p t

/-- **Exercise 9.12(b): the unique monetary equilibrium** (LS, p. 377). For `f` strictly increasing
on `(0, ∞)`, `f(1) > 0`, `H(0) > 0` and `p̄ = H(0)/f(1)`: `(R, p, H)` is an equilibrium iff
`1 + r(t) = 1`, `p(t) = p̄` and `H(t) = H(0)` for all `t ≥ 1`. -/
theorem exercise_9_12 {f : ℝ → ℝ} {H₀ : ℝ} {R p H : ℕ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    (hf1 : 0 < f 1) (hH : 0 < H₀) :
    lsEx912Equilibrium f H₀ (H₀ / f 1) R p H ↔ ∀ t ≥ 1, R t = 1 ∧ p t = H₀ / f 1 ∧ H t = H₀ := by
  have hpbar : 0 < H₀ / f 1 := div_pos hH hf1
  constructor
  · rintro ⟨hH1, h⟩
    have hp : ∀ t ≥ 1, p t = H₀ / f 1 := by
      intro t ht
      obtain ⟨-, hR, hRp, -, -⟩ := h t ht
      have h2 : R t * 1 = R t * (p t / (H₀ / f 1)) := by rw [mul_one, mul_div_assoc']; exact hRp
      have h3 := mul_left_cancel₀ hR.ne' h2
      rw [eq_comm, div_eq_one_iff_eq hpbar.ne'] at h3
      exact h3
    have key : ∀ k, R (k + 1) = 1 ∧ H (k + 1) = H₀ := by
      intro k
      induction k with
      | zero =>
        obtain ⟨-, hR, -, -, hfR⟩ := h 1 le_rfl
        rw [hH1, hp 1 le_rfl, div_div_eq_mul_div, mul_div_cancel_left₀ _ hH.ne'] at hfR
        exact ⟨hf.injOn hR (Set.mem_Ioi.2 one_pos) hfR, hH1⟩
      | succ k ih =>
        obtain ⟨-, -, -, hbud, -⟩ := h (k + 1) (by omega)
        rw [ih.1, hp (k + 1 + 1) (by omega), one_mul, div_self hpbar.ne', sub_self, zero_mul,
          sub_eq_zero] at hbud
        have hHk : H (k + 1 + 1) = H₀ := hbud.trans ih.2
        obtain ⟨-, hR, -, -, hfR⟩ := h (k + 1 + 1) (by omega)
        rw [hHk, hp (k + 1 + 1) (by omega), div_div_eq_mul_div,
          mul_div_cancel_left₀ _ hH.ne'] at hfR
        exact ⟨hf.injOn hR (Set.mem_Ioi.2 one_pos) hfR, hHk⟩
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact ⟨(key k).1, hp _ ht, (key k).2⟩
  · intro h
    refine ⟨(h 1 le_rfl).2.2, fun t ht => ?_⟩
    obtain ⟨hR, hp, hHt⟩ := h t ht
    obtain ⟨-, hp1, hHt1⟩ := h (t + 1) (by omega)
    refine ⟨by rw [hp]; exact hpbar, by rw [hR]; exact one_pos, ?_, ?_, ?_⟩
    · rw [hR, hp, one_mul, div_self hpbar.ne']
    · rw [hR, hp1, hHt, hHt1, one_mul, div_self hpbar.ne']; ring
    · rw [hR, hHt, hp]; field_simp

/-- **An instance for Exercise 9.12** (LS, p. 376): the log saving function
`f(R) = ½(w₁ − w₂/R)` with `0 < w₂ < w₁` is strictly increasing on `(0, ∞)` with `f(1) > 0`. -/
theorem ls_ex912_instance {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    StrictMonoOn (fun R : ℝ => (w₁ - w₂ / R) / 2) (Set.Ioi 0) ∧ 0 < (w₁ - w₂ / 1) / 2 := by
  refine ⟨fun a ha b hb hab => ?_, by rw [div_one]; linarith⟩
  simp only [Set.mem_Ioi] at ha hb
  have : w₂ / b < w₂ / a := div_lt_div_of_pos_left hw₂ ha hab
  simp only
  linarith

/-- The log saving `w₁/2 − w₂/(2R)` is positive iff `R > w₂/w₁`. -/
theorem ls_ex913_saving_pos {w₁ w₂ R : ℝ} (hw₁ : 0 < w₁) (hR : 0 < R) :
    0 < w₁ / 2 - w₂ / (2 * R) ↔ w₂ / w₁ < R := by
  rw [div_lt_iff₀ hw₁, sub_pos, div_lt_div_iff₀ (by positivity) two_pos]
  constructor <;> intro h <;> nlinarith

/-- **Exercise 9.13(a)–(b): a stationary equilibrium for small `g`** (LS, p. 377). Stationary
equilibria with valued currency solve `f(R)(1 − R) = g`, `f(R) = w₁/2 − w₂/(2R) > 0` (§9.5,
`eq_9_5_5`, with `τ = 0`, `d = g`). For `0 < w₂ < w₁` and `0 < g < (√w₁ − √w₂)²/2` such an
`R ∈ (w₂/w₁, 1)` exists. -/
theorem exercise_9_13_b {w₁ w₂ g : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) (hg : 0 < g)
    (hgp : g < (√w₁ - √w₂) ^ 2 / 2) :
    ∃ R, w₂ / w₁ < R ∧ R < 1 ∧ (w₁ / 2 - w₂ / (2 * R)) * (1 - R) = g ∧
      0 < w₁ / 2 - w₂ / (2 * R) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  obtain ⟨Rl, Rh, h0, hlt, -, -, hroot, hbl, hh1⟩ := ls_laffer_two hw hw₂ hg hgp
  exact ⟨Rl, hbl, hlt.trans hh1, (hroot Rl h0).2 (Or.inl rfl),
    (ls_ex913_saving_pos hw₁ h0).2 hbl⟩

/-- **Exercise 9.13(c): a second stationary equilibrium** (LS, pp. 377–378). Below the peak,
`0 < g < (√w₁ − √w₂)²/2`, every stationary equilibrium return `R₁` has a partner `R₂ ≠ R₁`
with valued currency. -/
theorem exercise_9_13_c {w₁ w₂ g R₁ : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) (hg : 0 < g)
    (hgp : g < (√w₁ - √w₂) ^ 2 / 2) (hR₁ : 0 < R₁)
    (h₁ : (w₁ / 2 - w₂ / (2 * R₁)) * (1 - R₁) = g) :
    ∃ R₂, 0 < R₂ ∧ R₂ ≠ R₁ ∧ (w₁ / 2 - w₂ / (2 * R₂)) * (1 - R₂) = g ∧
      0 < w₁ / 2 - w₂ / (2 * R₂) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  obtain ⟨Rl, Rh, h0, hlt, -, -, hroot, hbl, -⟩ := ls_laffer_two hw hw₂ hg hgp
  have hRh := h0.trans hlt
  have pos : ∀ R, 0 < R → w₂ / w₁ < R → 0 < w₁ / 2 - w₂ / (2 * R) :=
    fun R hR h => (ls_ex913_saving_pos hw₁ hR).2 h
  rcases (hroot R₁ hR₁).1 h₁ with h | h
  · exact ⟨Rh, hRh, by rw [h]; exact hlt.ne', (hroot Rh hRh).2 (Or.inr rfl),
      pos Rh hRh (hbl.trans hlt)⟩
  · exact ⟨Rl, h0, by rw [h]; exact hlt.ne, (hroot Rl h0).2 (Or.inl rfl), pos Rl h0 hbl⟩

/-- **Counterexample to Exercise 9.13(c)** (LS, p. 378; correction). At the peak
`g = (√w₁ − √w₂)²/2` there is a stationary equilibrium, `R₁ = √w₂/√w₁`, and no other. -/
theorem exercise_9_13_c_counterexample {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    ∃ R₁, 0 < R₁ ∧ (w₁ / 2 - w₂ / (2 * R₁)) * (1 - R₁) = (√w₁ - √w₂) ^ 2 / 2 ∧
      0 < w₁ / 2 - w₂ / (2 * R₁) ∧
      ∀ R₂, 0 < R₂ → (w₁ / 2 - w₂ / (2 * R₂)) * (1 - R₂) = (√w₁ - √w₂) ^ 2 / 2 → R₂ = R₁ := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hs1 : 0 < √w₁ := Real.sqrt_pos.2 hw₁
  have hs2 : 0 < √w₂ := Real.sqrt_pos.2 hw₂
  have hR : 0 < √w₂ / √w₁ := div_pos hs2 hs1
  refine ⟨√w₂ / √w₁, hR, (ls_laffer_peak_unique hw₁ hw₂.le hR).2 rfl, ?_,
    fun R₂ hR₂ h => (ls_laffer_peak_unique hw₁ hw₂.le hR₂).1 h⟩
  rw [ls_ex913_saving_pos hw₁ hR, div_lt_div_iff₀ hw₁ hs1]
  have h1 : √w₁ * √w₁ = w₁ := Real.mul_self_sqrt hw₁.le
  have h2 : √w₂ * √w₂ = w₂ := Real.mul_self_sqrt hw₂.le
  have hlt : √w₂ < √w₁ := Real.sqrt_lt_sqrt hw₂.le hw
  nlinarith [mul_pos hs1 hs2]

/-- **Exercise 9.13(d): ranking the stationary equilibria** (LS, p. 378). The young of every
generation consume `(½(w₁ + w₂/R), R·½(w₁ + w₂/R))`; for two stationary returns
`w₂/w₁ < R₁ < R₂` the high-return equilibrium gives strictly higher utility. -/
theorem exercise_9_13_d {w₁ w₂ R₁ R₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (h₁ : w₂ / w₁ < R₁)
    (h₁₂ : R₁ < R₂) :
    Real.log ((w₁ + w₂ / R₁) / 2) + Real.log (R₁ * ((w₁ + w₂ / R₁) / 2)) <
      Real.log ((w₁ + w₂ / R₂) / 2) + Real.log (R₂ * ((w₁ + w₂ / R₂) / 2)) :=
  ls_ex_log_value_mono hw₁ hw₂ h₁.le h₁₂

/-- **Exercise 9.13(e): forced saving** (LS, p. 378). Let `R > 0` and `s = w₁/2 − w₂/(2R) > 0` be a
stationary monetary equilibrium, `g = s(1 − R)`. Bonds paying `1 + r₂ = R` with minimum `F = s` and
`B = s`: saving `s` is optimal among all `b ≥ 0` (so in particular among `{0} ∪ [F, ∞)`), the
budget `g = B − B(1 + r₂)` holds, and the date-1 redemption `B − g = sR > 0` is feasible. -/
theorem exercise_9_13_e {w₁ w₂ R s g : ℝ} (hw₂ : 0 < w₂) (hR : 0 < R) (hs : 0 < s)
    (hsf : s = w₁ / 2 - w₂ / (2 * R)) (hg : g = s * (1 - R)) :
    lsMoneyOpt Real.log 1 R w₁ w₂ s ∧ g = s - s * R ∧ 0 < s - g := by
  refine ⟨(eq_9_5_3_log hw₂ hR hs).2 hsf, by rw [hg]; ring, by rw [hg]; nlinarith⟩

/-- **Exercise 9.13(f): the optimal forced-saving scheme** (LS, p. 378). With `R₂B = B − g`, the
young's utility `ln(w₁ − B) + ln(w₂ + B − g)` is maximised exactly at
`B* = (w₁ − w₂ + g)/2`, where `c₁ = c₂ = (w₁ + w₂ − g)/2`. For `0 < g < w₁ − w₂` the return
`R₂ = (w₁ − w₂ − g)/(w₁ − w₂ + g)` lies in `(0, 1)`, `R₂B* = B* − g`, and the young's own
saving at `R₂` falls short of `B*`: the minimum `F = B*` binds. -/
theorem exercise_9_13_f {w₁ w₂ g : ℝ} (hw₂ : 0 < w₂) (hg : 0 < g) (hgw : g < w₁ - w₂) :
    (∀ B, 0 < w₁ - B → 0 < w₂ + B - g →
      Real.log (w₁ - B) + Real.log (w₂ + B - g) ≤
        Real.log (w₁ - (w₁ - w₂ + g) / 2) + Real.log (w₂ + (w₁ - w₂ + g) / 2 - g)) ∧
      (∀ B, 0 < w₁ - B → 0 < w₂ + B - g →
        Real.log (w₁ - B) + Real.log (w₂ + B - g) =
          Real.log (w₁ - (w₁ - w₂ + g) / 2) + Real.log (w₂ + (w₁ - w₂ + g) / 2 - g) →
        B = (w₁ - w₂ + g) / 2) ∧
      w₁ - (w₁ - w₂ + g) / 2 = (w₁ + w₂ - g) / 2 ∧ w₂ + (w₁ - w₂ + g) / 2 - g = (w₁ + w₂ - g) / 2 ∧
      0 < (w₁ - w₂ - g) / (w₁ - w₂ + g) ∧ (w₁ - w₂ - g) / (w₁ - w₂ + g) < 1 ∧
      (w₁ - w₂ - g) / (w₁ - w₂ + g) * ((w₁ - w₂ + g) / 2) = (w₁ - w₂ + g) / 2 - g ∧
      w₁ / 2 - w₂ / (2 * ((w₁ - w₂ - g) / (w₁ - w₂ + g))) < (w₁ - w₂ + g) / 2 := by
  have hd : 0 < w₁ - w₂ + g := by linarith
  have hn : 0 < w₁ - w₂ - g := by linarith
  have e1 : w₁ - (w₁ - w₂ + g) / 2 = (w₁ + w₂ - g) / 2 := by ring
  have e2 : w₂ + (w₁ - w₂ + g) / 2 - g = (w₁ + w₂ - g) / 2 := by ring
  have hc : 0 < (w₁ + w₂ - g) / 2 := by linarith
  have amgm : ∀ B, (w₁ - B) * (w₂ + B - g) ≤ (w₁ + w₂ - g) / 2 * ((w₁ + w₂ - g) / 2) :=
    fun B => by nlinarith [sq_nonneg (w₁ - B - (w₂ + B - g))]
  have hU : ∀ B, 0 < w₁ - B → 0 < w₂ + B - g →
      Real.log (w₁ - B) + Real.log (w₂ + B - g) = Real.log ((w₁ - B) * (w₂ + B - g)) :=
    fun B h1 h2 => (Real.log_mul h1.ne' h2.ne').symm
  have hstar : Real.log (w₁ - (w₁ - w₂ + g) / 2) + Real.log (w₂ + (w₁ - w₂ + g) / 2 - g) =
      Real.log ((w₁ + w₂ - g) / 2 * ((w₁ + w₂ - g) / 2)) := by
    rw [e1, e2, Real.log_mul hc.ne' hc.ne']
  have hR2 : (w₁ - w₂ - g) / (w₁ - w₂ + g) < 1 := by rw [div_lt_one hd]; linarith
  have hR20 : 0 < (w₁ - w₂ - g) / (w₁ - w₂ + g) := div_pos hn hd
  refine ⟨fun B h1 h2 => ?_, fun B h1 h2 h => ?_, e1, e2, hR20, hR2, by field_simp; ring, ?_⟩
  · rw [hU B h1 h2, hstar]
    exact Real.log_le_log (mul_pos h1 h2) (amgm B)
  · rw [hU B h1 h2, hstar] at h
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos h1 h2)) (Set.mem_Ioi.2 (by positivity)) h
    nlinarith [sq_nonneg (w₁ - B - (w₂ + B - g))]
  · -- `w₂/R₂ > w₂`, so the saving is below `(w₁ − w₂)/2 < B*`
    have : w₂ < w₂ / ((w₁ - w₂ - g) / (w₁ - w₂ + g)) := by
      rw [lt_div_iff₀ hR20]; nlinarith
    have e : w₂ / (2 * ((w₁ - w₂ - g) / (w₁ - w₂ + g))) =
        w₂ / ((w₁ - w₂ - g) / (w₁ - w₂ + g)) / 2 := by
      rw [div_div, mul_comm ((w₁ - w₂ - g) / (w₁ - w₂ + g)) 2]
    rw [e]
    linarith

/-- **Exercise 9.13(f): participation** (LS, p. 378). If `g ≤ (√w₁ − √w₂)²` (in particular below
the peak of the Laffer curve), the scheme of part (f) is at least as good as not saving:
`ln w₁ + ln w₂ ≤ 2 ln((w₁ + w₂ − g)/2)`. -/
theorem exercise_9_13_f_participation {w₁ w₂ g : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hg : g ≤ (√w₁ - √w₂) ^ 2) :
    Real.log w₁ + Real.log w₂ ≤
      Real.log ((w₁ + w₂ - g) / 2) + Real.log ((w₁ + w₂ - g) / 2) := by
  have h1 : √w₁ * √w₁ = w₁ := Real.mul_self_sqrt hw₁.le
  have h2 : √w₂ * √w₂ = w₂ := Real.mul_self_sqrt hw₂.le
  have hs1 : 0 < √w₁ := Real.sqrt_pos.2 hw₁
  have hs2 : 0 < √w₂ := Real.sqrt_pos.2 hw₂
  have hge : √w₁ * √w₂ ≤ (w₁ + w₂ - g) / 2 := by nlinarith
  have hc : 0 < (w₁ + w₂ - g) / 2 := lt_of_lt_of_le (mul_pos hs1 hs2) hge
  rw [← Real.log_mul hw₁.ne' hw₂.ne', ← Real.log_mul hc.ne' hc.ne']
  apply Real.log_le_log (mul_pos hw₁ hw₂)
  have : (√w₁ * √w₂) * (√w₁ * √w₂) = w₁ * w₂ := by rw [mul_mul_mul_comm, h1, h2]
  nlinarith [mul_pos hs1 hs2]

/-- **Exercise 9.13(g): optimality among stationary allocations** (LS, p. 378). Every stationary
allocation leaving `g` per young to the government, `c₁ + c₂ = w₁ + w₂ − g`, gives at most the
utility of `c₁ = c₂ = (w₁ + w₂ − g)/2`. (Optimality among nonstationary allocations is the
informal part of the exercise and is not formalised.) -/
theorem exercise_9_13_g {w₁ w₂ g c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hfeas : c₁ + c₂ = w₁ + w₂ - g) :
    Real.log c₁ + Real.log c₂ ≤
      Real.log ((w₁ + w₂ - g) / 2) + Real.log ((w₁ + w₂ - g) / 2) := by
  have hc : 0 < (w₁ + w₂ - g) / 2 := by linarith
  rw [← Real.log_mul hc₁.ne' hc₂.ne', ← Real.log_mul hc.ne' hc.ne']
  apply Real.log_le_log (mul_pos hc₁ hc₂)
  rw [← hfeas]
  nlinarith [sq_nonneg (c₁ - c₂)]

end LS.OverlappingGenerations

set_option linter.style.longLine false
#print axioms LS.OverlappingGenerations.lsMob
#print axioms LS.OverlappingGenerations.ls_mob_sub_s
#print axioms LS.OverlappingGenerations.ls_mob_sub_r
#print axioms LS.OverlappingGenerations.ls_mob_sub_self
#print axioms LS.OverlappingGenerations.ls_mob_fixed_r
#print axioms LS.OverlappingGenerations.ls_mob_fixed_s
#print axioms LS.OverlappingGenerations.ls_mob_fixed_iff
#print axioms LS.OverlappingGenerations.ls_mob_const
#print axioms LS.OverlappingGenerations.ls_mob_lower
#print axioms LS.OverlappingGenerations.ls_mob_between
#print axioms LS.OverlappingGenerations.ls_mob_strictMono
#print axioms LS.OverlappingGenerations.ls_mob_tendsto
#print axioms LS.OverlappingGenerations.ls_mob_hits_nonpos
#print axioms LS.OverlappingGenerations.ls_mob_unstable_r
#print axioms LS.OverlappingGenerations.ls_mob_stable_s
#print axioms LS.OverlappingGenerations.ls_log_prod_le
#print axioms LS.OverlappingGenerations.ls_log_argmax_iff
#print axioms LS.OverlappingGenerations.ls_log_saving
#print axioms LS.OverlappingGenerations.ls_log_saving_eq
#print axioms LS.OverlappingGenerations.lsHouseholdOpt
#print axioms LS.OverlappingGenerations.lsFeasible
#print axioms LS.OverlappingGenerations.lsT0Equilibrium
#print axioms LS.OverlappingGenerations.lsStationary
#print axioms LS.OverlappingGenerations.ls_initial_old
#print axioms LS.OverlappingGenerations.eq_9_2_3_of_equilibrium
#print axioms LS.OverlappingGenerations.ls_concave_tangent
#print axioms LS.OverlappingGenerations.ls_opt_of_foc
#print axioms LS.OverlappingGenerations.eq_9_2_2
#print axioms LS.OverlappingGenerations.ls_strictMonoOn_of_deriv
#print axioms LS.OverlappingGenerations.ls_budget_binds
#print axioms LS.OverlappingGenerations.ls_householdOpt_normalise
#print axioms LS.OverlappingGenerations.eq_9_2_5
#print axioms LS.OverlappingGenerations.lsYoungEndow
#print axioms LS.OverlappingGenerations.lsOldEndow
#print axioms LS.OverlappingGenerations.lsHOld
#print axioms LS.OverlappingGenerations.ls_equilibriumH
#print axioms LS.OverlappingGenerations.ls_equilibriumH_slack
#print axioms LS.OverlappingGenerations.ls_alphaL_gt_one
#print axioms LS.OverlappingGenerations.ls_equilibriumL
#print axioms LS.OverlappingGenerations.ls_H_dominates_L
#print axioms LS.OverlappingGenerations.ls_L_infinite_value
#print axioms LS.OverlappingGenerations.ls_H_giveaway
#print axioms LS.OverlappingGenerations.eq_9_2_6
#print axioms LS.OverlappingGenerations.ls_gale_price
#print axioms LS.OverlappingGenerations.ls_log_hyps
#print axioms LS.OverlappingGenerations.ls_equilibriumH_log
#print axioms LS.OverlappingGenerations.ls_equilibriumL_log
#print axioms LS.OverlappingGenerations.ls_gale_price_counterexample
#print axioms LS.OverlappingGenerations.lsT0EquilibriumD
#print axioms LS.OverlappingGenerations.ls_T0_eq_D_zero
#print axioms LS.OverlappingGenerations.lsAlpha
#print axioms LS.OverlappingGenerations.ls_log_household
#print axioms LS.OverlappingGenerations.eq_9_2_8_iff
#print axioms LS.OverlappingGenerations.ls_eq_9_2_9_mob
#print axioms LS.OverlappingGenerations.ls_log_equilibrium_iff
#print axioms LS.OverlappingGenerations.ls_alpha_mob
#print axioms LS.OverlappingGenerations.ls_example5_below_one
#print axioms LS.OverlappingGenerations.ls_log_alpha_ge_one
#print axioms LS.OverlappingGenerations.ls_example5_alpha1_le
#print axioms LS.OverlappingGenerations.ls_example5_above_theta
#print axioms LS.OverlappingGenerations.lsPricesOf
#print axioms LS.OverlappingGenerations.ls_pricesOf_alpha
#print axioms LS.OverlappingGenerations.ls_example5_equilibrium
#print axioms LS.OverlappingGenerations.ls_example5_theta_eq
#print axioms LS.OverlappingGenerations.ls_example5_tendsto
#print axioms LS.OverlappingGenerations.ls_example5_stability
#print axioms LS.OverlappingGenerations.ls_example5_tail_counterexample
#print axioms LS.OverlappingGenerations.lsEx2Equilibrium
#print axioms LS.OverlappingGenerations.ls_prices_ge_pow
#print axioms LS.OverlappingGenerations.ls_example2_unique
#print axioms LS.OverlappingGenerations.ls_example2_exists
#print axioms LS.OverlappingGenerations.ls_example2_printed
#print axioms LS.OverlappingGenerations.ls_quad_two_roots
#print axioms LS.OverlappingGenerations.ls_quad_one_root
#print axioms LS.OverlappingGenerations.ls_quad_no_root
#print axioms LS.OverlappingGenerations.eq_9_2_7
#print axioms LS.OverlappingGenerations.ls_stationary_quad
#print axioms LS.OverlappingGenerations.ls_recursion_mob
#print axioms LS.OverlappingGenerations.ls_log_equilibrium_of_alpha
#print axioms LS.OverlappingGenerations.ls_tree_roots
#print axioms LS.OverlappingGenerations.lsTreeEquilibrium
#print axioms LS.OverlappingGenerations.ls_tree_unique
#print axioms LS.OverlappingGenerations.ls_tree_exists
#print axioms LS.OverlappingGenerations.ls_tree_price
#print axioms LS.OverlappingGenerations.ls_govt_stationary_gt_one
#print axioms LS.OverlappingGenerations.ls_govt_threshold
#print axioms LS.OverlappingGenerations.ls_govt_two
#print axioms LS.OverlappingGenerations.ls_govt_peak_unique
#print axioms LS.OverlappingGenerations.ls_govt_none
#print axioms LS.OverlappingGenerations.ls_govt_continuum
#print axioms LS.OverlappingGenerations.ls_govt_converge
#print axioms LS.OverlappingGenerations.lsMoneyBudget
#print axioms LS.OverlappingGenerations.eq_9_4_4
#print axioms LS.OverlappingGenerations.ls_money_budget_iff
#print axioms LS.OverlappingGenerations.ls_9_4_4_iff_9_2_1
#print axioms LS.OverlappingGenerations.lsMoneyOpt
#print axioms LS.OverlappingGenerations.lsMoneyEquilibrium
#print axioms LS.OverlappingGenerations.lsMonetary
#print axioms LS.OverlappingGenerations.ls_money_feasible
#print axioms LS.OverlappingGenerations.ls_nonmonetary_equilibrium
#print axioms LS.OverlappingGenerations.ls_moneyOpt_iff_householdOpt
#print axioms LS.OverlappingGenerations.ls_log_money_opt
#print axioms LS.OverlappingGenerations.eq_9_4_7
#print axioms LS.OverlappingGenerations.ls_log_monetary_iff
#print axioms LS.OverlappingGenerations.eq_9_4_8
#print axioms LS.OverlappingGenerations.ls_9_4_8_stationary
#print axioms LS.OverlappingGenerations.ls_9_4_8_higher
#print axioms LS.OverlappingGenerations.ls_prop_T0_to_money
#print axioms LS.OverlappingGenerations.ls_prop_money_to_T0
#print axioms LS.OverlappingGenerations.eq_9_5_2
#print axioms LS.OverlappingGenerations.eq_9_5_3_log
#print axioms LS.OverlappingGenerations.lsDeficitEquilibrium
#print axioms LS.OverlappingGenerations.eq_9_5_4
#print axioms LS.OverlappingGenerations.ls_deficit_of_9_5_4
#print axioms LS.OverlappingGenerations.eq_9_5_5
#print axioms LS.OverlappingGenerations.ls_laffer_identity
#print axioms LS.OverlappingGenerations.ls_laffer_max
#print axioms LS.OverlappingGenerations.ls_laffer_quad
#print axioms LS.OverlappingGenerations.ls_laffer_two
#print axioms LS.OverlappingGenerations.ls_laffer_peak_unique
#print axioms LS.OverlappingGenerations.ls_laffer_none
#print axioms LS.OverlappingGenerations.ls_laffer_counterexample
#print axioms LS.OverlappingGenerations.ls_deficit_log_recursion
#print axioms LS.OverlappingGenerations.ls_deficit_dynamics
#print axioms LS.OverlappingGenerations.ls_deficit_continuum
#print axioms LS.OverlappingGenerations.lsMoneyFinanced
#print axioms LS.OverlappingGenerations.lsBondOpt
#print axioms LS.OverlappingGenerations.lsBondFinanced
#print axioms LS.OverlappingGenerations.ls_money_to_bonds
#print axioms LS.OverlappingGenerations.lsSaveOpt
#print axioms LS.OverlappingGenerations.ls_bondOpt_iff_saveOpt
#print axioms LS.OverlappingGenerations.eq_9_6_4
#print axioms LS.OverlappingGenerations.eq_9_6_3
#print axioms LS.OverlappingGenerations.ls_9_6_3_neg
#print axioms LS.OverlappingGenerations.eq_9_6_5
#print axioms LS.OverlappingGenerations.ls_growth_steady_state
#print axioms LS.OverlappingGenerations.ls_bond_growth
#print axioms LS.OverlappingGenerations.eq_9_7_5
#print axioms LS.OverlappingGenerations.lsWallaceMonetary
#print axioms LS.OverlappingGenerations.eq_9_7_4_ineq
#print axioms LS.OverlappingGenerations.ls_theta_mono
#print axioms LS.OverlappingGenerations.eq_9_7_6
#print axioms LS.OverlappingGenerations.ls_wallace_necessity
#print axioms LS.OverlappingGenerations.ls_wallace_sufficiency
#print axioms LS.OverlappingGenerations.ls_wallace_existence
#print axioms LS.OverlappingGenerations.ls_wallace_mhat_unique
#print axioms LS.OverlappingGenerations.lsWFeasible
#print axioms LS.OverlappingGenerations.lsWParetoOptimal
#print axioms LS.OverlappingGenerations.eq_9_7_15
#print axioms LS.OverlappingGenerations.eq_9_7_17
#print axioms LS.OverlappingGenerations.ls_indiff_tangent
#print axioms LS.OverlappingGenerations.eq_9_7_9
#print axioms LS.OverlappingGenerations.eq_9_7_12
#print axioms LS.OverlappingGenerations.ls_wallace_stationary_optimal_iff
#print axioms LS.OverlappingGenerations.ls_wallace_autarky_optimal_iff
#print axioms LS.OverlappingGenerations.ls_wallace_mhat_optimal_iff
#print axioms LS.OverlappingGenerations.ls_log_theta_hyps
#print axioms LS.OverlappingGenerations.ls_log_indiff
#print axioms LS.OverlappingGenerations.ls_wallace_log_optimal_iff
#print axioms LS.OverlappingGenerations.ls_wallace_log_existence
#print axioms LS.OverlappingGenerations.ls_wallace_log_foc
#print axioms LS.OverlappingGenerations.ls_wallace_example_inflation
#print axioms LS.OverlappingGenerations.ls_wallace_example_constant_prices
#print axioms LS.OverlappingGenerations.ls_wallace_log_z_one
#print axioms LS.OverlappingGenerations.ls_wallace_log_z_le_one
#print axioms LS.OverlappingGenerations.ls_inv_seqPrice
#print axioms LS.OverlappingGenerations.eq_9_7_18
#print axioms LS.OverlappingGenerations.eq_9_7_18_log
#print axioms LS.OverlappingGenerations.ls_het_saving_log
#print axioms LS.OverlappingGenerations.ls_het_example_savings
#print axioms LS.OverlappingGenerations.ls_het_nonmonetary_log
#print axioms LS.OverlappingGenerations.eq_9_8_1
#print axioms LS.OverlappingGenerations.ls_het_9_8_1_log
#print axioms LS.OverlappingGenerations.ls_het_9_4_7
#print axioms LS.OverlappingGenerations.ls_het_continuum
#print axioms LS.OverlappingGenerations.eq_9_8_5
#print axioms LS.OverlappingGenerations.eq_9_8_4
#print axioms LS.OverlappingGenerations.ls_real_bills_irrelevance
#print axioms LS.OverlappingGenerations.lsGift
#print axioms LS.OverlappingGenerations.lsGiftNext
#print axioms LS.OverlappingGenerations.lsGiftPayoff
#print axioms LS.OverlappingGenerations.ls_gift_transition
#print axioms LS.OverlappingGenerations.ls_gift_values
#print axioms LS.OverlappingGenerations.ls_gift_subgame_perfect
#print axioms LS.OverlappingGenerations.ls_gift_strict
#print axioms LS.OverlappingGenerations.lsCRRA
#print axioms LS.OverlappingGenerations.ls_crra_one
#print axioms LS.OverlappingGenerations.ls_crra_hasDerivAt
#print axioms LS.OverlappingGenerations.ls_crra_hyps
#print axioms LS.OverlappingGenerations.ls_rpow_neg_inj
#print axioms LS.OverlappingGenerations.ls_ex_money_foc
#print axioms LS.OverlappingGenerations.exercise_9_1_a
#print axioms LS.OverlappingGenerations.lsEx91Equilibrium
#print axioms LS.OverlappingGenerations.lsEx91Stationary
#print axioms LS.OverlappingGenerations.exercise_9_1_b
#print axioms LS.OverlappingGenerations.exercise_9_1_d
#print axioms LS.OverlappingGenerations.exercise_9_1_e_log
#print axioms LS.OverlappingGenerations.ls_ex91_B_strictMono
#print axioms LS.OverlappingGenerations.ls_ex91_A_lt_B
#print axioms LS.OverlappingGenerations.exercise_9_1_e
#print axioms LS.OverlappingGenerations.exercise_9_1_f_limit
#print axioms LS.OverlappingGenerations.exercise_9_1_f
#print axioms LS.OverlappingGenerations.exercise_9_2_a
#print axioms LS.OverlappingGenerations.exercise_9_2_b
#print axioms LS.OverlappingGenerations.lsEx92Equilibrium
#print axioms LS.OverlappingGenerations.exercise_9_2_d
#print axioms LS.OverlappingGenerations.exercise_9_2_e
#print axioms LS.OverlappingGenerations.ls_ex_return_order
#print axioms LS.OverlappingGenerations.exercise_9_2_f
#print axioms LS.OverlappingGenerations.exercise_9_3_a
#print axioms LS.OverlappingGenerations.exercise_9_3_b
#print axioms LS.OverlappingGenerations.lsEx94Equilibrium
#print axioms LS.OverlappingGenerations.exercise_9_4_a
#print axioms LS.OverlappingGenerations.ls_ex95_step
#print axioms LS.OverlappingGenerations.exercise_9_4_b
#print axioms LS.OverlappingGenerations.ls_ex_947_none
#print axioms LS.OverlappingGenerations.exercise_9_5_c
#print axioms LS.OverlappingGenerations.exercise_9_5_c_none
#print axioms LS.OverlappingGenerations.exercise_9_5_d
#print axioms LS.OverlappingGenerations.ls_ex_log_value_mono
#print axioms LS.OverlappingGenerations.exercise_9_5_e
#print axioms LS.OverlappingGenerations.lsEx96PoorOpt
#print axioms LS.OverlappingGenerations.ls_ex96_poorOpt_comm
#print axioms LS.OverlappingGenerations.ls_ex96_dominated
#print axioms LS.OverlappingGenerations.ls_ex96_poor_saving
#print axioms LS.OverlappingGenerations.lsEx96Currency
#print axioms LS.OverlappingGenerations.exercise_9_6_b
#print axioms LS.OverlappingGenerations.exercise_9_6_c
#print axioms LS.OverlappingGenerations.exercise_9_6_d
#print axioms LS.OverlappingGenerations.exercise_9_6_d_zero_debt
#print axioms LS.OverlappingGenerations.exercise_9_6_e_counterexample
#print axioms LS.OverlappingGenerations.exercise_9_7_b
#print axioms LS.OverlappingGenerations.ls_ex97_step
#print axioms LS.OverlappingGenerations.exercise_9_7_d
#print axioms LS.OverlappingGenerations.lsEx97BorrowOpt
#print axioms LS.OverlappingGenerations.ls_ex97_borrow
#print axioms LS.OverlappingGenerations.exercise_9_7_e
#print axioms LS.OverlappingGenerations.lsEx97Equilibrium
#print axioms LS.OverlappingGenerations.exercise_9_7_f
#print axioms LS.OverlappingGenerations.exercise_9_7_g
#print axioms LS.OverlappingGenerations.exercise_9_8_a
#print axioms LS.OverlappingGenerations.exercise_9_8_b
#print axioms LS.OverlappingGenerations.exercise_9_8_c
#print axioms LS.OverlappingGenerations.exercise_9_8_c_pareto
#print axioms LS.OverlappingGenerations.exercise_9_8_d
#print axioms LS.OverlappingGenerations.ls_ex99_saving
#print axioms LS.OverlappingGenerations.exercise_9_9_a
#print axioms LS.OverlappingGenerations.exercise_9_9_c
#print axioms LS.OverlappingGenerations.exercise_9_9_b
#print axioms LS.OverlappingGenerations.exercise_9_9_d
#print axioms LS.OverlappingGenerations.exercise_9_10_a
#print axioms LS.OverlappingGenerations.exercise_9_10_b
#print axioms LS.OverlappingGenerations.exercise_9_10_c
#print axioms LS.OverlappingGenerations.exercise_9_10_d
#print axioms LS.OverlappingGenerations.exercise_9_10_e
#print axioms LS.OverlappingGenerations.exercise_9_10_f
#print axioms LS.OverlappingGenerations.exercise_9_11_stationary
#print axioms LS.OverlappingGenerations.ls_ex911_two
#print axioms LS.OverlappingGenerations.exercise_9_11_a
#print axioms LS.OverlappingGenerations.exercise_9_11_b
#print axioms LS.OverlappingGenerations.exercise_9_11_c
#print axioms LS.OverlappingGenerations.ls_ex911_instance
#print axioms LS.OverlappingGenerations.lsEx912Equilibrium
#print axioms LS.OverlappingGenerations.exercise_9_12
#print axioms LS.OverlappingGenerations.ls_ex912_instance
#print axioms LS.OverlappingGenerations.ls_ex913_saving_pos
#print axioms LS.OverlappingGenerations.exercise_9_13_b
#print axioms LS.OverlappingGenerations.exercise_9_13_c
#print axioms LS.OverlappingGenerations.exercise_9_13_c_counterexample
#print axioms LS.OverlappingGenerations.exercise_9_13_d
#print axioms LS.OverlappingGenerations.exercise_9_13_e
#print axioms LS.OverlappingGenerations.exercise_9_13_f
#print axioms LS.OverlappingGenerations.exercise_9_13_f_participation
#print axioms LS.OverlappingGenerations.exercise_9_13_g
