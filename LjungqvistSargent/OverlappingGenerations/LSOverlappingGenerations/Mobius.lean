/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic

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
