/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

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
