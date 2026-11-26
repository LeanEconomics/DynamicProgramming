/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Relative entropy and the finite Jensen inequality for the logarithm

Ljungqvist and Sargent (LS), Chapter 8, Appendix B.1 and footnote 17, pp. 292–293, and the
Jensen step of Appendix C.2, p. 300.

For distributions `π, πⁱ` on a finite set with `π(s), πⁱ(s) > 0`, the relative entropy is
`ent(π, πⁱ) = Σ_s π(s) log(π(s)/πⁱ(s))` (`ls_ent`).

* Footnote 17: `ent(π, πⁱ) ≥ 0` (`ls_ent_nonneg`), `ent(π, π) = 0` (`ls_ent_self`), and
  `ent(π, πⁱ) > 0` for `πⁱ ≠ π` (`ls_ent_pos`); so `ent(π, πⁱ) = 0 ↔ πⁱ = π`
  (`ls_ent_eq_zero_iff`).
* The mean under `π` of the log-likelihood ratio `log(π¹/πⁱ)` is `ent(π, πⁱ) − ent(π, π¹)`
  (`ls_ent_sub`).
* Jensen for the logarithm: `Σ π log Z ≤ log Σ π Z` (`ls_jensen_log`), strictly when `Z` is not
  constant (`ls_jensen_log_strict`).

The book proves footnote 17 by Jensen's inequality; we use the equivalent tangent-line bound
`log x ≤ x − 1`, strict for `x ≠ 1`.
-/

namespace LS.CompleteMarkets

open Real

variable {S : Type*} [Fintype S]

/-- LS, Appendix B.1, p. 292: the entropy of `π` relative to `q`,
`ent(π, q) = Σ_s π(s) log(π(s)/q(s))`. -/
noncomputable def ls_ent (pr q : S → ℝ) : ℝ := ∑ s, pr s * log (pr s / q s)

/-- LS, footnote 17, p. 292: `−ent(π, q) = Σ π log(q/π) ≤ Σ (q − π) = 0`. -/
theorem ls_ent_nonneg {pr q : S → ℝ} (hpr : ∀ s, 0 < pr s) (hq : ∀ s, 0 < q s)
    (hpr1 : ∑ s, pr s = 1) (hq1 : ∑ s, q s = 1) : 0 ≤ ls_ent pr q := by
  have key : ∀ s, pr s * log (q s / pr s) ≤ q s - pr s := fun s ↦ by
    have h := log_le_sub_one_of_pos (div_pos (hq s) (hpr s))
    have := mul_le_mul_of_nonneg_left h (hpr s).le
    rw [mul_sub, mul_div_cancel₀ _ (hpr s).ne', mul_one] at this
    exact this
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ key s
  rw [Finset.sum_sub_distrib, hpr1, hq1, sub_self] at hsum
  have : ls_ent pr q = -∑ s, pr s * log (q s / pr s) := by
    rw [ls_ent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_neg, ← log_inv, inv_div]
  linarith

/-- LS, footnote 17, p. 292: relative entropy attains the value `0` at `q = π`. -/
theorem ls_ent_self {pr : S → ℝ} (hpr : ∀ s, 0 < pr s) : ls_ent pr pr = 0 := by
  simp only [ls_ent]
  exact Finset.sum_eq_zero fun s _ ↦ by rw [div_self (hpr s).ne', log_one, mul_zero]

/-- LS, footnote 17, p. 292: by strict concavity of the logarithm, `ent(π, q) > 0` for
`q ≠ π`. -/
theorem ls_ent_pos {pr q : S → ℝ} (hpr : ∀ s, 0 < pr s) (hq : ∀ s, 0 < q s)
    (hpr1 : ∑ s, pr s = 1) (hq1 : ∑ s, q s = 1) (hne : q ≠ pr) : 0 < ls_ent pr q := by
  obtain ⟨s₀, hs₀⟩ : ∃ s, q s ≠ pr s := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have key : ∀ s, pr s * log (q s / pr s) ≤ q s - pr s := fun s ↦ by
    have h := log_le_sub_one_of_pos (div_pos (hq s) (hpr s))
    have := mul_le_mul_of_nonneg_left h (hpr s).le
    rw [mul_sub, mul_div_cancel₀ _ (hpr s).ne', mul_one] at this
    exact this
  have key0 : pr s₀ * log (q s₀ / pr s₀) < q s₀ - pr s₀ := by
    have hne1 : q s₀ / pr s₀ ≠ 1 := fun h ↦ hs₀ ((div_eq_one_iff_eq (hpr s₀).ne').mp h)
    have h := log_lt_sub_one_of_pos (div_pos (hq s₀) (hpr s₀)) hne1
    have := mul_lt_mul_of_pos_left h (hpr s₀)
    rw [mul_sub, mul_div_cancel₀ _ (hpr s₀).ne', mul_one] at this
    exact this
  have hsum := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) ↦ key s)
    ⟨s₀, Finset.mem_univ _, key0⟩
  rw [Finset.sum_sub_distrib, hpr1, hq1, sub_self] at hsum
  have : ls_ent pr q = -∑ s, pr s * log (q s / pr s) := by
    rw [ls_ent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_neg, ← log_inv, inv_div]
  linarith

/-- LS, footnote 17, p. 292: relative entropy vanishes exactly at `q = π`. -/
theorem ls_ent_eq_zero_iff {pr q : S → ℝ} (hpr : ∀ s, 0 < pr s) (hq : ∀ s, 0 < q s)
    (hpr1 : ∑ s, pr s = 1) (hq1 : ∑ s, q s = 1) : ls_ent pr q = 0 ↔ q = pr := by
  constructor
  · intro h
    by_contra hne
    exact (ls_ent_pos hpr hq hpr1 hq1 hne).ne' h
  · rintro rfl
    exact ls_ent_self hpr

/-- LS, Appendix B.1, p. 293: the mean under `π` of the log-likelihood ratio
`log(π¹/πⁱ) = log(π/πⁱ) − log(π/π¹)` is `ent(π, πⁱ) − ent(π, π¹)`. -/
theorem ls_ent_sub {pr p1 q : S → ℝ} (hpr : ∀ s, 0 < pr s) (hp1 : ∀ s, 0 < p1 s)
    (hq : ∀ s, 0 < q s) :
    ∑ s, pr s * log (p1 s / q s) = ls_ent pr q - ls_ent pr p1 := by
  rw [ls_ent, ls_ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_sub, ← log_div (div_pos (hpr s) (hq s)).ne' (div_pos (hpr s) (hp1 s)).ne']
  congr 2
  field_simp
  rw [mul_div_mul_right _ _ (hpr s).ne']

/-- LS, Appendix C.2, p. 300 (Jensen's inequality for the logarithm): for a distribution `π` and
`Z > 0`, `Σ_s π(s) log Z(s) ≤ log Σ_s π(s) Z(s)`. -/
theorem ls_jensen_log {pr Z : S → ℝ} (hpr : ∀ s, 0 ≤ pr s) (hpr1 : ∑ s, pr s = 1)
    (hZ : ∀ s, 0 < Z s) : ∑ s, pr s * log (Z s) ≤ log (∑ s, pr s * Z s) := by
  have hA : 0 < ∑ s, pr s * Z s := by
    obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < pr s := by
      by_contra h
      push Not at h
      have : ∑ s, pr s = 0 := Finset.sum_eq_zero fun s _ ↦ le_antisymm (h s) (hpr s)
      linarith
    exact lt_of_lt_of_le (mul_pos hs₀ (hZ s₀))
      (Finset.single_le_sum (fun s _ ↦ mul_nonneg (hpr s) (hZ s).le) (Finset.mem_univ s₀))
  set A := ∑ s, pr s * Z s with hAdef
  have key : ∀ s, pr s * log (Z s / A) ≤ pr s * Z s / A - pr s := fun s ↦ by
    have h := log_le_sub_one_of_pos (div_pos (hZ s) hA)
    have := mul_le_mul_of_nonneg_left h (hpr s)
    rw [mul_sub, mul_one, ← mul_div_assoc] at this
    exact this
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ key s
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hAdef, div_self hA.ne', hpr1, sub_self]
    at hsum
  have : ∑ s, pr s * log (Z s / A) = ∑ s, pr s * log (Z s) - log A := by
    rw [show log A = ∑ s, pr s * log A by rw [← Finset.sum_mul, hpr1, one_mul],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [log_div (hZ s).ne' hA.ne']; ring
  linarith

/-- LS, Appendix C.2, p. 300 (strict Jensen): if `π(s) > 0` for every `s` and `Z > 0` is not
constant, then `Σ_s π(s) log Z(s) < log Σ_s π(s) Z(s)`. -/
theorem ls_jensen_log_strict {pr Z : S → ℝ} (hpr : ∀ s, 0 < pr s) (hpr1 : ∑ s, pr s = 1)
    (hZ : ∀ s, 0 < Z s) (hnc : ∃ s s', Z s ≠ Z s') :
    ∑ s, pr s * log (Z s) < log (∑ s, pr s * Z s) := by
  obtain ⟨s₁, s₂, h12⟩ := hnc
  have hA : 0 < ∑ s, pr s * Z s :=
    lt_of_lt_of_le (mul_pos (hpr s₁) (hZ s₁))
      (Finset.single_le_sum (fun s _ ↦ mul_nonneg (hpr s).le (hZ s).le) (Finset.mem_univ s₁))
  set A := ∑ s, pr s * Z s with hAdef
  obtain ⟨s₀, hs₀⟩ : ∃ s, Z s ≠ A := by
    by_contra h
    push Not at h
    exact h12 ((h s₁).trans (h s₂).symm)
  have key : ∀ s, pr s * log (Z s / A) ≤ pr s * Z s / A - pr s := fun s ↦ by
    have h := log_le_sub_one_of_pos (div_pos (hZ s) hA)
    have := mul_le_mul_of_nonneg_left h (hpr s).le
    rw [mul_sub, mul_one, ← mul_div_assoc] at this
    exact this
  have key0 : pr s₀ * log (Z s₀ / A) < pr s₀ * Z s₀ / A - pr s₀ := by
    have hne1 : Z s₀ / A ≠ 1 := fun h ↦ hs₀ ((div_eq_one_iff_eq hA.ne').mp h)
    have h := log_lt_sub_one_of_pos (div_pos (hZ s₀) hA) hne1
    have := mul_lt_mul_of_pos_left h (hpr s₀)
    rw [mul_sub, mul_one, ← mul_div_assoc] at this
    exact this
  have hsum := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) ↦ key s)
    ⟨s₀, Finset.mem_univ _, key0⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hAdef, div_self hA.ne', hpr1, sub_self]
    at hsum
  have : ∑ s, pr s * log (Z s / A) = ∑ s, pr s * log (Z s) - log A := by
    rw [show log A = ∑ s, pr s * log A by rw [← Finset.sum_mul, hpr1, one_mul],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [log_div (hZ s).ne' hA.ne']; ring
  linarith

end LS.CompleteMarkets
