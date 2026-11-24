/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.Power

/-!
# Richardson's extrapolation

HM, §14.2.1, pp. 794–795: (14.8) and Algorithm 14.2.1.

A formula `D(h)` approximates `D̄` to order `k` in the variable `h^q` (`q = 1` in (14.8), `q = 2`
for the central difference) when `D(h) − D̄ = ∑_{j ≤ N} cⱼ h^{q(k + j)} + R(h)` with
`|R(h)| ≤ M h^{q(k + N + 1)}` for `0 < h ≤ h₀`. The extrapolation
`D_{k+1}(h) = D(h/2) + (D(h/2) − D(h))/(2^{qk} − 1)` (`richStep`) kills the leading term:

* `eq_14_8`: `D_{k+1}` has an expansion of order `k + 1` with the coefficients `richCoef` and an
  explicit remainder constant;
* `eq_14_8_coeffs`: for `q = 1` the two leading coefficients are `−c₂/(2(2ᵏ − 1))` and
  `−3c₃/(4(2ᵏ − 1))`, as printed in the book's error formula (the book's `c₁, c₂, c₃` are our
  `c 0, c 1, c 2`);
* `algorithm_14_2_1`: the columns of the table of Algorithm 14.2.1 (`richCol`) have order
  `k + j` after `j` extrapolations (by induction, as the book suggests), so `a_{1,k+1}` has order
  `k + 1` for a first-order `D`; the even-power variant with `4ʲ − 1` is the case `q = 2`;
* `algorithm_14_2_1_table`: the table entries `a_{i,j} = richCol j (h/2^{i−1})` obey Step 3.

**Departures.** The book writes the expansion as an infinite series
`c₁hᵏ + c₂hᵏ⁺¹ + c₃hᵏ⁺³ + …`; we use a finite expansion with a bounded remainder (no
convergence of the series is needed), and the printed exponent `k + 3` is `k + 2` (the book's
own error formula uses `hᵏ⁺²`). The relative-error stopping rule after Step 3 is a heuristic
with no claim attached and is not formalised.
-/

namespace HM.DifferentiationIntegration

open Finset

/-- HM, (14.8), p. 794: one Richardson step `D(h/2) + (D(h/2) − D(h))/(r − 1)` with ratio
`r = 2^{qk}`. -/
noncomputable def richStep (D : ℝ → ℝ) (r h : ℝ) : ℝ := D (h / 2) + (D (h / 2) - D h) / (r - 1)

/-- HM, p. 794: the coefficients of the extrapolated expansion,
`c′ⱼ = c_{j+1} (2^{−q(j+1)} − 1)/(2^{qk} − 1)`. -/
noncomputable def richCoef (c : ℕ → ℝ) (q k j : ℕ) : ℝ :=
  c (j + 1) * (((2 : ℝ) ^ (q * (j + 1)))⁻¹ - 1) / (2 ^ (q * k) - 1)

/-- HM, (14.8), p. 794: if `D(h) − D̄ = ∑_{j ≤ N} cⱼ h^{q(k+j)} + R(h)` with
`|R(h)| ≤ M h^{q(k+N+1)}` on `(0, h₀]` (`q, k ≥ 1`), then the extrapolation with `r = 2^{qk}`
satisfies `D_{k+1}(h) − D̄ = ∑_{j < N} c′ⱼ h^{q(k+1+j)} + R′(h)` with
`|R′(h)| ≤ M (2^{−q(N+1)} + 1)/(2^{qk} − 1) · h^{q(k+N+1)}`: the order rises from `k` to `k + 1`. -/
theorem eq_14_8 {D : ℝ → ℝ} {Dbar M h₀ : ℝ} {c : ℕ → ℝ} {q k N : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hexp : ∀ h ∈ Set.Ioc 0 h₀,
      |D h - Dbar - ∑ j ∈ range (N + 1), c j * h ^ (q * (k + j))| ≤ M * h ^ (q * (k + N + 1))) :
    ∀ h ∈ Set.Ioc 0 h₀,
      |richStep D (2 ^ (q * k)) h - Dbar - ∑ j ∈ range N, richCoef c q k j * h ^ (q * (k + 1 + j))|
        ≤ M * (((2 : ℝ) ^ (q * (N + 1)))⁻¹ + 1) / (2 ^ (q * k) - 1) * h ^ (q * (k + N + 1)) := by
  intro h hh
  have hh2 : h / 2 ∈ Set.Ioc 0 h₀ := ⟨by linarith [hh.1], by linarith [hh.1, hh.2]⟩
  set r : ℝ := 2 ^ (q * k) with hr
  have hr1 : 1 < r := one_lt_pow₀ (by norm_num) (Nat.mul_ne_zero hq.ne' hk.ne')
  have hr0 : 0 < r - 1 := by linarith
  set E : ℝ → ℝ := fun t => D t - Dbar - ∑ j ∈ range (N + 1), c j * t ^ (q * (k + j)) with hE
  have hsplit : richStep D r h - Dbar -
      ∑ j ∈ range N, richCoef c q k j * h ^ (q * (k + 1 + j)) =
        (r * E (h / 2) - E h) / (r - 1) := by
    have hterm : ∀ j : ℕ, r * (h / 2) ^ (q * (k + j)) =
        h ^ (q * (k + j)) * (((2 : ℝ) ^ (q * j))⁻¹) := by
      intro j
      rw [hr, div_pow, show q * (k + j) = q * k + q * j by ring, pow_add, pow_add]
      field_simp
    have hsum : ∑ j ∈ range (N + 1), c j * (r * (h / 2) ^ (q * (k + j)) - h ^ (q * (k + j))) =
        (r - 1) * ∑ j ∈ range N, richCoef c q k j * h ^ (q * (k + 1 + j)) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have h0 : c 0 * (r * (h / 2) ^ (q * (k + 0)) - h ^ (q * (k + 0))) = 0 := by
        rw [hterm 0]; simp
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm (j + 1), richCoef, ← hr, show k + 1 + j = k + (j + 1) by ring]
      field_simp [hr0.ne']
    have hs : ∑ j ∈ range (N + 1), c j * (r * (h / 2) ^ (q * (k + j)) - h ^ (q * (k + j))) =
        r * ∑ j ∈ range (N + 1), c j * (h / 2) ^ (q * (k + j)) -
          ∑ j ∈ range (N + 1), c j * h ^ (q * (k + j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hQ : (D (h / 2) - D h) / (r - 1) * (r - 1) = D (h / 2) - D h :=
      div_mul_cancel₀ _ hr0.ne'
    simp only [hE, richStep]
    rw [eq_div_iff hr0.ne']
    linear_combination hQ + hsum - hs
  rw [hsplit, abs_div, abs_of_pos hr0]
  have b1 := hexp (h / 2) hh2
  have b2 := hexp h hh
  have hrE : |r * E (h / 2) - E h| ≤
      M * (((2 : ℝ) ^ (q * (N + 1)))⁻¹ + 1) * h ^ (q * (k + N + 1)) := by
    have e1 : r * (h / 2) ^ (q * (k + N + 1)) =
        h ^ (q * (k + N + 1)) * ((2 : ℝ) ^ (q * (N + 1)))⁻¹ := by
      rw [hr, div_pow, show q * (k + N + 1) = q * k + q * (N + 1) by ring, pow_add, pow_add]
      field_simp
    calc |r * E (h / 2) - E h| ≤ |r * E (h / 2)| + |E h| := abs_sub _ _
      _ = r * |E (h / 2)| + |E h| := by rw [abs_mul, abs_of_pos (by linarith)]
      _ ≤ r * (M * (h / 2) ^ (q * (k + N + 1))) + M * h ^ (q * (k + N + 1)) := by
          gcongr
      _ = M * (((2 : ℝ) ^ (q * (N + 1)))⁻¹ + 1) * h ^ (q * (k + N + 1)) := by
          rw [mul_left_comm, e1]; ring
  calc |r * E (h / 2) - E h| / (r - 1)
      ≤ M * (((2 : ℝ) ^ (q * (N + 1)))⁻¹ + 1) * h ^ (q * (k + N + 1)) / (r - 1) :=
        div_le_div_of_nonneg_right hrE hr0.le
    _ = _ := by ring

/-- HM, p. 794: for `q = 1` the leading coefficients of `D_{k+1} − D̄` are
`−c₂/(2(2ᵏ − 1))` (at `hᵏ⁺¹`) and `−3c₃/(4(2ᵏ − 1))` (at `hᵏ⁺²`). -/
theorem eq_14_8_coeffs (c : ℕ → ℝ) (k : ℕ) :
    richCoef c 1 k 0 = -c 1 / (2 * (2 ^ k - 1)) ∧
      richCoef c 1 k 1 = -(3 * c 2) / (4 * (2 ^ k - 1)) := by
  constructor
  · rw [richCoef, show ((2 : ℝ) ^ (1 * (0 + 1)))⁻¹ - 1 = -1 / 2 by norm_num,
      div_mul_eq_div_div, one_mul]
    congr 1
    ring
  · rw [richCoef, show ((2 : ℝ) ^ (1 * (1 + 1)))⁻¹ - 1 = -3 / 4 by norm_num,
      div_mul_eq_div_div, one_mul]
    congr 1
    ring

/-- HM, Algorithm 14.2.1, p. 795: column `j` of the extrapolation table, as a function of the
step: `richCol 0 = D` and `richCol (j + 1) h = richCol j (h/2) + (richCol j (h/2) − richCol j h)/
(2^{q(k+j)} − 1)` (the book: `k = q = 1`, divisor `2ʲ − 1`; the even-power variant `q = 2`,
divisor `4ʲ − 1`). -/
noncomputable def richCol (D : ℝ → ℝ) (q k : ℕ) : ℕ → ℝ → ℝ
  | 0 => D
  | j + 1 => fun h => richStep (richCol D q k j) (2 ^ (q * (k + j))) h

/-- HM, Algorithm 14.2.1, Steps 2–3, p. 795: the entries `a_{i,j} = richCol (j−1) (h/2^{i−1})`
(here 0-based: `a i j = richCol j (h/2^i)`) satisfy the recursion of Step 3,
`a_{i,j+1} = a_{i+1,j} + (a_{i+1,j} − a_{i,j})/(2^{q(k+j)} − 1)`, and `a_{i,0} = D(h/2^i)`. -/
theorem algorithm_14_2_1_table (D : ℝ → ℝ) (q k i j : ℕ) (h : ℝ) :
    richCol D q k 0 (h / 2 ^ i) = D (h / 2 ^ i) ∧
      richCol D q k (j + 1) (h / 2 ^ i) = richCol D q k j (h / 2 ^ (i + 1)) +
        (richCol D q k j (h / 2 ^ (i + 1)) - richCol D q k j (h / 2 ^ i)) /
          (2 ^ (q * (k + j)) - 1) := by
  refine ⟨rfl, ?_⟩
  have e : h / 2 ^ i / 2 = h / 2 ^ (i + 1) := by rw [pow_succ, div_div]
  simp only [richCol, richStep, e]

/-- HM, Algorithm 14.2.1, p. 795 (the order claim, by induction over the columns): if `D` has an
expansion of order `k` in `h^q` with `N + j + 1` terms and remainder `O(h^{q(k+N+j+1)})` on
`(0, h₀]`, then column `j` has an expansion of order `k + j` with `N + 1` terms and a remainder of
the same order. With `k = q = 1` the returned `a_{1,k+1}` has order `k + 1`; with `q = 2` (the
central difference, divisor `4ʲ − 1`) it has order `2(k + 1)` in `h`. -/
theorem algorithm_14_2_1 {D : ℝ → ℝ} {Dbar h₀ : ℝ} {q k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    ∀ j N : ℕ, ∀ (c : ℕ → ℝ) (M : ℝ), (∀ h ∈ Set.Ioc 0 h₀,
      |D h - Dbar - ∑ l ∈ range (N + j + 1), c l * h ^ (q * (k + l))| ≤
        M * h ^ (q * (k + N + j + 1))) →
    ∃ (c' : ℕ → ℝ) (M' : ℝ), ∀ h ∈ Set.Ioc 0 h₀,
      |richCol D q k j h - Dbar - ∑ l ∈ range (N + 1), c' l * h ^ (q * (k + j + l))| ≤
        M' * h ^ (q * (k + N + j + 1)) := by
  intro j
  induction j with
  | zero =>
    intro N c M hD
    exact ⟨c, M, fun h hh => by simpa [richCol] using hD h hh⟩
  | succ j ih =>
    intro N c M hD
    obtain ⟨c', M', hc'⟩ := ih (N + 1) c M (by
      intro h hh
      have := hD h hh
      rw [show N + (j + 1) + 1 = N + 1 + j + 1 by ring,
        show k + N + (j + 1) + 1 = k + (N + 1) + j + 1 by ring] at this
      exact this)
    have hstep := eq_14_8 (D := richCol D q k j) (k := k + j) (N := N + 1) (c := c') (M := M') hq
      (by omega) (by
        intro h hh
        have := hc' h hh
        rw [show k + (N + 1) + j + 1 = k + j + (N + 1) + 1 by ring] at this
        exact this)
    refine ⟨richCoef c' q (k + j), M' * (((2 : ℝ) ^ (q * (N + 1 + 1)))⁻¹ + 1) /
      (2 ^ (q * (k + j)) - 1), fun h hh => ?_⟩
    have := hstep h hh
    have e1 : ∀ l, k + j + 1 + l = k + (j + 1) + l := fun l => by ring
    have e2 : k + j + (N + 1) + 1 = k + N + (j + 1) + 1 := by ring
    simp only [e1, e2] at this
    exact this

end HM.DifferentiationIntegration
