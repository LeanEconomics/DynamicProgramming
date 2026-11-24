/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import StationaryDistributions.CDF

/-!
# Discretisation of the distribution function (Algorithm 8.4.2)

Heer and Maußner (HM), §8.4.1, pp. 442–449. The distribution of agents over the grid
`a₀ < a₁ < ⋯ < aₙ` (indices from `0`) in employment state `ε` has masses `ψ(ε, i)`; the
policy `a′(ε, aᵢ) = σ(ε, i)` is a real number, not necessarily on the grid. Proved here:

* the generalised inverse of a nondecreasing policy: `invIdx σ n y` is the number of grid
  points whose next-period assets are `≤ y`; for monotone `σ` these points are exactly the first
  `invIdx` ones (`invIdx_filter`), so the next-period CDF of the employment-`ε` agents at `y` is
  the current CDF at the generalised inverse `a′^{−1}(ε, y) = a_{invIdx−1}` (`eq_8_42_inverse`,
  `cdfAt_grid`), even when `a′` is not invertible (p. 443, footnote 21);
* the operator (8.42): `F′(ε′, y) = Σ_ε π(ε′|ε) F(ε, a′^{−1}(ε, y))` is the CDF of the
  next-period distribution (`eq_8_42`), with the book's boundary conventions: `F = 0` if the
  inverse is below `a_min` (`invIdx_eq_zero`) and `F = ` the whole mass if it is above `a_max`
  (`invIdx_eq_top`); mass is preserved and the normalisation of p. 444 restores the ergodic
  masses (`eq_8_42_mass`, `cdf_normalize`);
* the uniform-within-cell formulas: the density `ΔF/Δa` integrates to `ΔF` and (8.43)
  `∫ a f = ½ΔF(a_j + a_{j−1})` (`eq_8_43_mass`, `eq_8_43`), and the capital formula (8.44) is the
  exact mean of the distribution with these cell densities and an atom `F(a₀)` at `a₀`
  (`eq_8_44`).

The book makes no convergence claim for Algorithm 8.4.2 (it reports that convergence is "rather
the exception than the rule", p. 445); none is formalised.
-/

namespace HM.StationaryDistributions

open Finset

/-! ### The generalised inverse of a monotone policy -/

/-- The generalised inverse index: the first index `i` with `i > n` or `σ(i) > y`. For
nondecreasing `σ`, `{i ≤ n : σ(i) ≤ y} = {0, …, invIdx − 1}` and the generalised inverse
`a′^{−1}(y) = max{aᵢ : σ(i) ≤ y}` of p. 443 is `a_{invIdx−1}`. -/
noncomputable def invIdx (σ : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℕ := by
  classical
  exact Nat.find (⟨n + 1, Or.inl (Nat.lt_succ_self n)⟩ : ∃ i, n < i ∨ y < σ i)

theorem invIdx_spec (σ : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    n < invIdx σ n y ∨ y < σ (invIdx σ n y) := by
  classical
  unfold invIdx
  convert Nat.find_spec (⟨n + 1, Or.inl (Nat.lt_succ_self n)⟩ : ∃ i, n < i ∨ y < σ i)

theorem lt_invIdx {σ : ℕ → ℝ} {n : ℕ} {y : ℝ} {i : ℕ} (hi : i < invIdx σ n y) :
    i ≤ n ∧ σ i ≤ y := by
  classical
  have h : ¬ (n < i ∨ y < σ i) := by
    unfold invIdx at hi
    convert Nat.find_min (⟨n + 1, Or.inl (Nat.lt_succ_self n)⟩ : ∃ i, n < i ∨ y < σ i) hi
  rw [not_or, not_lt, not_lt] at h
  exact h

theorem invIdx_le (σ : ℕ → ℝ) (n : ℕ) (y : ℝ) : invIdx σ n y ≤ n + 1 := by
  classical
  unfold invIdx
  exact Nat.find_min' _ (Or.inl (Nat.lt_succ_self n))

/-- For `σ` nondecreasing on `{0, …, n}`, the grid points whose next-period assets are `≤ y`
are exactly the first `invIdx σ n y`. -/
theorem invIdx_filter {σ : ℕ → ℝ} {n : ℕ} (hσ : ∀ i j, i ≤ j → j ≤ n → σ i ≤ σ j) (y : ℝ) :
    (range (n + 1)).filter (fun i => σ i ≤ y) = range (invIdx σ n y) := by
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, hy⟩
    by_contra h
    rw [not_lt] at h
    rcases invIdx_spec σ n y with h' | h'
    · omega
    · have := hσ _ _ h (by omega)
      linarith
  · intro hi
    have := lt_invIdx hi
    exact ⟨by omega, this.2⟩

/-- HM, (8.42), p. 443: for nondecreasing `a′(ε, ·)`, the mass of agents with next-period assets
`≤ y` is the current cumulative mass up to the generalised inverse:
`Σ_{i≤n, σ(i)≤y} ψᵢ = Σ_{i<invIdx} ψᵢ`. -/
theorem eq_8_42_inverse {σ : ℕ → ℝ} {n : ℕ} (hσ : ∀ i j, i ≤ j → j ≤ n → σ i ≤ σ j)
    (ψ : ℕ → ℝ) (y : ℝ) :
    ∑ i ∈ range (n + 1), (if σ i ≤ y then ψ i else 0) = ∑ i ∈ range (invIdx σ n y), ψ i := by
  rw [← sum_filter, invIdx_filter hσ]

/-- HM, p. 444, boundary condition 1): if the inverse lies below `a_min` (`y < a′(a₀)`), the
next-period CDF is `0`. -/
theorem invIdx_eq_zero {σ : ℕ → ℝ} {n : ℕ} {y : ℝ} (h : y < σ 0) : invIdx σ n y = 0 := by
  by_contra h0
  have := (lt_invIdx (Nat.pos_of_ne_zero h0)).2
  linarith

/-- HM, p. 444, boundary condition 2): if the inverse lies above `a_max` (`a′(aₙ) ≤ y`), the
next-period CDF is the whole mass `Σ_{i≤n} ψᵢ`. -/
theorem invIdx_eq_top {σ : ℕ → ℝ} {n : ℕ} (hσ : ∀ i j, i ≤ j → j ≤ n → σ i ≤ σ j) {y : ℝ}
    (h : σ n ≤ y) : invIdx σ n y = n + 1 := by
  refine le_antisymm (invIdx_le σ n y) ?_
  by_contra hlt
  rw [not_le] at hlt
  rcases invIdx_spec σ n y with h' | h'
  · omega
  · have := hσ _ _ (by omega : invIdx σ n y ≤ n) le_rfl
    linarith

/-- The CDF of a grid distribution at a real argument: `F(x) = Σ_{aᵢ ≤ x} ψᵢ`. -/
noncomputable def cdfAt (a : ℕ → ℝ) (n : ℕ) (ψ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), if a i ≤ x then ψ i else 0

/-- On a strictly increasing grid, `F(a_j) = Σ_{i≤j} ψᵢ` (the `cdf` of
`DPExtensions.StationaryDistributions`); hence for `invIdx ≥ 1` the right side of
`eq_8_42_inverse` is `F(a′^{−1}(y))` with `a′^{−1}(y) = a_{invIdx−1}`. -/
theorem cdfAt_grid {a : ℕ → ℝ} (ha : StrictMono a) {n j : ℕ} (hj : j ≤ n) (ψ : ℕ → ℝ) :
    cdfAt a n ψ (a j) = DPExtensions.StationaryDistributions.cdf ψ j := by
  rw [cdfAt, DPExtensions.StationaryDistributions.cdf, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, ha.le_iff_le]
  omega

/-- HM, (8.42), p. 443: the next-period CDF `F′(ε′, y) = Σ_ε π(ε′|ε) Σ_{i≤n, a′(ε,aᵢ)≤y} ψ(ε, i)`
(the push-forward of the current distribution) equals
`Σ_ε π(ε′|ε) F(ε, a′^{−1}(ε, y))` for nondecreasing policies. -/
theorem eq_8_42 {E : Type*} [Fintype E] (π : E → E → ℝ) {σ : E → ℕ → ℝ} {n : ℕ}
    (hσ : ∀ e i j, i ≤ j → j ≤ n → σ e i ≤ σ e j) (ψ : E → ℕ → ℝ) (e' : E) (y : ℝ) :
    ∑ e, π e e' * ∑ i ∈ range (n + 1), (if σ e i ≤ y then ψ e i else 0) =
      ∑ e, π e e' * ∑ i ∈ range (invIdx (σ e) n y), ψ e i := by
  refine sum_congr rfl fun e _ => ?_
  rw [eq_8_42_inverse (hσ e)]

/-- HM, p. 444: above the largest next-period asset level, (8.42) returns the masses
`Σ_ε π(ε′|ε)g(ε)`, which is `g(ε′)` when `g` is the ergodic distribution of `π`. -/
theorem eq_8_42_mass {E : Type*} [Fintype E] (π : E → E → ℝ) {σ : E → ℕ → ℝ} {n : ℕ}
    (hσ : ∀ e i j, i ≤ j → j ≤ n → σ e i ≤ σ e j) (ψ : E → ℕ → ℝ) (g : E → ℝ)
    (hg : ∀ e, ∑ i ∈ range (n + 1), ψ e i = g e) (hstat : ∀ e', ∑ e, π e e' * g e = g e')
    (e' : E) {y : ℝ} (hy : ∀ e, σ e n ≤ y) :
    ∑ e, π e e' * ∑ i ∈ range (n + 1), (if σ e i ≤ y then ψ e i else 0) = g e' := by
  rw [eq_8_42 π hσ]
  simp only [invIdx_eq_top (hσ _) (hy _), hg]
  rw [← hstat e']

/-- HM, p. 444: the normalisation `F(ε, ·) ↦ g(ε)/F(ε, a_max) · F(ε, ·)` restores the ergodic
mass `g(ε)` at `a_max`. -/
theorem cdf_normalize {Fmax g : ℝ} (h : Fmax ≠ 0) : g / Fmax * Fmax = g :=
  div_mul_cancel₀ g h

/-! ### Uniform density within cells: (8.43)–(8.44) -/

/-- HM, p. 448: the uniform density `ΔF/(a_j − a_{j−1})` on `[a_{j−1}, a_j]` integrates to
`ΔF`. -/
theorem eq_8_43_mass {lo hi Δ : ℝ} (h : lo ≠ hi) : ∫ _ in lo..hi, Δ / (hi - lo) = Δ := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have : hi - lo ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  field_simp

/-- HM, (8.43), p. 444: `∫_{a_{j−1}}^{a_j} a · ΔF/(a_j − a_{j−1}) da = ½ΔF(a_j + a_{j−1})`. -/
theorem eq_8_43 {lo hi Δ : ℝ} (h : lo ≠ hi) :
    ∫ x in lo..hi, x * (Δ / (hi - lo)) = Δ * (hi + lo) / 2 := by
  rw [intervalIntegral.integral_mul_const, integral_id]
  have : hi - lo ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  field_simp
  ring

/-- HM, (8.44), p. 445: the capital formula
`Σ_{j=1}^{m}(F(a_j) − F(a_{j−1}))(a_j + a_{j−1})/2 + F(a₀)a₀` is the exact mean of the
distribution with an atom `F(a₀)` at `a₀` and uniform densities on the cells. -/
theorem eq_8_44 {a F : ℕ → ℝ} (ha : StrictMono a) (m : ℕ) :
    ∑ j ∈ range m, (∫ x in a j..a (j + 1), x * ((F (j + 1) - F j) / (a (j + 1) - a j))) +
        F 0 * a 0 =
      ∑ j ∈ range m, (F (j + 1) - F j) * (a (j + 1) + a j) / 2 + F 0 * a 0 := by
  rw [add_left_inj]
  exact Finset.sum_congr rfl fun j _ => eq_8_43 (ha (Nat.lt_add_one j)).ne

end HM.StationaryDistributions
