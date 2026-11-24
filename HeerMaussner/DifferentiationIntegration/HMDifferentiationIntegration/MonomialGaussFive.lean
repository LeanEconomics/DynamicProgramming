/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.MonomialGauss

/-!
# Degree-5 monomial rules for Gaussian expectations

HM, §14.4.3, pp. 807–809, (14.38)–(14.41) (Stroud (1971), p. 317). Write `P = π^{n/2}`.

* (14.38), corrected: with `r = √((n + 2)/2)` and `s = √(n + 2)/2`,
  `2P/(n + 2) g(0) + (4 − n)P/(2(n + 2)²) ∑ⱼ [g(reⱼ) + g(−reⱼ)] + P/(n + 2)² ∑_{s ∈ S} g(s)` has
  degree 5 (`eq_14_38`) and `2n² + 1` nodes (`eq_14_38_card`). The printed `s = √((n + 2)/2)`
  makes the rule wrong already for `z₁²` when `n ≥ 2` (`eq_14_38_printed_counterexample`).
* (14.39): the expectation form, exact for `g(√2Ωz + µ) = z^α`, `|α| ≤ 5` (`eq_14_39`).
* (14.40), `n ≥ 3`: `4P/(n + 2)² ∑ⱼ [g(qeⱼ) + g(−qeⱼ)] + (n − 2)²P/(2ⁿ(n + 2)²) ∑_{v ∈ V} g(tv)`,
  `q = √((n + 2)/4)`, `t = √((n + 2)/(2(n − 2)))`, has degree 5 (`eq_14_40`).
* (14.41): the expectation form with the corrected weight `(n − 2)²/(2ⁿ(n + 2)²)` (`eq_14_41`);
  the printed weight `(n − 2)/(2ⁿ(n + 2)²)` gives total weight `(9n − 2)/(n + 2)² ≠ 1` for `n ≥ 4`
  (`eq_14_41_printed_counterexample`).

**Departures.** The book's text calls (14.38) "the formula of degree 5 with `2ⁿ + 1` nodes" (its
heading says `2n² + 1`, which is right) and heads (14.40) "Degree 5, `2N² + 2N` nodes" (it has
`2n + 2ⁿ`); (14.40)–(14.41) need `n ≥ 3`, which is unstated. In (14.41) the stray `1` in
`√(n + 2)1Ωeⱼ` is dropped and `√(n + 2)Ωeⱼ/√2` is written `√((n + 2)/2) Ωeⱼ`.
-/

namespace HM.DifferentiationIntegration

open MeasureTheory Matrix Real Finset

/-- The corrected (14.38) as an `msRule`. -/
noncomputable def mgRule38 (n : ℕ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  msRule (2 * (√π) ^ n / (n + 2)) ((4 - n) * (√π) ^ n / (2 * (n + 2) ^ 2)) √((n + 2) / 2) 0 0
    ((√π) ^ n / (n + 2) ^ 2) (√(n + 2) / 2) g

/-- (14.38) as printed, with `s = √((n + 2)/2)`. -/
noncomputable def mgRule38Printed (n : ℕ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  msRule (2 * (√π) ^ n / (n + 2)) ((4 - n) * (√π) ^ n / (2 * (n + 2) ^ 2)) √((n + 2) / 2) 0 0
    ((√π) ^ n / (n + 2) ^ 2) √((n + 2) / 2) g

/-- **(14.38)** (HM, p. 808; Stroud, p. 317), corrected node `s = √(n + 2)/2`: for `n ≥ 1` the
rule has degree 5 for `I`. -/
theorem eq_14_38 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => mgRule38 n (msMono α)) (fun α => gaussInt (msMono α)) 5 := by
  obtain ⟨h0, -, -, -⟩ := gauss_moment_values
  obtain ⟨p2, p4, p6⟩ := gauss_moment_pow hn
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have hN : (0 : ℝ) < n + 2 := by positivity
  have hr2 : √(((n : ℝ) + 2) / 2) ^ 2 = (n + 2) / 2 := Real.sq_sqrt (by positivity)
  have hs2 : (√((n : ℝ) + 2) / 2) ^ 2 = (n + 2) / 4 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hP : (0 : ℝ) < (√π) ^ n := by positivity
  have sq6 : ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 := fun x => by ring
  constructor
  · intro α hα
    beta_reduce
    rw [gauss_mono_integral, mgRule38]
    refine ms_exact5 gaussMoment (fun k hk => gauss_moment_odd hk) ?_ ?_ ?_ ?_ α hα
    · rw [h0, hn1]; field_simp; ring
    · rw [p2, hn1, hr2, hs2]; field_simp; ring
    · rw [p4, hn1, show √(((n : ℝ) + 2) / 2) ^ 4 = (√(((n : ℝ) + 2) / 2) ^ 2) ^ 2 by ring,
        show (√((n : ℝ) + 2) / 2) ^ 4 = ((√((n : ℝ) + 2) / 2) ^ 2) ^ 2 by ring, hr2, hs2]
      field_simp; ring
    · intro h2
      rw [gauss_moment_pow22 h2,
        show (√((n : ℝ) + 2) / 2) ^ 4 = ((√((n : ℝ) + 2) / 2) ^ 2) ^ 2 by ring, hs2]
      field_simp; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 6, by simp, ?_⟩
    beta_reduce
    set N : ℝ := ((m + 1 : ℕ) : ℝ) with hNdef
    rw [mgRule38, ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), gauss_mono_integral,
      ms_prod_single, p6, hn1, sq6 (√((N + 2) / 2)), sq6 (√(N + 2) / 2), hr2, hs2]
    intro h
    have hL : 2 * ((N + 2) / 2) ^ 3 * ((4 - N) * (√π) ^ (m + 1) / (2 * (N + 2) ^ 2)) +
        2 ^ (m + 1) * 0 ^ 6 * 0 + 4 * (N - 1) * ((N + 2) / 4) ^ 3 *
          ((√π) ^ (m + 1) / (N + 2) ^ 2) =
        (√π) ^ (m + 1) * ((N + 2) * (7 - N) / 16) := by
      field_simp; ring
    rw [hL] at h
    have h' : (N + 2) * (7 - N) = 30 := by
      have := mul_left_cancel₀ hP.ne' (h.trans (by ring : 15 * (√π) ^ (m + 1) / 8 =
        (√π) ^ (m + 1) * (30 / 16)))
      linarith
    nlinarith [sq_nonneg (N - 5 / 2)]

/-- HM, p. 807: (14.38) has `1 + 2n + 2n(n − 1) = 2n² + 1` nodes (the set `S` has `2n(n − 1)`). -/
theorem eq_14_38_card {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    1 + 2 * (n : ℝ) + msPairSum (n := n) s (fun _ => 1) = 2 * n ^ 2 + 1 := by
  rw [ms_pairSum_one, Nat.cast_sub hn]
  push_cast
  ring

/-- HM, (14.38), p. 807, as printed (`s = √((n + 2)/2)`): for `n ≥ 2` the rule is not exact for
`z₁²`; it gives `3nπ^{n/2}/(2(n + 2))` instead of `π^{n/2}/2`. -/
theorem eq_14_38_printed_counterexample {n : ℕ} (hn : 2 ≤ n) :
    mgRule38Printed n (msMono (Pi.single ⟨0, by omega⟩ 2)) ≠
      gaussInt (msMono (Pi.single (⟨0, by omega⟩ : Fin n) 2)) := by
  obtain ⟨p2, -, -⟩ := gauss_moment_pow (n := n) (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr2 : √(((n : ℝ) + 2) / 2) ^ 2 = (n + 2) / 2 := Real.sq_sqrt (by positivity)
  have hP : (0 : ℝ) < (√π) ^ n := by positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [mgRule38Printed, ms_rule_single _ _ _ _ _ _ _ _ (by norm_num) even_two, gauss_mono_integral,
    ms_prod_single, p2, hn1, hr2]
  intro h
  have hL : 2 * (((n : ℝ) + 2) / 2) * ((4 - (n : ℝ)) * (√π) ^ n / (2 * ((n : ℝ) + 2) ^ 2)) +
      2 ^ n * 0 ^ 2 * 0 + 4 * ((n : ℝ) - 1) * (((n : ℝ) + 2) / 2) * ((√π) ^ n / ((n : ℝ) + 2) ^ 2) =
      (√π) ^ n * (3 * n / (2 * (n + 2))) := by
    field_simp; ring
  rw [hL] at h
  have h' : 3 * (n : ℝ) / (2 * (n + 2)) = 1 / 2 := by
    have := mul_left_cancel₀ hP.ne' (h.trans (by ring : (√π) ^ n / 2 = (√π) ^ n * (1 / 2)))
    exact this
  field_simp at h'
  linarith

/-- HM, (14.39), p. 808: the expectation form of (14.38),
`2/(n + 2) g(µ) + (4 − n)/(2(n + 2)²) ∑ⱼ [g(√(n + 2)Ωeⱼ + µ) + g(−√(n + 2)Ωeⱼ + µ)] +
1/(n + 2)² ∑_{s ∈ S} g(√2Ωs + µ)`. -/
noncomputable def mgRule39 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  2 / (n + 2) * g mu + (4 - n) / (2 * (n + 2) ^ 2) *
    ∑ j, (g (√(n + 2) • (Ω *ᵥ Pi.single j 1) + mu) +
      g ((-√(n + 2)) • (Ω *ᵥ Pi.single j 1) + mu)) +
    1 / (n + 2) ^ 2 * ∑ i, ∑ j ∈ Ioi i, ∑ b : Bool × Bool,
      g (√2 • (Ω *ᵥ msPairNode (√(n + 2) / 2) i j b) + mu)

/-- **(14.39)** (HM, p. 808): (14.39) is `π^{−n/2}` times the corrected (14.38) applied to
`g(√2Ωz + µ)`, and gives `E g(x)` exactly whenever `g(√2Ωz + µ) = z^α` with `|α| ≤ 5`. -/
theorem eq_14_39 {n : ℕ} (hn : 1 ≤ n) (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) (g : (Fin n → ℝ) → ℝ) :
    mgRule39 Ω mu g = ((√π) ^ n)⁻¹ * mgRule38 n (fun z => g ((√2 • Ω) *ᵥ z + mu)) ∧
      ∀ α : Fin n → ℕ, ∑ k, α k ≤ 5 → (∀ z, g ((√2 • Ω) *ᵥ z + mu) = msMono α z) →
        ∫ x, g x * geDensity mu Ω x = mgRule39 Ω mu g := by
  have hs : √2 * √(((n : ℝ) + 2) / 2) = √(n + 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have ha : g ((√2 • Ω) *ᵥ 0 + mu) = g mu := by simp
  have hb : msAxisSum √(((n : ℝ) + 2) / 2) (fun z => g ((√2 • Ω) *ᵥ z + mu)) =
      ∑ j, (g (√(n + 2) • (Ω *ᵥ Pi.single j 1) + mu) +
        g ((-√(n + 2)) • (Ω *ᵥ Pi.single j 1) + mu)) := by
    unfold msAxisSum
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [mg_axis_map, mg_axis_map, hs, mul_neg, hs]
  have hc : msPairSum (√((n : ℝ) + 2) / 2) (fun z => g ((√2 • Ω) *ᵥ z + mu)) =
      ∑ i, ∑ j ∈ Ioi i, ∑ b : Bool × Bool,
        g (√2 • (Ω *ᵥ msPairNode (√(n + 2) / 2) i j b) + mu) := by
    unfold msPairSum
    simp only [smul_mulVec]
  have hform : mgRule39 Ω mu g = ((√π) ^ n)⁻¹ * mgRule38 n (fun z => g ((√2 • Ω) *ᵥ z + mu)) := by
    rw [mgRule39, mgRule38, msRule, ha, hb, hc]
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hform, fun α hα hg => ?_⟩
  rw [eq_14_29 mu hΩ g, hform]
  congr 1
  have h := (eq_14_38 hn).1 α hα
  simp only at h
  rw [show (fun z => g ((√2 • Ω) *ᵥ z + mu)) = msMono α from funext hg, h, gaussInt]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hg])

/-- The rule (14.40) as an `msRule` (`n ≥ 3`). -/
noncomputable def mgRule40 (n : ℕ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  msRule 0 (4 * (√π) ^ n / (n + 2) ^ 2) √((n + 2) / 4)
    ((n - 2) ^ 2 * (√π) ^ n / (2 ^ n * (n + 2) ^ 2)) √((n + 2) / (2 * (n - 2))) 0 0 g

/-- **(14.40)** (HM, p. 808): for `n ≥ 3` the rule
`4π^{n/2}/(n + 2)² ∑ⱼ [g(√((n + 2)/4)eⱼ) + g(−√((n + 2)/4)eⱼ)] +
(n − 2)²π^{n/2}/(2ⁿ(n + 2)²) ∑_{v ∈ V} g(v√((n + 2)/(2(n − 2))))` has degree 5 for `I`. -/
theorem eq_14_40 {n : ℕ} (hn : 3 ≤ n) :
    msHasDegree (n := n) (fun α => mgRule40 n (msMono α)) (fun α => gaussInt (msMono α)) 5 := by
  obtain ⟨h0, -, -, -⟩ := gauss_moment_values
  obtain ⟨p2, p4, p6⟩ := gauss_moment_pow (n := n) (by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n - 2 := by linarith
  have hr2 : √(((n : ℝ) + 2) / 4) ^ 2 = (n + 2) / 4 := Real.sq_sqrt (by positivity)
  have ht2 : √(((n : ℝ) + 2) / (2 * (n - 2))) ^ 2 = (n + 2) / (2 * (n - 2)) :=
    Real.sq_sqrt (by positivity)
  have hP : (0 : ℝ) < (√π) ^ n := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have sq4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  have sq6 : ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 := fun x => by ring
  constructor
  · intro α hα
    beta_reduce
    rw [gauss_mono_integral, mgRule40]
    refine ms_exact5 gaussMoment (fun k hk => gauss_moment_odd hk) ?_ ?_ ?_ ?_ α hα
    · rw [h0]; field_simp; ring
    · rw [p2, hr2, ht2]; field_simp; ring
    · rw [p4, sq4, sq4, hr2, ht2]; field_simp; ring
    · intro h2
      rw [gauss_moment_pow22 h2, sq4, ht2]; field_simp; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 6, by simp, ?_⟩
    beta_reduce
    rw [mgRule40, ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), gauss_mono_integral,
      ms_prod_single, p6, sq6, sq6, hr2, ht2]
    intro h
    set N : ℝ := ((m + 1 : ℕ) : ℝ) with hNdef
    have hL : 2 * ((N + 2) / 4) ^ 3 * (4 * (√π) ^ (m + 1) / (N + 2) ^ 2) +
        2 ^ (m + 1) * ((N + 2) / (2 * (N - 2))) ^ 3 *
          ((N - 2) ^ 2 * (√π) ^ (m + 1) / (2 ^ (m + 1) * (N + 2) ^ 2)) +
        4 * ((m + 1 - 1 : ℕ) : ℝ) * 0 ^ 6 * 0 =
        (√π) ^ (m + 1) * ((N + 2) * (N - 1) / (8 * (N - 2))) := by
      field_simp; ring
    rw [hL] at h
    have h' : (N + 2) * (N - 1) = 15 * (N - 2) := by
      have := mul_left_cancel₀ hP.ne' (h.trans (by ring : 15 * (√π) ^ (m + 1) / 8 =
        (√π) ^ (m + 1) * (15 / 8)))
      field_simp at this
      linarith
    -- `(N − 7)² = 21` has no natural solution
    have key : (N - 7) ^ 2 = 21 := by nlinarith
    rcases (by omega : m + 1 ≤ 2 ∨ (3 ≤ m + 1 ∧ m + 1 ≤ 11) ∨ 12 ≤ m + 1) with h1 | h1 | h1
    · have : N ≤ 2 := by rw [hNdef]; exact_mod_cast h1
      nlinarith
    · have a : 3 ≤ N := by rw [hNdef]; exact_mod_cast h1.1
      have b : N ≤ 11 := by rw [hNdef]; exact_mod_cast h1.2
      -- then `N ∈ {3, …, 11}` and `(N − 7)² ∈ {0, 1, 4, 9, 16}`
      have hint : ∃ k : ℕ, N = k ∧ 3 ≤ k ∧ k ≤ 11 := ⟨m + 1, rfl, h1.1, h1.2⟩
      obtain ⟨k, hk, hk3, hk11⟩ := hint
      rw [hk] at key
      interval_cases k <;> norm_num at key
    · have : 12 ≤ N := by rw [hNdef]; exact_mod_cast h1
      nlinarith

/-- HM, (14.41), p. 809 (corrected weight `(n − 2)²/(2ⁿ(n + 2)²)`): the expectation form
`4/(n + 2)² ∑ⱼ [g(√((n + 2)/2)Ωeⱼ + µ) + g(−√((n + 2)/2)Ωeⱼ + µ)] +
(n − 2)²/(2ⁿ(n + 2)²) ∑_{v ∈ V} g(√((n + 2)/(n − 2)) Ωv + µ)`. -/
noncomputable def mgRule41 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  4 / (n + 2) ^ 2 * ∑ j, (g (√((n + 2) / 2) • (Ω *ᵥ Pi.single j 1) + mu) +
      g ((-√((n + 2) / 2)) • (Ω *ᵥ Pi.single j 1) + mu)) +
    (n - 2) ^ 2 / (2 ^ n * (n + 2) ^ 2) *
      ∑ σ : Fin n → Bool, g (√((n + 2) / (n - 2)) • (Ω *ᵥ msVertex 1 σ) + mu)

/-- HM, (14.41), p. 809, as printed: the vertex weight `(n − 2)/(2ⁿ(n + 2)²)`. -/
noncomputable def mgRule41Printed {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  4 / (n + 2) ^ 2 * ∑ j, (g (√((n + 2) / 2) • (Ω *ᵥ Pi.single j 1) + mu) +
      g ((-√((n + 2) / 2)) • (Ω *ᵥ Pi.single j 1) + mu)) +
    (n - 2) / (2 ^ n * (n + 2) ^ 2) *
      ∑ σ : Fin n → Bool, g (√((n + 2) / (n - 2)) • (Ω *ᵥ msVertex 1 σ) + mu)

/-- **(14.41)** (HM, p. 809), corrected: for `n ≥ 3`, (14.41) is `π^{−n/2}` times (14.40) applied
to `g(√2Ωz + µ)`, and gives `E g(x)` exactly whenever `g(√2Ωz + µ) = z^α` with `|α| ≤ 5`. -/
theorem eq_14_41 {n : ℕ} (hn : 3 ≤ n) (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) (g : (Fin n → ℝ) → ℝ) :
    mgRule41 Ω mu g = ((√π) ^ n)⁻¹ * mgRule40 n (fun z => g ((√2 • Ω) *ᵥ z + mu)) ∧
      ∀ α : Fin n → ℕ, ∑ k, α k ≤ 5 → (∀ z, g ((√2 • Ω) *ᵥ z + mu) = msMono α z) →
        ∫ x, g x * geDensity mu Ω x = mgRule41 Ω mu g := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : √2 * √(((n : ℝ) + 2) / 4) = √((n + 2) / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have ht : √2 * √(((n : ℝ) + 2) / (2 * (n - 2))) = √((n + 2) / (n - 2)) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; field_simp
  have hb : msAxisSum √(((n : ℝ) + 2) / 4) (fun z => g ((√2 • Ω) *ᵥ z + mu)) =
      ∑ j, (g (√((n + 2) / 2) • (Ω *ᵥ Pi.single j 1) + mu) +
        g ((-√((n + 2) / 2)) • (Ω *ᵥ Pi.single j 1) + mu)) := by
    unfold msAxisSum
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [mg_axis_map, mg_axis_map, hr, mul_neg, hr]
  have hv : msVertexSum √(((n : ℝ) + 2) / (2 * (n - 2))) (fun z => g ((√2 • Ω) *ᵥ z + mu)) =
      ∑ σ : Fin n → Bool, g (√((n + 2) / (n - 2)) • (Ω *ᵥ msVertex 1 σ) + mu) := by
    unfold msVertexSum
    refine Finset.sum_congr rfl fun σ _ => ?_
    beta_reduce
    rw [mg_vertex_map, ht]
  have hform : mgRule41 Ω mu g = ((√π) ^ n)⁻¹ * mgRule40 n (fun z => g ((√2 • Ω) *ᵥ z + mu)) := by
    rw [mgRule41, mgRule40, msRule, hb, hv]
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hform, fun α hα hg => ?_⟩
  rw [eq_14_29 mu hΩ g, hform]
  congr 1
  have h := (eq_14_40 hn).1 α hα
  simp only at h
  rw [show (fun z => g ((√2 • Ω) *ᵥ z + mu)) = msMono α from funext hg, h, gaussInt]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hg])

/-- HM, (14.41), p. 809, as printed: for `n ≥ 4` the printed weights do not sum to one, so the
rule fails for `g = 1`: it gives `(9n − 2)/(n + 2)²` while `E 1 = 1`. -/
theorem eq_14_41_printed_counterexample {n : ℕ} (hn : 4 ≤ n) (mu : Fin n → ℝ)
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det) :
    mgRule41Printed Ω mu (fun _ => 1) = (9 * n - 2) / (n + 2) ^ 2 ∧
      mgRule41Printed Ω mu (fun _ => 1) ≠ ∫ x, (fun _ => (1 : ℝ)) x * geDensity mu Ω x := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hval : mgRule41Printed Ω mu (fun _ => 1) = (9 * n - 2) / (n + 2) ^ 2 := by
    rw [mgRule41Printed]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  refine ⟨hval, ?_⟩
  simp only [one_mul]
  rw [eq_14_27_mass mu hΩ, hval]
  intro h
  have : (0 : ℝ) < (n + 2) ^ 2 := by positivity
  field_simp at h
  nlinarith

end HM.DifferentiationIntegration
