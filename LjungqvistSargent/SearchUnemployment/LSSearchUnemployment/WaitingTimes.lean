/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.McCall
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Module

/-!
# Waiting times (LS §6.3.4, pp. 168–169)

Let `λ = F(w̄)` be the probability that an offer is rejected.

* With independent offers (the product measure on `ℕ → ℝ`), the event that the first `n` offers
  are rejected and offer `n` is accepted has probability `λⁿ(1 − λ)`, i.e.
  `Prob{N = j} = (1 − λ)λ^{j−1}` (`wait_prob_first_accept`); these probabilities sum to one
  (`wait_prob_sum`).
* `N̄ = ∑ j(1 − λ)λ^{j−1} = (1 − λ)⁻¹` (`wait_mean`), and the recursive argument
  `N̄ = (1 − λ)·1 + λ(1 + N̄)` gives the same (`wait_recursive`).
* Footnote 4: the `z`-transform `∑ (1 − λ)λ^{j−1}zʲ = (1 − λ)z/(1 − λz)` (`footnote_4`) has
  derivative `1/(1 − λ)` at `z = 1` (`footnote_4_deriv`).
* The exercise on p. 169: `N̄` is weakly increasing in `c` (`wait_mean_mono_c`). It is not
  strictly increasing: with offers `0` or `10` with probability `1/2` each, `N̄ = 2` for
  `c = 1` and `c = 2` (`wait_mean_not_strictMono`). Sargent–Stachurski's
  `exercise_8_1_11` gives the pathwise version.

An offer is accepted when `w > w̄` (the text's `λ = ∫₀^w̄ dF` counts `w = w̄` as a rejection).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (wstar example_8_1_1)

/-- LS, p. 168: with independent offers, the first `n` offers are rejected (`ωᵢ ≤ w̄`) and offer
`n` is accepted with probability `λⁿ(1 − λ)`, `λ = F(w̄)`: `Prob{N = n + 1} = (1 − λ)λⁿ`. -/
theorem wait_prob_first_accept (φ : Measure ℝ) [IsProbabilityMeasure φ] (wb : ℝ) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => φ).real
        (Set.pi (↑(Finset.range (n + 1))) fun i => if i < n then Iic wb else Ioi wb) =
      lsCdf φ wb ^ n * (1 - lsCdf φ wb) := by
  rw [measureReal_def, Measure.infinitePi_pi (μ := fun _ : ℕ => φ) (fun i _ => by
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioi), Finset.prod_range_succ]
  have h1 : ∏ i ∈ Finset.range n, φ (if i < n then Iic wb else Ioi wb) = φ (Iic wb) ^ n := by
    rw [Finset.prod_congr (g := fun _ => φ (Iic wb)) rfl
      (fun i hi => by simp only [Finset.mem_range.1 hi, ↓reduceIte]),
      Finset.prod_const, Finset.card_range]
  simp only [lt_irrefl, ↓reduceIte]
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_pow]
  have h2 : (φ (Ioi wb)).toReal = 1 - lsCdf φ wb := by
    have : Ioi wb = (Iic wb)ᶜ := by ext; simp
    rw [this, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic, lsCdf]
  rw [h2, lsCdf, measureReal_def]

/-- LS, p. 168: `∑_{j ≥ 1} (1 − λ)λ^{j−1} = 1` for `0 ≤ λ < 1`. -/
theorem wait_prob_sum {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    HasSum (fun n : ℕ => (1 - lam) * lam ^ n) 1 := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - lam)
  rwa [mul_inv_cancel₀ (sub_pos.2 h1).ne'] at this

/-- LS, p. 168: the mean waiting time `N̄ = ∑_{j ≥ 1} j(1 − λ)λ^{j−1} = (1 − λ)⁻¹`. -/
theorem wait_mean {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((1 - lam) * lam ^ n)) (1 - lam)⁻¹ := by
  have hn : ‖lam‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one h0 h1)).mul_left (1 - lam)
  have hp : 1 - lam ≠ 0 := (sub_pos.2 h1).ne'
  convert h using 1
  · funext n
    ring
  · field_simp
    ring

/-- LS, p. 169: the recursion `N̄ = (1 − λ)·1 + λ(1 + N̄)` has the unique solution
`N̄ = (1 − λ)⁻¹`. -/
theorem wait_recursive {lam N : ℝ} (h1 : lam < 1) :
    N = (1 - lam) * 1 + lam * (1 + N) ↔ N = (1 - lam)⁻¹ := by
  have hp : 1 - lam ≠ 0 := (sub_pos.2 h1).ne'
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_left (by linarith)
  · intro h
    rw [h]
    field_simp
    ring

/-- **Footnote 4** (LS, p. 168): the `z`-transform of `(1 − λ)λ^{j−1}`, `j ≥ 1`, is
`(1 − λ)z/(1 − λz)` for `|λz| < 1`. -/
theorem footnote_4 {lam z : ℝ} (hz : |lam * z| < 1) :
    HasSum (fun n : ℕ => (1 - lam) * lam ^ n * z ^ (n + 1))
      ((1 - lam) * z / (1 - lam * z)) := by
  have hn : ‖lam * z‖ < 1 := by rw [Real.norm_eq_abs]; exact hz
  have h := (hasSum_geometric_of_norm_lt_one hn).mul_left ((1 - lam) * z)
  have hp : 1 - lam * z ≠ 0 := by
    have := (abs_lt.1 hz).2
    linarith
  convert h using 1
  · funext n
    rw [mul_pow, pow_succ]
    ring
  · field_simp

/-- Footnote 4 (LS, p. 168): `h′(1) = 1/(1 − λ)`, the mean waiting time. -/
theorem footnote_4_deriv {lam : ℝ} (h1 : lam < 1) :
    HasDerivAt (fun z => (1 - lam) * z / (1 - lam * z)) (1 / (1 - lam)) 1 := by
  have hp : 1 - lam ≠ 0 := (sub_pos.2 h1).ne'
  have hd : HasDerivAt (fun z => 1 - lam * z) (-lam) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul lam).const_sub 1
  have h : HasDerivAt (fun z => (1 - lam) * z / (1 - lam * z))
      (((1 - lam) * 1 * (1 - lam * 1) - (1 - lam) * 1 * -lam) / (1 - lam * 1) ^ 2) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).const_mul (1 - lam)).div hd (by simpa using hp)
  convert h using 1
  field_simp
  ring

/-- The mean waiting time `N̄ = 1/(1 − F(w̄))` as a function of `c`. -/
noncomputable def waitMean (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ℝ :=
  (1 - lsCdf φ (wstar φ hi c hβ0 hβ1))⁻¹

/-- LS, p. 169 (left to the reader): the mean waiting time is (weakly) increasing in `c`. -/
theorem wait_mean_mono_c {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hlt : lsCdf φ (wstar φ hi c₂ hβ0 hβ1) < 1) :
    waitMean φ hi c₁ hβ0 hβ1 ≤ waitMean φ hi c₂ hβ0 hβ1 := by
  have hF := lsCdf_mono φ (example_8_1_1 hi hβ0 hβ1 hc).2
  exact inv_anti₀ (sub_pos.2 hlt) (by linarith)

/-- The offer distribution of `wait_mean_not_strictMono`: `0` or `10`, each with probability
`1/2`. -/
noncomputable def waitEx : Measure ℝ :=
  (2 : ENNReal)⁻¹ • Measure.dirac 0 + (2 : ENNReal)⁻¹ • Measure.dirac 10

theorem waitEx_isProb : IsProbabilityMeasure waitEx := ⟨by
  simp [waitEx, ENNReal.inv_two_add_inv_two]⟩

theorem waitEx_integrable : Integrable id waitEx :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- Correction (LS, p. 169): the mean waiting time need not increase strictly with `c`. With
offers `0` or `10`, `F(w̄) = 1/2` whenever `0 ≤ w̄ < 10`, so `N̄ = 2` at `c = 1` and `c = 2`. -/
theorem wait_mean_not_strictMono {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    @waitMean waitEx waitEx_isProb waitEx_integrable 1 β hβ0 hβ1 = 2 ∧
      @waitMean waitEx waitEx_isProb waitEx_integrable 2 β hβ0 hβ1 = 2 := by
  have := waitEx_isProb
  have hB : ∀ᵐ x ∂waitEx, x ≤ 10 := by
    rw [waitEx, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff (p := fun x : ℝ => x ≤ 10) measurableSet_Iic).2
      (by norm_num)) _, Measure.ae_smul_measure ((ae_dirac_iff (p := fun x : ℝ => x ≤ 10)
        measurableSet_Iic).2 le_rfl) _⟩
  have hF : ∀ w : ℝ, 0 ≤ w → w < 10 → lsCdf waitEx w = 1 / 2 := fun w h0 h10 => by
    simp only [lsCdf, waitEx, measureReal_def, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    simp [h0, not_le.2 h10]
  have key : ∀ c : ℝ, 0 < c → c < 10 →
      @waitMean waitEx waitEx_isProb waitEx_integrable c β hβ0 hβ1 = 2 := fun c h0 h10 => by
    obtain ⟨h1, h2, h3⟩ := mc_wstar_bounds waitEx_integrable h0 h10 hβ0 hβ1 hB
    rw [waitMean, hF _ h2.le h3]
    norm_num
  exact ⟨key 1 (by norm_num) (by norm_num), key 2 (by norm_num) (by norm_num)⟩

end LS.SearchUnemployment
