/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.RelativeEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exercises 8.11, 8.12 and 8.21: twisted measures and relative entropy

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.11, 8.12, 8.21, pp. 314–315, 323.

At each date `t` the histories form a finite set `N t`; `m_t(sᵗ) = βᵗ uᵢ'(cⁱ_t(sᵗ)) π_t(sᵗ)/μᵢ`
is the Arrow–Debreu price `q⁰_t(sᵗ)` by (8.5.4).

* Exercise 8.11: `b_t = Σ_{sᵗ} m_t(sᵗ)` is the price of a sure claim on one unit at `t` (a
  `t`-period zero-coupon bond) (`exercise_8_11_bond`); `π̃_t = m_t/b_t` is a probability
  measure, positive exactly where `π_t` is (`exercise_8_11_prob`); and
  `a₀ = Σ_t Σ_{sᵗ} m_t d_t = Σ_t b_t Ẽ_t d_t` (`exercise_8_11_rep`).
* Exercise 8.12: with `p⁰_t = q⁰_t/(βᵗπ_t)`, `a₀ = Σ_t Σ_{sᵗ} βᵗ p⁰_t d_t π_t = E₀ Σ βᵗ p⁰_t d_t`
  (`exercise_8_12`), using that `q⁰_t = 0` wherever `π_t = 0` (which (8.5.4) gives).
* Exercise 8.21: for densities `f > 0`, `f̃ ≥ 0` with respect to any measure, with `∫ f = ∫ f̃ = 1`,
  `ent(f, f̃) = ∫ f̃ log(f̃/f) ≥ 0` and `ent(f̃, f̃) = 0` (`exercise_8_21`), by the hints: with
  `m = f̃/f`, `ent = ∫ m log m · f` (`exercise_8_21_hint1`), `m log m ≥ m − 1`
  (`exercise_8_21_hint2`) and `∫ m f = 1` (`exercise_8_21_hint3`). The finite-state version is
  `ls_ent_nonneg` (footnote 17).
-/

namespace LS.CompleteMarkets

open Finset Real MeasureTheory

/-- LS, Exercise 8.11, p. 315: `b_t = Σ_{sᵗ} q⁰_t(sᵗ)` is the time-0 price of the payout `1` at
every date-`t` history, a `t`-period zero-coupon bond. -/
theorem exercise_8_11_bond {N : Type*} [Fintype N] (q : N → ℝ) :
    ∑ s, q s * 1 = ∑ s, q s := by simp

/-- LS, Exercise 8.11, p. 315: the twisted measure `π̃_t = m_t/b_t`, `m_t = βᵗ u'(c_t) π_t/μ`,
is a probability measure on date-`t` histories, and it is equivalent to `π_t`: `π̃_t(sᵗ) > 0`
iff `π_t(sᵗ) > 0` (given `β, μ > 0`, `u' > 0`). -/
theorem exercise_8_11_prob {N : Type*} [Fintype N] {pr du : N → ℝ} {bt mu : ℝ} (hbt : 0 < bt)
    (hmu : 0 < mu) (hpr : ∀ s, 0 ≤ pr s) (hdu : ∀ s, 0 < du s)
    (hb : 0 < ∑ s, bt * du s * pr s / mu) :
    let m : N → ℝ := fun s ↦ bt * du s * pr s / mu
    (∀ s, 0 ≤ m s / ∑ s', m s') ∧ ∑ s, m s / ∑ s', m s' = 1 ∧
      ∀ s, (0 < m s / ∑ s', m s' ↔ 0 < pr s) := by
  intro m
  have hm : ∀ s, 0 ≤ m s := fun s ↦ by simp only [m]; have := hdu s; have := hpr s; positivity
  refine ⟨fun s ↦ div_nonneg (hm s) hb.le, ?_, fun s ↦ ?_⟩
  · rw [← sum_div, div_self hb.ne']
  · rw [div_pos_iff_of_pos_right hb]
    simp only [m]
    constructor
    · intro h
      by_contra hc
      have : pr s = 0 := le_antisymm (not_lt.mp hc) (hpr s)
      rw [this] at h; simp at h
    · intro h; have := hdu s; positivity

/-- LS, Exercise 8.11, (1), p. 314: `a₀ = Σ_t Σ_{sᵗ} m_t(sᵗ) d_t(sᵗ) = Σ_t b_t Σ_{sᵗ} d_t π̃_t
= Ẽ₀ Σ_t b_t d_t`, with `b_t = Σ m_t > 0` and `π̃_t = m_t/b_t`. -/
theorem exercise_8_11_rep {N : ℕ → Type*} [∀ t, Fintype (N t)] (m d : ∀ t, N t → ℝ)
    (hb : ∀ t, 0 < ∑ s, m t s) :
    ∑' t, ∑ s, m t s * d t s = ∑' t, (∑ s', m t s') * ∑ s, d t s * (m t s / ∑ s', m t s') := by
  refine tsum_congr fun t ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  have := (hb t).ne'
  field_simp

/-- LS, Exercise 8.12, p. 315: the Harrison–Kreps representation. With
`p⁰_t(sᵗ) = q⁰_t(sᵗ)/(βᵗ π_t(sᵗ))` and `q⁰_t = 0` where `π_t = 0`,
`a₀ = Σ_t Σ_{sᵗ} q⁰_t d_t = Σ_t Σ_{sᵗ} βᵗ p⁰_t d_t π_t`. -/
theorem exercise_8_12 {N : ℕ → Type*} [∀ t, Fintype (N t)] {β : ℝ} (hβ : β ≠ 0)
    (q pr d : ∀ t, N t → ℝ) (hq0 : ∀ t s, pr t s = 0 → q t s = 0) :
    ∑' t, ∑ s, q t s * d t s = ∑' t, ∑ s, β ^ t * (q t s / (β ^ t * pr t s)) * d t s * pr t s := by
  refine tsum_congr fun t ↦ sum_congr rfl fun s _ ↦ ?_
  by_cases h : pr t s = 0
  · simp [h, hq0 t s h]
  · have : β ^ t ≠ 0 := pow_ne_zero t hβ
    field_simp

/-- LS, Exercise 8.21, Hint 2, p. 323: `m log m ≥ m − 1` for `m ≥ 0`. -/
theorem exercise_8_21_hint2 {m : ℝ} (hm : 0 ≤ m) : m - 1 ≤ m * log m := by
  rcases hm.eq_or_lt with rfl | hm
  · simp
  · have h := log_le_sub_one_of_pos (inv_pos.mpr hm)
    rw [log_inv] at h
    have h' := mul_le_mul_of_nonneg_left h hm.le
    rw [mul_sub, mul_inv_cancel₀ hm.ne', mul_one] at h'
    linarith

/-- LS, Exercise 8.21, Hint 1, p. 323: with `m = f̃/f`, `f̃ log(f̃/f) = m log m · f`. -/
theorem exercise_8_21_hint1 {Ω : Type*} {f ft : Ω → ℝ} (hf : ∀ s, 0 < f s) (s : Ω) :
    ft s * log (ft s / f s) = ft s / f s * log (ft s / f s) * f s := by
  have := (hf s).ne'
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- LS, Exercise 8.21, Hint 3, p. 323: `∫ m f = ∫ f̃ = 1`. -/
theorem exercise_8_21_hint3 {f ft : Ω → ℝ} (hf : ∀ s, 0 < f s) (hft1 : ∫ s, ft s ∂μ = 1) :
    ∫ s, ft s / f s * f s ∂μ = 1 := by
  rw [← hft1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  have := (hf s).ne'
  simp only
  field_simp

/-- LS, Exercise 8.21, p. 323: relative entropy is nonnegative and vanishes on the diagonal.
For densities `f > 0` and `f̃ ≥ 0` with `∫ f = ∫ f̃ = 1` and `f̃ log(f̃/f)` integrable,
`ent(f, f̃) = ∫ f̃ log(f̃/f) ≥ 0`, and `ent(f̃, f̃) = ∫ f̃ log(f̃/f̃) = 0`. -/
theorem exercise_8_21 {f ft : Ω → ℝ} (hf : ∀ s, 0 < f s) (hft : ∀ s, 0 ≤ ft s)
    (if1 : Integrable f μ) (ift : Integrable ft μ)
    (ient : Integrable (fun s ↦ ft s * log (ft s / f s)) μ)
    (hf1 : ∫ s, f s ∂μ = 1) (hft1 : ∫ s, ft s ∂μ = 1) :
    0 ≤ ∫ s, ft s * log (ft s / f s) ∂μ ∧ ∫ s, ft s * log (ft s / ft s) ∂μ = 0 := by
  constructor
  · have hpt : ∀ s, ft s - f s ≤ ft s * log (ft s / f s) := by
      intro s
      have h := mul_le_mul_of_nonneg_right
        (exercise_8_21_hint2 (div_nonneg (hft s) (hf s).le)) (hf s).le
      rw [← exercise_8_21_hint1 hf s, sub_mul, div_mul_cancel₀ _ (hf s).ne', one_mul] at h
      exact h
    have := integral_mono (ift.sub if1) ient hpt
    simp only [Pi.sub_apply] at this
    rw [integral_sub ift if1, hft1, hf1, sub_self] at this
    exact this
  · have : (fun s ↦ ft s * log (ft s / ft s)) = fun _ ↦ 0 := by
      funext s
      rcases (hft s).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [div_self h.ne', log_one, mul_zero]
    rw [this, integral_zero]

end LS.CompleteMarkets
